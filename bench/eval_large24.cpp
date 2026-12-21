// R24 Large-Sample Evaluation:
//   1. 500-trial KeyGen certificate acceptance rate (empirical alpha with Clopper-Pearson 95% CI).
//   2. 20,000 honest ciphertexts per profile (60,000 total across 15 accepted keys) measuring:
//      - ct_decaps_fixed greedy hit rate (zero-fallback verification),
//      - decaps_full exact recovery and latency distribution (median, mean, P99, P99.9, max).
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <vector>
#include "../src/ct_kem24.hpp"

using namespace ct24;
using clk = std::chrono::steady_clock;

int main() {
    std::printf("R24 Large-Sample Acceptance (500 trials) & Decapsulation Evaluation (20,000 CTs/profile)\n");
    std::printf("========================================================================================\n");
    bool all_ok = true;
    for (const auto& sp : SPECS) {
        CtFamilyKEM kem(sp);
        auto acc = kem.measure_acceptance(500);

        std::vector<KeyPair> kps;
        std::vector<CtFamilyKEM::PubKeyCache> pcs;
        for (int k = 0; k < 5; ++k) {
            B64 seed{}; seed[0] = u8(0x10 + k); seed[32] = u8(0x80 + k);
            kps.push_back(kem.keygen_from_seed(seed));
            pcs.push_back(kem.parse_pk(kps.back().pk));
        }

        constexpr int TOTAL = 20000;
        int fixed_pass = 0, full_pass = 0, fallbacks = 0;
        std::vector<double> t_full_us;
        t_full_us.reserve(TOTAL);
        double sum_fb_us = 0.0;
        for (int i = 0; i < TOTAL; ++i) {
            int ki = i % 5;
            int tries = 0;
            auto ck = kem.encaps_bench_det(pcs[ki], unsigned(100000 + i), tries);
            u64 vm = 0;
            B32 k_fix = kem.ct_decaps_fixed(kps[ki], ck.first.data(), vm);
            if (vm != 0 && k_fix == ck.second) fixed_pass++;

            bool rec = false, fb = false;
            auto t0 = clk::now();
            B32 k_full = kem.decaps_full(kps[ki], ck.first.data(), rec, fb);
            auto t1 = clk::now();
            double us = std::chrono::duration<double, std::micro>(t1 - t0).count();
            t_full_us.push_back(us);
            if (rec && k_full == ck.second) full_pass++;
            if (fb) { fallbacks++; sum_fb_us += us; }
        }
        std::sort(t_full_us.begin(), t_full_us.end());
        double mean_us = 0.0;
        for (double x : t_full_us) mean_us += x;
        mean_us /= TOTAL;
        std::printf("[%s] alpha=%d/%d (%.2f%%) | N=%d honest CTs: ct_decaps_fixed=%d/%d (misses=%d) | decaps_full=%d/%d (fallbacks=%d)\n",
                    sp.name, acc.first, acc.second, 100.0 * acc.first / acc.second,
                    TOTAL, fixed_pass, TOTAL, TOTAL - fixed_pass, full_pass, TOTAL, fallbacks);
        if (fallbacks > 0) {
            std::printf("   decaps_full us: median=%.1f, mean=%.1f, p99=%.1f, p99.9=%.1f, max=%.1f (avg_fb=%.1f)\n",
                        t_full_us[TOTAL / 2], mean_us, t_full_us[TOTAL * 99 / 100], t_full_us[TOTAL * 999 / 1000],
                        t_full_us.back(), sum_fb_us / fallbacks);
        } else {
            std::printf("   decaps_full us: median=%.1f, mean=%.1f, p99=%.1f, p99.9=%.1f, max=%.1f (avg_fb=N/A)\n",
                        t_full_us[TOTAL / 2], mean_us, t_full_us[TOTAL * 99 / 100], t_full_us[TOTAL * 999 / 1000],
                        t_full_us.back());
        }
        if (fixed_pass != TOTAL || full_pass != TOTAL) all_ok = false;
        std::fflush(stdout);
    }
    return all_ok ? 0 : 1;
}
