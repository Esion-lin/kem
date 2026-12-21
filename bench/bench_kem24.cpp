// R24 Unified Constant-Time Verification, Key-Certificate Dumper, Controlled Dudect Harness,
// and Same-Platform Apple Silicon Benchmark Suite (KEM824, KEM875, KEM797, OpenSSL ML-KEM-512).
#include "../src/ct_kem24.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#include <openssl/evp.h>

using clk = std::chrono::steady_clock;

static inline double us_since(clk::time_point t0) {
    return std::chrono::duration<double, std::micro>(clk::now() - t0).count();
}

static double median_of(std::vector<double> v) {
    std::sort(v.begin(), v.end());
    size_t n = v.size();
    return (n % 2) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

struct DudectResult {
    int samples_per_class = 0;
    double mean0_us = 0.0, mean1_us = 0.0;
    double t_raw = 0.0;
    double t_crop95 = 0.0;
};

static double welch_t(const std::vector<double>& a, const std::vector<double>& b) {
    if (a.size() < 2 || b.size() < 2) return 0.0;
    double m0 = 0.0, m1 = 0.0;
    for (double x : a) m0 += x;
    for (double x : b) m1 += x;
    m0 /= double(a.size());
    m1 /= double(b.size());
    double v0 = 0.0, v1 = 0.0;
    for (double x : a) v0 += (x - m0) * (x - m0);
    for (double x : b) v1 += (x - m1) * (x - m1);
    v0 /= double(a.size() - 1);
    v1 /= double(b.size() - 1);
    double denom = std::sqrt(v0 / double(a.size()) + v1 / double(b.size()));
    return (denom > 0.0) ? ((m0 - m1) / denom) : 0.0;
}

// Controlled Dudect runner: class selection & input array construction happen STRICTLY OUTSIDE
// the timed region! Every slot `i` has its own distinct memory address (identical cache footprint
// for class 0 and class 1), and the timed loop executes ONLY `eval_slot(i)`.
template <typename EvalFn>
static DudectResult run_dudect_flat(int total_slots, const std::vector<int>& cls_of_slot, EvalFn&& eval_slot) {
    // Warm up
    for (int i = 0; i < std::min(total_slots, 400); ++i) eval_slot(i);
    std::vector<double> times(size_t(total_slots), 0.0);
    for (int i = 0; i < total_slots; ++i) {
        auto t0 = clk::now();
        eval_slot(i);
        times[size_t(i)] = us_since(t0);
    }
    std::vector<double> c0, c1;
    c0.reserve(size_t(total_slots / 2));
    c1.reserve(size_t(total_slots / 2));
    for (int i = 0; i < total_slots; ++i) {
        if (cls_of_slot[size_t(i)] == 0) c0.push_back(times[size_t(i)]);
        else c1.push_back(times[size_t(i)]);
    }
    DudectResult res;
    res.samples_per_class = int(c0.size());
    res.t_raw = welch_t(c0, c1);
    std::vector<double> all = times;
    std::sort(all.begin(), all.end());
    double cut = all[size_t(0.95 * double(all.size()))];
    std::vector<double> f0, f1;
    for (double x : c0) if (x <= cut) f0.push_back(x);
    for (double x : c1) if (x <= cut) f1.push_back(x);
    double s0 = 0.0, s1 = 0.0;
    for (double x : f0) s0 += x;
    for (double x : f1) s1 += x;
    res.mean0_us = s0 / double(f0.size());
    res.mean1_us = s1 / double(f1.size());
    res.t_crop95 = welch_t(f0, f1);
    return res;
}

static void write_int_array(std::ofstream& out, const ct24::P& a) {
    out << "[";
    for (int i = 0; i < ct24::N; ++i) {
        if (i) out << ",";
        out << a[i];
    }
    out << "]";
}

static void write_pred_json(std::ofstream& out, const ct24::Predictor& pr, const char* pk, const char* sk) {
    out << "\"" << pk << "\":[";
    for (size_t i = 0; i < pr.p.size(); ++i) {
        if (i) out << ",";
        out << pr.p[i];
    }
    out << "],\"" << sk << "\":[";
    for (int i = 0; i < ct24::N; ++i) {
        if (i) out << ",";
        out << pr.slope[i];
    }
    out << "]";
}

static void bench_openssl_mlkem512(int n_kg, int n_ops) {
    std::vector<double> t_kg, t_enc, t_dec;
    size_t pk_len = 0, ct_len = 0, ss_len = 0;
    int ok_rt = 0, ok_tamper = 0;

    EVP_PKEY* pkey = nullptr;
    for (int i = 0; i < n_kg + 10; ++i) {
        EVP_PKEY* tmp = nullptr;
        auto t0 = clk::now();
        EVP_PKEY_CTX* kctx = EVP_PKEY_CTX_new_from_name(nullptr, "ML-KEM-512", nullptr);
        ct24::require(kctx != nullptr && EVP_PKEY_keygen_init(kctx) == 1);
        ct24::require(EVP_PKEY_generate(kctx, &tmp) == 1);
        EVP_PKEY_CTX_free(kctx);
        double dt = us_since(t0);
        if (i >= 10) t_kg.push_back(dt);
        if (pkey) EVP_PKEY_free(pkey);
        pkey = tmp;
    }
    ct24::require(EVP_PKEY_get_raw_public_key(pkey, nullptr, &pk_len) == 1);

    std::vector<uint8_t> ct, ss1, ss2, ss_bad;
    {
        EVP_PKEY_CTX* ectx = EVP_PKEY_CTX_new_from_pkey(nullptr, pkey, nullptr);
        ct24::require(EVP_PKEY_encapsulate_init(ectx, nullptr) == 1);
        ct24::require(EVP_PKEY_encapsulate(ectx, nullptr, &ct_len, nullptr, &ss_len) == 1);
        EVP_PKEY_CTX_free(ectx);
    }
    ct.resize(ct_len); ss1.resize(ss_len); ss2.resize(ss_len); ss_bad.resize(ss_len);

    for (int i = 0; i < n_ops + 50; ++i) {
        size_t cl = ct_len, sl = ss_len;
        auto t0 = clk::now();
        EVP_PKEY_CTX* ectx = EVP_PKEY_CTX_new_from_pkey(nullptr, pkey, nullptr);
        ct24::require(EVP_PKEY_encapsulate_init(ectx, nullptr) == 1);
        ct24::require(EVP_PKEY_encapsulate(ectx, ct.data(), &cl, ss1.data(), &sl) == 1);
        EVP_PKEY_CTX_free(ectx);
        double de = us_since(t0);

        size_t sl2 = ss_len;
        auto t1 = clk::now();
        EVP_PKEY_CTX* dctx = EVP_PKEY_CTX_new_from_pkey(nullptr, pkey, nullptr);
        ct24::require(EVP_PKEY_decapsulate_init(dctx, nullptr) == 1);
        ct24::require(EVP_PKEY_decapsulate(dctx, ss2.data(), &sl2, ct.data(), cl) == 1);
        EVP_PKEY_CTX_free(dctx);
        double dd = us_since(t1);

        if (i >= 50) {
            t_enc.push_back(de);
            t_dec.push_back(dd);
            if (ss1 == ss2) ok_rt++;
            if (i < 100) {
                auto bad = ct;
                bad[0] ^= 0x01;
                size_t slb = ss_len;
                EVP_PKEY_CTX* bctx = EVP_PKEY_CTX_new_from_pkey(nullptr, pkey, nullptr);
                ct24::require(EVP_PKEY_decapsulate_init(bctx, nullptr) == 1);
                ct24::require(EVP_PKEY_decapsulate(bctx, ss_bad.data(), &slb, bad.data(), bad.size()) == 1);
                EVP_PKEY_CTX_free(bctx);
                if (ss_bad != ss1) ok_tamper++;
            }
        }
    }
    EVP_PKEY_free(pkey);
    std::printf("[ML-KEM-512 (OpenSSL 3.6.3)] wire=%zu+%zu=%zu B | RT=%d/%d | Tamper=%d/50 | "
                "median us: KeyGen=%.1f, Enc=%.1f, Dec=%.1f\n",
                pk_len, ct_len, pk_len + ct_len, ok_rt, n_ops, ok_tamper,
                median_of(t_kg), median_of(t_enc), median_of(t_dec));
}

int main(int argc, char** argv) {
    const std::string dump_path = (argc > 1) ? argv[1] : "results/keys_dump24.json";
    const int N_DUMP_KEYS = 5;
    const int N_BENCH_KG = 20;
    const int N_BENCH_OPS = 500;
    const int N_UNCACHED = 50;
    const int N_DUDECT = 10000; // 10,000 per class = 20,000 interleaved runs per test!

    std::printf("R24 Constant-Time KEM Verification, Controlled Dudect Audit & Apple Silicon Benchmarks\n");
    std::printf("=========================================================================================\n");

    std::ofstream jf(dump_path);
    ct24::require(bool(jf), "failed to open keys_dump24.json");
    jf << "{\n";

    for (size_t si = 0; si < ct24::SPECS.size(); ++si) {
        const auto& sp = ct24::SPECS[si];
        ct24::CtFamilyKEM kem(sp);

        // 0. Exhaustive 2048/2048 oblivious orientation-inverse verification
        kem.verify_all_orientations();

        // 0b. 100-trial empirical key-screening acceptance rate alpha
        auto [acc_pass, acc_tot] = kem.measure_acceptance(100);

        // 1. KeyGen benchmark + dump 5 real accepted keys for independent Python DFR auditor
        std::vector<double> t_kg;
        std::vector<ct24::KeyPair> dumped_keys;
        std::vector<ct24::CtFamilyKEM::PubKeyCache> pk_caches;
        for (int ki = 0; ki < N_BENCH_KG; ++ki) {
            auto le = ct24::le32(unsigned(ki + 1));
            auto svec = ct24::shake_digest(sp.domain, 0xF0, 64, {{le.data(), 4}});
            ct24::B64 seed{};
            std::copy(svec.begin(), svec.end(), seed.begin());
            auto t0 = clk::now();
            auto kp = kem.keygen_from_seed(seed);
            t_kg.push_back(us_since(t0));
            if (int(dumped_keys.size()) < N_DUMP_KEYS) {
                pk_caches.push_back(kem.parse_pk(kp.pk));
                dumped_keys.push_back(std::move(kp));
            }
        }

        jf << "  \"" << sp.name << "\": [\n";
        for (size_t k = 0; k < dumped_keys.size(); ++k) {
            const auto& dk = dumped_keys[k];
            jf << "    {\"f\":"; write_int_array(jf, dk.f);
            jf << ",\"g\":"; write_int_array(jf, dk.g);
            jf << ",\"h\":"; write_int_array(jf, dk.h);
            jf << ",\"F\":"; write_int_array(jf, dk.F);
            jf << ",\"G\":"; write_int_array(jf, dk.G);
            jf << ",\"w\":"; write_int_array(jf, dk.w);
            jf << ",\"energy_limit\":" << dk.energy_limit << ",";
            write_pred_json(jf, dk.first, "p1", "s1");
            jf << ",";
            write_pred_json(jf, dk.second, "p2", "s2");
            jf << "}" << (k + 1 < dumped_keys.size() ? "," : "") << "\n";
        }
        jf << "  ]" << (si + 1 < ct24::SPECS.size() ? "," : "") << "\n";

        // 2. End-to-end Enc/Dec correctness across all 5 keys (500 cached + 50 uncached trials)
        std::vector<double> t_enc_cached, t_enc_full, t_dec_ct, t_dec_full;
        int ok_ct_rt = 0, ok_full_rt = 0, ok_tamper = 0, fallback_cnt = 0;
        long long tot_tries = 0;

        for (int i = 0; i < N_BENCH_OPS + 50; ++i) {
            const size_t ki = size_t(i % N_DUMP_KEYS);
            const auto& kp = dumped_keys[ki];
            const auto& pc = pk_caches[ki];
            int tries = 0;
            auto t0 = clk::now();
            auto [ct, K1] = kem.encaps_bench_det(pc, unsigned(i + 1000), tries);
            double de_cached = us_since(t0);

            ct24::u64 vmask = 0;
            auto t1 = clk::now();
            auto K_ct = kem.ct_decaps_fixed(kp, ct.data(), vmask);
            double dd_ct = us_since(t1);

            bool rec = false, used_fb = false;
            auto t2 = clk::now();
            auto K_full = kem.decaps_full(kp, ct.data(), rec, used_fb);
            double dd_full = us_since(t2);

            if (i >= 50) {
                tot_tries += tries;
                t_enc_cached.push_back(de_cached);
                t_dec_ct.push_back(dd_ct);
                t_dec_full.push_back(dd_full);
                if (vmask != 0 && K_ct == K1) ok_ct_rt++;
                ct24::require(rec && K_full == K1, "decaps_full mismatch!");
                ok_full_rt++;
                if (used_fb) fallback_cnt++;

                if (i < 100) {
                    auto bad = ct;
                    bad[0] ^= 0x01;
                    ct24::u64 bmask = 1;
                    auto K_b = kem.ct_decaps_fixed(kp, bad.data(), bmask);
                    auto K_exp = kem.implicit_reject(kp, bad.data(), bad.size());
                    ct24::require(bmask == 0 && K_b == K_exp && K_b != K1, "tamper CT mismatch!");
                    ok_tamper++;
                }
            }
        }
        for (int i = 0; i < N_UNCACHED; ++i) {
            const auto& kp = dumped_keys[size_t(i % N_DUMP_KEYS)];
            int tries = 0;
            auto t0 = clk::now();
            auto pc2 = kem.parse_pk(kp.pk);
            auto [ct, K1] = kem.encaps_bench_det(pc2, unsigned(i + 9000), tries);
            t_enc_full.push_back(us_since(t0));
            (void)ct; (void)K1;
        }

        // 3. Controlled flat-array Dudect side-channel tests (ZERO class branch inside timed loop!)
        const int TOT = 2 * N_DUDECT;
        const size_t ct_len = size_t(sp.r_bytes + sp.body_bytes);
        std::mt19937_64 rng(20261221ULL + si * 97ULL);

        // 3a. Encaps Dudect: class 0 = distinct copies of fixed_msg; class 1 = distinct SHAKE random msgs
        std::vector<int> enc_cls(size_t(TOT), 0);
        for (int i = N_DUDECT; i < TOT; ++i) enc_cls[size_t(i)] = 1;
        std::shuffle(enc_cls.begin(), enc_cls.end(), rng);
        std::vector<ct24::B64> enc_msgs(static_cast<size_t>(TOT));
        ct24::B64 fixed_msg{};
        fixed_msg.fill(0x5A);
        for (int i = 0; i < TOT; ++i) {
            if (enc_cls[size_t(i)] == 0) {
                enc_msgs[size_t(i)] = fixed_msg;
            } else {
                auto le = ct24::le32(unsigned(i + 1));
                std::pair<const ct24::u8*, size_t> p[1] = {{le.data(), 4}};
                ct24::shake_digest_into(sp.domain, 0xE1, enc_msgs[size_t(i)].data(), 64, p, 1);
            }
        }
        std::vector<ct24::u8> ct_tmp(ct_len);
        ct24::B32 K_tmp{};
        volatile ct24::u64 sink = 0;
        DudectResult d_enc = run_dudect_flat(TOT, enc_cls, [&](int idx) {
            const auto& pc = pk_caches[size_t(idx % N_DUMP_KEYS)];
            sink ^= kem.ct_encaps_from_msg(pc, enc_msgs[size_t(idx)], ct_tmp.data(), K_tmp);
        });

        // 3b. Decaps Dudect: pre-generate 250 valid + 250 tampered ciphertexts across all 5 keys,
        //     replicate into distinct flat slots so class 0 & class 1 have identical memory access footprints!
        std::vector<std::vector<ct24::u8>> pool_valid(size_t(N_DUMP_KEYS) * 50), pool_bad(size_t(N_DUMP_KEYS) * 50);
        for (int k = 0; k < N_DUMP_KEYS; ++k) {
            for (int j = 0; j < 50; ++j) {
                int tr = 0;
                auto [ct, K1] = kem.encaps_bench_det(pk_caches[size_t(k)], unsigned(50000 + k * 100 + j), tr);
                (void)K1;
                auto bad = ct;
                bad[size_t((k * 17 + j) % ct_len)] ^= 0x80;
                pool_valid[size_t(k * 50 + j)] = std::move(ct);
                pool_bad[size_t(k * 50 + j)] = std::move(bad);
            }
        }
        std::vector<int> dec_cls(size_t(TOT), 0);
        for (int i = N_DUDECT; i < TOT; ++i) dec_cls[size_t(i)] = 1;
        std::shuffle(dec_cls.begin(), dec_cls.end(), rng);
        std::vector<ct24::u8> dec_cts(size_t(TOT) * ct_len);
        for (int i = 0; i < TOT; ++i) {
            int k = i % N_DUMP_KEYS;
            int j = (i / N_DUMP_KEYS) % 50;
            const auto& src = (dec_cls[size_t(i)] == 0) ? pool_valid[size_t(k * 50 + j)] : pool_bad[size_t(k * 50 + j)];
            std::memcpy(dec_cts.data() + size_t(i) * ct_len, src.data(), ct_len);
        }
        DudectResult d_dec = run_dudect_flat(TOT, dec_cls, [&](int idx) {
            ct24::u64 vm = 0;
            const auto& kp = dumped_keys[size_t(idx % N_DUMP_KEYS)];
            auto K = kem.ct_decaps_fixed(kp, dec_cts.data() + size_t(idx) * ct_len, vm);
            sink ^= vm ^ K[0];
        });

        std::printf("[%s (CT C++17)]        wire=%d+%d=%d B | alpha=%d/%d (%.1f%%) | orient=2048/2048 PASS\n",
                    sp.name, sp.pk_bytes, sp.r_bytes + sp.body_bytes, sp.pk_bytes + sp.r_bytes + sp.body_bytes,
                    acc_pass, acc_tot, 100.0 * acc_pass / acc_tot);
        std::printf("   RT: CT=%d/%d | Full=%d/%d (fb=%d) | Tamper=%d/50 | avg_tries=%.2f\n",
                    ok_ct_rt, N_BENCH_OPS, ok_full_rt, N_BENCH_OPS, fallback_cnt, ok_tamper,
                    double(tot_tries) / N_BENCH_OPS);
        std::printf("   median us: KeyGen=%.1f (%.2f ms) | Enc(cached,500)=%.1f | Enc(uncached,50)=%.1f | Dec(CT,500)=%.1f\n",
                    median_of(t_kg), median_of(t_kg) / 1000.0, median_of(t_enc_cached),
                    median_of(t_enc_full), median_of(t_dec_ct));
        std::printf("   Dudect (N=%d/cls, 5 keys, flat): Enc |t_crop95|=%.2f |t_raw|=%.2f (m0=%.1f, m1=%.1f us) | "
                    "Dec |t_crop95|=%.2f |t_raw|=%.2f (m0=%.1f, m1=%.1f us)\n",
                    N_DUDECT, std::abs(d_enc.t_crop95), std::abs(d_enc.t_raw), d_enc.mean0_us, d_enc.mean1_us,
                    std::abs(d_dec.t_crop95), std::abs(d_dec.t_raw), d_dec.mean0_us, d_dec.mean1_us);
        std::fflush(stdout);
    }
    jf << "}\n";
    jf.close();

    std::printf("-----------------------------------------------------------------------------------------\n");
    bench_openssl_mlkem512(50, 500);
    std::printf("ALL CT KEM24 + OPENSSL ML-KEM-512 BENCHMARKS COMPLETE.\n");
    return 0;
}
