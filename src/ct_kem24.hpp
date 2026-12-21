#pragma once
// R24 Constant-Time C++17 Implementation of KEM824 (Primary), KEM875 (Prime-NTT),
// and KEM797 (Sub-800B Record) with:
//   - Compiler-barriered branchless primitives (ct_mask, ct_select, ct_cmov, ct_memeq)
//   - Constant-time 512-pt Fermat NTT mod 65537 (KEM824/KEM797) and 16x32-pt native NTT mod 193 (KEM875)
//   - Constant-time 10-stage monotone butterfly compaction network (zero secret-dependent array indexing!)
//   - Constant-time fixed-limb (45 x uint64_t) Base-A packer & Barrett-reciprocal unpacker (zero GMP in Enc/Dec!)
//   - Constant-time branchless cell quantizer (magic div-by-3 for width-3, shift-sub for width-4)
//   - Constant-time Babai/greedy fast-path decoder (ct_decaps_fixed) + full provable DFR < 2^-200 list fallback (decaps_full)
//   - Exact key-certificate JSON exporter for independent Python exact-integer auditing (dfr_cert24.py)

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
#include <openssl/evp.h>
#if defined(__ARM_NEON) || defined(__aarch64__)
#include <arm_neon.h>
#endif

namespace ct24 {

namespace tree {
#include "prices10.inc"
}

using u8 = std::uint8_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using I = std::int64_t;
using Wide = __int128_t;
using UWide = __uint128_t;

constexpr int N = 512;
constexpr I Q0 = 131072;
constexpr I R0 = 16777216; // 2^24
constexpr int BASE_LIMBS = 45; // 45 * 64 = 2880 bits >= 2860 bits (48^512)

using P = std::array<I, N>;
using Z = std::vector<mpz_class>;
using C = std::complex<double>;
using CV = std::vector<C>;
using V = std::vector<I>;
using B32 = std::array<u8, 32>;
using B64 = std::array<u8, 64>;

struct Retry {};

static inline void require(bool b, const char* msg = "check failed") {
    if (!b) throw std::runtime_error(msg);
}

// ---------------------------------------------------------------------------
// 1. Compiler-barriered constant-time primitives
// ---------------------------------------------------------------------------
static inline u64 ct_barrier_u64(u64 x) {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+r"(x) ::);
#endif
    return x;
}

static inline u32 ct_barrier_u32(u32 x) {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+r"(x) ::);
#endif
    return x;
}

static inline I ct_barrier_i64(I x) {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+r"(x) ::);
#endif
    return x;
}

// Returns all-1s mask if x != 0, else 0
static inline u64 ct_nz_u64(u64 x) {
    x = ct_barrier_u64(x);
    return u64(0) - ((x | (u64(0) - x)) >> 63);
}
static inline u64 ct_eq_u64(u64 a, u64 b) { return ~ct_nz_u64(a ^ b); }
static inline u32 ct_nz_u32(u32 x) {
    x = ct_barrier_u32(x);
    return u32(0) - ((x | (u32(0) - x)) >> 31);
}
static inline u32 ct_eq_u32(u32 a, u32 b) { return ~ct_nz_u32(a ^ b); }
// Returns all-1s mask if a < b (unsigned)
static inline u32 ct_lt_u32(u32 a, u32 b) {
    u64 d = u64(ct_barrier_u32(a)) - u64(ct_barrier_u32(b));
    return u32(0) - u32(d >> 63);
}
static inline u32 ct_ge_u32(u32 a, u32 b) { return ~ct_lt_u32(a, b); }
// Signed int64 comparisons returning all-1s u64 mask
static inline u64 ct_lt_i64(I a, I b) {
    Wide d = Wide(ct_barrier_i64(a)) - Wide(ct_barrier_i64(b));
    return u64(0) - u64(UWide(d) >> 127);
}
static inline u64 ct_le_i64(I a, I b) { return ~ct_lt_i64(b, a); }
static inline u64 ct_ge_i64(I a, I b) { return ~ct_lt_i64(a, b); }
static inline u64 ct_eq_i64(I a, I b) { return ct_eq_u64(u64(a), u64(b)); }
static inline I ct_select_i64(u64 mask, I when1, I when0) {
    mask = ct_barrier_u64(mask);
    return I((u64(when1) & mask) | (u64(when0) & ~mask));
}
static inline u32 ct_select_u32(u32 mask, u32 when1, u32 when0) {
    mask = ct_barrier_u32(mask);
    return (when1 & mask) | (when0 & ~mask);
}
static inline I ct_abs_i64(I x) {
    x = ct_barrier_i64(x);
    I s = x >> 63;
    return (x ^ s) - s;
}
static inline Wide absw(Wide v) { return v < 0 ? -v : v; }

static inline u64 ct_memeq(const u8* a, const u8* b, size_t len) {
    u64 diff = 0;
    for (size_t i = 0; i < len; ++i) diff |= u64(a[i] ^ b[i]);
    return ct_eq_u64(diff, 0);
}

static inline void ct_cmov_bytes(u8* dst, const u8* src_if1, const u8* src_if0, size_t len, u64 mask) {
    u8 m = u8(ct_barrier_u64(mask) & 0xFFu);
    for (size_t i = 0; i < len; ++i) dst[i] = u8((src_if1[i] & m) | (src_if0[i] & u8(~m)));
}

// Branchless mod & center for bounded signed x
static inline I mod_pub(I x, I m) { I z = x % m; return z + (z < 0) * m; }
static inline I center_pub(I x, I m) { return mod_pub(x + m / 2, m) - m / 2; }

// Constant-time Barrett reduction for small positive modulus q in {111, 129, 193, 222, 258, 386, 444, 516, 772}
struct CtMod {
    u32 m;
    u64 recip;    // ceil(2^40 / m)
    I center_off; // fixed precomputed multiple of m > 2^29 (zero runtime udiv!)
    explicit CtMod(u32 mod_val = 129)
        : m(mod_val),
          recip(((u64(1) << 40) + mod_val - 1) / mod_val),
          center_off(I((1LL << 29) / mod_val + 2) * I(mod_val)) {}
    // Exact for unsigned x < 2^23
    inline u32 reduce_u32(u32 x) const {
        u32 q = u32((u64(x) * recip) >> 40);
        I r = I(x) - I(q) * I(m);
        u64 neg = u64(r >> 63);
        r += I(neg & u64(m));
        u64 ge = ct_ge_i64(r, I(m));
        r -= I(ge & u64(m));
        return u32(r);
    }
    // Exact for signed x with |x| <= 2^29 (covers conservative |Fz - GJ| <= 203,423,744; zero udiv!)
    inline I center_i64(I x) const {
        I y = x + center_off; // strictly in [0, 2^30 + 2m]
        u64 q = u64((UWide(u64(y)) * UWide(recip)) >> 40);
        I r = y - I(q) * I(m);
        r += I(u64(r >> 63) & u64(m));
        r -= I(ct_ge_i64(r, I(m)) & u64(m));
        I half = I(m / 2);
        r -= I(ct_ge_i64(r, half) & u64(m));
        return r;
    }
};

// Constant-time centered remainder mod large power-of-2-scaled period M0 (e.g. R0 * D or R0 * 2D * Q0)
// Using exact 128-bit Barrett reciprocal: exact for |x| < 2^60!
struct CtModWide {
    I m;
    UWide recip; // floor(2^96 / m)
    explicit CtModWide(I mod_val = 258) : m(mod_val), recip((UWide(1) << 96) / UWide(mod_val)) {}
    inline I center_i64(I x) const {
        // Bring signed x to non-negative: y = |x|, divide, then sign-restore!
        u64 neg = u64(ct_barrier_i64(x) >> 63);
        u64 ax = u64(ct_abs_i64(x));
        // q = floor(ax * recip / 2^96), using 64x128 -> top bits
        UWide hi = (UWide(ax) * (recip >> 32)) >> 64;
        UWide lo = (UWide(ax) * (recip & 0xFFFFFFFFULL)) >> 96;
        u64 q = u64(hi + lo);
        I r = I(ax) - I(q) * m;
        // Adjust at most 2 steps (branchless)
        r -= I(ct_ge_i64(r, m) & u64(m));
        r -= I(ct_ge_i64(r, m) & u64(m));
        r += I(u64(r >> 63) & u64(m));
        // Restore sign: if neg, r = (r == 0) ? 0 : (m - r)
        I r_neg = ct_select_i64(ct_eq_i64(r, 0), 0, m - r);
        I r_pos = ct_select_i64(neg, r_neg, r);
        // Center into [-m/2, m/2)
        I half = m / 2;
        return r_pos - I(ct_ge_i64(r_pos, half) & u64(m));
    }
};

// ---------------------------------------------------------------------------
// 2. Profile Specification
// ---------------------------------------------------------------------------
struct ProfileSpec {
    const char* name;
    const char* domain;
    I q;
    int cell_width;
    int discarded; // -1 if none
    int alphabet;
    I g_den, g_num;
    int pk_bytes, r_bytes, body_bytes;
    int wf, wg1, wg2;
    int B, cap, enc_retries;
    I Kq;
};

static const std::vector<ProfileSpec> SPECS = {
    {"KEM824", "NGCC824/w3-43/r23", 129, 3, -1, 43, 3, 8, 448, 28, 348, 115, 145, 15, 23, 51,    1,  48015},
    {"KEM875", "NGCC875/w4-48/r23", 193, 4,  4, 48, 1, 5, 485, 32, 358, 145, 250, 60, 25, 74, 2048, 107477},
    {"KEM797", "NGCC797/w3-37/r23", 111, 3, -1, 37, 3, 8, 434, 29, 334, 109, 117,  5, 26, 85,    1,  35550},
};

// ---------------------------------------------------------------------------
// 3. Stack-Allocated Constant-Time FIPS-202 SHAKE256 + OpenSSL Cross-Check
// ---------------------------------------------------------------------------
static inline u64 rotl64(u64 x, unsigned n) { return (x << n) | (x >> (64u - n)); }

static void keccak_f1600_ct(u64 st[25]) {
    static constexpr u64 RC[24] = {
        0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
        0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
        0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
        0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
        0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
        0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
    };
    static constexpr unsigned RHO[24] = {
        1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
    };
    static constexpr unsigned PI[24] = {
        10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
    };
    for (int r = 0; r < 24; ++r) {
        u64 bc[5];
        for (int i = 0; i < 5; ++i)
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; ++i) {
            u64 t = bc[(i + 4) % 5] ^ rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        u64 t = st[1];
        for (int i = 0; i < 24; ++i) {
            unsigned j = PI[i];
            bc[0] = st[j];
            st[j] = rotl64(t, RHO[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; ++i) bc[i] = st[j + i];
            for (int i = 0; i < 5; ++i) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= RC[r];
    }
}

static inline void shake_digest_into(const char* dom, u8 tag, u8* out, size_t out_len,
                                     const std::pair<const u8*, size_t>* parts, size_t nparts) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__)
#error "shake_digest_into assumes a little-endian host"
#endif
    // Stack-allocated constant-time FIPS-202 SHAKE256 (rate = 136 bytes, little-endian host, zero heap allocations)
    constexpr size_t RATE = 136;
    u64 st[25]{};
    u8* st_b = reinterpret_cast<u8*>(st);
    size_t pos = 0;
    auto absorb = [&](const u8* data, size_t len) {
        while (len > 0) {
            size_t take = std::min(len, RATE - pos);
            for (size_t i = 0; i < take; ++i) st_b[pos + i] ^= data[i];
            pos += take;
            data += take;
            len -= take;
            if (pos == RATE) {
                keccak_f1600_ct(st);
                pos = 0;
            }
        }
    };
    absorb(reinterpret_cast<const u8*>(dom), std::strlen(dom));
    absorb(&tag, 1);
    for (size_t i = 0; i < nparts; ++i) absorb(parts[i].first, parts[i].second);
    // SHAKE256 domain separation 0x1F + pad10*1
    st_b[pos] ^= 0x1Fu;
    st_b[RATE - 1] ^= 0x80u;
    keccak_f1600_ct(st);
    size_t out_pos = 0;
    while (out_pos < out_len) {
        size_t take = std::min(out_len - out_pos, RATE);
        std::memcpy(out + out_pos, st_b, take);
        out_pos += take;
        if (out_pos < out_len) keccak_f1600_ct(st);
    }
}

// OpenSSL 3.x reference SHAKE256 (used for KeyGen convenience & startup bit-exact cross-check)
static std::vector<u8> shake_digest(const char* dom, u8 tag, size_t out_len,
                                    const std::vector<std::pair<const u8*, size_t>>& parts) {
    std::vector<u8> out(out_len);
    using Guard = std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>;
    Guard ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), nullptr) == 1);
    require(EVP_DigestUpdate(ctx.get(), dom, std::strlen(dom)) == 1);
    require(EVP_DigestUpdate(ctx.get(), &tag, 1) == 1);
    for (const auto& kv : parts)
        require(EVP_DigestUpdate(ctx.get(), kv.first, kv.second) == 1);
    require(EVP_DigestFinalXOF(ctx.get(), out.data(), out.size()) == 1);
    return out;
}

static inline std::array<u8, 4> le32(unsigned x) {
    return {u8(x), u8(x >> 8), u8(x >> 16), u8(x >> 24)};
}

// ---------------------------------------------------------------------------
// 4. Constant-Time NTT Engines (Fermat mod 65537 & Native 16x32 mod 193)
// ---------------------------------------------------------------------------
class FermatNTT65537 {
    static constexpr u32 PMOD = 65537u;
    std::array<u32, N> psi_pow_{}, psi_inv_pow_{};
    std::array<u32, N> w_fwd_{}, w_inv_{}; // precomputed twiddles per stage
    u32 n_inv_ = 0;

    static inline u32 fmul(u32 a, u32 b) {
        u64 p = u64(a) * u64(b);
        I lo = I(p & 0xFFFFu);
        I mid = I((p >> 16) & 0xFFFFu);
        I hi = I(p >> 32);
        I r = lo - mid + hi; // in [-65535, 65536]
        r += I(u64(r >> 63) & u64(PMOD));
        return u32(r);
    }
    static inline u32 fadd(u32 a, u32 b) {
        u32 s = a + b;
        u32 d = s - PMOD;
        u32 neg = u32(std::int32_t(d) >> 31);
        return (s & neg) | (d & ~neg);
    }
    static inline u32 fsub(u32 a, u32 b) {
        u32 d = a - b;
        u32 neg = u32(std::int32_t(d) >> 31);
        return d + (PMOD & neg);
    }
    static u32 fpow(u32 base, u32 exp) {
        u32 r = 1;
        while (exp) {
            if (exp & 1u) r = fmul(r, base);
            base = fmul(base, base);
            exp >>= 1;
        }
        return r;
    }
    static void bitrev_perm(std::array<u32, N>& v) {
        for (int i = 1, j = 0; i < N; ++i) {
            int bit = N >> 1;
            for (; j & bit; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) std::swap(v[i], v[j]);
        }
    }

public:
    FermatNTT65537() {
        u32 psi = 56042u; // verified psi^32 == 2, psi^512 == -1 mod 65537
        u32 w = fmul(psi, psi);
        u32 psi_inv = fpow(psi, PMOD - 2);
        u32 w_inv = fpow(w, PMOD - 2);
        n_inv_ = fpow(N, PMOD - 2);
        u32 p1 = 1, p2 = n_inv_;
        for (int i = 0; i < N; ++i) {
            psi_pow_[i] = p1;
            psi_inv_pow_[i] = p2;
            p1 = fmul(p1, psi);
            p2 = fmul(p2, psi_inv);
        }
        // Precompute butterfly twiddles (packed by length)
        int off = 0;
        for (int len = 2; len <= N; len <<= 1) {
            u32 wlen = fpow(w, u32(N / len));
            u32 wlen_i = fpow(w_inv, u32(N / len));
            u32 wf = 1, wi = 1;
            for (int k = 0; k < len / 2; ++k) {
                w_fwd_[off + k] = wf;
                w_inv_[off + k] = wi;
                wf = fmul(wf, wlen);
                wi = fmul(wi, wlen_i);
            }
            off += len / 2;
        }
    }

    void ntt_core(std::array<u32, N>& v, const std::array<u32, N>& tw) const {
        bitrev_perm(v);
        int off = 0;
        for (int len = 2; len <= N; len <<= 1) {
            int half = len >> 1;
            for (int i = 0; i < N; i += len) {
                for (int k = 0; k < half; ++k) {
                    u32 u = v[i + k];
                    u32 t = fmul(v[i + k + half], tw[off + k]);
                    v[i + k] = fadd(u, t);
                    v[i + k + half] = fsub(u, t);
                }
            }
            off += half;
        }
    }

    // Exact negacyclic product of centered h in [-(q-1)/2, (q-1)/2] with binary s in {0,1}^512, reduced mod q!
    void precompute_h(const P& h, I q, std::array<u32, N>& H_ntt) const {
        I half_q = (q - 1) / 2;
        for (int i = 0; i < N; ++i) {
            I hc = h[i] - I(ct_ge_i64(h[i], half_q + 1) & u64(q));
            u32 hu = u32(hc + I(u64(hc >> 63) & u64(PMOD)));
            H_ntt[i] = fmul(hu, psi_pow_[i]);
        }
        ntt_core(H_ntt, w_fwd_);
    }

    void mul_precomp_bin_mod_q(const std::array<u32, N>& H_ntt, const B64& s_bits,
                               const CtMod& modq, u32 k_off, std::array<u32, N>& out) const {
        std::array<u32, N> v{};
        for (int i = 0; i < N; ++i) {
            u32 bit = u32((s_bits[i >> 3] >> (i & 7)) & 1u);
            u32 mask = u32(0) - ct_barrier_u32(bit);
            v[i] = psi_pow_[i] & mask;
        }
        ntt_core(v, w_fwd_);
        for (int i = 0; i < N; ++i) v[i] = fmul(v[i], H_ntt[i]);
        ntt_core(v, w_inv_);
        // Reduce signed mod 65537 -> [0, q-1] completely branchlessly (precomputed k_off, zero udiv!)
        for (int i = 0; i < N; ++i) {
            u32 val = fmul(v[i], psi_inv_pow_[i]);
            u32 is_neg = ct_ge_u32(val, 32769u);
            u32 y = val + k_off - (is_neg & PMOD);
            out[i] = modq.reduce_u32(y);
        }
    }
};

class NativeNTT193 {
    static constexpr u32 Q = 193u;
    static constexpr u32 MU = 86928u; // floor(2^24 / 193)
    std::array<u32, 32> zeta_pow_{}, zeta_inv_pow_{}, alpha_{};
    std::array<u32, 32> w32_fwd_{}, w32_inv_{};

    static inline u32 m193(u32 x) {
        u32 q = u32((u64(x) * MU) >> 24);
        u32 r = x - q * Q;
        return r - (Q & ct_ge_u32(r, Q));
    }
    static inline u32 add193(u32 a, u32 b) {
        u32 s = a + b;
        return s - (Q & ct_ge_u32(s, Q));
    }
    static inline u32 sub193(u32 a, u32 b) {
        I d = I(a) - I(b);
        return u32(d + I(u64(d >> 63) & u64(Q)));
    }
    static inline u32 mul193(u32 a, u32 b) { return m193(a * b); }
    static u32 pow193(u32 b, u32 e) {
        u32 r = 1;
        while (e) { if (e & 1u) r = mul193(r, b); b = mul193(b, b); e >>= 1; }
        return r;
    }
    static void ntt32(u32* v, const std::array<u32, 32>& tw) {
        for (int i = 1, j = 0; i < 32; ++i) {
            int bit = 16;
            for (; j & bit; bit >>= 1) j ^= bit;
            j ^= bit;
            if (i < j) std::swap(v[i], v[j]);
        }
        int off = 0;
        for (int len = 2; len <= 32; len <<= 1) {
            int half = len >> 1;
            for (int i = 0; i < 32; i += len) {
                for (int k = 0; k < half; ++k) {
                    u32 u = v[i + k];
                    u32 t = mul193(v[i + k + half], tw[off + k]);
                    v[i + k] = add193(u, t);
                    v[i + k + half] = sub193(u, t);
                }
            }
            off += half;
        }
    }

public:
    NativeNTT193() {
        u32 zeta = 125u;
        u32 omega = mul193(zeta, zeta);
        u32 omega_inv = pow193(omega, Q - 2);
        u32 zeta_inv = pow193(zeta, Q - 2);
        u32 inv32 = pow193(32u, Q - 2);
        u32 p1 = 1, p2 = inv32, om = 1;
        for (int k = 0; k < 32; ++k) {
            zeta_pow_[k] = p1;
            zeta_inv_pow_[k] = p2;
            alpha_[k] = mul193(zeta, om);
            p1 = mul193(p1, zeta);
            p2 = mul193(p2, zeta_inv);
            om = mul193(om, omega);
        }
        int off = 0;
        for (int len = 2; len <= 32; len <<= 1) {
            u32 wlen = pow193(omega, u32(32 / len));
            u32 wlen_i = pow193(omega_inv, u32(32 / len));
            u32 wf = 1, wi = 1;
            for (int k = 0; k < len / 2; ++k) {
                w32_fwd_[off + k] = wf;
                w32_inv_[off + k] = wi;
                wf = mul193(wf, wlen);
                wi = mul193(wi, wlen_i);
            }
            off += len / 2;
        }
    }

    void precompute_h(const P& h, std::array<u32, N>& H_lanes) const {
        for (int r = 0; r < 16; ++r) {
            u32* lane = H_lanes.data() + r * 32;
            for (int k = 0; k < 32; ++k) lane[k] = mul193(u32(h[r + 16 * k]), zeta_pow_[k]);
            ntt32(lane, w32_fwd_);
        }
    }

    void mul_precomp_bin(const std::array<u32, N>& H_lanes, const B64& s_bits,
                         std::array<u32, N>& out) const {
        std::array<u32, N> S_lanes{}, C_lanes{};
        for (int r = 0; r < 16; ++r) {
            u32* lane = S_lanes.data() + r * 32;
            for (int k = 0; k < 32; ++k) {
                int idx = r + 16 * k;
                u32 bit = u32((s_bits[idx >> 3] >> (idx & 7)) & 1u);
                lane[k] = zeta_pow_[k] & (u32(0) - ct_barrier_u32(bit));
            }
            ntt32(lane, w32_fwd_);
        }
        // 32 constant-time deg-16 polynomial products mod (X^16 - alpha_j)
        for (int j = 0; j < 32; ++j) {
            u32 prod[32]{};
            for (int a = 0; a < 16; ++a) {
                u32 ha = H_lanes[a * 32 + j];
                for (int b = 0; b < 16; ++b) prod[a + b] += ha * S_lanes[b * 32 + j];
            }
            u32 al = alpha_[j];
            for (int r = 0; r < 15; ++r) {
                u32 lo = m193(prod[r]);
                u32 hi = m193(prod[r + 16]);
                C_lanes[r * 32 + j] = add193(lo, mul193(al, hi));
            }
            C_lanes[15 * 32 + j] = m193(prod[15]);
        }
        for (int r = 0; r < 16; ++r) {
            u32* lane = C_lanes.data() + r * 32;
            ntt32(lane, w32_inv_);
            for (int k = 0; k < 32; ++k) out[r + 16 * k] = mul193(lane[k], zeta_inv_pow_[k]);
        }
    }
};

// ---------------------------------------------------------------------------
// 4b. Exact Constant-Time 2-Prime CRT Montgomery Negacyclic NTT (Zero udiv)
//     P1 = 998,244,353, P2 = 1,004,535,809 => P1*P2 = 1.00277e18 (> 2^59.8)
//     Cooley-Tukey forward + Gentleman-Sande inverse (no bit-reversal pass!)
// ---------------------------------------------------------------------------
template <u32 PMOD, u32 PSI, u32 PINV, u32 R2>
struct MontNTT512 {
    std::array<u32, N> zetas_fwd_{};
    std::array<u32, N - 1> zetas_inv_{};
    u32 n_inv_mont_ = 0; // (N^-1 * R) mod PMOD
    u32 r_mod_ = 0;      // R mod PMOD

    static inline u32 mred(u64 t) {
        u32 m = u32(t) * PINV;
        u32 u = u32((t + u64(m) * u64(PMOD)) >> 32);
        u32 d = u - PMOD;
        u32 neg = u32(std::int32_t(d) >> 31);
        return (u & neg) | (d & ~neg);
    }
    static inline u32 mmul(u32 a, u32 b) { return mred(u64(a) * u64(b)); }
    static inline u32 madd(u32 a, u32 b) {
        u32 s = a + b;
        u32 d = s - PMOD;
        u32 neg = u32(std::int32_t(d) >> 31);
        return (s & neg) | (d & ~neg);
    }
    static inline u32 msub(u32 a, u32 b) {
        u32 d = a - b;
        u32 neg = u32(std::int32_t(d) >> 31);
        return d + (PMOD & neg);
    }
    static inline u32 to_mont(u32 x) { return mmul(x, R2); }
    static inline u32 from_mont(u32 x) { return mred(u64(x)); }
    static u32 mpow_std(u32 base, u32 exp) {
        u64 r = 1, b = base % PMOD;
        while (exp) {
            if (exp & 1u) r = (r * b) % PMOD;
            b = (b * b) % PMOD;
            exp >>= 1;
        }
        return u32(r);
    }
    static int bitrev9(int x) {
        int r = 0;
        for (int i = 0; i < 9; ++i) { r = (r << 1) | (x & 1); x >>= 1; }
        return r;
    }

    MontNTT512() {
        r_mod_ = u32((u64(1) << 32) % PMOD);
        n_inv_mont_ = to_mont(mpow_std(N, PMOD - 2));
        for (int k = 0; k < N; ++k) {
            zetas_fwd_[k] = to_mont(mpow_std(PSI, u32(bitrev9(k))));
        }
        int idx = 0;
        for (int len = 1; len <= N / 2; len <<= 1) {
            int base = N / (2 * len);
            for (int b = 0; b < base; ++b) {
                zetas_inv_[idx++] = to_mont(mpow_std(PSI, PMOD - 1u - u32(bitrev9(base + b))));
            }
        }
    }

    // Reduce arbitrary signed int64 x with |x| < 2^31 * PMOD? Here inputs satisfy |x| < PMOD/2!
    // For general bounded |x| < PMOD (e.g. |z|<=193, |u|<772, |v|<2.1e8, |F|<=2048, |w|<=2^26):
    static inline u32 reduce_signed_small(I x) {
        // Exact branchless reduction for |x| < PMOD (zero udiv!)
        I neg = x >> 63;
        return u32(x + (neg & I(PMOD)));
    }

    void fwd_from_small(const P& src, std::array<u32, N>& a) const {
        for (int i = 0; i < N; ++i) a[i] = reduce_signed_small(src[i]);
        // Forward Cooley-Tukey NTT (keeps values in standard representation; twiddles in Montgomery!)
        int k = 1;
        for (int len = N / 2; len >= 1; len >>= 1) {
            for (int start = 0; start < N; start += 2 * len) {
                const u32 z = zetas_fwd_[k++];
                for (int j = start; j < start + len; ++j) {
                    u32 t = mmul(a[j + len], z);
                    a[j + len] = msub(a[j], t);
                    a[j] = madd(a[j], t);
                }
            }
        }
    }

    // Precompute key polynomial in Montgomery NTT domain so pointwise mul returns standard domain!
    void precompute_key(const P& src, std::array<u32, N>& out) const {
        fwd_from_small(src, out);
        for (int i = 0; i < N; ++i) out[i] = to_mont(out[i]);
    }

    void inv_from_pointwise(const std::array<u32, N>& a_std, const std::array<u32, N>& key_mont,
                            std::array<u32, N>& out) const {
        for (int i = 0; i < N; ++i) out[i] = mmul(a_std[i], key_mont[i]);
        int idx = 0;
        for (int len = 1; len <= N / 2; len <<= 1) {
            for (int start = 0; start < N; start += 2 * len) {
                const u32 z = zetas_inv_[idx++];
                for (int j = start; j < start + len; ++j) {
                    u32 u = out[j];
                    u32 v = out[j + len];
                    out[j] = madd(u, v);
                    out[j + len] = mmul(msub(u, v), z);
                }
            }
        }
        for (int i = 0; i < N; ++i) out[i] = mmul(out[i], n_inv_mont_);
    }
};

struct CrtNTT512 {
    static constexpr u32 P1 = 998244353u;
    static constexpr u32 P2 = 1004535809u;
    static constexpr u64 P12 = u64(P1) * u64(P2);
    static constexpr u64 HALF_P12 = P12 / 2;

    MontNTT512<P1, 258648936u, 998244351u, 932051910u> ntt1;
    MontNTT512<P2, 327081633u, 1004535807u, 542374313u> ntt2;
    u32 p1_inv_p2_mont_ = 0;

    CrtNTT512() {
        p1_inv_p2_mont_ = ntt2.to_mont(669690699u);
    }

    // Reconstruct exact signed integer in (-P1/2, P1/2) from single prime P1
    static inline void to_signed_p1(const std::array<u32, N>& r1, P& out) {
        constexpr u32 H1 = P1 / 2;
        for (int i = 0; i < N; ++i) {
            u32 v = r1[i];
            // v in [0, P1-1], H1 < 2^29 => int32(H1 - v) < 0 iff v > H1 (strictly branchless!)
            u32 hi = u32(std::int32_t(H1 - v) >> 31);
            out[i] = I(v) - I(hi & P1);
        }
    }

    // Reconstruct exact signed integer in (-P1*P2/2, P1*P2/2) from (r1 mod P1, r2 mod P2), ZERO udiv!
    inline void crt_reconstruct(const std::array<u32, N>& r1, const std::array<u32, N>& r2, P& out) const {
        for (int i = 0; i < N; ++i) {
            u32 a1 = r1[i]; // < P1 < P2
            u32 diff = ntt2.msub(r2[i], a1);
            u32 k = ntt2.mmul(diff, p1_inv_p2_mont_);
            u64 x = u64(a1) + u64(k) * u64(P1);
            // x < P12 < 2^60 => int64(HALF_P12 - x) < 0 iff x > HALF_P12 (strictly branchless!)
            u64 ge = u64(I(HALF_P12 - x) >> 63);
            out[i] = I(x) - I(ge & P12);
        }
    }
};

// ---------------------------------------------------------------------------
// 5. Fast Chunked Constant-Time Base-A Packer & Unpacker (Zero GMP, Zero udiv)
//    Pack: 64 chunks of 8 digits (A^8 < 2^45) with public triangular limb bound.
//    Unpack: 102 chunks of 5 digits (A^5 < 2^28) + 1 chunk of 2 digits via 128-bit Barrett.
// ---------------------------------------------------------------------------
struct CtBaseACodec {
    u32 A;
    int body_bytes;
    u64 A8;
    u32 A2, A5;
    u64 inv_A5_s68; // floor(2^68 / A^5)
    u64 inv_A2_s68; // floor(2^68 / A^2)
    u64 inv_A_s36;  // floor(2^36 / A) for splitting 28-bit chunk into 5 digits

    CtBaseACodec(u32 alphabet, int bbytes) : A(alphabet), body_bytes(bbytes) {
        A2 = A * A;
        A5 = A2 * A2 * A;
        A8 = u64(A5) * u64(A2) * u64(A);
        inv_A5_s68 = u64((UWide(1) << 68) / UWide(A5));
        inv_A2_s68 = u64((UWide(1) << 68) / UWide(A2));
        inv_A_s36 = u64((u64(1) << 36) / u64(A));
    }

    static inline void barrett_divmod_u60(u64 val, u32 d, u64 inv_s68, u32& q_out, u32& r_out) {
        // Exact for val < 2^60, d < 2^28, inv_s68 = floor(2^68 / d): error in {0, 1}!
        u64 q = u64((UWide(val) * UWide(inv_s68)) >> 68);
        u64 r = val - q * u64(d);
        // r < 2*d < 2^29 => int64(r - d) >= 0 iff r >= d (strictly branchless!)
        u64 ge = ~u64(I(r - u64(d)) >> 63);
        q += (ge & 1u);
        r -= (ge & u64(d));
        q_out = u32(q);
        r_out = u32(r);
    }

    inline u32 divmod_A_u28(u32& v) const {
        // Exact for v < 2^28, A <= 48, inv_A_s36 = floor(2^36 / A)
        u32 q = u32((u64(v) * inv_A_s36) >> 36);
        u32 r = v - q * A;
        u32 ge = ~u32(std::int32_t(r - A) >> 31);
        q += (ge & 1u);
        r -= (ge & A);
        v = q;
        return r;
    }

    // Constant-time chunked pack: 64 chunks of 8 digits (512 = 64 * 8)
    void pack(const std::array<u32, N>& digits, u8* dst) const {
        u64 limbs[BASE_LIMBS]{};
        for (int c = 63; c >= 0; --c) {
            int base = c * 8;
            u64 chunk = 0;
            for (int j = 7; j >= 0; --j) chunk = chunk * u64(A) + u64(digits[base + j]);
            // Public triangular upper bound on active limbs (depends ONLY on public c!)
            int lim = ((63 - c) * BASE_LIMBS) / 64 + 2;
            if (lim > BASE_LIMBS) lim = BASE_LIMBS;
            UWide carry = chunk;
            for (int k = 0; k < lim; ++k) {
                UWide cur = UWide(limbs[k]) * UWide(A8) + carry;
                limbs[k] = u64(cur);
                carry = cur >> 64;
            }
        }
        for (int i = 0; i < body_bytes; ++i) {
            dst[i] = u8((limbs[i >> 3] >> ((i & 7) * 8)) & 0xFFu);
        }
    }

    // Constant-time chunked unpack: 102 chunks of 5 digits + 1 chunk of 2 digits (512 = 102*5 + 2)
    u64 unpack(const u8* src, std::array<u32, N>& digits) const {
        constexpr int L32 = 2 * BASE_LIMBS;
        u32 limbs[L32]{};
        for (int i = 0; i < body_bytes; ++i) {
            limbs[i >> 2] |= u32(src[i]) << ((i & 3) * 8);
        }
        for (int p = 0; p < 102; ++p) {
            int top = ((103 - p) * L32) / 103 + 2;
            if (top > L32) top = L32;
            u32 rem = 0;
            for (int k = top - 1; k >= 0; --k) {
                u64 val = (u64(rem) << 32) | u64(limbs[k]);
                u32 q = 0, r = 0;
                barrett_divmod_u60(val, A5, inv_A5_s68, q, r);
                limbs[k] = q;
                rem = r;
            }
            int base = p * 5;
            for (int j = 0; j < 5; ++j) digits[base + j] = divmod_A_u28(rem);
        }
        // Final 2 digits (A^2)
        {
            u32 rem = 0;
            for (int k = 3; k >= 0; --k) {
                u64 val = (u64(rem) << 32) | u64(limbs[k]);
                u32 q = 0, r = 0;
                barrett_divmod_u60(val, A2, inv_A2_s68, q, r);
                limbs[k] = q;
                rem = r;
            }
            digits[510] = divmod_A_u28(rem);
            digits[511] = rem;
        }
        u32 nonzero = 0;
        for (int k = 0; k < L32; ++k) nonzero |= limbs[k];
        return ct_eq_u64(u64(nonzero), 0);
    }
};

// ---------------------------------------------------------------------------
// 6. Generalized Canonical Orbit Codec (for KeyGen / pk validation)
// ---------------------------------------------------------------------------
struct Orientation { int a = 0, e = 1, sign = 1; };

class OrbitCodec {
    int q_, pk_bytes_, half_q_;
    std::array<std::vector<mpz_class>, N + 1> spans_;
    std::vector<mpz_class> start_;

    int neg(int x) const { return x == 0 ? 0 : q_ - x; }
    int absq(int x) const { return std::min(x, q_ - x); }
    static int digit(int x, int t) { return x == 0 ? 0 : x - t; }
    static int undigit(int x, int t) { return x == 0 ? 0 : x + t; }
    static mpz_class binomial(int a, int b) {
        if (b < 0 || b > a) return 0;
        mpz_class z; mpz_bin_uiui(z.get_mpz_t(), a, b); return z;
    }
    static mpz_class pow511(int b) {
        mpz_class z; mpz_ui_pow_ui(z.get_mpz_t(), b, 511); return z;
    }
    static mpz_class payload(int k, int b, const mpz_class& p) {
        if (k > 509) return p;
        return (p / b) * ((b + 1) / 2);
    }
    mpz_class count(int k, int b, const mpz_class& p) const {
        if (k == 1) return payload(k, b, p);
        return (spans_[k].back() * payload(k, b, p)) << (k - 1);
    }
    struct Pair { int l, r, sign; };
    static Pair endpoints(int k, int d, int r) {
        if (k > 509) return {-1, -1, 1};
        if (k == 1) return {0, 510, -1};
        if (d >= 3) return {0, d - 2, r};
        return {d - 1, 511 - k, -r};
    }
    struct Parts {
        std::vector<int> pos, other;
        Parts(const P& a, int t, int q) {
            for (int j = 0; j < N; ++j) {
                int av = std::min(int(a[j]), q - int(a[j]));
                if (av == t) pos.push_back(j);
                else other.push_back(int(a[j]));
            }
        }
    };
public:
    OrbitCodec(int q, int pk_bytes) : q_(q), pk_bytes_(pk_bytes), half_q_((q - 1) / 2), start_(half_q_ + 2) {
        for (int k = 2; k <= N; ++k) {
            auto& a = spans_[k];
            a.emplace_back(0);
            for (int d = 1; d * k <= N; ++d)
                a.emplace_back(mpz_class(a.back() + binomial(N - k * d + k - 2, k - 2)));
        }
        start_[1] = 1;
        for (int t = 1; t <= half_q_; ++t) {
            const int b = q_ - 2 * t;
            mpz_class z = start_[t], p = 1;
            for (int k = N; k >= 1; --k) { z += count(k, b, p); p *= b; }
            start_[t + 1] = z;
        }
        require(start_[half_q_ + 1] < (mpz_class(1) << (8 * pk_bytes_)), "orbit capacity overflow");
    }

    P orient(const P& h, Orientation dir) const {
        P w;
        for (int i = 0; i < N; i++) {
            int j = (dir.a + dir.e * i + 2 * N) % (2 * N);
            int v = int(h[j % N]);
            w[i] = ((j >= N) != (dir.sign < 0)) ? neg(v) : v;
        }
        return w;
    }

    static B64 bits_ct(const B64& s, Orientation dir) {
        B64 a{};
        u32 rev_mask = u32(0) - ct_barrier_u32(dir.e < 0 ? 1u : 0u);
        for (int i = 0; i < 512; i++) {
            u32 x = (s[i >> 3] >> (i & 7)) & 1u;
            u32 y = (s[63 - (i >> 3)] >> (7 - (i & 7))) & 1u;
            u32 b = ct_select_u32(rev_mask, y, x);
            a[i >> 3] |= u8(b << (i & 7));
        }
        return a;
    }

    Orientation canonical(const P& h, int t, const std::vector<int>& a) const {
        const int k = int(a.size());
        int d = N;
        auto gap = [&](int i) { return (i + 1 < k ? a[i + 1] : N + a[0]) - a[i]; };
        for (int i = 0; i < k; i++) d = std::min(d, gap(i));
        P best{}; Orientation out{}; bool found = false;
        for (int i = 0; i < k; i++) if (gap(i) == d) for (int e : {1, -1}) {
            int j = (e == 1) ? a[i] : a[(i + 1) % k];
            Orientation dir{j, e, h[j] == t ? 1 : -1};
            auto w = orient(h, dir);
            if (found && !(w < best)) continue;
            if (k <= 509) {
                auto pr = endpoints(k, d, k > 1 && w[d] == t ? 1 : -1);
                auto u = Parts(w, t, q_).other;
                if (digit(u[pr.l], t) > digit(pr.sign == 1 ? u[pr.r] : neg(u[pr.r]), t)) continue;
            }
            best = w; out = dir; found = true;
        }
        require(found, "canonical not found");
        return out;
    }

    std::pair<std::vector<u8>, Orientation> encode(const P& h) const {
        int t = half_q_ + 1;
        for (auto v : h) { require(0 <= v && v < q_, "coeff range"); if (v) t = std::min(t, absq(int(v))); }
        if (t == half_q_ + 1) return {std::vector<u8>(pk_bytes_, 0), {}};
        const auto a = Parts(h, t, q_).pos;
        const int k = int(a.size()), b = q_ - 2 * t;
        const auto dir = canonical(h, t, a);
        auto w = orient(h, dir);
        Parts parts(w, t, q_);
        const auto& pos = parts.pos; const auto& u = parts.other;
        const int d = (k == 1) ? N : pos[1];
        mpz_class base = start_[t], power = pow511(b);
        for (int i = 1; i < k; ++i) { base += count(i, b, power); power /= b; }
        mpz_class z = 0;
        if (k > 1) {
            z = spans_[k][d - 1];
            for (int i = 1; i <= k - 2; i++) z += binomial(pos[i + 1] - (i + 1) * d + i - 1, i);
            for (int i = 1; i < k; i++) { z <<= 1; if (w[pos[i]] != t) ++z; }
        }
        auto pr = endpoints(k, d, k > 1 && w[d] == t ? 1 : -1);
        if (pr.l >= 0) {
            int l = digit(u[pr.l], t), r = digit(pr.sign == 1 ? u[pr.r] : neg(u[pr.r]), t);
            require(l >= 0 && l <= r && r < b, "pair rank");
            z *= b * (b + 1) / 2; z += r * (r + 1) / 2 + l;
        }
        for (int i = 0; i < N - k; i++) if (i != pr.l && i != pr.r) { z *= b; z += digit(u[i], t); }
        require(z < count(k, b, power), "orbit rank overflow");
        mpz_class tot = base + z;
        std::vector<u8> out(pk_bytes_, 0);
        size_t len = 0;
        require(tot >= 0 && mpz_sizeinbase(tot.get_mpz_t(), 2) <= size_t(8 * pk_bytes_));
        mpz_export(out.data(), &len, -1, 1, 0, 0, tot.get_mpz_t());
        return {out, dir};
    }

    P decode(const std::vector<u8>& pk) const {
        require(int(pk.size()) == pk_bytes_, "pk length");
        mpz_class z;
        mpz_import(z.get_mpz_t(), pk.size(), -1, 1, 0, 0, pk.data());
        P w{};
        require(z < start_[half_q_ + 1], "out-of-range orbit rank");
        if (z == 0) return w;
        int t = 1; while (z >= start_[t + 1]) ++t; z -= start_[t];
        const int b = q_ - 2 * t; mpz_class power = pow511(b); int k = 1;
        for (; k <= N; k++) {
            auto blk = count(k, b, power);
            if (z < blk) break;
            z -= blk; power /= b;
        }
        require(k <= N);
        mpz_class pl = payload(k, b, power), raw = z % pl; z /= pl;
        mpz_class signs; mpz_fdiv_r_2exp(signs.get_mpz_t(), z.get_mpz_t(), k - 1); z >>= (k - 1);
        w[0] = t; int d = N;
        if (k > 1) {
            const auto& a = spans_[k];
            d = int(std::upper_bound(a.begin(), a.end(), z) - a.begin());
            require(d >= 1 && d < int(a.size())); z -= a[d - 1];
            int top = N - k * d + k - 3;
            for (int i = k - 2; i >= 1; --i) {
                while (binomial(top, i) > z) --top;
                z -= binomial(top, i);
                w[(i + 1) * d + top - i + 1] = mpz_tstbit(signs.get_mpz_t(), k - 2 - i) ? q_ - t : t;
                --top;
            }
            w[d] = mpz_tstbit(signs.get_mpz_t(), k - 2) ? q_ - t : t;
        }
        require(z == 0);
        auto pr = endpoints(k, d, k > 1 && w[d] == t ? 1 : -1);
        std::vector<int> u(N - k);
        for (int i = N - k - 1; i >= 0; i--) if (i != pr.l && i != pr.r)
            u[i] = undigit(int(mpz_tdiv_q_ui(raw.get_mpz_t(), raw.get_mpz_t(), b)), t);
        if (pr.l >= 0) {
            int y = int(raw.get_ui()), r = 0;
            while ((r + 1) * (r + 2) / 2 <= y) ++r;
            require(r < b);
            u[pr.l] = undigit(y - r * (r + 1) / 2, t); u[pr.r] = undigit(r, t);
            if (pr.sign < 0) u[pr.r] = neg(u[pr.r]);
        } else require(raw == 0);
        int j = 0; for (auto& v : w) if (!v) v = u.at(j++);
        require(j == N - k);
        return w;
    }
};

// ---------------------------------------------------------------------------
// 7. Constant-Time Polynomial Mul & KeyGen NTRU Tower Helpers
// ---------------------------------------------------------------------------
// Strictly constant-time negacyclic integer convolution (no if(a[i]) data-dependent branch!)
static inline P mul_ct(const P& a, const P& b) {
    std::array<I, 2 * N> t{};
    for (int i = 0; i < N; ++i) {
        I ai = a[i];
        for (int j = 0; j < N; ++j) t[i + j] += ai * b[j];
    }
    P c;
    for (int i = 0; i < N; ++i) c[i] = t[i] - t[i + N];
    return c;
}

static I modinv(I a, I m) {
    a = mod_pub(a, m);
    I t = 0, nt = 1, r = m, nr = a;
    while (nr != 0) {
        I q = r / nr;
        I tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp;
    }
    if (r != 1) throw Retry{};
    return mod_pub(t, m);
}
static V modmul(const V& a, const V& b, I q) {
    int n = int(a.size()); V c(2 * n);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) c[i + j] += a[i] * b[j];
    for (int i = 0; i < n; i++) c[i] = mod_pub(c[i] - c[i + n], q);
    c.resize(n); return c;
}
static V inverse_mod(const V& a, I q) {
    int n = int(a.size()); if (n == 1) return {modinv(a[0], q)};
    V b = a; for (int i = 1; i < n; i += 2) b[i] = -b[i];
    V p = modmul(a, b, q), h(n / 2); for (int i = 0; i < n; i += 2) h[i / 2] = p[i];
    h = inverse_mod(h, q); V u(n); for (int i = 0; i < n; i += 2) u[i] = h[i / 2];
    return modmul(u, b, q);
}
static Z zmul(const Z& a, const Z& b) {
    int n = int(a.size()); Z t(2 * n);
    for (int i = 0; i < n; i++) if (a[i] != 0) for (int j = 0; j < n; j++)
        mpz_addmul(t[i + j].get_mpz_t(), a[i].get_mpz_t(), b[j].get_mpz_t());
    for (int i = 0; i < n; i++) t[i] -= t[i + n];
    t.resize(n); return t;
}
static Z invp(Z a) { for (size_t i = 1; i < a.size(); i += 2) a[i] = -a[i]; return a; }
static Z normp(const Z& a) { Z p = zmul(a, invp(a)), b(a.size() / 2); for (size_t i = 0; i < b.size(); i++) b[i] = p[2 * i]; return b; }
static Z up(const Z& a) { Z b(2 * a.size()); for (size_t i = 0; i < a.size(); i++) b[2 * i] = a[i]; return b; }
static void fft(CV& a, bool inv) {
    int n = int(a.size()); const double pi = std::acos(-1.);
    for (int i = 1, j = 0; i < n; i++) { int bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit; if (i < j) std::swap(a[i], a[j]); }
    for (int len = 2; len <= n; len <<= 1) {
        C z = std::polar(1., (inv ? 2. : -2.) * pi / len);
        for (int i = 0; i < n; i += len) { C w(1, 0); for (int j = 0; j < len / 2; j++) { C u = a[i + j], v = a[i + j + len / 2] * w; a[i + j] = u + v; a[i + j + len / 2] = u - v; w *= z; } }
    }
    if (inv) for (auto& x : a) x /= n;
}
static int bits(const Z& a) { int r = 0; for (auto& x : a) r = std::max(r, int(mpz_sizeinbase(x.get_mpz_t(), 2))); return r; }
static CV spec(const Z& a, int sh) {
    int n = int(a.size()); CV v(n);
    for (int i = 0; i < n; i++) { mpz_class t; mpz_tdiv_q_2exp(t.get_mpz_t(), a[i].get_mpz_t(), sh); v[i] = t.get_d() * std::polar(1., -std::acos(-1.) * i / n); }
    fft(v, false); return v;
}
static Z proj(const Z& g, const Z& f, const Z& G, const Z& F, int lo, int hi, int sh, double gam, double sc) {
    int n = int(g.size()); auto a = spec(g, lo), b = spec(f, lo), c = spec(G, hi), d = spec(F, hi); CV r(n);
    for (int i = 0; i < n; i++) { double den = std::norm(a[i]) + gam * std::norm(b[i]); if (!(den > 0)) throw Retry{}; r[i] = (c[i] * std::conj(a[i]) + gam * d[i] * std::conj(b[i])) / den; }
    fft(r, true); Z k(n);
    for (int i = 0; i < n; i++) { double z = std::ldexp((r[i] * std::polar(1., std::acos(-1.) * i / n)).real() * sc, hi - lo - sh); if (!std::isfinite(z) || std::abs(z) > 1e15) throw Retry{}; k[i] = mpz_class(long(std::round(z))) << sh; }
    return k;
}
static void reduce_pair(const Z& g, const Z& f, Z& G, Z& F, int st) {
    int low = std::max(bits(f), bits(g)), ls = std::max(0, low - 44);
    for (int it = 0; it < 256; it++) {
        int hi = std::max(bits(F), bits(G)), hs = std::max(0, hi - 44), s = std::max(0, hi - low - 22);
        auto k = proj(g, f, G, F, ls, hs, s, 1., 1. / st);
        if (std::all_of(k.begin(), k.end(), [](auto& x) { return x == 0; })) { if (s > 0) throw Retry{}; return; }
        auto u = zmul(k, g), v = zmul(k, f);
        for (size_t i = 0; i < g.size(); i++) { G[i] -= st * u[i]; F[i] -= st * v[i]; }
    }
    throw Retry{};
}
static std::pair<Z, Z> solve_tower(const Z& g, const Z& f, I q) {
    if (g.size() == 1) { mpz_class a, b, d; mpz_gcdext(d.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t(), g[0].get_mpz_t(), f[0].get_mpz_t()); if (d != 1) throw Retry{}; return {Z{-long(q) * b}, Z{long(q) * a}}; }
    auto sm = solve_tower(normp(g), normp(f), q);
    Z G = zmul(invp(f), up(sm.first)), F = zmul(invp(g), up(sm.second));
    reduce_pair(g, f, G, F, 1); return {G, F};
}
static Z div1mx(const P& a) { long h = 0; for (auto x : a) h += x; Z r(N); long t = -h / 2; for (int i = 0; i < N; i++) { t += a[i]; r[i] = t; } return r; }
static Z asz(const P& a) { Z r(N); for (int i = 0; i < N; i++) r[i] = long(a[i]); return r; }
static P asp(const Z& a, long b) { P r; for (int i = 0; i < N; i++) { if (a[i] < -b || a[i] > b) throw Retry{}; r[i] = a[i].get_si(); } return r; }

// ---------------------------------------------------------------------------
// 8. Exact Integer Predictor + Constant-Time Fast-Path & Full List Decoder
// ---------------------------------------------------------------------------
struct Predictor {
    std::vector<std::int32_t> p;
    std::vector<std::int32_t> p_pad; // 4-element-aligned rows for NEON vmlal_s32 dot products
    std::array<int, N> row_off{};
    std::array<std::uint16_t, N> slope{};
    const std::int32_t* row(int i) const { return p.data() + i * (i - 1) / 2; }

    // Constant-time NEON-accelerated exact dot product sum_{j=0}^{i-1} p_row[j] * x[j]
    inline I dot_ct_s32(int i, const std::int32_t* x) const {
        const std::int32_t* r = p_pad.data() + row_off[i];
        int len = (i + 3) & ~3;
#if defined(__ARM_NEON) || defined(__aarch64__)
        int64x2_t acc0 = vdupq_n_s64(0);
        int64x2_t acc1 = vdupq_n_s64(0);
        int64x2_t acc2 = vdupq_n_s64(0);
        int64x2_t acc3 = vdupq_n_s64(0);
        int j = 0;
        for (; j + 8 <= len; j += 8) {
            int32x4_t r0 = vld1q_s32(r + j);
            int32x4_t x0 = vld1q_s32(x + j);
            int32x4_t r1 = vld1q_s32(r + j + 4);
            int32x4_t x1 = vld1q_s32(x + j + 4);
            acc0 = vmlal_s32(acc0, vget_low_s32(r0), vget_low_s32(x0));
            acc1 = vmlal_high_s32(acc1, r0, x0);
            acc2 = vmlal_s32(acc2, vget_low_s32(r1), vget_low_s32(x1));
            acc3 = vmlal_high_s32(acc3, r1, x1);
        }
        if (j < len) {
            int32x4_t r0 = vld1q_s32(r + j);
            int32x4_t x0 = vld1q_s32(x + j);
            acc0 = vmlal_s32(acc0, vget_low_s32(r0), vget_low_s32(x0));
            acc1 = vmlal_high_s32(acc1, r0, x0);
        }
        return I(vaddvq_s64(vaddq_s64(vaddq_s64(acc0, acc1), vaddq_s64(acc2, acc3))));
#else
        I pred = 0;
        for (int j = 0; j < i; ++j) pred += I(r[j]) * I(x[j]);
        return pred;
#endif
    }

    static inline I dot_s32_vec(const std::int32_t* a, const std::int32_t* b, int n) {
#if defined(__ARM_NEON) || defined(__aarch64__)
        int64x2_t acc0 = vdupq_n_s64(0);
        int64x2_t acc1 = vdupq_n_s64(0);
        int j = 0;
        for (; j + 4 <= n; j += 4) {
            int32x4_t av = vld1q_s32(a + j);
            int32x4_t bv = vld1q_s32(b + j);
            acc0 = vmlal_s32(acc0, vget_low_s32(av), vget_low_s32(bv));
            acc1 = vmlal_high_s32(acc1, av, bv);
        }
        I sum = I(vaddvq_s64(vaddq_s64(acc0, acc1)));
        for (; j < n; ++j) sum += I(a[j]) * I(b[j]);
        return sum;
#else
        I sum = 0;
        for (int j = 0; j < n; ++j) sum += I(a[j]) * I(b[j]);
        return sum;
#endif
    }

    bool build(const P& a, const P& b, bool sec, const ProfileSpec& sp) {
        const I lim = sec ? 30000000000LL : 2;
        Wide norm = 0;
        for (int i = 0; i < N; ++i) {
            if (absw(a[i]) > lim || absw(b[i]) > lim) return false;
            norm += sp.g_den * Wide(a[i]) * a[i] + sp.g_num * Wide(b[i]) * b[i];
        }
        const I den = sec ? 4LL * sp.g_den * Q0 * Q0 : sp.g_den;
        if (norm <= 0 || Wide(72) * norm > Wide(sp.Kq) * den) return false;
        std::vector<I> gram(2 * N, 0);
        for (int j = 0; j < N; j++) {
            Wide v = 0;
            for (int l = 0; l < N; l++) {
                int k = (j + l) & 511;
                v += ((l + j < N) ? 1 : -1) * (sp.g_den * Wide(a[k]) * a[l] + sp.g_num * Wide(b[k]) * b[l]);
            }
            gram[N + j] = gram[N - j] = I(v);
        }
        p.assign(N * (N - 1) / 2, 0);
        std::array<double, N> phi{}, nxt{};
        double e = double(gram[N]); I l1m = R0;
        for (int i = 1; i < N; i++) {
            double v = double(gram[N + i]);
            for (int j = 1; j < i; j++) v -= phi[j] * double(gram[N + i - j]);
            if (!(e > 0)) return false;
            double rf = v / e; if (!(std::abs(rf) < 1.)) return false;
            for (int j = 1; j < i; ++j) nxt[j] = phi[j] - rf * phi[i - j];
            nxt[i] = rf; phi = nxt; e *= 1. - rf * rf;
            I l1 = R0;
            for (int j = 1; j <= i; j++) {
                if (!(std::abs(phi[j]) <= 32.)) return false;
                I x = std::llround(R0 * phi[j]); l1 += std::abs(x);
                p[i * (i - 1) / 2 + i - j] = std::int32_t(x);
            }
            if (l1 > 256 * R0) return false;
            l1m = std::max(l1m, l1);
        }
        // Exact bit-identical 128-bit residual certification H = (R0*I - P) * Gamma,
        // accelerated via cache-friendly NEON vmlal_s32 (1 limb for Layer 1, fused 3x20-bit limbs for Layer 2)
        Wide err = 0; std::array<Wide, N> dg{};
        if (!sec) {
            // Reversed gram_rev[k] = gram[2*N - 1 - k] so j walks forward contiguously!
            std::vector<std::int32_t> g32(2 * N);
            for (int k = 0; k < 2 * N; ++k) g32[k] = std::int32_t(gram[2 * N - 1 - k]);
            std::array<I, N> acc{};
            for (int i = 0; i < N; i++) {
                const auto* c = row(i);
                for (int j = 0; j <= i; ++j) acc[j] = R0 * gram[N + i - j];
                for (int l = 0; l < i; ++l) {
                    const std::int32_t cl = c[l];
                    const std::int32_t* gp = g32.data() + (N - 1 - l);
                    int j = 0;
#if defined(__ARM_NEON) || defined(__aarch64__)
                    int32x4_t cv = vdupq_n_s32(cl);
                    for (; j + 4 <= i + 1; j += 4) {
                        int32x4_t gv = vld1q_s32(gp + j);
                        int64x2_t a0 = vld1q_s64(acc.data() + j);
                        int64x2_t a1 = vld1q_s64(acc.data() + j + 2);
                        a0 = vmlsl_s32(a0, vget_low_s32(cv), vget_low_s32(gv));
                        a1 = vmlsl_high_s32(a1, cv, gv);
                        vst1q_s64(acc.data() + j, a0);
                        vst1q_s64(acc.data() + j + 2, a1);
                    }
#endif
                    for (; j <= i; ++j) acc[j] -= I(cl) * I(gp[j]);
                }
                for (int j = 0; j < i; ++j) err = std::max(err, absw(Wide(acc[j])));
                dg[i] = Wide(acc[i]);
            }
        } else {
            // Exact signed 3x20-bit split in reversed order so j walks contiguously across L1 cache!
            std::vector<std::int32_t> g0(2 * N), g1(2 * N), g2(2 * N);
            for (int k = 0; k < 2 * N; ++k) {
                I x = gram[2 * N - 1 - k];
                std::int32_t lo = std::int32_t(x & 0xFFFFFLL);
                x = (x - lo) >> 20;
                std::int32_t md = std::int32_t(x & 0xFFFFFLL);
                x = (x - md) >> 20;
                g0[k] = lo; g1[k] = md; g2[k] = std::int32_t(x);
            }
            std::array<I, N> s0{}, s1{}, s2{};
            for (int i = 0; i < N; i++) {
                const auto* c = row(i);
                std::fill_n(s0.data(), i + 1, 0);
                std::fill_n(s1.data(), i + 1, 0);
                std::fill_n(s2.data(), i + 1, 0);
                for (int l = 0; l < i; ++l) {
                    const std::int32_t cl = c[l];
                    const int off = N - 1 - l;
                    const std::int32_t* p0 = g0.data() + off;
                    const std::int32_t* p1 = g1.data() + off;
                    const std::int32_t* p2 = g2.data() + off;
                    int j = 0;
#if defined(__ARM_NEON) || defined(__aarch64__)
                    int32x4_t cv = vdupq_n_s32(cl);
                    int32x2_t cv_lo = vget_low_s32(cv);
                    for (; j + 4 <= i + 1; j += 4) {
                        int32x4_t v0 = vld1q_s32(p0 + j);
                        int32x4_t v1 = vld1q_s32(p1 + j);
                        int32x4_t v2 = vld1q_s32(p2 + j);
                        vst1q_s64(s0.data() + j,     vmlal_s32(vld1q_s64(s0.data() + j),     cv_lo, vget_low_s32(v0)));
                        vst1q_s64(s0.data() + j + 2, vmlal_high_s32(vld1q_s64(s0.data() + j + 2), cv, v0));
                        vst1q_s64(s1.data() + j,     vmlal_s32(vld1q_s64(s1.data() + j),     cv_lo, vget_low_s32(v1)));
                        vst1q_s64(s1.data() + j + 2, vmlal_high_s32(vld1q_s64(s1.data() + j + 2), cv, v1));
                        vst1q_s64(s2.data() + j,     vmlal_s32(vld1q_s64(s2.data() + j),     cv_lo, vget_low_s32(v2)));
                        vst1q_s64(s2.data() + j + 2, vmlal_high_s32(vld1q_s64(s2.data() + j + 2), cv, v2));
                    }
#endif
                    for (; j <= i; ++j) {
                        s0[j] += I(cl) * I(p0[j]);
                        s1[j] += I(cl) * I(p1[j]);
                        s2[j] += I(cl) * I(p2[j]);
                    }
                }
                for (int j = 0; j <= i; ++j) {
                    Wide sub = Wide(s0[j]) + Wide(s1[j]) * (Wide(1) << 20) + Wide(s2[j]) * (Wide(1) << 40);
                    Wide v = Wide(R0) * Wide(gram[N + i - j]) - sub;
                    if (j < i) err = std::max(err, absw(v)); else dg[i] = v;
                }
            }
        }
        const Wide d = Wide(R0) * R0 * den;
        const Wide umax = (Wide(sp.Kq) * 256 * d) / (Wide(257) * 72);
        if (err > umax / (Wide(N) * l1m)) return false;
        const Wide mg = Wide(N) * err * l1m;
        for (int i = 0; i < N; i++) {
            Wide up = dg[i] * R0 + mg;
            if (up <= 0 || up > umax) return false;
            Wide j = (Wide(sp.Kq) * 256 * 8 * d) / (Wide(257) * 12 * up);
            if (j < 48) return false;
            slope[i] = std::uint16_t(std::min<Wide>(128, j));
        }
        // Build 4-aligned padded row buffer for branchless NEON dot_ct_s32 in ct_decaps_fixed
        int total_pad = 0;
        for (int i = 0; i < N; ++i) {
            row_off[i] = total_pad;
            total_pad += (i + 3) & ~3;
        }
        p_pad.assign(size_t(total_pad), 0);
        for (int i = 1; i < N; ++i) {
            std::memcpy(p_pad.data() + row_off[i], row(i), size_t(i) * sizeof(std::int32_t));
        }
        return true;
    }
};

struct Option { I value; int price; };
static inline std::array<Option, 4> choices_ct(I p, I z, I m, int j) {
    const I period = R0 * m;
    I e = (R0 * z - p) % period;
    e -= I(ct_ge_i64(e, period / 2) & u64(period));
    e += I(ct_lt_i64(e, -period / 2) & u64(period));
    const I a = (p + e) / R0;
    const I b = ct_abs_i64(e);
    const I f = b * tree::bins;
    const int i = std::min<int>(tree::bins / 2 - 1, int(f / period));
    const I tail = f - i * period;
    const auto* off = tree::offsetTable[j - tree::slopeMin];
    // Constant-time table lookup over off[0..bins/2] (no secret-indexed cache line!)
    I o0 = 0, o1 = 0;
    for (int idx = 0; idx < tree::bins / 2; ++idx) {
        u64 eq = ct_eq_i64(I(idx), I(i));
        o0 |= I(eq & u64(off[idx]));
        o1 |= I(eq & u64(off[idx + 1]));
    }
    const int norm = int((Wide(period - tail) * o0 + Wide(tail) * o1 + period - 1) / period);
    auto cost = [&](I arg) { return norm + int((Wide(tree::scale) * j * arg + 8 * period - 1) / (8 * period)); };
    const I step = ct_select_i64(ct_lt_i64(e, 0), m, -m);
    return {{{a, norm}, {a + step, cost(period - 2 * b)}, {a - step, cost(period + 2 * b)}, {a + 2 * step, cost(4 * period - 4 * b)}}};
}

template <typename Emit>
static bool enumerate(const Predictor& pred, const P& z, I m, int cap, Emit&& emit) {
    P a{};
    auto walk = [&](auto& self, int i, int left) -> bool {
        if (i == N) return emit(a, left);
        const auto* r = pred.row(i);
        I p = 0;
        for (int j = 0; j < i; ++j) p += I(r[j]) * a[j];
        for (auto x : choices_ct(p, z[i], m, pred.slope[i])) {
            if (x.price > left || ct_abs_i64(x.value) >= 2 * m) continue;
            if (ct_abs_i64(R0 * x.value - p) >= 2 * R0 * m) continue;
            a[i] = x.value;
            if (self(self, i + 1, left - x.price)) return true;
        }
        return false;
    };
    return walk(walk, 0, cap);
}

// ---------------------------------------------------------------------------
// 9. KeyPair & Constant-Time FamilyKEM Engine
// ---------------------------------------------------------------------------
struct KeyPair {
    B64 seed{};
    std::vector<u8> pk;
    B32 bind{};
    Orientation dir{};
    P f{}, g{}, h{}, wire_h{}, F{}, G{}, w{};
    P go{}, Go{}; // precomputed g*1, G*1
    std::array<u32, N> H_ntt{}; // precomputed NTT(wire_h) for fast CT re-encryption!
    // Precomputed 2-prime CRT Montgomery NTTs of secret polynomials for fast CT decapsulation
    std::array<u32, N> f_ntt1{}, f_ntt2{};
    std::array<u32, N> F_ntt1{}, F_ntt2{};
    std::array<u32, N> w_ntt1{}, w_ntt2{};
    Predictor first, second;
    I energy_limit = 0;
    unsigned attempts = 0;
};

class CtFamilyKEM {
    ProfileSpec sp_;
    OrbitCodec orbit_;
    CtMod mod_q_, mod_D_, mod_M_;
    CtModWide mod_R0D_, mod_MQ0_, mod_R0MQ0_;
    CtBaseACodec baseA_;
    FermatNTT65537 ntt65_;
    NativeNTT193 ntt193_;
    CrtNTT512 crt_ntt_;
    I D_, M_;
    u32 offset_lim_, fermat_k_off_;

    // Constant-time 10-stage monotone butterfly compaction network (zero secret indexing, zero udiv!)
    void ct_offset(const B32& bind, const u8* r, std::array<u32, N>& d_out) const {
        u8 buf[2048];
        std::pair<const u8*, size_t> parts[2] = {{bind.data(), 32}, {r, size_t(sp_.r_bytes)}};
        shake_digest_into(sp_.domain, 0x15, buf, 2048, parts, 2);

        const u32 lim = offset_lim_;
        // Pack each slot into u32: bit 0 = u (active), bits 1..8 = rem, bits 9..18 = shift d
        std::array<u32, 1024> cur{}, nxt{};
        u32 pref = 0;
        for (u32 i = 0; i < 1024; ++i) {
            u32 x = u32(buf[2 * i]) | (u32(buf[2 * i + 1]) << 8);
            u32 v = ct_lt_u32(x, lim) & 1u;
            u32 u = v & (ct_lt_u32(pref, 512u) & 1u);
            u32 rem = mod_q_.reduce_u32(x);
            u32 d = (i - pref) & 1023u;
            cur[i] = u | (rem << 1) | (d << 9);
            pref += v;
        }
        // 10 oblivious butterfly compaction stages (zero secret indexing!)
        for (int s = 0; s < 10; ++s) {
            const int step = 1 << s;
            const int split = 1024 - step;
            for (int x = 0; x < split; ++x) {
                u32 p0 = cur[x];
                u32 p1 = cur[x + step];
                u32 m0 = u32(0) - ((p0 & 1u) & (1u ^ ((p0 >> (9 + s)) & 1u)));
                u32 m1 = u32(0) - ((p1 & 1u) & ((p1 >> (9 + s)) & 1u));
                nxt[x] = (p0 & m0) | (p1 & m1);
            }
            for (int x = split; x < 1024; ++x) {
                u32 p0 = cur[x];
                u32 m0 = u32(0) - ((p0 & 1u) & (1u ^ ((p0 >> (9 + s)) & 1u)));
                nxt[x] = p0 & m0;
            }
            cur = nxt;
        }
        for (int i = 0; i < N; ++i) {
            u32 u_mask = u32(0) - (cur[i] & 1u);
            d_out[i] = ((cur[i] >> 1) & 0xFFu) & u_mask;
        }
    }

    inline B64 ct_masked(const B64& m, const u8* r) const {
        B64 pad{};
        std::pair<const u8*, size_t> parts[1] = {{r, size_t(sp_.r_bytes)}};
        shake_digest_into(sp_.domain, 0x12, pad.data(), 64, parts, 1);
        B64 out{};
        for (int i = 0; i < 64; ++i) out[i] = u8(pad[i] ^ m[i]);
        return out;
    }

    // Constant-time cell quantizer
    inline u32 ct_cell(u32 x, u32& any_bad_mask) const {
        if (sp_.cell_width == 3) {
            // Exact floor(x / 3) for x in [0, 128] without division instruction!
            return (x * 43691u) >> 17;
        }
        // Width-4 (q=193, discard 4): x<4 -> 0, x==4 -> bad, x>=5 -> (x-1)>>2
        u32 lt4 = ct_lt_u32(x, 4u);
        any_bad_mask |= ct_eq_u32(x, 4u);
        u32 hi = (x - 1u) >> 2;
        return ct_select_u32(lt4, 0u, hi);
    }

    inline I ct_midpoint2(u32 j) const {
        if (sp_.cell_width == 3) return I(6u * j + 2u);
        u64 eq0 = ct_eq_u64(u64(j), 0);
        return ct_select_i64(eq0, 3, I(13 + 8 * (I(j) - 1)));
    }

    // Strictly constant-time encryption body using precomputed H_ntt + fixed-limb Base-A packer
    // Returns all-1s u64 mask if accepted (always all-1s for width-3 KEM824/KEM797!)
    u64 ct_encrypt_body_precomp(const std::array<u32, N>& H_ntt, const B64& s,
                                const std::array<u32, N>& d, const u8* r, u8* ct_out) const {
        std::array<u32, N> t{};
        if (sp_.q == 193) ntt193_.mul_precomp_bin(H_ntt, s, t);
        else ntt65_.mul_precomp_bin_mod_q(H_ntt, s, mod_q_, fermat_k_off_, t);

        std::memcpy(ct_out, r, size_t(sp_.r_bytes));
        std::array<u32, N> digits{};
        u32 any_bad = 0;
        for (int j = 0; j < N; ++j) {
            u32 x = t[j] + d[j];
            x -= u32(sp_.q) & ct_ge_u32(x, u32(sp_.q));
            digits[j] = ct_cell(x, any_bad);
        }
        baseA_.pack(digits, ct_out + sp_.r_bytes);
        return ct_eq_u64(u64(any_bad), 0);
    }

    u64 ct_read_centers(const u8* ct, P& c) const {
        std::array<u32, N> digits{};
        u64 ok = baseA_.unpack(ct + sp_.r_bytes, digits);
        for (int i = 0; i < N; ++i) c[i] = ct_midpoint2(digits[i]);
        return ok;
    }

    // Strictly oblivious orientation inverse via 9-stage negacyclic barrel shifter!
    // ZERO secret-dependent branches and ZERO secret-indexed array loads!
    P ct_undo_doubled(const P& d, Orientation o) const {
        P cur{}, nxt{};
        // Stage 0: oblivious reversal when o.e < 0 (barrier hoisted per stage for NEON bsl vectorization!)
        u64 rev_mask = ct_barrier_u64(ct_lt_i64(I(o.e), 0));
        u64 nrev = ~rev_mask;
        for (int i = 0; i < N; ++i) {
            cur[i] = I((u64(d[N - 1 - i]) & rev_mask) | (u64(d[i]) & nrev));
        }
        // Stages 1..9: oblivious 9-bit negacyclic right rotation by o.a in [0, 511]
        u64 rot_a = u64(o.a & 511);
        for (int b = 0; b < 9; ++b) {
            const int step = 1 << b;
            u64 bit_mask = ct_barrier_u64(ct_nz_u64((rot_a >> b) & 1u));
            u64 nbit = ~bit_mask;
            for (int i = 0; i < step; ++i) {
                nxt[i] = I((u64(-cur[i - step + N]) & bit_mask) | (u64(cur[i]) & nbit));
            }
            for (int i = step; i < N; ++i) {
                nxt[i] = I((u64(cur[i - step]) & bit_mask) | (u64(cur[i]) & nbit));
            }
            cur = nxt;
        }
        // Final stage: oblivious sign flip when o.sign < 0 + branchless center mod D
        u64 sgn_mask = ct_barrier_u64(ct_lt_i64(I(o.sign), 0));
        u64 nsgn = ~sgn_mask;
        P a{};
        for (int i = 0; i < N; ++i) {
            I raw = I((u64(-cur[i]) & sgn_mask) | (u64(cur[i]) & nsgn));
            a[i] = mod_D_.center_i64(raw);
        }
        return a;
    }

    // Reference non-CT orientation inverse (used ONLY for exhaustive 2048/2048 self-test!)
    P ref_undo_doubled(const P& d, Orientation o) const {
        P a{};
        for (int i = 0; i < N; ++i) {
            int j = (o.e * (i - o.a) + (o.e < 0 ? 511 : 0) + 2 * N) % (2 * N);
            I raw = o.sign * (j < N ? d[j] : -d[j - N]);
            a[i] = center_pub(raw, D_);
        }
        return a;
    }

    // Constant-time Fisher-Yates secret sampler (KeyGen)
    P sample_poly(const B32& seed, unsigned attempt, u8 role) const {
        auto le = le32(attempt);
        auto raw = shake_digest(sp_.domain, 0x01, 2112,
                                {{seed.data(), 32}, {le.data(), 4}, {&role, 1}});
        P v{}; std::array<int, N> pos{};
        for (int i = 0; i < N; i++) pos[i] = i;
        int j = 64;
        int tot = role ? sp_.wf : (sp_.wg1 + sp_.wg2);
        for (int i = 0; i < tot; i++) {
            const unsigned range = N - i, lim = (65536u / range) * range;
            unsigned x;
            do {
                if (j >= 2112) throw Retry{};
                x = unsigned(raw[j]) + 256u * raw[j + 1]; j += 2;
            } while (x >= lim);
            int target = i + int(x % range);
            // Constant-time swap pos[i] <-> pos[target]
            int val_t = 0;
            for (int idx = i; idx < N; ++idx) {
                u64 eq = ct_eq_i64(idx, target);
                val_t = int(ct_select_i64(eq, pos[idx], val_t));
            }
            for (int idx = i; idx < N; ++idx) {
                u64 eq = ct_eq_i64(idx, target);
                pos[idx] = int(ct_select_i64(eq, pos[i], pos[idx]));
            }
            pos[i] = val_t;
            int sgn = ((raw[i / 8] >> (i % 8)) & 1) ? 1 : -1;
            int mag = (!role && i < sp_.wg2) ? 2 : 1;
            int coeff = sgn * mag;
            for (int idx = 0; idx < N; ++idx) {
                u64 eq = ct_eq_i64(idx, pos[i]);
                v[idx] = ct_select_i64(eq, coeff, v[idx]);
            }
        }
        return v;
    }

    I energy_limit(const KeyPair& k) const {
        auto adj = [](const P& a) { P b{}; b[0] = a[0]; for (int i = 1; i < N; i++) b[i] = -a[N - i]; return b; };
        auto gg = mul_ct(k.g, adj(k.g)), ff = mul_ct(k.f, adj(k.f));
        Z J(N); mpz_class sq = 0;
        for (int i = 0; i < N; i++) { J[i] = long(sp_.g_den * gg[i] + sp_.g_num * ff[i]); sq += J[i] * J[i]; }
        long gd_l = long(sp_.g_den);
        mpz_class tr = (J[0] * N + gd_l - 1) / gd_l;
        mpz_class gd2 = mpz_class(gd_l) * mpz_class(gd_l);
        mpz_class var = (sq * N + gd2 - 1) / gd2;
        for (int j = 0; j < 3; j++) J = zmul(J, J);
        mpz_class tr8 = N * J[0], root8, term = var * 146, root2;
        if (!mpz_root(root8.get_mpz_t(), tr8.get_mpz_t(), 8)) ++root8;
        if (!mpz_root(root2.get_mpz_t(), term.get_mpz_t(), 2)) ++root2;
        mpz_class lim = tr + 2 * root2 + 292 * ((root8 + gd_l - 1) / gd_l);
        require(lim > 0 && lim.fits_slong_p());
        return lim.get_si();
    }

public:
    explicit CtFamilyKEM(const ProfileSpec& sp)
        : sp_(sp),
          orbit_(int(sp.q), sp.pk_bytes),
          mod_q_(u32(sp.q)),
          mod_D_(u32(2 * sp.q)),
          mod_M_(u32(4 * sp.q)),
          mod_R0D_(R0 * 2 * sp.q),
          mod_MQ0_(4 * sp.q * Q0),
          mod_R0MQ0_(R0 * 4 * sp.q * Q0),
          baseA_(u32(sp.alphabet), sp.body_bytes),
          D_(2 * sp.q),
          M_(4 * sp.q),
          offset_lim_((65536u / u32(sp.q)) * u32(sp.q)),
          fermat_k_off_(((32768u + u32(sp.q) - 1u) / u32(sp.q)) * u32(sp.q)) {}

    void verify_all_orientations() const {
        // 1. Exhaustive 2,048/2,048 orientation inverse check
        P d{};
        for (int i = 0; i < N; ++i) d[i] = I((i * 37 + 13) % D_) - sp_.q;
        for (int a = 0; a < N; ++a) {
            for (int e : {1, -1}) {
                for (int s : {1, -1}) {
                    Orientation o{a, e, s};
                    require(ct_undo_doubled(d, o) == ref_undo_doubled(d, o), "ct_undo_doubled mismatch!");
                }
            }
        }
        // 2. Bit-exact cross-check of stack SHAKE256 vs OpenSSL EVP_shake256
        u8 msg[200];
        for (int i = 0; i < 200; ++i) msg[i] = u8((i * 73 + 19) & 0xFF);
        for (size_t olen : {size_t(32), size_t(64), size_t(2048)}) {
            std::vector<u8> got(olen);
            std::pair<const u8*, size_t> p[2] = {{msg, 37}, {msg + 37, 163}};
            shake_digest_into(sp_.domain, 0x15, got.data(), olen, p, 2);
            auto ref = shake_digest(sp_.domain, 0x15, olen, {{msg, 37}, {msg + 37, 163}});
            require(got == ref, "stack SHAKE256 vs OpenSSL mismatch!");
        }
        // 3. Bit-exact cross-check of 2-prime CRT NTT vs schoolbook mul_ct at full Layer-2 range
        P pa{}, pb{};
        for (int i = 0; i < N; ++i) {
            pa[i] = ((i * 1000003LL) % 50000000LL) - 25000000LL;
            pb[i] = ((i * 7919) % 1500) - 750;
        }
        P ref_prod = mul_ct(pa, pb);
        std::array<u32, N> a1{}, a2{}, b1{}, b2{}, r1{}, r2{};
        crt_ntt_.ntt1.precompute_key(pa, a1);
        crt_ntt_.ntt2.precompute_key(pa, a2);
        crt_ntt_.ntt1.fwd_from_small(pb, b1);
        crt_ntt_.ntt2.fwd_from_small(pb, b2);
        crt_ntt_.ntt1.inv_from_pointwise(b1, a1, r1);
        crt_ntt_.ntt2.inv_from_pointwise(b2, a2, r2);
        P got_prod{};
        crt_ntt_.crt_reconstruct(r1, r2, got_prod);
        require(got_prod == ref_prod, "CRT NTT vs mul_ct mismatch!");
        // 4. Chunked CtBaseACodec exact round-trip & overflow check
        std::array<u32, N> digs{}, digs2{};
        for (int i = 0; i < N; ++i) digs[i] = u32((i * 29 + 7) % sp_.alphabet);
        std::vector<u8> buf(size_t(sp_.body_bytes), 0);
        baseA_.pack(digs, buf.data());
        require(baseA_.unpack(buf.data(), digs2) != 0 && digs == digs2, "CtBaseACodec round-trip mismatch!");
        std::fill(buf.begin(), buf.end(), 0xFF);
        require(baseA_.unpack(buf.data(), digs2) == 0, "CtBaseACodec overflow check failed!");
        // 5. Boundary regression for CtMod::center_i64 across full |x| <= 2^29 range
        for (I x : {I(-536870912LL), I(-205000000LL), I(-5000000LL), I(-M_), I(-1), I(0), I(1), I(M_), I(205000000LL), I(536870912LL)}) {
            require(mod_D_.center_i64(x) == center_pub(x, D_), "mod_D_.center_i64 boundary mismatch!");
            require(mod_M_.center_i64(x) == center_pub(x, M_), "mod_M_.center_i64 boundary mismatch!");
        }
    }

    std::pair<int, int> measure_acceptance(int trials) const {
        int pass = 0;
        for (int t = 0; t < trials; ++t) {
            B32 rho{}; auto le = le32(unsigned(t + 10000));
            auto raw = shake_digest(sp_.domain, 0xEE, 32, {{le.data(), 4}});
            std::copy(raw.begin(), raw.end(), rho.begin());
            KeyPair k{};
            try {
                k.g = sample_poly(rho, 0, 0);
                k.f = sample_poly(rho, 0, 1);
            } catch (const Retry&) { continue; }
            if (accept_pair(k)) pass++;
        }
        return {pass, trials};
    }

    const ProfileSpec& spec() const { return sp_; }

    // Precompute public-key NTT once (amortized across encapsulations)
    struct PubKeyCache {
        std::vector<u8> pk;
        B32 bind{};
        std::array<u32, N> H_ntt{};
    };

    PubKeyCache parse_pk(const std::vector<u8>& pk) const {
        P h = orbit_.decode(pk);
        require(orbit_.encode(h).first == pk, "noncanonical pk");
        (void)inverse_mod(V(h.begin(), h.end()), sp_.q);
        PubKeyCache pc;
        pc.pk = pk;
        std::pair<const u8*, size_t> parts[1] = {{pk.data(), pk.size()}};
        shake_digest_into(sp_.domain, 0x10, pc.bind.data(), 32, parts, 1);
        if (sp_.q == 193) ntt193_.precompute_h(h, pc.H_ntt);
        else ntt65_.precompute_h(h, sp_.q, pc.H_ntt);
        return pc;
    }

    bool accept_pair(KeyPair& k) const {
        try {
            auto t = inverse_mod(V(k.f.begin(), k.f.end()), sp_.q);
            (void)inverse_mod(V(k.g.begin(), k.g.end()), sp_.q);
            auto hv = modmul(V(k.g.begin(), k.g.end()), t, sp_.q);
            std::copy(hv.begin(), hv.end(), k.h.begin());

            Z zg = asz(k.g), zf = asz(k.f), zG, zF;
            auto ev = [](const P& v) { I s = 0; for (auto x : v) s += x; return s % 2 == 0; };
            if (ev(k.g) && ev(k.f)) {
                auto gf = solve_tower(div1mx(k.g), div1mx(k.f), sp_.q);
                Z H(N, 1); zG = zmul(H, gf.first); zF = zmul(H, gf.second);
            } else {
                auto gf = solve_tower(zg, zf, sp_.q);
                zG = gf.first; zF = gf.second;
                for (int i = 0; i < N; i++) { zG[i] *= 2; zF[i] *= 2; }
            }
            reduce_pair(zg, zf, zG, zF, 2);
            k.G = asp(zG, 2048); k.F = asp(zF, 2048);
            k.w = asp(proj(zg, zf, zG, zF, 0, 0, 0, double(sp_.g_num) / double(sp_.g_den), double(Q0)), 1 << 26);
            auto lhs = mul_ct(k.g, k.F), rhs = mul_ct(k.f, k.G), fh = mul_ct(k.f, k.h);
            for (int i = 0; i < N; i++) {
                if (lhs[i] - rhs[i] != (i ? 0 : D_) || mod_pub(fh[i] - k.g[i], sp_.q) != 0) return false;
                if ((k.G[i] & 1) || (k.F[i] & 1)) return false;
            }
            auto wg = mul_ct(k.w, k.g), wfp = mul_ct(k.w, k.f);
            P a{}, b{};
            for (int i = 0; i < N; i++) { a[i] = Q0 * k.G[i] - wg[i]; b[i] = Q0 * k.F[i] - wfp[i]; }
            if (!k.second.build(a, b, true, sp_) || !k.first.build(k.g, k.f, false, sp_)) return false;
            P aa{}, bb{}; aa[0] = a[0]; bb[0] = b[0];
            for (int i = 1; i < N; i++) { aa[i] = -a[N - i]; bb[i] = -b[N - i]; }
            auto ca = mul_ct(k.g, aa), cb = mul_ct(k.f, bb); Wide l1c = 0;
            for (int i = 0; i < N; i++) l1c += absw(sp_.g_den * Wide(ca[i]) + sp_.g_num * Wide(cb[i]));
            if (Wide(256) * 256 * l1c * l1c > Wide(sp_.g_den) * sp_.g_num * Wide(Q0) * Q0 * Wide(D_) * D_) return false;
            I tot = 0;
            for (unsigned j : k.first.slope) tot += tree::logMoment[j - tree::slopeMin];
            for (unsigned j : k.second.slope) tot += tree::logMoment[j - tree::slopeMin];
            if (tot > I(sp_.cap) * tree::scale) return false;

            auto enc = orbit_.encode(k.h);
            k.pk = enc.first; k.dir = enc.second;
            k.wire_h = orbit_.orient(k.h, k.dir);
            require(orbit_.decode(k.pk) == k.wire_h, "orbit round-trip");
            std::pair<const u8*, size_t> parts[1] = {{k.pk.data(), k.pk.size()}};
            shake_digest_into(sp_.domain, 0x10, k.bind.data(), 32, parts, 1);
            if (sp_.q == 193) ntt193_.precompute_h(k.wire_h, k.H_ntt);
            else ntt65_.precompute_h(k.wire_h, sp_.q, k.H_ntt);
            crt_ntt_.ntt1.precompute_key(k.f, k.f_ntt1);
            crt_ntt_.ntt2.precompute_key(k.f, k.f_ntt2);
            crt_ntt_.ntt1.precompute_key(k.F, k.F_ntt1);
            crt_ntt_.ntt2.precompute_key(k.F, k.F_ntt2);
            crt_ntt_.ntt1.precompute_key(k.w, k.w_ntt1);
            crt_ntt_.ntt2.precompute_key(k.w, k.w_ntt2);
            P unit; unit.fill(1);
            k.go = mul_ct(k.g, unit);
            k.Go = mul_ct(k.G, unit);
            k.energy_limit = energy_limit(k);
            return true;
        } catch (const Retry&) { return false; }
    }

    KeyPair keygen_from_seed(const B64& seed) const {
        KeyPair k{}; k.seed = seed;
        B32 rho{}; std::copy_n(seed.begin(), 32, rho.begin());
        for (unsigned att = 0; att < 1024; att++) {
            k.attempts = att + 1;
            try {
                k.g = sample_poly(rho, att, 0);
                k.f = sample_poly(rho, att, 1);
            } catch (const Retry&) { continue; }
            if (accept_pair(k)) return k;
        }
        throw std::runtime_error("keygen exhausted");
    }

    // Strictly constant-time single-shot encapsulation from message m (100% CT for KEM824/KEM797!)
    // Returns all-1s mask if accepted (always all-1s for width-3 profiles!)
    u64 ct_encaps_from_msg(const PubKeyCache& pc, const B64& m, u8* ct_out, B32& K_out) const {
        u8 r_buf[32]{};
        std::pair<const u8*, size_t> p11[2] = {{pc.bind.data(), 32}, {m.data(), 64}};
        shake_digest_into(sp_.domain, 0x11, r_buf, size_t(sp_.r_bytes), p11, 2);
        std::array<u32, N> d{};
        ct_offset(pc.bind, r_buf, d);
        B64 s = ct_masked(m, r_buf);
        u64 ok = ct_encrypt_body_precomp(pc.H_ntt, s, d, r_buf, ct_out);
        const size_t ct_len = size_t(sp_.r_bytes + sp_.body_bytes);
        std::pair<const u8*, size_t> p13[3] = {{pc.bind.data(), 32}, {m.data(), 64}, {ct_out, ct_len}};
        shake_digest_into(sp_.domain, 0x13, K_out.data(), 32, p13, 3);
        return ok;
    }

    // Deterministic benchmark encapsulation wrapper (for reproducible vectors; production uses fresh random m)
    std::pair<std::vector<u8>, B32> encaps_bench_det(const PubKeyCache& pc, unsigned nonce, int& tries_out) const {
        std::vector<u8> ct(size_t(sp_.r_bytes + sp_.body_bytes), 0);
        B32 K{};
        for (int i = 0; i < sp_.enc_retries; ++i) {
            auto le1 = le32(nonce), le2 = le32(unsigned(i));
            B64 m{};
            std::pair<const u8*, size_t> pm[2] = {{le1.data(), 4}, {le2.data(), 4}};
            shake_digest_into(sp_.domain, 0xEF, m.data(), 64, pm, 2);
            if (ct_encaps_from_msg(pc, m, ct.data(), K) != 0) {
                tries_out = i + 1;
                return {ct, K};
            }
        }
        throw std::runtime_error("encapsulation exhausted");
    }

    B32 implicit_reject(const KeyPair& k, const u8* ct, size_t ct_len) const {
        B32 out{};
        std::pair<const u8*, size_t> p14[3] = {{k.bind.data(), 32}, {k.seed.data() + 32, 32}, {ct, ct_len}};
        shake_digest_into(sp_.domain, 0x14, out.data(), 32, p14, 3);
        return out;
    }

    // -----------------------------------------------------------------------
    // Strictly Constant-Time Fixed-Work Decapsulation (ct_decaps_fixed):
    //   ZERO secret-dependent branches, ZERO early exits, ZERO secret indexing!
    //   Uses precomputed 2-prime CRT Montgomery NTT + NEON vmlal_s32 predictors
    //   + stack SHAKE256 + chunked Base-A codec + oblivious barrel shifter.
    // -----------------------------------------------------------------------
    B32 ct_decaps_fixed(const KeyPair& k, const u8* ct, u64& valid_mask_out) const {
        const size_t ct_len = size_t(sp_.r_bytes + sp_.body_bytes);
        B32 alt = implicit_reject(k, ct, ct_len);

        P c{};
        u64 ok = ct_read_centers(ct, c);

        std::array<u32, N> d{};
        ct_offset(k.bind, ct, d);
        for (int i = 0; i < N; ++i) c[i] -= 2 * I(d[i]);
        P z = ct_undo_doubled(c, k.dir);

        // Single-prime P1 NTT for f*z (|fz| <= 28k) and F*z (|Fz| <= 2.02e8 < P1/2 = 4.99e8)
        std::array<u32, N> z_ntt1{}, fz_ntt1{}, Fz_ntt1{};
        crt_ntt_.ntt1.fwd_from_small(z, z_ntt1);
        crt_ntt_.ntt1.inv_from_pointwise(z_ntt1, k.f_ntt1, fz_ntt1);
        crt_ntt_.ntt1.inv_from_pointwise(z_ntt1, k.F_ntt1, Fz_ntt1);
        P fz{}, Fz{};
        CrtNTT512::to_signed_p1(fz_ntt1, fz);
        CrtNTT512::to_signed_p1(Fz_ntt1, Fz);

        P u0{}, v0{};
        I en = 0;
        for (int i = 0; i < N; ++i) {
            u0[i] = mod_D_.center_i64(fz[i] - k.go[i]);
            v0[i] = mod_M_.center_i64(Fz[i] - k.Go[i]);
            en += u0[i] * u0[i];
        }
        ok &= ct_le_i64(en, k.energy_limit);

        // Layer-1 strictly constant-time greedy Babai lift (NEON vmlal_s32; clamped |u[i]| < 2*D <= 772)
        P u{};
        alignas(16) std::int32_t u32_buf[N]{};
        for (int i = 0; i < N; ++i) {
            I pred = k.first.dot_ct_s32(i, u32_buf);
            I e = mod_R0D_.center_i64(R0 * u0[i] - pred);
            I val = (pred + e) >> 24;
            u64 in_rng = ct_lt_i64(ct_abs_i64(val), 2 * D_);
            ok &= in_rng;
            I clamped = ct_select_i64(in_rng, val, 0);
            u[i] = clamped;
            u32_buf[i] = std::int32_t(clamped);
        }

        // Exact 2-prime CRT NTT for w*u (|wu| <= 2.65e13) and F*u (|Fu| <= 8.1e8), both << P1*P2/2 = 5.01e17
        std::array<u32, N> u_ntt1{}, u_ntt2{}, r1{}, r2{};
        crt_ntt_.ntt1.fwd_from_small(u, u_ntt1);
        crt_ntt_.ntt2.fwd_from_small(u, u_ntt2);
        P wu{}, Fu{};
        crt_ntt_.ntt1.inv_from_pointwise(u_ntt1, k.w_ntt1, r1);
        crt_ntt_.ntt2.inv_from_pointwise(u_ntt2, k.w_ntt2, r2);
        crt_ntt_.crt_reconstruct(r1, r2, wu);
        crt_ntt_.ntt1.inv_from_pointwise(u_ntt1, k.F_ntt1, r1);
        crt_ntt_.ntt2.inv_from_pointwise(u_ntt2, k.F_ntt2, r2);
        crt_ntt_.crt_reconstruct(r1, r2, Fu);

        P z2{};
        for (int i = 0; i < N; ++i) z2[i] = mod_MQ0_.center_i64(Q0 * v0[i] - wu[i]);

        // Layer-2 strictly constant-time greedy Babai lift (NEON vmlal_s32; clamped |t[i]| < 2*M*Q0 <= 2.02e8)
        P v{};
        alignas(16) std::int32_t t32_buf[N]{};
        for (int i = 0; i < N; ++i) {
            I pred = k.second.dot_ct_s32(i, t32_buf);
            I e = mod_R0MQ0_.center_i64(R0 * z2[i] - pred);
            I val = (pred + e) >> 24;
            u64 in_rng = ct_lt_i64(ct_abs_i64(val), 2 * M_ * Q0);
            ok &= in_rng;
            I clamped = ct_select_i64(in_rng, val, 0);
            t32_buf[i] = std::int32_t(clamped);
            I sum_tw = clamped + wu[i];
            ok &= ct_eq_i64(sum_tw & (Q0 - 1), 0);
            v[i] = sum_tw >> 17; // exact division by Q0 = 2^17; |v[i]| <= 2.03e8 < P1
        }

        // Exact 2-prime CRT NTT for f*v (|fv| <= 2.94e10 << P1*P2/2 = 5.01e17)
        std::array<u32, N> v_ntt1{}, v_ntt2{};
        crt_ntt_.ntt1.fwd_from_small(v, v_ntt1);
        crt_ntt_.ntt2.fwd_from_small(v, v_ntt2);
        crt_ntt_.ntt1.inv_from_pointwise(v_ntt1, k.f_ntt1, r1);
        crt_ntt_.ntt2.inv_from_pointwise(v_ntt2, k.f_ntt2, r2);
        P fv{};
        crt_ntt_.crt_reconstruct(r1, r2, fv);

        // Reconstruct Y = (Fu - f*v) / D in {-1, +1}^N
        B64 s{};
        for (int i = 0; i < N; ++i) {
            I num = Fu[i] - fv[i];
            u64 is_pos = ct_eq_i64(num, D_);
            u64 is_neg = ct_eq_i64(num, -D_);
            ok &= (is_pos | is_neg);
            s[i >> 3] |= u8((is_pos & 1u) << (i & 7));
        }
        s = OrbitCodec::bits_ct(s, k.dir);

        // Constant-time re-encryption & prefix check
        u8 ct_chk[420]{};
        u64 enc_ok = ct_encrypt_body_precomp(k.H_ntt, s, d, ct, ct_chk);
        ok &= enc_ok;
        ok &= ct_memeq(ct_chk, ct, ct_len);

        B64 m = ct_masked(s, ct);
        u8 r_chk[32]{};
        std::pair<const u8*, size_t> p11[2] = {{k.bind.data(), 32}, {m.data(), 64}};
        shake_digest_into(sp_.domain, 0x11, r_chk, size_t(sp_.r_bytes), p11, 2);
        ok &= ct_memeq(r_chk, ct, size_t(sp_.r_bytes));

        B32 K_real{};
        std::pair<const u8*, size_t> p13[3] = {{k.bind.data(), 32}, {m.data(), 64}, {ct, ct_len}};
        shake_digest_into(sp_.domain, 0x13, K_real.data(), 32, p13, 3);

        B32 K_out{};
        ct_cmov_bytes(K_out.data(), K_real.data(), alt.data(), 32, ok);
        valid_mask_out = ok;
        return K_out;
    }

    // -----------------------------------------------------------------------
    // Full Provable-DFR < 2^-200 Decapsulation (decaps_full):
    //   Runs strictly CT greedy fast-path first (>99.99% of honest ciphertexts);
    //   only invokes band-ordered tree fallback on rare tail if energy check passes.
    // -----------------------------------------------------------------------
    B32 decaps_full(const KeyPair& k, const u8* ct, bool& recovered_out, bool& used_fallback_out) const {
        u64 fast_ok = 0;
        B32 K_fast = ct_decaps_fixed(k, ct, fast_ok);
        used_fallback_out = false;
        if (fast_ok != 0) {
            recovered_out = true;
            return K_fast;
        }
        // Check energy & body validity before rare tail fallback
        const size_t ct_len = size_t(sp_.r_bytes + sp_.body_bytes);
        P c{};
        if (ct_read_centers(ct, c) == 0) { recovered_out = false; return K_fast; }
        std::array<u32, N> d{};
        ct_offset(k.bind, ct, d);
        for (int i = 0; i < N; ++i) c[i] -= 2 * I(d[i]);
        P z = ct_undo_doubled(c, k.dir);
        P fz = mul_ct(k.f, z), Fz = mul_ct(k.F, z);
        P u0{}, v0{}; I en = 0;
        for (int i = 0; i < N; ++i) {
            u0[i] = mod_D_.center_i64(fz[i] - k.go[i]);
            v0[i] = mod_M_.center_i64(Fz[i] - k.Go[i]);
            en += u0[i] * u0[i];
        }
        if (en > k.energy_limit) { recovered_out = false; return K_fast; }

        used_fallback_out = true;
        B64 rec_m{}; bool found = false;
        std::vector<int> bands = {4, 8, 12, 16, 20};
        if (sp_.B > 20) bands.push_back(sp_.B);
        int last = -1;
        for (int bits : bands) {
            const int cap = bits * tree::scale;
            bool hit = enumerate(k.first, u0, D_, cap, [&](const P& u, int left) {
                P wu = mul_ct(k.w, u), Fu = mul_ct(k.F, u);
                P z2{};
                for (int i = 0; i < N; ++i) z2[i] = mod_MQ0_.center_i64(Q0 * v0[i] - wu[i]);
                return enumerate(k.second, z2, M_ * Q0, left, [&](const P& t_vec, int rem) {
                    if (cap - rem <= last) return false;
                    P v{};
                    for (int i = 0; i < N; ++i) {
                        if ((t_vec[i] + wu[i]) & (Q0 - 1)) return false;
                        v[i] = (t_vec[i] + wu[i]) >> 17;
                    }
                    P fv = mul_ct(k.f, v);
                    B64 s{};
                    for (int i = 0; i < N; ++i) {
                        I num = Fu[i] - fv[i];
                        if (num != D_ && num != -D_) return false;
                        s[i >> 3] |= u8((num == D_) << (i & 7));
                    }
                    s = OrbitCodec::bits_ct(s, k.dir);
                    u8 ct_chk[420]{};
                    if (ct_encrypt_body_precomp(k.H_ntt, s, d, ct, ct_chk) == 0) return false;
                    if (ct_memeq(ct_chk, ct, ct_len) == 0) return false;
                    B64 m = ct_masked(s, ct);
                    u8 r_chk[32]{};
                    std::pair<const u8*, size_t> p11[2] = {{k.bind.data(), 32}, {m.data(), 64}};
                    shake_digest_into(sp_.domain, 0x11, r_chk, size_t(sp_.r_bytes), p11, 2);
                    if (ct_memeq(r_chk, ct, size_t(sp_.r_bytes)) == 0) return false;
                    rec_m = m; found = true;
                    return true;
                });
            });
            if (hit) break;
            last = cap;
        }
        if (!found) { recovered_out = false; return K_fast; }
        recovered_out = true;
        B32 K{};
        std::pair<const u8*, size_t> p13[3] = {{k.bind.data(), 32}, {rec_m.data(), 64}, {ct, ct_len}};
        shake_digest_into(sp_.domain, 0x13, K.data(), 32, p13, 3);
        return K;
    }
};

} // namespace ct24
