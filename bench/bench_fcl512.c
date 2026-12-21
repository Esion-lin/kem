/* Same-platform Apple Silicon benchmark wrapper for Official FCL-ML-KEM-512 C reference
 * (Icarid-Liu/Explore_NTRU_Decryption/FCL-ML-KEM compiled with -DKYBER_K=2).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "kem.h"

static double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median_arr(double *a, int n) {
    qsort(a, (size_t)n, sizeof(double), cmp_double);
    return (n & 1) ? a[n / 2] : 0.5 * (a[n / 2 - 1] + a[n / 2]);
}

int main(void) {
    const int N_KG = 50;
    const int N_OPS = 500;
    uint8_t pk[CRYPTO_PUBLICKEYBYTES];
    uint8_t sk[CRYPTO_SECRETKEYBYTES];
    uint8_t ct[CRYPTO_CIPHERTEXTBYTES];
    uint8_t ss1[CRYPTO_BYTES], ss2[CRYPTO_BYTES];

    double t_kg[N_KG], t_enc[N_OPS], t_dec[N_OPS];
    for (int i = 0; i < N_KG + 10; ++i) {
        double t0 = now_us();
        crypto_kem_keypair(pk, sk);
        double dt = now_us() - t0;
        if (i >= 10) t_kg[i - 10] = dt;
    }

    int ok_rt = 0, ok_tamper = 0;
    for (int i = 0; i < N_OPS + 50; ++i) {
        double t0 = now_us();
        crypto_kem_enc(ct, ss1, pk);
        double de = now_us() - t0;

        double t1 = now_us();
        crypto_kem_dec(ss2, ct, sk);
        double dd = now_us() - t1;

        if (i >= 50) {
            t_enc[i - 50] = de;
            t_dec[i - 50] = dd;
            if (memcmp(ss1, ss2, CRYPTO_BYTES) == 0) ok_rt++;
            if (i < 100) {
                uint8_t bad[CRYPTO_CIPHERTEXTBYTES];
                memcpy(bad, ct, CRYPTO_CIPHERTEXTBYTES);
                bad[0] ^= 1;
                crypto_kem_dec(ss2, bad, sk);
                if (memcmp(ss1, ss2, CRYPTO_BYTES) != 0) ok_tamper++;
            }
        }
    }

    printf("[FCL-ML-KEM-512 (Ref C)]     wire=%d+%d=%d B | RT=%d/%d | Tamper=%d/50 | "
           "median us: KeyGen=%.1f, Enc=%.1f, Dec=%.1f\n",
           CRYPTO_PUBLICKEYBYTES, CRYPTO_CIPHERTEXTBYTES,
           CRYPTO_PUBLICKEYBYTES + CRYPTO_CIPHERTEXTBYTES, ok_rt, N_OPS, ok_tamper,
           median_arr(t_kg, N_KG), median_arr(t_enc, N_OPS), median_arr(t_dec, N_OPS));
    return 0;
}
