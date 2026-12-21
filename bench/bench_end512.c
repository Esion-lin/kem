/* Same-platform Apple Silicon benchmark wrapper for Official END-512 C reference
 * (Icarid-Liu/Explore_NTRU_Decryption/END KEM/END-512/END-512-257-C).
 * Uses identical CLOCK_MONOTONIC microsecond median measurement to bench_kem24.cpp.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "param.h"
#include "keygen.h"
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
    int8_t *h = (int8_t *)malloc(PKLEN);
    int8_t *f = (int8_t *)malloc(DIM_N);
    int8_t *g = (int8_t *)malloc(DIM_N);
    int8_t *F = (int8_t *)malloc(DIM_N);
    int8_t *G = (int8_t *)malloc(DIM_N);
    int8_t *k = (int8_t *)malloc(DIM_N);
    int16_t *w = (int16_t *)malloc(DIM_N * sizeof(*w));
    int8_t *c = (int8_t *)malloc(CIPHLEN);
    int8_t *K1 = (int8_t *)malloc(SECRETLEN);
    int8_t *K2 = (int8_t *)malloc(SECRETLEN);
    void *tmpbytes = malloc(22 * DIM_N + 18);
    uint32_t *tmp = (uint32_t *)(((uintptr_t)tmpbytes + 7) & ~(uintptr_t)7);

    double *t_kg = (double *)malloc((size_t)N_KG * sizeof(double));
    double *t_enc = (double *)malloc((size_t)N_OPS * sizeof(double));
    double *t_dec = (double *)malloc((size_t)N_OPS * sizeof(double));

    for (int i = 0; i < N_KG + 5; ++i) {
        double t0 = now_us();
        END_keygen(h, f, g, F, G, w, k, tmp, 22 * DIM_N);
        double dt = now_us() - t0;
        if (i >= 5) t_kg[i - 5] = dt;
    }

    int ok_rt = 0, ok_tamper = 0;
    for (int i = 0; i < N_OPS + 50; ++i) {
        double t0 = now_us();
        END_cca_encrypt(h, c, K1);
        double de = now_us() - t0;

        double t1 = now_us();
        END_cca_decrypt(h, c, K2, f, g, F, G, k, w);
        double dd = now_us() - t1;

        if (i >= 50) {
            t_enc[i - 50] = de;
            t_dec[i - 50] = dd;
            if (memcmp(K1, K2, SECRETLEN) == 0) ok_rt++;
            if (i < 100) {
                int8_t bad_c[CIPHLEN];
                memcpy(bad_c, c, CIPHLEN);
                bad_c[0] ^= 1;
                END_cca_decrypt(h, bad_c, K2, f, g, F, G, k, w);
                if (memcmp(K1, K2, SECRETLEN) != 0) ok_tamper++;
            }
        }
    }

    printf("[END-512 (Official C ref)]   wire=%d+%d=%d B | RT=%d/%d | Tamper=%d/50 | "
           "median us: KeyGen=%.1f, Enc=%.1f, Dec=%.1f\n",
           PKLEN, CIPHLEN, PKLEN + CIPHLEN, ok_rt, N_OPS, ok_tamper,
           median_arr(t_kg, N_KG), median_arr(t_enc, N_OPS), median_arr(t_dec, N_OPS));

    free(h); free(f); free(g); free(F); free(G); free(k); free(w);
    free(c); free(K1); free(K2); free(tmpbytes);
    free(t_kg); free(t_enc); free(t_dec);
    return 0;
}
