/*
 * Independent standalone C99 verifier for the n = 51 Ehlich Hadamard witness M_51.
 *
 * Compile:
 *   cc -O3 -std=c99 -Wall -Wextra -Werror verifiers/verify_c99.c -o verify_c99
 * Run:
 *   ./verify_c99 witnesses/M_51.txt
 *
 * Verifies:
 *   1. Strict 51 x 51 +/-1 matrix format.
 *   2. Exact 4-block Ehlich Gram identity M_51 * M_51^T = G_Ehlich([15, 15, 15, 6]).
 *   3. Non-self-duality M_51^T * M_51 != M_51 * M_51^T and 6-block 4-way profile
 *      witnessing true Hadamard inequivalence of M_51 and M_51^T.
 *   4. Direct Gaussian elimination determinant of M_51 modulo 10 distinct 31-bit
 *      primes (> 309-bit CRT modulus vs 145-bit exact determinant +2^98 * 3^29).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 51
#define NUM_PRIMES 10

static const uint64_t PRIMES[NUM_PRIMES] = {
    2147483647ULL, /* 2^31 - 1 */
    2147483629ULL,
    2147483587ULL,
    2147483579ULL,
    2147483563ULL,
    2147483549ULL,
    2147483543ULL,
    2147483497ULL,
    2147483489ULL,
    2147483477ULL
};

static int ehlich_block(int i) {
    if (i < 45) {
        return (i % 15) / 5;
    }
    return 3;
}

static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1ULL;
    base %= mod;
    while (exp > 0ULL) {
        if (exp & 1ULL) {
            res = (res * base) % mod;
        }
        base = (base * base) % mod;
        exp >>= 1;
    }
    return res;
}

static uint64_t det_mod_p(const int M[N][N], uint64_t p) {
    uint64_t A[N][N];
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            A[i][j] = (M[i][j] == 1) ? 1ULL : (p - 1ULL);
        }
    }

    uint64_t det = 1ULL;
    for (int k = 0; k < N; ++k) {
        int piv = -1;
        for (int r = k; r < N; ++r) {
            if (A[r][k] != 0ULL) {
                piv = r;
                break;
            }
        }
        if (piv < 0) {
            return 0ULL;
        }
        if (piv != k) {
            for (int c = k; c < N; ++c) {
                uint64_t tmp = A[k][c];
                A[k][c] = A[piv][c];
                A[piv][c] = tmp;
            }
            det = (p - det) % p;
        }
        uint64_t akk = A[k][k];
        det = (det * akk) % p;
        uint64_t inv = mod_pow(akk, p - 2ULL, p);
        for (int i = k + 1; i < N; ++i) {
            if (A[i][k] == 0ULL) {
                continue;
            }
            uint64_t factor = (A[i][k] * inv) % p;
            for (int j = k + 1; j < N; ++j) {
                uint64_t sub = (factor * A[k][j]) % p;
                A[i][j] = (A[i][j] >= sub) ? (A[i][j] - sub) : (A[i][j] + p - sub);
            }
            A[i][k] = 0ULL;
        }
    }
    return det;
}

int main(int argc, char **argv) {
    const char *path = (argc >= 2) ? argv[1] : "witnesses/M_51.txt";
    FILE *fp = fopen(path, "r");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s\n", path);
        return 1;
    }

    int M[N][N];
    char buf[256];
    int row = 0;
    while (fgets(buf, (int)sizeof(buf), fp) != NULL) {
        size_t len = strlen(buf);
        while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) {
            buf[--len] = '\0';
        }
        if (len == 0) {
            continue;
        }
        if (row >= N || len != N) {
            fprintf(stderr, "ERROR: invalid shape at row %d (len=%zu)\n", row, len);
            fclose(fp);
            return 1;
        }
        for (int j = 0; j < N; ++j) {
            if (buf[j] == '+') {
                M[row][j] = 1;
            } else if (buf[j] == '-') {
                M[row][j] = -1;
            } else {
                fprintf(stderr, "ERROR: invalid char '%c' at (%d,%d)\n", buf[j], row, j);
                fclose(fp);
                return 1;
            }
        }
        row++;
    }
    fclose(fp);
    if (row != N) {
        fprintf(stderr, "ERROR: expected %d rows, got %d\n", N, row);
        return 1;
    }
    printf("[OK] Loaded 51 x 51 +/-1 matrix from %s\n", path);

    /* 1. Exact Ehlich 4-block Gram identity M * M^T = G_Ehlich([15, 15, 15, 6]) */
    int G_row[N][N];
    int G_col[N][N];
    int diff_gram = 0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int s_row = 0;
            int s_col = 0;
            for (int k = 0; k < N; ++k) {
                s_row += M[i][k] * M[j][k];
                s_col += M[k][i] * M[k][j];
            }
            G_row[i][j] = s_row;
            G_col[i][j] = s_col;
            int exp = (i == j) ? 51 : ((ehlich_block(i) == ehlich_block(j)) ? 3 : -1);
            if (s_row != exp) {
                fprintf(stderr, "ERROR: Gram mismatch at (%d,%d): %d != %d\n", i, j, s_row, exp);
                return 1;
            }
            if (s_col != s_row) {
                diff_gram++;
            }
        }
    }
    if (diff_gram == 0) {
        fprintf(stderr, "ERROR: expected M^T M != M M^T\n");
        return 1;
    }
    printf("[OK] Exact Ehlich Gram M_51 * M_51^T = G_Ehlich([15,15,15,6]) verified.\n");

    /* 2. Hadamard inequivalence via unique 6-block degree and 4-way profile */
    for (int i = 0; i < N; ++i) {
        int d_row = 0, d_col = 0;
        for (int j = 0; j < N; ++j) {
            if (j == i) continue;
            if (G_row[i][j] == 3 || G_row[i][j] == -3) d_row++;
            if (G_col[i][j] == 3 || G_col[i][j] == -3) d_col++;
        }
        int exp_d = (i >= 45) ? 5 : 14;
        if (d_row != exp_d || d_col != exp_d) {
            fprintf(stderr, "ERROR: unexpected |G|=3 degree at %d: row=%d col=%d\n", i, d_row, d_col);
            return 1;
        }
    }
    int count_m_3 = 0, count_mt_3 = 0, count_mt_21 = 0;
    for (int a = 45; a < 51; ++a) {
        for (int b = a + 1; b < 51; ++b) {
            for (int c = b + 1; c < 51; ++c) {
                for (int d = c + 1; d < 51; ++d) {
                    int sm = 0, smt = 0;
                    for (int k = 0; k < N; ++k) {
                        sm += M[a][k] * M[b][k] * M[c][k] * M[d][k];
                        smt += M[k][a] * M[k][b] * M[k][c] * M[k][d];
                    }
                    int am = (sm < 0) ? -sm : sm;
                    int amt = (smt < 0) ? -smt : smt;
                    if (am == 3) count_m_3++;
                    if (amt == 3) count_mt_3++;
                    if (amt == 21) count_mt_21++;
                }
            }
        }
    }
    if (count_m_3 != 15 || count_mt_3 != 10 || count_mt_21 != 5) {
        fprintf(stderr, "ERROR: unexpected 6-block P4 profile (%d, %d, %d)\n",
                count_m_3, count_mt_3, count_mt_21);
        return 1;
    }
    printf("[OK] Hadamard inequivalence M_51 vs M_51^T verified (6-block P4: 15x{3} vs 10x{3}+5x{21}).\n");

    /* 3. Direct modular Gaussian elimination modulo 10 distinct 31-bit primes (> 309 bits) */
    for (int idx = 0; idx < NUM_PRIMES; ++idx) {
        uint64_t p = PRIMES[idx];
        uint64_t actual = det_mod_p(M, p);
        uint64_t expected = (mod_pow(2ULL, 98ULL, p) * mod_pow(3ULL, 29ULL, p)) % p;
        if (actual != expected) {
            fprintf(stderr, "ERROR: det mod %llu mismatch: actual=%llu expected=%llu\n",
                    (unsigned long long)p,
                    (unsigned long long)actual,
                    (unsigned long long)expected);
            return 1;
        }
    }
    printf("[OK] Direct Gaussian elimination matched +2^98 * 3^29 across all %d 31-bit primes (>309-bit CRT).\n",
           NUM_PRIMES);
    printf("ALL C99 VERIFICATION CHECKS PASSED.\n");
    return 0;
}
