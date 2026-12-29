/* confere_ciclico_fast.c - Verificador rapido e de baixa RAM para CSQS(v) ciclicos.
 * Uso: confere_ciclico_fast.exe <v> <arquivo_blocos_base.txt>
 *
 * Usa bijecao colexicografica exata para trios 0 <= x < y < w < v:
 *   idx(x,y,w) = C(w,3) + C(y,2) + x
 * Memoria: ~v^3 / 48 bytes (ex.: 437 MB para v = 2758, em vez de > 110 GB em Python).
 * Sai com 0 (OK), 1 (erro de uso/IO/bloco), 2 (trio duplicado), 3 (incompleto).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define SWAP(a, b) do { if ((a) > (b)) { int _t = (a); (a) = (b); (b) = _t; } } while (0)

static inline void sort4(int *a, int *b, int *c, int *d) {
    SWAP(*a, *b);
    SWAP(*c, *d);
    SWAP(*a, *c);
    SWAP(*b, *d);
    SWAP(*b, *c);
}

static inline uint64_t triple_idx(int x, int y, int w) {
    uint64_t uw = (uint64_t)w;
    uint64_t uy = (uint64_t)y;
    return uw * (uw - 1) * (uw - 2) / 6 + uy * (uy - 1) / 2 + (uint64_t)x;
}

static inline int mark_triple(uint64_t *cob, uint64_t *tot, int x, int y, int w) {
    uint64_t idx = triple_idx(x, y, w);
    uint64_t word = idx >> 6;
    uint64_t mask = 1ULL << (idx & 63);
    if (cob[word] & mask) return 0;
    cob[word] |= mask;
    (*tot)++;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Uso: %s <v> <blocks_txt_path>\n", argv[0]);
        return 1;
    }

    int v = atoi(argv[1]);
    if (v < 4) {
        fprintf(stderr, "FAIL_BAD_V v=%d\n", v);
        return 1;
    }

    FILE *fp = fopen(argv[2], "r");
    if (!fp) {
        fprintf(stderr, "FAIL_OPEN %s\n", argv[2]);
        return 1;
    }

    uint64_t uv = (uint64_t)v;
    uint64_t exp_triples = uv * (uv - 1) * (uv - 2) / 6;
    uint64_t n_words = (exp_triples + 63) / 64;
    uint64_t *cob = (uint64_t *)calloc((size_t)n_words, sizeof(uint64_t));
    if (!cob) {
        fclose(fp);
        fprintf(stderr, "FAIL_ALLOC bytes=%llu\n", (unsigned long long)(n_words * 8));
        return 1;
    }

    uint64_t n_blocks = 0;
    uint64_t tot = 0;
    char line[256];

    while (fgets(line, sizeof(line), fp)) {
        int b0, b1, b2, b3;
        int nread = sscanf(line, "%d %d %d %d", &b0, &b1, &b2, &b3);
        if (nread <= 0) continue;
        if (nread != 4) {
            free(cob);
            fclose(fp);
            fprintf(stderr, "FAIL_BAD_LINE %s", line);
            return 1;
        }

        int s0 = ((b0 % v) + v) % v;
        int s1 = ((b1 % v) + v) % v;
        int s2 = ((b2 % v) + v) % v;
        int s3 = ((b3 % v) + v) % v;
        sort4(&s0, &s1, &s2, &s3);
        if (s0 == s1 || s1 == s2 || s2 == s3) {
            free(cob);
            fclose(fp);
            fprintf(stderr, "FAIL_DUP_IN_BLOCK (%d,%d,%d,%d)\n", s0, s1, s2, s3);
            return 1;
        }

        for (int sh = 0; sh < v; sh++) {
            int q0 = s0 + sh; if (q0 >= v) q0 -= v;
            int q1 = s1 + sh; if (q1 >= v) q1 -= v;
            int q2 = s2 + sh; if (q2 >= v) q2 -= v;
            int q3 = s3 + sh; if (q3 >= v) q3 -= v;
            sort4(&q0, &q1, &q2, &q3);

            if (sh > 0 && q0 == s0 && q1 == s1 && q2 == s2 && q3 == s3) {
                break;
            }

            n_blocks++;
            if (!mark_triple(cob, &tot, q0, q1, q2)) {
                printf("FAIL_DUP_TRIPLE block=%llu triple=(%d,%d,%d)\n",
                       (unsigned long long)n_blocks, q0, q1, q2);
                free(cob); fclose(fp); return 2;
            }
            if (!mark_triple(cob, &tot, q0, q1, q3)) {
                printf("FAIL_DUP_TRIPLE block=%llu triple=(%d,%d,%d)\n",
                       (unsigned long long)n_blocks, q0, q1, q3);
                free(cob); fclose(fp); return 2;
            }
            if (!mark_triple(cob, &tot, q0, q2, q3)) {
                printf("FAIL_DUP_TRIPLE block=%llu triple=(%d,%d,%d)\n",
                       (unsigned long long)n_blocks, q0, q2, q3);
                free(cob); fclose(fp); return 2;
            }
            if (!mark_triple(cob, &tot, q1, q2, q3)) {
                printf("FAIL_DUP_TRIPLE block=%llu triple=(%d,%d,%d)\n",
                       (unsigned long long)n_blocks, q1, q2, q3);
                free(cob); fclose(fp); return 2;
            }
        }
    }

    fclose(fp);
    free(cob);

    if (tot != exp_triples) {
        printf("FAIL_INCOMPLETE blocks=%llu triples=%llu exp=%llu\n",
               (unsigned long long)n_blocks,
               (unsigned long long)tot,
               (unsigned long long)exp_triples);
        return 3;
    }

    printf("OK blocks=%llu triples=%llu\n",
           (unsigned long long)n_blocks,
           (unsigned long long)tot);
    return 0;
}
