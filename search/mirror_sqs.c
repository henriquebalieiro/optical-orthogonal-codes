/* Cyclic Steiner quadruple systems equal to their mirror image (R-cyclic), of order v = 2, 4, 10 or 20 (mod 24).

   The points are the integers modulo v, and h = v/2.
   1. The blocks {0, d, -d, h} with 1 <= d <= v/4 are forced. They cover every triple with two points at distance h
      and every triple {x-d, x, x+d}.
   2. Take the other triples up to shifts and mirror image: these classes are the vertices of a graph. A block
      {x, x+a, x+b, x+a+b} is a shift of its own mirror image and covers two classes, so it is an edge. Every vertex has at
      most three edges. This is Koehler's graph.
   3. A maximum matching (Edmonds) gives most of the blocks. The few vertices left over are covered with pairs {B, -B},
      and each pair covers four vertices.
   4. The list of base blocks is then checked on its own: every ordered pair of differences (y-x, z-x) must appear once.

   cc -O2 -o mirror_sqs mirror_sqs.c
   ./mirror_sqs 154 ooc_154.txt      order and output file; a third argument changes the seed
   When 4 divides v, the block {0, v/4, v/2, 3v/4} also belongs to the system. Its orbit is short, so it is not in the file. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int v, h, N;                    /* order, half of it, number of vertices */
static int *vertex, *A, *B;            /* vertex[x*v+y] = class of {0,x,y}, or -1; {0,A[i],B[i]} represents vertex i */
static int *adj, *fourth;              /* three possible edges per vertex and the fourth point of each block */
static int *mate, *label, *parent, *blossom, *seen, *root, *queue, *gone, head, tail, stamp;
static uint64_t state;

static uint32_t rnd(uint32_t n) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return (uint32_t)(state >> 20) % n; }
static int mod(int x) { x %= v; return x < 0 ? x + v : x; }
static int class_of(int a, int b, int c) { return vertex[mod(b - a) * v + mod(c - a)]; }

/* maximum matching with blossoms */
static int find(int x) { while (blossom[x] != x) x = blossom[x] = blossom[blossom[x]]; return x; }
static int common(int x, int y) {
    for (stamp++;; ) {
        if (x >= 0) { x = find(x); if (seen[x] == stamp) return x; seen[x] = stamp; x = mate[x] < 0 ? -1 : parent[mate[x]]; }
        int t = x; x = y; y = t;
    }
}
static void shrink(int x, int y, int top) {
    while (find(x) != top) {
        parent[x] = y; y = mate[x];
        if (label[y] == 2) { label[y] = 1; root[y] = root[top]; queue[tail++] = y; }
        if (blossom[x] == x) blossom[x] = top;
        if (blossom[y] == y) blossom[y] = top;
        x = parent[y];
    }
}
static void reset(void) { for (int i = 0; i < N; i++) { label[i] = 0; blossom[i] = i; parent[i] = root[i] = -1; } head = tail = 0; }
static int grow(void) {                /* 1 = the matching grew */
    while (head < tail) {
        int u = queue[head++];
        for (int k = 0; k < 3; k++) {
            int w = adj[3 * u + k];
            if (w < 0 || gone[w]) continue;
            if (!label[w]) {
                label[w] = 2; parent[w] = u; root[w] = root[u];
                if (mate[w] < 0) { while (w >= 0) { int p = parent[w], next = mate[p]; mate[w] = p; mate[p] = w; w = next; } return 1; }
                label[mate[w]] = 1; root[mate[w]] = root[u]; queue[tail++] = mate[w];
            } else if (label[w] == 1 && find(u) != find(w)) { int t = common(u, w); shrink(u, w, t); shrink(w, u, t); }
        }
    }
    return 0;
}
static int maximum(void) {             /* returns how many vertices stay free */
    int left = 0;
    for (int i = 0; i < N; i++) if (!gone[i] && mate[i] < 0) { reset(); label[i] = 1; root[i] = i; queue[tail++] = i; left += !grow(); }
    return left;
}
/* alternating trees from all free vertices; returns how many are small and lists the outer vertices of those (or of all) */
static int forest(int *list, int *n) {
    static int *size; if (!size) size = malloc(4 * (N + 1));
    memset(size, 0, 4 * N); reset();
    int alive = 0, small = 0;
    for (int i = 0; i < N; i++) { alive += !gone[i]; if (!gone[i] && mate[i] < 0) { label[i] = 1; root[i] = i; queue[tail++] = i; } }
    grow();
    for (int i = 0; i < N; i++) if (!gone[i] && label[i] == 1) size[root[i]]++;
    for (int i = 0; i < N; i++) small += size[i] && 2 * size[i] < alive;
    *n = 0;
    for (int i = 0; i < N; i++) if (!gone[i] && label[i] == 1 && (!small || 2 * size[root[i]] < alive)) list[(*n)++] = i;
    return small;
}

int main(int argc, char **argv) {
    if (argc < 3) { printf("usage: mirror_sqs ORDER OUTPUT [SEED]\n"); return 2; }
    v = atoi(argv[1]); h = v / 2; state = 88172645463325252ull ^ (argc > 3 ? strtoull(argv[3], 0, 10) : 1) * 0x9E3779B97F4A7C15ull;
    for (int i = 0; i < 30; i++) rnd(2);
    if (v < 10 || (v % 24 != 2 && v % 24 != 4 && v % 24 != 10 && v % 24 != 20)) { printf("order %d: no such system\n", v); return 2; }

    /* vertices */
    vertex = malloc(sizeof(int) * v * v); A = malloc(sizeof(int) * v * v); B = malloc(sizeof(int) * v * v);
    memset(vertex, -1, sizeof(int) * v * v);
    for (int a = 1; a < v; a++) for (int b = 1; b < v; b++) {
        if (a == b || vertex[a * v + b] >= 0 || a == h || b == h || mod(b - a) == h) continue;
        if (mod(2 * a) == b || mod(2 * b) == a || a + b == v) continue;
        for (int side = 0; side < 2; side++) {
            int p[3] = {0, side ? v - a : a, side ? v - b : b};
            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) vertex[mod(p[j] - p[i]) * v + mod(p[3 - i - j] - p[i])] = N;
        }
        A[N] = a; B[N++] = b;
    }
    /* edges */
    adj = malloc(12 * N); fourth = malloc(12 * N);
    int **arrays[] = {&mate, &label, &parent, &blossom, &seen, &root, &queue, &gone};
    for (int i = 0; i < 8; i++) *arrays[i] = calloc(N + 1, sizeof(int));
    for (int i = 0; i < N; i++) {
        int a = A[i], b = B[i], x3[3] = {mod(a - b), mod(b - a), mod(a + b)};
        mate[i] = -1;
        for (int k = 0; k < 3; k++) {
            int x = x3[k], other = -1, same = 0, bad = 0;
            adj[3 * i + k] = -1; fourth[3 * i + k] = x;
            if (!x || x == a || x == b || x == h || mod(x - a) == h || mod(x - b) == h) continue;
            int c[3] = {class_of(0, a, x), class_of(0, b, x), class_of(a, b, x)};
            for (int j = 0; j < 3; j++) { if (c[j] < 0) bad = 1; else if (c[j] == i) same++; else if (other < 0 || other == c[j]) other = c[j]; else bad = 1; }
            if (!bad && same == 1 && other >= 0) adj[3 * i + k] = other;
        }
    }
    /* greedy start, vertices with few edges first; then the maximum matching */
    for (int g = 0; g < 4; g++) for (int i = 0; i < N; i++) if (mate[i] < 0) {
        int d = 0; for (int k = 0; k < 3; k++) d += adj[3 * i + k] >= 0;
        if (d == g || g == 3) for (int k = 0; k < 3; k++) { int w = adj[3 * i + k]; if (w >= 0 && mate[w] < 0) { mate[i] = w; mate[w] = i; break; } }
    }
    int left = maximum(), pairs = 0, n, dummy, (*pair)[3] = malloc(12 * (N / 4 + 1));
    int *list = malloc(4 * N + 4), *list2 = malloc(4 * N + 4), *mate0 = malloc(4 * N + 4), *gone0 = malloc(4 * N + 4);
    while (left) {                     /* one more pair {B, -B} */
        int small = forest(list, &n), done = 0;
        memcpy(mate0, mate, 4 * N); memcpy(gone0, gone, 4 * N);
        for (int tries = 0; tries < 400000 && !done; tries++) {
            int t = list[rnd(n)], a = A[t], b = B[t], x = 1 + rnd(v - 1);
            if (x == a || x == b || x == h || mod(x - a) == h || mod(x - b) == h) continue;
            int c[4] = {t, class_of(0, a, x), class_of(0, b, x), class_of(a, b, x)}, bad = 0;
            for (int i = 0; i < 4; i++) { if (c[i] < 0 || gone[c[i]]) bad = 1; for (int j = 0; j < i; j++) bad |= c[i] == c[j]; }
            if (bad) continue;
            for (int i = 0; i < 4; i++) { gone[c[i]] = 1; if (mate[c[i]] >= 0) { mate[mate[c[i]]] = -1; mate[c[i]] = -1; } }
            int now = maximum();
            if (now < left || (now == left && forest(list2, &dummy) < small)) { left = now; pair[pairs][0] = a; pair[pairs][1] = b; pair[pairs++][2] = x; done = 1; }
            else { memcpy(mate, mate0, 4 * N); memcpy(gone, gone0, 4 * N); }
        }
        if (!done) { printf("order %d: not found with this seed\n", v); return 1; }
    }
    /* base blocks */
    int (*block)[4] = malloc(16 * ((size_t)v * v / 20 + 99)), blocks = 0;
    #define ADD(p, q, r) (block[blocks][0] = 0, block[blocks][1] = (p), block[blocks][2] = (q), block[blocks++][3] = (r))
    for (int d = 1; 4 * d < v; d++) ADD(d, h, v - d);
    for (int i = 0; i < N; i++) if (!gone[i] && mate[i] > i) { int k = 0; while (adj[3 * i + k] != mate[i]) k++; ADD(A[i], B[i], fourth[3 * i + k]); }
    for (int i = 0; i < pairs; i++) { ADD(pair[i][0], pair[i][1], pair[i][2]); ADD(v - pair[i][0], v - pair[i][1], v - pair[i][2]); }
    int codewords = blocks;
    if (v % 4 == 0) ADD(v / 4, h, 3 * (v / 4));
    /* check, from the list alone */
    unsigned char *used = calloc(v, v); long total = 0, repeated = 0;
    for (int i = 0; i < blocks; i++) for (int a = 0; a < (i < codewords ? 4 : 1); a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) if (a != b && b != c && a != c) {
        unsigned char *u = &used[mod(block[i][b] - block[i][a]) * v + mod(block[i][c] - block[i][a])]; repeated += *u; *u = 1; total++;
    }
    if (repeated || total != (long)(v - 1) * (v - 2)) { printf("order %d: the check FAILED\n", v); return 3; }
    FILE *f = fopen(argv[2], "w"); if (!f) { printf("cannot write %s\n", argv[2]); return 2; }
    fprintf(f, "# optimal (%d,4,2) optical orthogonal code, %d codewords; each line = the 4 pulse positions modulo %d\n", v, codewords, v);
    for (int i = 0; i < codewords; i++) {
        int *b = block[i]; for (int x = 1; x < 3; x++) for (int y = 1; y < 3; y++) if (b[y] > b[y + 1]) { int t = b[y]; b[y] = b[y + 1]; b[y + 1] = t; }
        fprintf(f, "0 %d %d %d\n", b[1], b[2], b[3]);
    }
    fclose(f);
    printf("%d,%d,%d,", v, codewords, pairs); for (int i = 0; i < pairs; i++) printf("%s0 %d %d %d", i ? "; " : "", pair[i][0], pair[i][1], pair[i][2]); printf("\n");
    return 0;
}
