/* Quotient-graph certifier for cyclic SQS(2p) and SQS(4p), primes p = 11 (mod 12).
   Uses the decomposable 3-vertex patch R3 (window K=10: r* = +-{4,15,-19},
   edge e1 = +-{4,6,-10} -- +-{6,10,-16}), with the 5-vertex decomposable patch R5
   (K=7: r* = +-{4,9,-13}, e1 = +-{1,10,-11}--+-{1,11,-12}, e2 = +-{2,6,-8}--+-{2,8,-10})
   as fallback.

   For each prime p = 11 (mod 12) in [p0, p1] with (index mod step) == rem:
     1) Builds the quotient multigraph G_p = K_p / M_p (M_p = F_p^x / {+-1}, odd order N = (p-1)/2,
        V = (p-5)/6 odd vertices) with exact voltages in M_p, and checks edge/voltage symmetry.
     2) (Q1) Finds a perfect matching F0 of G_p - X (X = 3 orbits of R3, or 5 of R5) via
        Karp-Sipser followed by Edmonds' blossom algorithm.
     3) (Q2) Finds a simple odd F0-alternating cycle C through w in G_p - (X \ {w}) whose net
        voltage g generates M_p (g^{N/q} != +-1 mod p for every prime divisor q of N).
     4) Independently verifies the certificate (F0, C) in memory before printing.
     5) Optionally (--bridges) counts bridges in G_p and G_p - X (iterative Tarjan, O(V)).
     6) Optionally (--cert dir max_p [--cert-stride k]) writes certificates (F0, C) to disk so
        an independent verifier can lift the flower to K_p - R and verify the full SQS(2p).

   Usage:
     quotient_p11 p0 p1 step rem [--bridges] [--cert dir max_p] [--cert-stride k]
   Output columns:
     p V patch q1 q2 cyc_len cyc_vol ok_cert bridges_G bridges_GX seconds
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef int32_t I;
typedef int64_t LL;

static inline I normM(LL x, I p, I N) {
    x %= p;
    if (x < 0) x += p;
    return (x > N) ? (I)(p - x) : (I)x;
}
static inline I mulmod(I a, I b, I p) { return (I)((LL)a * b % p); }
static I powmod(I a, I e, I p) {
    LL r = 1, b = a % p;
    while (e > 0) {
        if (e & 1) r = r * b % p;
        b = b * b % p;
        e >>= 1;
    }
    return (I)r;
}

static int prime_factors(I n, I *pf) {
    int k = 0;
    for (I d = 2; (LL)d * d <= n; d++) {
        if (n % d == 0) {
            pf[k++] = d;
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) pf[k++] = n;
    return k;
}

/* Returns 1 iff g generates M_p = F_p^x / {+-1} of order N = (p-1)/2 */
static int generates_Mp(I g, I p, I N, const I *pf, int npf) {
    if (g <= 1 || g >= p - 1) return 0;
    for (int i = 0; i < npf; i++) {
        I r = powmod(g, N / pf[i], p);
        if (r == 1 || r == p - 1) return 0;
    }
    return 1;
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

static I P, N, V;
static I *inv_arr, *vid_arr, *mult_arr, *canon_arr;
static I *nbr, *vol;
static uint8_t *degG;

static uint8_t *gone;
static I *mate, *mate_ek, *lab, *par, *bas, *degM, *mk, *toc, *Q;
static I st_mark, nt, qh, qt;

static int build_Gp(I p) {
    P = p; N = (p - 1) / 2;
    V = (p - 5) / 6;
    inv_arr = (I*)malloc((size_t)(p + 1) * sizeof(I));
    vid_arr = (I*)malloc((size_t)(p + 1) * sizeof(I));
    mult_arr = (I*)malloc((size_t)(p + 1) * sizeof(I));
    canon_arr = (I*)malloc((size_t)(V + 4) * sizeof(I));
    nbr = (I*)malloc((size_t)(3 * V + 12) * sizeof(I));
    vol = (I*)malloc((size_t)(3 * V + 12) * sizeof(I));
    degG = (uint8_t*)calloc((size_t)(V + 4), 1);
    if (!inv_arr || !vid_arr || !mult_arr || !canon_arr || !nbr || !vol || !degG) return 0;

    inv_arr[0] = 0; inv_arr[1] = 1;
    for (I i = 2; i < p; i++) inv_arr[i] = p - (I)((LL)(p / i) * inv_arr[p % i] % p);
    for (I i = 0; i < p; i++) vid_arr[i] = -1;

    I inv2 = (p + 1) / 2;
    I vcnt = 0;
    for (I a = 3; a < p - 1; a++) {
        if (a == inv2 || vid_arr[a] != -1) continue;
        I b = a;
        I r0 = b;
        I r1 = (p + 1 - b) % p;
        I r2 = inv_arr[b];
        I r3 = (p + 1 - r2) % p;
        I r4 = inv_arr[r1];
        I r5 = (p + 1 - r4) % p;
        I m01 = 1;
        I m23 = normM(r2, p, N);
        I m45 = normM(r4, p, N);
        I rs[6] = {r0, r1, r2, r3, r4, r5};
        I ms[6] = {m01, m01, m23, m23, m45, m45};
        for (int j = 0; j < 6; j++) {
            if (vid_arr[rs[j]] != -1) return 0;
            vid_arr[rs[j]] = vcnt;
            mult_arr[rs[j]] = ms[j];
        }
        canon_arr[vcnt++] = b;
    }
    if (vcnt != V) return 0;

    for (I v = 0; v < V; v++) {
        I a = canon_arr[v];
        I d = 0;
        I b1 = p - a;
        if (vid_arr[b1] >= 0) {
            nbr[3 * v + d] = vid_arr[b1];
            vol[3 * v + d] = mult_arr[b1];
            d++;
        }
        I b2 = a - 1;
        if (vid_arr[b2] >= 0) {
            nbr[3 * v + d] = vid_arr[b2];
            vol[3 * v + d] = mult_arr[b2];
            d++;
        }
        I b3 = inv_arr[a] - 1;
        if (b3 < 0) b3 += p;
        if (vid_arr[b3] >= 0) {
            nbr[3 * v + d] = vid_arr[b3];
            vol[3 * v + d] = normM((LL)a * mult_arr[b3], p, N);
            d++;
        }
        degG[v] = (uint8_t)d;
    }

    for (I v = 0; v < V; v++) {
        for (int k = 0; k < degG[v]; k++) {
            I u = nbr[3 * v + k];
            I phi = vol[3 * v + k];
            I iphi = normM(inv_arr[phi], p, N);
            if (u == v && phi == 1) return 0;
            int c1 = 0, c2 = 0;
            for (int j = 0; j < degG[v]; j++)
                if (nbr[3 * v + j] == u && vol[3 * v + j] == phi) c1++;
            for (int j = 0; j < degG[u]; j++)
                if (nbr[3 * u + j] == v && vol[3 * u + j] == iphi) c2++;
            if (c1 != c2) return 0;
        }
    }
    return 1;
}

static void free_Gp(void) {
    free(inv_arr); free(vid_arr); free(mult_arr); free(canon_arr);
    free(nbr); free(vol); free(degG);
}

static int map_Kp(I g1, I g2, I *out_v, I *out_m) {
    I a = ((g1 % P) + P) % P;
    I b = ((g2 % P) + P) % P;
    I c = (a + b) % P;
    if (a == 0 || b == 0 || c == 0) return 0;
    I r = mulmod(c, inv_arr[a], P);
    if (vid_arr[r] < 0) return 0;
    *out_v = vid_arr[r];
    *out_m = normM((LL)a * mult_arr[r], P, N);
    return 1;
}

static I find_base(I x) { while (bas[x] != x) x = bas[x] = bas[bas[x]]; return x; }
static void touch(I x) { toc[nt++] = x; }
static I lca(I x, I y) {
    for (st_mark++;;) {
        if (x >= 0) {
            x = find_base(x);
            if (mk[x] == st_mark) return x;
            mk[x] = st_mark;
            x = mate[x] < 0 ? -1 : par[mate[x]];
        }
        I z = x; x = y; y = z;
    }
}
static void contract(I x, I y, I top) {
    while (find_base(x) != top) {
        par[x] = y; y = mate[x];
        if (lab[y] == 2) { lab[y] = 1; Q[qt++] = y; }
        if (bas[x] == x) bas[x] = top;
        if (bas[y] == y) bas[y] = top;
        x = par[y];
    }
}
static I augment(I r) {
    nt = 0; qh = qt = 0; lab[r] = 1; touch(r); Q[qt++] = r; I ok = 0;
    while (qh < qt && !ok) {
        I u = Q[qh++];
        for (int k = 0; k < degG[u]; k++) {
            I w = nbr[3 * u + k];
            if (w == u || gone[w]) continue;
            if (!lab[w]) {
                lab[w] = 2; par[w] = u; touch(w);
                if (mate[w] < 0) {
                    while (w >= 0) {
                        I p0 = par[w], n0 = mate[p0];
                        mate[w] = p0; mate[p0] = w; w = n0;
                    }
                    ok = 1; break;
                }
                lab[mate[w]] = 1; touch(mate[w]); Q[qt++] = mate[w];
            } else if (lab[w] == 1 && find_base(u) != find_base(w)) {
                I c = lca(u, w); contract(u, w, c); contract(w, u, c);
            }
        }
    }
    for (I i = 0; i < nt; i++) { I x = toc[i]; lab[x] = 0; bas[x] = x; par[x] = -1; }
    return ok;
}

static I solve_Q1(void) {
    I unmatched = 0; qh = qt = 0;
    for (I i = 0; i < V; i++) { mate[i] = -1; mate_ek[i] = -1; lab[i] = 0; bas[i] = i; par[i] = -1; }
    for (I i = 0; i < V; i++) if (!gone[i]) {
        I d = 0;
        for (int k = 0; k < degG[i]; k++) {
            I w = nbr[3 * i + k];
            if (w != i && !gone[w]) d++;
        }
        degM[i] = d;
        if (d == 1) Q[qt++] = i;
    }
    I pos = 0;
    for (;;) {
        I v;
        if (qh < qt) v = Q[qh++];
        else {
            while (pos < V && (gone[pos] || mate[pos] >= 0)) pos++;
            if (pos >= V) break;
            v = pos++; qh = qt = 0;
        }
        if (gone[v] || mate[v] >= 0) continue;
        I best = -1, bd = 99;
        for (int k = 0; k < degG[v]; k++) {
            I w = nbr[3 * v + k];
            if (w != v && !gone[w] && mate[w] < 0 && degM[w] < bd) { best = w; bd = degM[w]; }
        }
        if (best < 0) continue;
        mate[v] = best; mate[best] = v;
        for (int z = 0; z < 2; z++) {
            I x = z ? best : v;
            for (int k = 0; k < degG[x]; k++) {
                I w = nbr[3 * x + k];
                if (w != x && !gone[w] && mate[w] < 0 && --degM[w] == 1 && qt < V) Q[qt++] = w;
            }
        }
    }
    for (I i = 0; i < V; i++) if (!gone[i] && mate[i] < 0 && !augment(i)) unmatched++;
    if (unmatched == 0) {
        for (I u = 0; u < V; u++) {
            if (gone[u] || mate[u] < u) continue;
            I w = mate[u];
            int ku = -1, kw = -1;
            for (int k = 0; k < degG[u]; k++) if (nbr[3 * u + k] == w) { ku = k; break; }
            if (ku < 0) return -1;
            I iphi = normM(inv_arr[vol[3 * u + ku]], P, N);
            for (int k = 0; k < degG[w]; k++)
                if (nbr[3 * w + k] == u && vol[3 * w + k] == iphi) { kw = k; break; }
            if (kw < 0) return -1;
            mate_ek[u] = ku; mate_ek[w] = kw;
        }
    }
    return unmatched;
}

static I *c_vis, *c_prev_u, *c_prev_ek, *c_pref_vol, *c_bfs_q;
static uint8_t *c_ban;
static I c_stamp = 0;
static I *cyc_v, *cyc_ek;
static I cyc_len = 0, cyc_vol = 0;

static int extract_cycle(I w, I u_end, int ek_back, I g_tot, const I *pf, int npf) {
    if (!generates_Mp(g_tot, P, N, pf, npf)) return 0;
    I len = 1;
    I cur = u_end;
    while (cur != w) {
        I v_odd = mate[cur];
        len += 2;
        cur = c_prev_u[v_odd];
    }
    cyc_len = len;
    cyc_vol = g_tot;
    cyc_v[len] = w;
    cyc_v[len - 1] = u_end;
    cyc_ek[len - 1] = ek_back;
    I pos = len - 1;
    cur = u_end;
    while (cur != w) {
        I v_odd = mate[cur];
        cyc_v[pos - 1] = v_odd;
        cyc_ek[pos - 1] = mate_ek[v_odd];
        I prev_even = c_prev_u[v_odd];
        cyc_v[pos - 2] = prev_even;
        cyc_ek[pos - 2] = c_prev_ek[v_odd];
        pos -= 2;
        cur = prev_even;
    }
    return 1;
}

static int try_Q2(I w, const I *pf, int npf, int mode, int ban_cnt, const I *ban_list) {
    for (int k = 0; k < degG[w]; k++) {
        if (nbr[3 * w + k] == w) {
            I g = vol[3 * w + k];
            if (generates_Mp(g, P, N, pf, npf)) {
                cyc_len = 1; cyc_vol = g;
                cyc_v[0] = w; cyc_v[1] = w; cyc_ek[0] = k;
                return 1;
            }
        }
    }
    for (int i = 0; i < ban_cnt; i++) c_ban[ban_list[i]] = 1;
    int ord_w[3] = {0, 1, 2}, dw = degG[w];
    if (mode > 0 && dw > 1) {
        for (int i = dw - 1; i > 0; i--) {
            int j = (int)(rng_next() % (uint64_t)(i + 1));
            int t = ord_w[i]; ord_w[i] = ord_w[j]; ord_w[j] = t;
        }
    }
    int found = 0;
    for (int sidx = 0; sidx < dw && !found; sidx++) {
        int ks = ord_w[sidx];
        I v1 = nbr[3 * w + ks];
        if (v1 == w || gone[v1] || c_ban[v1]) continue;
        I v2 = mate[v1];
        if (v2 < 0 || gone[v2] || c_ban[v2]) continue;

        c_stamp++;
        c_vis[v1] = c_stamp; c_vis[v2] = c_stamp;
        c_prev_u[v1] = w; c_prev_ek[v1] = ks;
        c_pref_vol[v2] = normM((LL)vol[3 * w + ks] * vol[3 * v1 + mate_ek[v1]], P, N);

        I head = 0, tail = 0;
        c_bfs_q[tail++] = v2;
        while (head < tail && !found) {
            I u_even = (mode == 2) ? c_bfs_q[--tail] : c_bfs_q[head++];
            I pref = c_pref_vol[u_even];
            for (int k = 0; k < degG[u_even]; k++) {
                if (nbr[3 * u_even + k] == w) {
                    I g = normM((LL)pref * vol[3 * u_even + k], P, N);
                    if (extract_cycle(w, u_even, k, g, pf, npf)) { found = 1; break; }
                }
            }
            if (found) break;
            int ord[3] = {0, 1, 2}, du = degG[u_even];
            if (mode > 0 && du > 1) {
                for (int i = du - 1; i > 0; i--) {
                    int j = (int)(rng_next() % (uint64_t)(i + 1));
                    int t = ord[i]; ord[i] = ord[j]; ord[j] = t;
                }
            }
            for (int idx = 0; idx < du; idx++) {
                int k = ord[idx];
                if (k == mate_ek[u_even]) continue;
                I y_odd = nbr[3 * u_even + k];
                if (y_odd == w || y_odd == u_even || gone[y_odd] || c_ban[y_odd]) continue;
                if (c_vis[y_odd] == c_stamp) continue;
                I y_even = mate[y_odd];
                if (y_even < 0 || gone[y_even] || c_ban[y_even] || c_vis[y_even] == c_stamp) continue;
                c_vis[y_odd] = c_stamp; c_vis[y_even] = c_stamp;
                c_prev_u[y_odd] = u_even; c_prev_ek[y_odd] = k;
                I vol_step = normM((LL)pref * vol[3 * u_even + k], P, N);
                c_pref_vol[y_even] = normM((LL)vol_step * vol[3 * y_odd + mate_ek[y_odd]], P, N);
                c_bfs_q[tail++] = y_even;
            }
        }
    }
    for (int i = 0; i < ban_cnt; i++) c_ban[ban_list[i]] = 0;
    return found;
}

static int solve_Q2(I w, const I *pf, int npf) {
    if (try_Q2(w, pf, npf, 0, 0, NULL)) return 1;
    for (int t = 0; t < 32; t++)
        if (try_Q2(w, pf, npf, (t & 1) ? 2 : 1, 0, NULL)) return 1;
    I ban[4];
    for (int t = 0; t < 32; t++) {
        int nb = 0;
        for (int j = 0; j < 2 && V > 10; j++) {
            I r = (I)(rng_next() % (uint64_t)V);
            if (!gone[r] && r != w) ban[nb++] = r;
        }
        if (try_Q2(w, pf, npf, 1, nb, ban)) return 1;
    }
    return 0;
}

static int verify_certificate(I w, int nx, const I *pf, int npf) {
    I matched = 0;
    for (I v = 0; v < V; v++) {
        if (gone[v]) { if (mate[v] != -1) return 0; continue; }
        I u = mate[v];
        if (u < 0 || u >= V || u == v || gone[u] || mate[u] != v) return 0;
        int kv = mate_ek[v], ku = mate_ek[u];
        if (kv < 0 || kv >= degG[v] || ku < 0 || ku >= degG[u]) return 0;
        if (nbr[3 * v + kv] != u || nbr[3 * u + ku] != v) return 0;
        if (normM((LL)vol[3 * v + kv] * vol[3 * u + ku], P, N) != 1) return 0;
        matched++;
    }
    if (matched != V - nx) return 0;
    if (cyc_len < 1 || (cyc_len % 2) == 0) return 0;
    if (cyc_v[0] != w || cyc_v[cyc_len] != w) return 0;
    c_stamp++;
    I g = 1;
    for (I i = 0; i < cyc_len; i++) {
        I u = cyc_v[i], v = cyc_v[i + 1];
        int k = cyc_ek[i];
        if (u < 0 || u >= V || k < 0 || k >= degG[u] || nbr[3 * u + k] != v) return 0;
        if (i > 0) {
            if (u == w || gone[u] || c_vis[u] == c_stamp) return 0;
            c_vis[u] = c_stamp;
        }
        if (i % 2 == 1 && (mate[u] != v || mate_ek[u] != k)) return 0;
        g = normM((LL)g * vol[3 * u + k], P, N);
    }
    return (g == cyc_vol && generates_Mp(g, P, N, pf, npf));
}

static I count_bridges(int use_gone) {
    I *tin = (I*)calloc((size_t)(V + 2), sizeof(I));
    I *low = (I*)calloc((size_t)(V + 2), sizeof(I));
    I *st_v = (I*)malloc((size_t)(V + 4) * sizeof(I));
    I *st_p = (I*)malloc((size_t)(V + 4) * sizeof(I));
    I *st_pe = (I*)malloc((size_t)(V + 4) * sizeof(I));
    uint8_t *st_k = (uint8_t*)malloc((size_t)(V + 4));
    I timer = 0, bridges = 0;

    for (I root = 0; root < V; root++) {
        if ((use_gone && gone[root]) || tin[root]) continue;
        I top = 0;
        st_v[0] = root; st_p[0] = -1; st_pe[0] = -1; st_k[0] = 0;
        tin[root] = low[root] = ++timer;
        while (top >= 0) {
            I u = st_v[top];
            uint8_t k = st_k[top];
            if (k < degG[u]) {
                st_k[top]++;
                I w = nbr[3 * u + k];
                if (w == u || (use_gone && gone[w])) continue;
                if (w == st_p[top] && st_pe[top] == 0) { st_pe[top] = 1; continue; }
                if (!tin[w]) {
                    tin[w] = low[w] = ++timer;
                    top++;
                    st_v[top] = w; st_p[top] = u; st_pe[top] = 0; st_k[top] = 0;
                } else if (tin[w] < low[u]) {
                    low[u] = tin[w];
                }
            } else {
                I par_u = st_p[top];
                top--;
                if (par_u >= 0) {
                    if (low[u] < low[par_u]) low[par_u] = low[u];
                    if (low[u] > tin[par_u]) bridges++;
                }
            }
        }
    }
    free(tin); free(low); free(st_v); free(st_p); free(st_pe); free(st_k);
    return bridges;
}

static void save_cert(const char *dir, I p, const char *patch_name, I w, const I *x_arr, int nx) {
    char fn[600];
    snprintf(fn, sizeof(fn), "%s/cert_%d.txt", dir, p);
    FILE *f = fopen(fn, "w");
    if (!f) return;
    fprintf(f, "p %d V %d N %d rem %s w %d nx %d", p, V, N, patch_name, w, nx);
    for (int i = 0; i < nx; i++) fprintf(f, " %d", x_arr[i]);
    fprintf(f, "\nCANON");
    for (I v = 0; v < V; v++) fprintf(f, " %d", canon_arr[v]);
    fprintf(f, "\nF0 %d\n", (V - nx) / 2);
    for (I u = 0; u < V; u++) {
        if (!gone[u] && mate[u] > u) {
            I v = mate[u];
            fprintf(f, "%d %d %d\n", u, v, vol[3 * u + mate_ek[u]]);
        }
    }
    fprintf(f, "CYC %d %d\n", cyc_len, cyc_vol);
    for (I i = 0; i < cyc_len; i++) {
        I u = cyc_v[i], v = cyc_v[i + 1];
        fprintf(f, "%d %d %d\n", u, v, vol[3 * u + cyc_ek[i]]);
    }
    fclose(f);
}

static int test_patch(const I (*verts)[2], int nv, int w_idx, const I (*edges)[2], int ne,
                      const I *pf, int npf, I *out_w, I *out_x, int *out_q1, int *out_q2, int *out_ok) {
    I xs[8], ms[8];
    for (int i = 0; i < nv; i++) {
        if (!map_Kp(verts[i][0], verts[i][1], &xs[i], &ms[i])) return 0;
        for (int j = 0; j < i; j++) if (xs[i] == xs[j]) return 0;
    }
    for (int e = 0; e < ne; e++) {
        int ia = edges[e][0], ib = edges[e][1];
        I va = xs[ia], vb = xs[ib];
        I want_vol = normM((LL)ms[ib] * inv_arr[ms[ia]], P, N);
        int found = 0;
        for (int k = 0; k < degG[va]; k++)
            if (nbr[3 * va + k] == vb && vol[3 * va + k] == want_vol) { found = 1; break; }
        if (!found) return 0;
    }
    memset(gone, 0, (size_t)(V + 2));
    for (int i = 0; i < nv; i++) gone[xs[i]] = 1;
    I w = xs[w_idx];
    *out_w = w;
    for (int i = 0; i < nv; i++) out_x[i] = xs[i];

    I unmatched = solve_Q1();
    *out_q1 = (unmatched == 0);
    *out_q2 = 0; *out_ok = 0;
    if (unmatched != 0) return 0;

    int q2 = solve_Q2(w, pf, npf);
    *out_q2 = q2;
    if (!q2) return 0;

    int ok = verify_certificate(w, nv, pf, npf);
    *out_ok = ok;
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: quotient_p11 p0 p1 step rem [--bridges] [--cert dir max_p] [--cert-stride k]\n");
        return 1;
    }
    I p0 = atoi(argv[1]), p1 = atoi(argv[2]), step = atoi(argv[3]), rem = atoi(argv[4]);
    int flag_bridges = 0;
    const char *cert_dir = NULL;
    I cert_max = 0, cert_stride = 0;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--bridges")) flag_bridges = 1;
        else if (!strcmp(argv[i], "--cert") && i + 2 < argc) { cert_dir = argv[++i]; cert_max = atoi(argv[++i]); }
        else if (!strcmp(argv[i], "--cert-stride") && i + 1 < argc) { cert_stride = atoi(argv[++i]); }
    }

    uint8_t *comp = (uint8_t*)calloc((size_t)(p1 + 2), 1);
    if (!comp) return 2;
    comp[0] = comp[1] = 1;
    for (I i = 2; (LL)i * i <= p1; i++)
        if (!comp[i]) for (LL j = (LL)i * i; j <= p1; j += i) comp[j] = 1;

    static const I R3_V[3][2] = {{4, 15}, {4, 6}, {6, 10}};
    static const I R3_E[1][2] = {{1, 2}};
    static const I R5_V[5][2] = {{4, 9}, {1, 10}, {1, 11}, {2, 6}, {2, 8}};
    static const I R5_E[2][2] = {{1, 2}, {3, 4}};

    I idx = 0;
    for (I p = (p0 < 47 ? 47 : p0); p <= p1; p++) {
        if (comp[p] || (p % 12) != 11) continue;
        if ((idx++ % step) != rem) continue;

        clock_t t0 = clock();
        if (!build_Gp(p)) {
            printf("%d -1 ERR 0 0 0 0 0 -1 -1 0.000\n", p);
            fflush(stdout);
            free_Gp();
            continue;
        }

        size_t sz = (size_t)(V + 8);
        gone = (uint8_t*)calloc(sz, 1);
        mate = (I*)malloc(sz * sizeof(I));
        mate_ek = (I*)malloc(sz * sizeof(I));
        lab = (I*)malloc(sz * sizeof(I));
        par = (I*)malloc(sz * sizeof(I));
        bas = (I*)malloc(sz * sizeof(I));
        degM = (I*)malloc(sz * sizeof(I));
        mk = (I*)calloc(sz, sizeof(I));
        toc = (I*)malloc(sz * sizeof(I));
        Q = (I*)malloc(sz * sizeof(I));
        c_vis = (I*)calloc(sz, sizeof(I));
        c_prev_u = (I*)malloc(sz * sizeof(I));
        c_prev_ek = (I*)malloc(sz * sizeof(I));
        c_pref_vol = (I*)malloc(sz * sizeof(I));
        c_bfs_q = (I*)malloc(sz * sizeof(I));
        c_ban = (uint8_t*)calloc(sz, 1);
        cyc_v = (I*)malloc(sz * sizeof(I));
        cyc_ek = (I*)malloc(sz * sizeof(I));
        st_mark = 0; c_stamp = 0;

        I pf[32]; int npf = prime_factors(N, pf);
        I w = -1, xs[8];
        int q1 = 0, q2 = 0, ok = 0, nx = 0;
        const char *patch_name = "NONE";

        if (test_patch(R3_V, 3, 0, R3_E, 1, pf, npf, &w, xs, &q1, &q2, &ok)) {
            patch_name = "R3"; nx = 3;
        } else if (test_patch(R5_V, 5, 0, R5_E, 2, pf, npf, &w, xs, &q1, &q2, &ok)) {
            patch_name = "R5"; nx = 5;
        }

        I bg = -1, bgx = -1;
        if (flag_bridges) {
            bg = count_bridges(0);
            if (nx > 0) bgx = count_bridges(1);
        }

        if (ok && cert_dir && (p <= cert_max || (cert_stride > 0 && ((idx - 1) % cert_stride == 0)))) {
            save_cert(cert_dir, p, patch_name, w, xs, nx);
        }

        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("%d %d %s %d %d %d %d %d %d %d %.3f\n",
               p, V, patch_name, q1, q2, ok ? cyc_len : 0, ok ? cyc_vol : 0, ok, bg, bgx, dt);
        fflush(stdout);

        free(gone); free(mate); free(mate_ek); free(lab); free(par); free(bas);
        free(degM); free(mk); free(toc); free(Q);
        free(c_vis); free(c_prev_u); free(c_prev_ek); free(c_pref_vol);
        free(c_bfs_q); free(c_ban); free(cyc_v); free(cyc_ek);
        free_Gp();
    }
    free(comp);
    return 0;
}
