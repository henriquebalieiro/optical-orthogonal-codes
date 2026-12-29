/* Robo do grafo quociente G*_p (primos p = 7 mod 12) para a pergunta de 1978 (P96).
   Usa o remendo decomponivel R3 (K=10: r*=[4,15], e1=[4,6]-[6,10]) e R5 (K=7: r*=[4,9],
   e1=[1,10]-[1,11], e2=[2,6]-[2,8]) como reserva.

   Para cada primo p = 7 (mod 12) em [p0, p1] (com (idx % passo) == resto):
     1) Calcula zeta com zeta^2 - zeta + 1 = 0 mod p e monta G*_p = (K_p \ V(zeta)) / M_p
        (|V(G*_p)| = (p-7)/6 PAR; N = (p-1)/2 impar com 3 | N; z = T(-zeta) de grau 2).
     2) (Q1_7) Emparelhamento perfeito F0 de G*_p - X - {z} (X = 3 formas de R3, ou 5 de R5)
        via Karp-Sipser + Edmonds (suporta re-semente se Q2 falhar).
     3) (Q2_7a) Ciclo impar simples F0-alternante C1 por w em G*_p - (X\{w}) - {z}
        cuja voltagem g1 gera M_p (g1^{N/q} != +-1 mod p para todo primo q | N).
     4) (Q2_7b) Ciclo impar simples F0-alternante C2 por z = T(-zeta) em G*_p - X - V(C1)
        (vertice-disjunto de C1!) cuja voltagem g2 satisfaz g2^{N/3} != +-1 mod p
        (equivale a W <= <g2>, onde W e o subgrupo de ordem 3 de M_p).
     5) Auto-conferencia independente rigorosa de F0, C1, C2, disjuncao e voltagens.
     6) Opcionalmente (--pontes) conta pontes de G*_p e G*_p - X - {z} (Tarjan O(V)).
     7) Opcionalmente (--cert pasta cert_max) exporta certificados (F0, C1, C2) para o 2o robo
        levantar explicitamente V(zeta) <-> V(-zeta), a flor C1 e o SQS(2p) inteiro.

   Uso:
     quociente_p7 p0 p1 passo resto [--pontes] [--cert pasta cert_max] [--cert-stride S] [--so-r5]
   Saida (uma linha por primo):
     p V remendo q1 q2a q2b clen1 g1 clen2 g2 ok_cert pontes_G pontes_GXZ segs
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef int32_t I;
typedef int64_t LL;

/* ---------- Utilidades aritmeticas ---------- */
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

static int fatora_primos(I n, I *pf) {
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

static int gera_Mp(I g, I p, I N, const I *pf, int npf) {
    if (g <= 1 || g >= p - 1) return 0;
    for (int i = 0; i < npf; i++) {
        I r = powmod(g, N / pf[i], p);
        if (r == 1 || r == p - 1) return 0;
    }
    return 1;
}

/* Testa se W (ordem 3) esta contido em <g> em M_p (3 | ord_{M_p}(g)) */
static inline int contem_W(I g, I p, I N) {
    if (g <= 1 || g >= p - 1) return 0;
    I r = powmod(g, N / 3, p);
    return (r != 1 && r != p - 1);
}

/* PRNG xorshift64 */
static uint64_t rng_state = 0xd1b54a32d192ed03ULL;
static inline uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

/* ---------- Estruturas do grafo quociente G*_p ---------- */
static I P, N, V, ZETA, ZETA_COMP, Z_VID;
static I *inv_arr, *vid_arr, *mult_arr, *canon_arr;
static I *nbr, *vol;
static uint8_t *degG;

/* Emparelhamento */
static uint8_t *gone, *ban_q1;
static I *mate, *mate_ek, *lab, *par, *bas, *degM, *mk, *toc, *Q;
static I st_mark, nt, qh, qt;

/* Busca de ciclo */
static I *c_vis, *c_prev_u, *c_prev_ek, *c_pref_vol, *c_bfs_q;
static uint8_t *c_ban, *c_forbid;
static I c_stamp = 0;

typedef struct {
    I len;
    I gvol;
    I *v;
    I *ek;
} Ciclo;

static Ciclo C1, C2;

static int monta_Gp7(I p) {
    P = p; N = (p - 1) / 2;
    V = (p - 7) / 6;
    if (N % 3 != 0 || V < 2) return 0;

    /* Calcula raiz de x^2 - x + 1 = 0 mod p (p = 7 mod 12 => p = 3 mod 4 e (-3/p) = +1) */
    I s = powmod(p - 3, (p + 1) / 4, p);
    if (mulmod(s, s, p) != p - 3) return 0;
    I inv2 = (p + 1) / 2;
    ZETA = mulmod((1 + s) % p, inv2, p);
    ZETA_COMP = (p + 1 - ZETA) % p; /* 1 - zeta = zeta^{-1} */
    if (((LL)ZETA * ZETA - ZETA + 1) % p != 0) return 0;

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

    /* Elementos excluidos de X*_p: 0, 1, p-1, 2, inv2, ZETA, ZETA_COMP */
    I vcnt = 0;
    for (I a = 3; a < p - 1; a++) {
        if (a == inv2 || a == ZETA || a == ZETA_COMP) continue;
        if (vid_arr[a] != -1) continue;
        I r0 = a;
        I r1 = (p + 1 - a) % p;
        I r2 = inv_arr[a];
        I r3 = (p + 1 - r2) % p;
        I r4 = inv_arr[r1];
        I r5 = (p + 1 - r4) % p;
        I m01 = 1;
        I m23 = normM(r2, p, N);
        I m45 = normM(r4, p, N);
        I rs[6] = {r0, r1, r2, r3, r4, r5};
        I ms[6] = {m01, m01, m23, m23, m45, m45};
        for (int j = 0; j < 6; j++) {
            if (rs[j] == ZETA || rs[j] == ZETA_COMP || rs[j] == 0 || rs[j] == 1 || rs[j] == p - 1 || rs[j] == 2 || rs[j] == inv2)
                return 0;
            if (vid_arr[rs[j]] != -1) return 0;
            vid_arr[rs[j]] = vcnt;
            mult_arr[rs[j]] = ms[j];
        }
        canon_arr[vcnt++] = a;
    }
    if (vcnt != V) return 0;

    Z_VID = vid_arr[p - ZETA];
    if (Z_VID < 0 || Z_VID != vid_arr[p - ZETA_COMP]) return 0;

    /* Construir arestas de G*_p (arestas para T(zeta) tem vid_arr < 0, logo sao omitidas) */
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

    /* Auto-verificacao de simetria das voltagens */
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

static void libera_Gp7(void) {
    free(inv_arr); free(vid_arr); free(mult_arr); free(canon_arr);
    free(nbr); free(vol); free(degG);
}

static int mapa_Kp(I g1, I g2, I *out_v, I *out_m) {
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

/* ---------- Emparelhamento perfeito em G*_p - X - {z} (Edmonds Blossom) ---------- */
static I acha(I x) { while (bas[x] != x) x = bas[x] = bas[bas[x]]; return x; }
static void poe(I x) { toc[nt++] = x; }
static I comum(I x, I y) {
    for (st_mark++;;) {
        if (x >= 0) {
            x = acha(x);
            if (mk[x] == st_mark) return x;
            mk[x] = st_mark;
            x = mate[x] < 0 ? -1 : par[mate[x]];
        }
        I z = x; x = y; y = z;
    }
}
static void encolhe(I x, I y, I top) {
    while (acha(x) != top) {
        par[x] = y; y = mate[x];
        if (lab[y] == 2) { lab[y] = 1; Q[qt++] = y; }
        if (bas[x] == x) bas[x] = top;
        if (bas[y] == y) bas[y] = top;
        x = par[y];
    }
}
static I aumenta(I r) {
    nt = 0; qh = qt = 0; lab[r] = 1; poe(r); Q[qt++] = r; I ok = 0;
    while (qh < qt && !ok) {
        I u = Q[qh++];
        for (int k = 0; k < degG[u]; k++) {
            I w = nbr[3 * u + k];
            if (w == u || gone[w]) continue;
            if (!lab[w]) {
                lab[w] = 2; par[w] = u; poe(w);
                if (mate[w] < 0) {
                    while (w >= 0) {
                        I p0 = par[w], n0 = mate[p0];
                        mate[w] = p0; mate[p0] = w; w = n0;
                    }
                    ok = 1; break;
                }
                lab[mate[w]] = 1; poe(mate[w]); Q[qt++] = mate[w];
            } else if (lab[w] == 1 && acha(u) != acha(w)) {
                I c = comum(u, w); encolhe(u, w, c); encolhe(w, u, c);
            }
        }
    }
    for (I i = 0; i < nt; i++) { I x = toc[i]; lab[x] = 0; bas[x] = x; par[x] = -1; }
    return ok;
}

static I resolve_Q1(int shuffle_seed) {
    I livres = 0; qh = qt = 0;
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
    I start_off = shuffle_seed ? (I)(rng_next() % (uint64_t)V) : 0;
    for (;;) {
        I v = -1;
        if (qh < qt) v = Q[qh++];
        else {
            while (pos < V) {
                I cand = (pos + start_off) % V;
                pos++;
                if (!gone[cand] && mate[cand] < 0) { v = cand; break; }
            }
            if (pos >= V && (v < 0 || gone[v] || mate[v] >= 0)) break;
            /* Se saiu do while pelo pos==V, confere se v e valido */
            qh = qt = 0;
            if (gone[v] || mate[v] >= 0) break;
        }
        if (gone[v] || mate[v] >= 0) continue;
        I best = -1, bd = 99;
        int ord[3] = {0, 1, 2}, dv = degG[v];
        if (shuffle_seed && dv > 1) {
            for (int i = dv - 1; i > 0; i--) {
                int j = (int)(rng_next() % (uint64_t)(i + 1));
                int t = ord[i]; ord[i] = ord[j]; ord[j] = t;
            }
        }
        for (int idx = 0; idx < dv; idx++) {
            int k = ord[idx];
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
    for (I i = 0; i < V; i++) if (!gone[i] && mate[i] < 0 && !aumenta(i)) livres++;
    if (livres == 0) {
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
    return livres;
}

/* ---------- Busca de ciclo impar simples F0-alternante ---------- */
/* need_gen: 1 -> exige gera_Mp(g); 0 -> exige contem_W(g) (3 | ord(g)) */
static int aceita_vol(I g, int need_gen, const I *pf, int npf) {
    return need_gen ? gera_Mp(g, P, N, pf, npf) : contem_W(g, P, N);
}

static int extrai_ciclo(Ciclo *C, I w, I u_end, int ek_back, I g_tot, int need_gen, const I *pf, int npf) {
    if (!aceita_vol(g_tot, need_gen, pf, npf)) return 0;
    I len = 1, cur = u_end;
    while (cur != w) {
        I v_odd = mate[cur];
        len += 2;
        cur = c_prev_u[v_odd];
    }
    C->len = len;
    C->gvol = g_tot;
    C->v[len] = w;
    C->v[len - 1] = u_end;
    C->ek[len - 1] = ek_back;
    I pos = len - 1;
    cur = u_end;
    while (cur != w) {
        I v_odd = mate[cur];
        C->v[pos - 1] = v_odd;
        C->ek[pos - 1] = mate_ek[v_odd];
        I prev_even = c_prev_u[v_odd];
        C->v[pos - 2] = prev_even;
        C->ek[pos - 2] = c_prev_ek[v_odd];
        pos -= 2;
        cur = prev_even;
    }
    return 1;
}

static int tenta_ciclo(Ciclo *C, I w, int need_gen, const I *pf, int npf, int modo, int ban_cnt, const I *ban_list) {
    for (int k = 0; k < degG[w]; k++) {
        if (nbr[3 * w + k] == w) {
            I g = vol[3 * w + k];
            if (aceita_vol(g, need_gen, pf, npf)) {
                C->len = 1; C->gvol = g;
                C->v[0] = w; C->v[1] = w; C->ek[0] = k;
                return 1;
            }
        }
    }
    for (int i = 0; i < ban_cnt; i++) c_ban[ban_list[i]] = 1;
    int ord_w[3] = {0, 1, 2}, dw = degG[w];
    if (modo > 0 && dw > 1) {
        for (int i = dw - 1; i > 0; i--) {
            int j = (int)(rng_next() % (uint64_t)(i + 1));
            int t = ord_w[i]; ord_w[i] = ord_w[j]; ord_w[j] = t;
        }
    }
    int achou = 0;
    for (int sidx = 0; sidx < dw && !achou; sidx++) {
        int ks = ord_w[sidx];
        I v1 = nbr[3 * w + ks];
        if (v1 == w || gone[v1] || c_forbid[v1] || c_ban[v1]) continue;
        I v2 = mate[v1];
        if (v2 < 0 || gone[v2] || c_forbid[v2] || c_ban[v2]) continue;

        c_stamp++;
        c_vis[v1] = c_stamp; c_vis[v2] = c_stamp;
        c_prev_u[v1] = w; c_prev_ek[v1] = ks;
        c_pref_vol[v2] = normM((LL)vol[3 * w + ks] * vol[3 * v1 + mate_ek[v1]], P, N);

        I head = 0, tail = 0;
        c_bfs_q[tail++] = v2;
        while (head < tail && !achou) {
            I u_even = (modo == 2) ? c_bfs_q[--tail] : c_bfs_q[head++];
            I pref = c_pref_vol[u_even];

            for (int k = 0; k < degG[u_even]; k++) {
                if (nbr[3 * u_even + k] == w) {
                    I g = normM((LL)pref * vol[3 * u_even + k], P, N);
                    if (extrai_ciclo(C, w, u_even, k, g, need_gen, pf, npf)) { achou = 1; break; }
                }
            }
            if (achou) break;

            int ord[3] = {0, 1, 2}, du = degG[u_even];
            if (modo > 0 && du > 1) {
                for (int i = du - 1; i > 0; i--) {
                    int j = (int)(rng_next() % (uint64_t)(i + 1));
                    int t = ord[i]; ord[i] = ord[j]; ord[j] = t;
                }
            }
            for (int idx = 0; idx < du; idx++) {
                int k = ord[idx];
                if (k == mate_ek[u_even]) continue;
                I y_odd = nbr[3 * u_even + k];
                if (y_odd == w || y_odd == u_even || gone[y_odd] || c_forbid[y_odd] || c_ban[y_odd]) continue;
                if (c_vis[y_odd] == c_stamp) continue;
                I y_even = mate[y_odd];
                if (y_even < 0 || gone[y_even] || c_forbid[y_even] || c_ban[y_even] || c_vis[y_even] == c_stamp) continue;
                c_vis[y_odd] = c_stamp; c_vis[y_even] = c_stamp;
                c_prev_u[y_odd] = u_even; c_prev_ek[y_odd] = k;
                I vol_step = normM((LL)pref * vol[3 * u_even + k], P, N);
                c_pref_vol[y_even] = normM((LL)vol_step * vol[3 * y_odd + mate_ek[y_odd]], P, N);
                c_bfs_q[tail++] = y_even;
            }
        }
    }
    for (int i = 0; i < ban_cnt; i++) c_ban[ban_list[i]] = 0;
    return achou;
}

static int resolve_ciclo(Ciclo *C, I w, int need_gen, const I *pf, int npf, int tent_max) {
    if (tenta_ciclo(C, w, need_gen, pf, npf, 0, 0, NULL)) return 1;
    for (int t = 0; t < tent_max; t++) {
        if (tenta_ciclo(C, w, need_gen, pf, npf, (t & 1) ? 2 : 1, 0, NULL)) return 1;
    }
    I ban[4];
    for (int t = 0; t < tent_max; t++) {
        int nb = 0;
        for (int j = 0; j < 2 && V > 12; j++) {
            I r = (I)(rng_next() % (uint64_t)V);
            if (!gone[r] && !c_forbid[r] && r != w) ban[nb++] = r;
        }
        if (tenta_ciclo(C, w, need_gen, pf, npf, 1, nb, ban)) return 1;
    }
    return 0;
}

/* ---------- Auto-conferencia rigorosa de (F0, C1, C2) ---------- */
static int verifica_um_ciclo(const Ciclo *C, I w, int need_gen, const I *pf, int npf) {
    if (C->len < 1 || (C->len % 2) == 0) return 0;
    if (C->v[0] != w || C->v[C->len] != w) return 0;
    c_stamp++;
    I g = 1;
    for (I i = 0; i < C->len; i++) {
        I u = C->v[i], v = C->v[i + 1];
        int k = C->ek[i];
        if (u < 0 || u >= V || k < 0 || k >= degG[u] || nbr[3 * u + k] != v) return 0;
        if (i > 0) {
            if (u == w || gone[u]) return 0;
            if (c_vis[u] == c_stamp) return 0;
            c_vis[u] = c_stamp;
        }
        if (i % 2 == 1) {
            if (mate[u] != v || mate_ek[u] != k) return 0;
        }
        g = normM((LL)g * vol[3 * u + k], P, N);
    }
    if (g != C->gvol) return 0;
    return aceita_vol(g, need_gen, pf, npf);
}

static int verifica_certificado(I w, int nx, const I *pf, int npf) {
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
    if (matched != V - (nx + 1)) return 0;
    if (!verifica_um_ciclo(&C1, w, 1, pf, npf)) return 0;
    if (!verifica_um_ciclo(&C2, Z_VID, 0, pf, npf)) return 0;
    /* Confere que C1 e C2 sao totalmente vertice-disjuntos */
    c_stamp++;
    for (I i = 0; i < C1.len; i++) c_vis[C1.v[i]] = c_stamp;
    for (I i = 0; i < C2.len; i++) if (c_vis[C2.v[i]] == c_stamp) return 0;
    return 1;
}

/* ---------- Pontes (Tarjan iterativo O(V)) ---------- */
static I conta_pontes(int usar_gone) {
    I *tin = (I*)calloc((size_t)(V + 2), sizeof(I));
    I *low = (I*)calloc((size_t)(V + 2), sizeof(I));
    I *st_v = (I*)malloc((size_t)(V + 4) * sizeof(I));
    I *st_p = (I*)malloc((size_t)(V + 4) * sizeof(I));
    I *st_pe = (I*)malloc((size_t)(V + 4) * sizeof(I));
    uint8_t *st_k = (uint8_t*)malloc((size_t)(V + 4));
    I timer = 0, pontes = 0;
    for (I root = 0; root < V; root++) {
        if ((usar_gone && gone[root]) || tin[root]) continue;
        I top = 0;
        st_v[0] = root; st_p[0] = -1; st_pe[0] = -1; st_k[0] = 0;
        tin[root] = low[root] = ++timer;
        while (top >= 0) {
            I u = st_v[top];
            uint8_t k = st_k[top];
            if (k < degG[u]) {
                st_k[top]++;
                I w = nbr[3 * u + k];
                if (w == u || (usar_gone && gone[w])) continue;
                if (w == st_p[top] && st_pe[top] == 0) { st_pe[top] = 1; continue; }
                if (!tin[w]) {
                    tin[w] = low[w] = ++timer;
                    top++;
                    st_v[top] = w; st_p[top] = u; st_pe[top] = 0; st_k[top] = 0;
                } else if (tin[w] < low[u]) low[u] = tin[w];
            } else {
                I par_u = st_p[top];
                top--;
                if (par_u >= 0) {
                    if (low[u] < low[par_u]) low[par_u] = low[u];
                    if (low[u] > tin[par_u]) pontes++;
                }
            }
        }
    }
    free(tin); free(low); free(st_v); free(st_p); free(st_pe); free(st_k);
    return pontes;
}

/* ---------- Exportacao do certificado ---------- */
static void salva_cert(const char *pasta, I p, const char *rem_nome, I w, const I *x_arr, int nx) {
    char fn[600];
    snprintf(fn, sizeof(fn), "%s/cert_%d.txt", pasta, p);
    FILE *f = fopen(fn, "w");
    if (!f) return;
    fprintf(f, "p %d V %d N %d zeta %d z %d rem %s w %d nx %d", p, V, N, ZETA, Z_VID, rem_nome, w, nx);
    for (int i = 0; i < nx; i++) fprintf(f, " %d", x_arr[i]);
    fprintf(f, "\nCANON");
    for (I v = 0; v < V; v++) fprintf(f, " %d", canon_arr[v]);
    fprintf(f, "\nF0 %d\n", (V - nx - 1) / 2);
    for (I u = 0; u < V; u++) {
        if (!gone[u] && mate[u] > u) {
            I v = mate[u]; int k = mate_ek[u];
            fprintf(f, "%d %d %d\n", u, v, vol[3 * u + k]);
        }
    }
    fprintf(f, "CYC1 %d %d\n", C1.len, C1.gvol);
    for (I i = 0; i < C1.len; i++) {
        I u = C1.v[i], v = C1.v[i + 1]; int k = C1.ek[i];
        fprintf(f, "%d %d %d\n", u, v, vol[3 * u + k]);
    }
    fprintf(f, "CYC2 %d %d\n", C2.len, C2.gvol);
    for (I i = 0; i < C2.len; i++) {
        I u = C2.v[i], v = C2.v[i + 1]; int k = C2.ek[i];
        fprintf(f, "%d %d %d\n", u, v, vol[3 * u + k]);
    }
    fclose(f);
}

static int testa_remendo(const I (*verts)[2], int nv, int w_idx, const I (*edges)[2], int ne,
                         const I *pf, int npf, I *out_w, I *out_x,
                         int *out_q1, int *out_q2a, int *out_q2b, int *out_ok) {
    I xs[8], ms[8];
    for (int i = 0; i < nv; i++) {
        if (!mapa_Kp(verts[i][0], verts[i][1], &xs[i], &ms[i])) return 0;
        if (xs[i] == Z_VID) return 0; /* R nao pode colidir com T(-zeta) */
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
    gone[Z_VID] = 1;
    I w = xs[w_idx];
    *out_w = w;
    for (int i = 0; i < nv; i++) out_x[i] = xs[i];

    *out_q1 = 0; *out_q2a = 0; *out_q2b = 0; *out_ok = 0;
    /* Tenta ate 10 re-sementes de F0 caso C1 e C2 colidam ou falhem */
    for (int retry = 0; retry < 10; retry++) {
        I livres = resolve_Q1(retry);
        if (livres != 0) {
            if (retry == 0) return 0;
            continue;
        }
        *out_q1 = 1;

        /* Tenta primeiro (C1 por w, depois C2 por z evitando C1); se falhar, tenta ordem inversa! */
        for (int ordem = 0; ordem < 2; ordem++) {
            memset(c_forbid, 0, (size_t)(V + 2));
            if (ordem == 0) {
                int a = resolve_ciclo(&C1, w, 1, pf, npf, retry == 0 ? 24 : 16);
                if (!a) continue;
                *out_q2a = 1;
                for (I i = 0; i < C1.len; i++) c_forbid[C1.v[i]] = 1;
                int b = resolve_ciclo(&C2, Z_VID, 0, pf, npf, retry == 0 ? 24 : 16);
                if (!b) continue;
                *out_q2b = 1;
            } else {
                int b = resolve_ciclo(&C2, Z_VID, 0, pf, npf, retry == 0 ? 24 : 16);
                if (!b) continue;
                *out_q2b = 1;
                for (I i = 0; i < C2.len; i++) c_forbid[C2.v[i]] = 1;
                int a = resolve_ciclo(&C1, w, 1, pf, npf, retry == 0 ? 24 : 16);
                if (!a) continue;
                *out_q2a = 1;
            }
            int ok = verifica_certificado(w, nv, pf, npf);
            if (ok) { *out_ok = 1; return 1; }
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "uso: quociente_p7 p0 p1 passo resto [--pontes] [--cert pasta cert_max] [--cert-stride S] [--so-r5]\n");
        return 1;
    }
    I p0 = atoi(argv[1]), p1 = atoi(argv[2]), passo = atoi(argv[3]), resto = atoi(argv[4]);
    int flag_pontes = 0, flag_sor5 = 0;
    const char *cert_dir = NULL;
    I cert_max = 0, cert_stride = 0;
    for (int i = 5; i < argc; i++) {
        if (!strcmp(argv[i], "--pontes")) flag_pontes = 1;
        else if (!strcmp(argv[i], "--so-r5")) flag_sor5 = 1;
        else if (!strcmp(argv[i], "--cert") && i + 2 < argc) {
            cert_dir = argv[++i]; cert_max = atoi(argv[++i]);
        } else if (!strcmp(argv[i], "--cert-stride") && i + 1 < argc) {
            cert_stride = atoi(argv[++i]);
        }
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
    for (I p = (p0 < 19 ? 19 : p0); p <= p1; p++) {
        if (comp[p] || (p % 12) != 7) continue;
        if ((idx++ % passo) != resto) continue;

        clock_t t0 = clock();
        if (!monta_Gp7(p)) {
            printf("%d -1 ERR 0 0 0 0 0 0 0 0 -1 -1 0.000\n", p);
            fflush(stdout);
            libera_Gp7();
            continue;
        }

        size_t sz = (size_t)(V + 8);
        gone = (uint8_t*)calloc(sz, 1);
        ban_q1 = (uint8_t*)calloc(sz, 1);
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
        c_forbid = (uint8_t*)calloc(sz, 1);
        C1.v = (I*)malloc(sz * sizeof(I)); C1.ek = (I*)malloc(sz * sizeof(I)); C1.len = 0; C1.gvol = 0;
        C2.v = (I*)malloc(sz * sizeof(I)); C2.ek = (I*)malloc(sz * sizeof(I)); C2.len = 0; C2.gvol = 0;
        st_mark = 0; c_stamp = 0;

        I pf[32]; int npf = fatora_primos(N, pf);
        I w = -1, xs[8];
        int q1 = 0, q2a = 0, q2b = 0, ok = 0, nx = 0;
        const char *rem_nome = "NONE";

        static const I T2_V[1][2] = {{1, 2}}; /* T(-2) = +-{1,2,-3} */
        static const I T2_E[1][2] = {{0, 0}};
        (void)R3_V; (void)R3_E; (void)R5_V; (void)R5_E; (void)T2_E;
        if (testa_remendo(T2_V, 1, 0, T2_E, 0, pf, npf, &w, xs, &q1, &q2a, &q2b, &ok)) {
            rem_nome = "T2"; nx = 1;
        }

        I pg = -1, pgxz = -1;
        if (flag_pontes) {
            pg = conta_pontes(0);
            if (nx > 0) pgxz = conta_pontes(1);
        }

        if (ok && cert_dir && (p <= cert_max || (cert_stride > 0 && ((idx - 1) % cert_stride == 0)))) {
            salva_cert(cert_dir, p, rem_nome, w, xs, nx);
        }

        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("%d %d %s %d %d %d %d %d %d %d %d %d %d %.3f\n",
               p, V, rem_nome, q1, q2a, q2b,
               ok ? C1.len : 0, ok ? C1.gvol : 0,
               ok ? C2.len : 0, ok ? C2.gvol : 0,
               ok, pg, pgxz, dt);
        fflush(stdout);

        free(gone); free(ban_q1); free(mate); free(mate_ek); free(lab); free(par); free(bas);
        free(degM); free(mk); free(toc); free(Q);
        free(c_vis); free(c_prev_u); free(c_prev_ek); free(c_pref_vol);
        free(c_bfs_q); free(c_ban); free(c_forbid);
        free(C1.v); free(C1.ek); free(C2.v); free(C2.ek);
        libera_Gp7();
    }
    free(comp);
    return 0;
}
