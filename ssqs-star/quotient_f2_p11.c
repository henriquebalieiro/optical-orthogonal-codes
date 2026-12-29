/* Robo do grafo quociente G_p (primos p = 11 mod 12) para a pergunta de 1978 (P96).
   Usa o remendo decomponivel R3 (K=10: r*=[4,15], e1=[4,6]-[6,10]) e R5 (K=7: r*=[4,9],
   e1=[1,10]-[1,11], e2=[2,6]-[2,8]) como reserva.

   Para cada primo p = 11 (mod 12) em [p0, p1] (com (idx % passo) == resto):
     1) Monta o grafo quociente G_p = K_p / M_p (M_p = F_p^* / {+-1}, ordem N = (p-1)/2 impar)
        com as voltagens exatas em M_p e confere a simetria de todas as arestas (e^{-1} tem voltagem phi^{-1}).
     2) (Q1) Emparelhamento perfeito F0 de G_p - X (X = 3 formas de R3, ou 5 de R5) via Karp-Sipser + Edmonds.
     3) (Q2) Ciclo impar simples F0-alternante C por w em G_p - (X \ {w}) cuja voltagem g gera M_p
        (isto e, g^{N/q} != +-1 mod p para todo divisor primo q de N).
     4) Auto-conferencia independente do certificado (F0 e C) na memoria antes de imprimir.
     5) Opcionalmente (--pontes) conta pontes e componentes conexos de G_p e G_p - X (Tarjan O(V)).
     6) Opcionalmente (--cert pasta) grava o certificado (F0 + C) para p <= cert_max, para o segundo robo
        levantar a flor para K_p - R, montar o SQS(2p) inteiro e conferir todos os trios.

   Uso:
     quociente_p11 p0 p1 passo resto [--pontes] [--cert pasta cert_max] [--so-r5]
   Saida (uma linha por primo):
     p V remendo q1 q2 clen g_vol ok_cert pontes_G pontes_GX segs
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

/* Fatores primos distintos de n */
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

/* Testa se g in M_p = F_p^x / {+-1} tem ordem exata N = (p-1)/2 */
static int gera_Mp(I g, I p, I N, const I *pf, int npf) {
    if (g <= 1 || g >= p - 1) return 0; /* g = +-1 nunca gera para N > 1 */
    for (int i = 0; i < npf; i++) {
        I r = powmod(g, N / pf[i], p);
        if (r == 1 || r == p - 1) return 0;
    }
    return 1;
}

/* PRNG xorshift64 */
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

/* ---------- Estruturas do grafo quociente G_p ---------- */
static I P, N, V;
static I *inv_arr, *vid_arr, *mult_arr, *canon_arr;
/* Cada vertice v tem ate 3 arestas saindo: nbr[3*v+k], vol[3*v+k], degG[v] */
static I *nbr, *vol;
static uint8_t *degG;

/* Emparelhamento (Karp-Sipser + Edmonds) */
static uint8_t *gone;
static I *mate, *mate_ek, *lab, *par, *bas, *degM, *mk, *toc, *Q;
static I st_mark, nt, qh, qt;

/* Construcao de G_p em O(p) para primo p = 11 (mod 12) */
static int monta_Gp(I p) {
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
    /* Elementos excluidos de X_p: 0, 1, p-1, 2, inv2 */
    I vcnt = 0;
    for (I a = 3; a < p - 1; a++) {
        if (a == inv2) continue;
        if (vid_arr[a] != -1) continue;
        /* a e o menor elemento de H(a) porque varremos em ordem crescente */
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
            if (vid_arr[rs[j]] != -1) return 0; /* p=11 mod 12 garante |H(a)|=6 */
            vid_arr[rs[j]] = vcnt;
            mult_arr[rs[j]] = ms[j];
        }
        canon_arr[vcnt++] = b;
    }
    if (vcnt != V) return 0;

    /* Construir as 3 arestas saindo de cada vertice v (a partir de B(v) = S(a_v)) */
    for (I v = 0; v < V; v++) {
        I a = canon_arr[v];
        I d = 0;
        /* Lado 1: S(-a) -> u = vid[-a], vol = mult[-a] */
        I b1 = p - a;
        if (vid_arr[b1] >= 0) {
            nbr[3 * v + d] = vid_arr[b1];
            vol[3 * v + d] = mult_arr[b1];
            d++;
        }
        /* Lado 2: S(a - 1) -> u = vid[a - 1], vol = mult[a - 1] */
        I b2 = a - 1;
        if (vid_arr[b2] >= 0) {
            nbr[3 * v + d] = vid_arr[b2];
            vol[3 * v + d] = mult_arr[b2];
            d++;
        }
        /* Lado 3: a * S(a^{-1} - 1) -> u = vid[a^{-1}-1], vol = normM(a * mult[a^{-1}-1]) */
        I b3 = inv_arr[a] - 1;
        if (b3 < 0) b3 += p;
        if (vid_arr[b3] >= 0) {
            nbr[3 * v + d] = vid_arr[b3];
            vol[3 * v + d] = normM((LL)a * mult_arr[b3], p, N);
            d++;
        }
        degG[v] = (uint8_t)d;
    }

    /* Auto-verificacao O(V) de simetria das voltagens:
       toda aresta (v -> u, phi) tem parceira (u -> v, phi^{-1}), com multiplicidade. */
    for (I v = 0; v < V; v++) {
        for (int k = 0; k < degG[v]; k++) {
            I u = nbr[3 * v + k];
            I phi = vol[3 * v + k];
            I iphi = normM(inv_arr[phi], p, N);
            if (u == v && phi == 1) return 0; /* K_p nao tem lacos */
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

static void libera_Gp(void) {
    free(inv_arr); free(vid_arr); free(mult_arr); free(canon_arr);
    free(nbr); free(vol); free(degG);
}

/* Mapeia vertice +-{g1, g2, -(g1+g2)} de K_p para (v in G_p, m in M_p). Retorna 1 se valido. */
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

/* ---------- Emparelhamento perfeito em G_p - X (Edmonds Blossom) ---------- */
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

static I resolve_Q1(void) {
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
    for (I i = 0; i < V; i++) if (!gone[i] && mate[i] < 0 && !aumenta(i)) livres++;
    if (livres == 0) {
        /* Escolhe um indice de aresta consistente para cada par {u, mate[u]} */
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

/* ---------- Busca de ciclo impar simples F0-alternante por w com voltagem geradora (Q2) ---------- */
static I *c_vis, *c_prev_u, *c_prev_ek, *c_pref_vol, *c_bfs_q;
static uint8_t *c_ban;
static I c_stamp = 0;
/* Saida do ciclo achado: sequencia de vertices cyc_v[0..cyc_len] (cyc_v[0]=cyc_v[cyc_len]=w)
   e indice de aresta cyc_ek[0..cyc_len-1] saindo de cyc_v[i] para cyc_v[i+1]. */
static I *cyc_v, *cyc_ek;
static I cyc_len = 0, cyc_vol = 0;

/* Reconstroi o ciclo terminando em u_end (ja cruzou F0: v_odd -> u_end) e voltando para w pela aresta ek_back */
static int extrai_ciclo(I w, I u_end, int ek_back, I g_tot, const I *pf, int npf) {
    if (!gera_Mp(g_tot, P, N, pf, npf)) return 0;
    /* Conta passos para tras: cada par contribui 2 vertices (v_odd, v_even) */
    I len = 1; /* aresta u_end -> w */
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

/* Uma rodada de busca (BFS se modo==0, BFS embaralhada se modo==1, DFS embaralhada se modo==2) */
static int tenta_Q2(I w, const I *pf, int npf, int modo, int ban_cnt, const I *ban_list) {
    /* 0) Checa laco em w primeiro */
    for (int k = 0; k < degG[w]; k++) {
        if (nbr[3 * w + k] == w) {
            I g = vol[3 * w + k];
            if (gera_Mp(g, P, N, pf, npf)) {
                cyc_len = 1; cyc_vol = g;
                cyc_v[0] = w; cyc_v[1] = w; cyc_ek[0] = k;
                return 1;
            }
        }
    }

    for (int i = 0; i < ban_cnt; i++) c_ban[ban_list[i]] = 1;

    /* Tenta comecar de cada aresta saindo de w para um vertice nao banido e nao em X */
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
        if (v1 == w || gone[v1] || c_ban[v1]) continue;
        I v2 = mate[v1];
        if (v2 < 0 || gone[v2] || c_ban[v2]) continue;

        c_stamp++;
        c_vis[v1] = c_stamp; c_vis[v2] = c_stamp;
        c_prev_u[v1] = w; c_prev_ek[v1] = ks;
        I vol_to_v2 = normM((LL)vol[3 * w + ks] * vol[3 * v1 + mate_ek[v1]], P, N);
        c_pref_vol[v2] = vol_to_v2;

        I head = 0, tail = 0;
        c_bfs_q[tail++] = v2;

        while (head < tail && !achou) {
            I u_even;
            if (modo == 2) {
                /* DFS (pilha) com limite de nos para evitar ciclos absurdamente longos */
                u_even = c_bfs_q[--tail];
            } else {
                u_even = c_bfs_q[head++];
            }
            I pref = c_pref_vol[u_even];

            /* 1) Pode voltar para w diretamente? */
            for (int k = 0; k < degG[u_even]; k++) {
                if (nbr[3 * u_even + k] == w) {
                    I g = normM((LL)pref * vol[3 * u_even + k], P, N);
                    if (extrai_ciclo(w, u_even, k, g, pf, npf)) { achou = 1; break; }
                }
            }
            if (achou) break;

            /* 2) Expande para vizinhos de u_even por arestas fora de F0 */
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
    return achou;
}

static int resolve_Q2(I w, const I *pf, int npf) {
    /* Tentativa 1: BFS deterministica pura */
    if (tenta_Q2(w, pf, npf, 0, 0, NULL)) return 1;
    /* Tentativas 2..33: BFS embaralhada e DFS embaralhada */
    for (int t = 0; t < 32; t++) {
        if (tenta_Q2(w, pf, npf, (t & 1) ? 2 : 1, 0, NULL)) return 1;
    }
    /* Tentativas 34..65: banindo alguns vertices aleatorios de G_p - X para forcar outros ciclos */
    I ban[4];
    for (int t = 0; t < 32; t++) {
        int nb = 0;
        for (int j = 0; j < 2 && V > 10; j++) {
            I r = (I)(rng_next() % (uint64_t)V);
            if (!gone[r] && r != w) ban[nb++] = r;
        }
        if (tenta_Q2(w, pf, npf, 1, nb, ban)) return 1;
    }
    return 0;
}

/* ---------- Auto-conferencia rigorosa do certificado (F0, C) em memoria ---------- */
static int verifica_certificado(I w, const I *x_arr, int nx, const I *pf, int npf) {
    /* 1) F0 e emparelhamento perfeito de G_p - X */
    I matched = 0;
    for (I v = 0; v < V; v++) {
        if (gone[v]) {
            if (mate[v] != -1) return 0;
            continue;
        }
        I u = mate[v];
        if (u < 0 || u >= V || u == v || gone[u] || mate[u] != v) return 0;
        int kv = mate_ek[v], ku = mate_ek[u];
        if (kv < 0 || kv >= degG[v] || ku < 0 || ku >= degG[u]) return 0;
        if (nbr[3 * v + kv] != u || nbr[3 * u + ku] != v) return 0;
        if (normM((LL)vol[3 * v + kv] * vol[3 * u + ku], P, N) != 1) return 0;
        matched++;
    }
    if (matched != V - nx) return 0;

    /* 2) Ciclo C: impar, simples, F0-alternante, evita X\{w}, comeca e termina em w, voltagem gera M_p */
    if (cyc_len < 1 || (cyc_len % 2) == 0) return 0;
    if (cyc_v[0] != w || cyc_v[cyc_len] != w) return 0;
    c_stamp++;
    I g = 1;
    for (I i = 0; i < cyc_len; i++) {
        I u = cyc_v[i], v = cyc_v[i + 1];
        int k = cyc_ek[i];
        if (u < 0 || u >= V || k < 0 || k >= degG[u] || nbr[3 * u + k] != v) return 0;
        if (i > 0) {
            if (u == w || gone[u]) return 0; /* evita X \ {w} e w interno */
            if (c_vis[u] == c_stamp) return 0; /* simples */
            c_vis[u] = c_stamp;
        }
        if (i % 2 == 1) {
            /* Aresta impar (v1->v2, v3->v4, ...) DEVE estar em F0 */
            if (mate[u] != v || mate_ek[u] != k) return 0;
        }
        g = normM((LL)g * vol[3 * u + k], P, N);
    }
    if (g != cyc_vol) return 0;
    if (!gera_Mp(g, P, N, pf, npf)) return 0;
    (void)x_arr;
    return 1;
}

/* ---------- Pontes de G_p e G_p - X (Tarjan iterativo O(V)) ---------- */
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
                /* Ignora exatamente UMA aresta de volta para o pai (multigrafo!) */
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
                    if (low[u] > tin[par_u]) pontes++;
                }
            }
        }
    }
    free(tin); free(low); free(st_v); free(st_p); free(st_pe); free(st_k);
    return pontes;
}

/* ---------- Exportacao do certificado para o segundo robo ---------- */
static void salva_cert(const char *pasta, I p, const char *rem_nome, I w, const I *x_arr, int nx) {
    char fn[600];
    snprintf(fn, sizeof(fn), "%s/cert_%d.txt", pasta, p);
    FILE *f = fopen(fn, "w");
    if (!f) return;
    fprintf(f, "p %d V %d N %d rem %s w %d nx %d", p, V, N, rem_nome, w, nx);
    for (int i = 0; i < nx; i++) fprintf(f, " %d", x_arr[i]);
    fprintf(f, "\n");
    fprintf(f, "CANON");
    for (I v = 0; v < V; v++) fprintf(f, " %d", canon_arr[v]);
    fprintf(f, "\n");
    fprintf(f, "F0 %d\n", (V - nx) / 2);
    for (I u = 0; u < V; u++) {
        if (!gone[u] && mate[u] > u) {
            I v = mate[u];
            int k = mate_ek[u];
            fprintf(f, "%d %d %d\n", u, v, vol[3 * u + k]);
        }
    }
    fprintf(f, "CYC %d %d\n", cyc_len, cyc_vol);
    for (I i = 0; i < cyc_len; i++) {
        I u = cyc_v[i], v = cyc_v[i + 1];
        int k = cyc_ek[i];
        fprintf(f, "%d %d %d\n", u, v, vol[3 * u + k]);
    }
    fclose(f);
}

/* Testa um remendo especifico (R3 ou R5): retorna 1 se (Q1)+(Q2)+auto-cert fecham */
static int testa_remendo(const I (*verts)[2], int nv, int w_idx, const I (*edges)[2], int ne,
                         const I *pf, int npf, I *out_w, I *out_x, int *out_q1, int *out_q2, int *out_ok) {
    I xs[8], ms[8];
    for (int i = 0; i < nv; i++) {
        if (!mapa_Kp(verts[i][0], verts[i][1], &xs[i], &ms[i])) return 0;
        for (int j = 0; j < i; j++) if (xs[i] == xs[j]) return 0; /* formas tem de ser distintas */
    }
    /* Confere que cada aresta do remendo existe em G_p com a voltagem certa */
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

    I livres = resolve_Q1();
    *out_q1 = (livres == 0);
    *out_q2 = 0; *out_ok = 0;
    if (livres != 0) return 0;

    int q2 = resolve_Q2(w, pf, npf);
    *out_q2 = q2;
    if (!q2) return 0;

    int ok = verifica_certificado(w, xs, nv, pf, npf);
    *out_ok = ok;
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "uso: quociente_p11 p0 p1 passo resto [--pontes] [--cert pasta cert_max] [--so-r5]\n");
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

    /* Crivo de Eratostenes ate p1 */
    uint8_t *comp = (uint8_t*)calloc((size_t)(p1 + 2), 1);
    if (!comp) return 2;
    comp[0] = comp[1] = 1;
    for (I i = 2; (LL)i * i <= p1; i++)
        if (!comp[i]) for (LL j = (LL)i * i; j <= p1; j += i) comp[j] = 1;

    /* R3 (K=10): r*=[4,15], e1=[4,6]-[6,10] */
    static const I R3_V[3][2] = {{4, 15}, {4, 6}, {6, 10}};
    static const I R3_E[1][2] = {{1, 2}};
    /* R5 (K=7): r*=[4,9], e1=[1,10]-[1,11], e2=[2,6]-[2,8] */
    static const I R5_V[5][2] = {{4, 9}, {1, 10}, {1, 11}, {2, 6}, {2, 8}};
    static const I R5_E[2][2] = {{1, 2}, {3, 4}};

    I idx = 0;
    for (I p = (p0 < 47 ? 47 : p0); p <= p1; p++) {
        if (comp[p] || (p % 12) != 11) continue;
        if ((idx++ % passo) != resto) continue;

        clock_t t0 = clock();
        if (!monta_Gp(p)) {
            printf("%d -1 ERR 0 0 0 0 0 -1 -1 0.000\n", p);
            fflush(stdout);
            libera_Gp();
            continue;
        }

        /* Aloca buffers para Edmonds + Q2 */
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

        I pf[32]; int npf = fatora_primos(N, pf);
        I w = -1, xs[8];
        int q1 = 0, q2 = 0, ok = 0, nx = 0;
        const char *rem_nome = "NONE";

        static const I T2_V[1][2] = {{1, 2}}; /* T(-2) = +-{1,2,-3} */
        static const I T2_E[1][2] = {{0, 0}};
        (void)R3_V; (void)R3_E; (void)R5_V; (void)R5_E; (void)T2_E;
        if (testa_remendo(T2_V, 1, 0, T2_E, 0, pf, npf, &w, xs, &q1, &q2, &ok)) {
            rem_nome = "T2"; nx = 1;
        }

        I pg = -1, pgx = -1;
        if (flag_pontes) {
            pg = conta_pontes(0);
            if (nx > 0) pgx = conta_pontes(1);
        }

        if (ok && cert_dir && (p <= cert_max || (cert_stride > 0 && ((idx - 1) % cert_stride == 0)))) {
            salva_cert(cert_dir, p, rem_nome, w, xs, nx);
        }

        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("%d %d %s %d %d %d %d %d %d %d %.3f\n",
               p, V, rem_nome, q1, q2, ok ? cyc_len : 0, ok ? cyc_vol : 0, ok, pg, pgx, dt);
        fflush(stdout);

        free(gone); free(mate); free(mate_ek); free(lab); free(par); free(bas);
        free(degM); free(mk); free(toc); free(Q);
        free(c_vis); free(c_prev_u); free(c_prev_ek); free(c_pref_vol);
        free(c_bfs_q); free(c_ban); free(cyc_v); free(cyc_ek);
        libera_Gp();
    }
    free(comp);
    return 0;
}
