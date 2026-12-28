# -*- coding: utf-8 -*-
"""Segundo robo conferidor (independente) para quociente_p7.c (primos p = 7 mod 12).
Dois modos:
  1) --levanta pasta_certs p1 [p2 ...]
     Le cada cert_{p}.txt, levanta F0 + arestas do remendo para K_p, aplica os (N-1)/2 caminhos
     de C1 (deixando so r*), aplica os d=(|H|-|H|/3)/2 caminhos de C2 em cada coset de H=<g2>
     (deixando em V(-zeta) um transversal R de W de tamanho N/3), liga R a TODOS os N/3 vertices
     de V(zeta) por arestas validas de K_p, monta o SQS(2p) inteiro e confere por A (orbitas de
     trios) e B (STS derivado em 0) + teste negativo.

  2) --faixa p0 p1 arquivo_log pasta_certs [min_full]
     Confere crivo independente de primos p = 7 mod 12, campos e ordens de g1 (gera M_p) e g2
     (3 | ord(g2), i.e., g2^{N/3} != +-1 mod p), levanta todos os certs com p <= 500 e confere
     em Python todos os certs grandes (p > 500).
"""
import json, os, sys
from collections import Counter

AQUI = os.path.dirname(os.path.abspath(__file__))

REMS = {
    'R3': os.path.join(AQUI, 'patch_r3_k10.json'),
    'R5': os.path.join(AQUI, 'patch_r5_k7.json'),
}


def normM(x, p):
    x %= p
    N = (p - 1) // 2
    return p - x if x > N else x


def vert_Kp(a, b, p):
    c = (-a - b) % p
    t = tuple(sorted((a % p, b % p, c)))
    u = tuple(sorted((-x) % p for x in t))
    return min(t, u)


def mult_vert(m, t, p):
    t1 = tuple(sorted((m * x) % p for x in t))
    t2 = tuple(sorted((-x) % p for x in t1))
    return min(t1, t2)


def par_trapezio(t1, t2, p):
    if sum(t1) % p == 0:
        d = t1
    else:
        d = tuple((-x) % p for x in t1)
        assert sum(d) % p == 0, f"vertice invalido {t1}"
    for i in range(3):
        for j in range(i + 1, 3):
            a, b = d[i], d[j]
            if vert_Kp(a, -b, p) == t2:
                return (a, b)
    return None


def fatora_primos(n):
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        res.append(n)
    return res


def gera_Mp(g, p):
    N = (p - 1) // 2
    if g <= 1 or g >= p - 1:
        return False
    for q in fatora_primos(N):
        r = pow(g, N // q, p)
        if r == 1 or r == p - 1:
            return False
    return True


def contem_W(g, p):
    N = (p - 1) // 2
    if g <= 1 or g >= p - 1 or N % 3 != 0:
        return False
    r = pow(g, N // 3, p)
    return r != 1 and r != p - 1


def ordem_Mp(g, p):
    N = (p - 1) // 2
    o = N
    for q in fatora_primos(N):
        while o % q == 0 and pow(g, o // q, p) in (1, p - 1):
            o //= q
    return o


def le_cert(fn):
    lines = [l.strip() for l in open(fn, encoding='utf-8') if l.strip()]
    hdr = lines[0].split()
    p = int(hdr[1]); V = int(hdr[3]); N = int(hdr[5])
    zeta = int(hdr[7]); z = int(hdr[9]); rem = hdr[11]
    w = int(hdr[13]); nx = int(hdr[15]); xs = [int(x) for x in hdr[16:16 + nx]]
    canon = [int(x) for x in lines[1].split()[1:]]
    assert len(canon) == V
    idx = 2
    assert lines[idx].startswith('F0 ')
    nf0 = int(lines[idx].split()[1]); idx += 1
    F0 = []
    for _ in range(nf0):
        u, v, phi = map(int, lines[idx].split())
        F0.append((u, v, phi)); idx += 1
    assert lines[idx].startswith('CYC1 ')
    _, cl1, g1 = lines[idx].split()
    cl1, g1 = int(cl1), int(g1); idx += 1
    C1 = []
    for _ in range(cl1):
        u, v, phi = map(int, lines[idx].split())
        C1.append((u, v, phi)); idx += 1
    assert lines[idx].startswith('CYC2 ')
    _, cl2, g2 = lines[idx].split()
    cl2, g2 = int(cl2), int(g2); idx += 1
    C2 = []
    for _ in range(cl2):
        u, v, phi = map(int, lines[idx].split())
        C2.append((u, v, phi)); idx += 1
    return dict(p=p, V=V, N=N, zeta=zeta, z=z, rem=rem, w=w, xs=xs,
                canon=canon, F0=F0, cyc1=C1, g1=g1, cyc2=C2, g2=g2)


def confA_sqs(v, B):
    m = v // 2
    cnt = {}
    for blk in B:
        s = sorted(blk)
        if len(set(s)) != 4 or s[0] < 0 or s[3] >= v:
            return False, 'bloco invalido'
        t = sorted((x + m) % v for x in s)
        w = 1 if t == s else 2
        for o in range(4):
            x = [s[i] for i in range(4) if i != o]
            g1, g2, g3 = x[1] - x[0], x[2] - x[1], v - x[2] + x[0]
            key = min((g1, g2), (g2, g3), (g3, g1))
            nv = cnt.get(key, 0) + w
            if nv > 2:
                return False, f'trio repetido {key}'
            cnt[key] = nv
    esperado = (v - 1) * (v - 2) // 6
    ok_vals = sum(1 for val in cnt.values() if val == 2)
    if len(cnt) != esperado or ok_vals != esperado:
        return False, f'cobertura incompleta: {ok_vals}/{esperado}'
    return True, esperado


def confB_sts(v, B):
    m = v // 2
    pares = set()
    for blk in B:
        s = sorted(blk)
        if len(set(s)) != 4 or s[0] < 0 or s[3] >= v:
            return False, 'bloco invalido'
        meia = sorted((x + m) % v for x in s) == s
        vistos_i = []
        for i in range(4):
            if meia and any((s[i] - s[j]) % v == m for j in vistos_i):
                continue
            vistos_i.append(i)
            x = sorted((s[j] - s[i]) % v for j in range(4) if j != i)
            if x[0] == 0:
                return False, 'ponto 0 repetido'
            for a, b in ((x[0], x[1]), (x[0], x[2]), (x[1], x[2])):
                if (a, b) in pares:
                    return False, f'par repetido {(a, b)}'
                pares.add((a, b))
    esperado = (v - 1) * (v - 2) // 2
    if len(pares) != esperado:
        return False, f'pares {len(pares)}/{esperado}'
    return True, esperado


def levanta_e_confere(fn_cert, testa_estrago=True):
    C = le_cert(fn_cert)
    p, V, N, zeta, z_vid = C['p'], C['V'], C['N'], C['zeta'], C['z']
    assert p % 12 == 7 and V == (p - 7) // 6 and N == (p - 1) // 2 and N % 3 == 0
    assert (zeta * zeta - zeta + 1) % p == 0
    assert gera_Mp(C['g1'], p), f"p={p}: g1 nao gera M_p"
    assert contem_W(C['g2'], p), f"p={p}: g2 nao contem W"

    rem_data = json.load(open(REMS[C['rem']], encoding='utf-8'))
    K = rem_data['K']
    REM = rem_data['REM']
    rstar_pair = rem_data['decomp']['rstar'][0]
    rem_edges_pairs = rem_data['decomp']['arestas']
    rstar_Kp = vert_Kp(rstar_pair[0], rstar_pair[1], p)
    rem_verts_Kp = {vert_Kp(a, b, p) for a, b in rem_data['vert']}

    Bbase = [vert_Kp(1, (a - 1) % p, p) for a in C['canon']]
    assert len(set(Bbase)) == V
    w = C['w']
    h0 = next(m for m in range(1, N + 1) if mult_vert(m, Bbase[w], p) == rstar_Kp)

    # Verifica que Bbase[z_vid] e adjacente a base de T(zeta)
    zeta_base = vert_Kp(1, (zeta - 1) % p, p)
    mz = None
    for m in range(1, N + 1):
        if par_trapezio(Bbase[z_vid], mult_vert(m, zeta_base, p), p) is not None:
            mz = m
            break
    assert mz is not None, f"p={p}: z={z_vid} nao conecta a V(zeta)!"

    # 1) Levanta F0 + arestas do remendo (sem m=1)
    M_edges = set()
    def add_edge(t1, t2):
        e = (t1, t2) if t1 < t2 else (t2, t1)
        assert e not in M_edges, f"aresta duplicada em p={p}"
        M_edges.add(e)

    for u, v, phi in C['F0']:
        bu, bv = Bbase[u], Bbase[v]
        assert par_trapezio(bu, mult_vert(phi, bv, p), p) is not None
        for m in range(1, N + 1):
            add_edge(mult_vert(m, bu, p), mult_vert(normM(m * phi, p), bv, p))

    for (p1, p2) in rem_edges_pairs:
        va = vert_Kp(p1[0], p1[1], p)
        vb = vert_Kp(p2[0], p2[1], p)
        assert par_trapezio(va, vb, p) is not None
        for m in range(2, N + 1):
            add_edge(mult_vert(m, va, p), mult_vert(m, vb, p))

    def aplica_ciclo_em(cyc, start_m):
        pref = [1]
        for u, v, phi in cyc:
            pref.append(normM(pref[-1] * phi, p))
        for step, (u, v, phi) in enumerate(cyc):
            t1 = mult_vert(normM(start_m * pref[step], p), Bbase[u], p)
            t2 = mult_vert(normM(start_m * pref[step + 1], p), Bbase[v], p)
            e = (t1, t2) if t1 < t2 else (t2, t1)
            if step % 2 == 0:
                assert e not in M_edges, f"aresta par ja em M (p={p})"
                M_edges.add(e)
            else:
                assert e in M_edges, f"aresta impar fora de M (p={p})"
                M_edges.remove(e)

    # 2) Aplica C1 em w: (N-1)/2 caminhos deixando so r* = h0 * Bbase[w]
    g1 = C['g1']; g1_2 = normM(g1 * g1, p)
    cur_h = normM(h0 * g1, p)
    for _ in range((N - 1) // 2):
        aplica_ciclo_em(C['cyc1'], cur_h)
        cur_h = normM(cur_h * g1_2, p)

    # 3) Aplica C2 em z: em cada coset cH de H=<g2> (|H|=3d), deixa R_c={c*g2^0..c*g2^{d-1}}
    #    e aplica os d caminhos nos pares consecutivos (c*g2^{d+2t}, c*g2^{d+2t+1})!
    g2 = C['g2']
    ord2 = ordem_Mp(g2, p)
    assert ord2 % 3 == 0
    d = ord2 // 3
    H = set()
    x = 1
    for _ in range(ord2):
        H.add(x)
        x = normM(x * g2, p)
    assert len(H) == ord2

    seen_Mp = set()
    R_trans = []
    for c in range(1, N + 1):
        if c in seen_Mp:
            continue
        # Coset c * H
        pows = []
        cur = c
        for _ in range(ord2):
            pows.append(cur)
            seen_Mp.add(cur)
            cur = normM(cur * g2, p)
        R_trans.extend(pows[:d])
        for t in range(d):
            aplica_ciclo_em(C['cyc2'], pows[d + 2 * t])
    assert len(seen_Mp) == N and len(R_trans) == N // 3

    # 4) Liga R_trans em V(-zeta) a TODOS os N/3 vertices de V(zeta)
    covered_zeta = set()
    for m in R_trans:
        tz = mult_vert(m, Bbase[z_vid], p)
        tzeta = mult_vert(normM(m * mz, p), zeta_base, p)
        assert par_trapezio(tz, tzeta, p) is not None
        assert tzeta not in covered_zeta, f"V(zeta) coberto duas vezes em p={p}!"
        covered_zeta.add(tzeta)
        add_edge(tz, tzeta)
    assert len(covered_zeta) == N // 3

    # 5) Verifica emparelhamento perfeito de K_p - rem_verts_Kp
    esperado_V_Kp = (p - 1) * (p - 5) // 12
    esperado_edges = (esperado_V_Kp - len(rem_verts_Kp)) // 2
    assert len(M_edges) == esperado_edges, f"arestas {len(M_edges)} != {esperado_edges}"
    usados = set()
    blocos = []
    zmap = lambda e, i: (i % p) if ((i % p) % 2 == e) else (i % p + p)
    for t1, t2 in M_edges:
        assert t1 not in rem_verts_Kp and t2 not in rem_verts_Kp
        assert t1 not in usados and t2 not in usados
        usados.add(t1); usados.add(t2)
        xy = par_trapezio(t1, t2, p)
        assert xy is not None
        a, b = xy
        blocos.append((zmap(0, 0), zmap(0, a), zmap(0, b), zmap(0, a + b)))

    h = (p - 1) // 2
    for b in range(K + 1, h + 1):
        blocos.append((zmap(0, 0), zmap(1, 0), zmap(1, b), zmap(1, -b)))
    for i in range(1, h + 1):
        for j in range(max(i, K) + 1, h + 1):
            blocos.append((zmap(0, 0), zmap(0, i + j), zmap(1, i), zmap(1, j)))
    for q, t in REM:
        if q == 'H': blocos.append((zmap(0, 0), zmap(1, 0), zmap(0, t[0]), zmap(1, t[0])))
        elif q == 'T': blocos.append((zmap(0, 0),) + tuple(zmap(1, x) for x in t))
        elif q == 'Q': blocos.append((zmap(0, 0), zmap(0, t[2]), zmap(1, t[0]), zmap(1, t[1])))

    v2p = 2 * p
    okA, infoA = confA_sqs(v2p, blocos)
    okB, infoB = confB_sts(v2p, blocos)
    assert okA and okB, f"p={p}: confA={okA}({infoA}) confB={okB}({infoB})"

    if testa_estrago:
        b_bad = list(blocos)
        q0 = list(b_bad[5])
        q0[3] = (q0[3] + 1) % v2p
        if q0[3] in q0[:3]: q0[3] = (q0[3] + 1) % v2p
        b_bad[5] = tuple(q0)
        badA, _ = confA_sqs(v2p, b_bad)
        badB, _ = confB_sts(v2p, b_bad)
        assert (not badA) and (not badB), f"p={p}: teste negativo falhou!"

    return dict(p=p, v=v2p, rem=C['rem'], cl1=len(C['cyc1']), cl2=len(C['cyc2']), blocos=len(blocos))


def primos_7mod12(p0, p1):
    n = p1 + 1
    c = bytearray([1]) * n
    c[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if c[i]:
            c[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [p for p in range(max(p0, 19), n) if c[p] and p % 12 == 7]


def confere_cert_grande(fn_cert):
    C = le_cert(fn_cert)
    p, V, N, zeta, z_vid = C['p'], C['V'], C['N'], C['zeta'], C['z']
    assert p % 12 == 7 and V == (p - 7) // 6 and N == (p - 1) // 2 and N % 3 == 0
    assert (zeta * zeta - zeta + 1) % p == 0
    rem_data = json.load(open(REMS[C['rem']], encoding='utf-8'))
    canon = C['canon']
    assert len(canon) == V and len(set(canon)) == V
    excl = {0, 1, p - 1, 2, (p + 1) // 2, zeta, (p + 1 - zeta) % p}
    Bbase = [vert_Kp(1, (a - 1) % p, p) for a in canon]
    seen_H = set()
    for a in canon:
        assert a not in excl
        ia = pow(a, -1, p); o1 = (1 - a) % p; io1 = pow(o1, -1, p)
        hmin = min(a, ia, o1, io1, (1 - ia) % p, (1 - io1) % p)
        assert hmin not in seen_H
        seen_H.add(hmin)

    def orb_min_Kp(g1, g2):
        r = ((g1 + g2) * pow(g1, -1, p)) % p
        ir = pow(r, -1, p); o1 = (1 - r) % p; io1 = pow(o1, -1, p)
        return min(r, ir, o1, io1, (1 - ir) % p, (1 - io1) % p)

    canon_to_v = {canon[v]: v for v in range(V)}
    assert canon_to_v[orb_min_Kp(1, (-1 - zeta) % p)] == z_vid or canon[z_vid] in {
        (p - zeta) % p, pow(p - zeta, -1, p), (1 + zeta) % p,
        pow((1 + zeta) % p, -1, p), (1 - pow(p - zeta, -1, p)) % p,
        (1 - pow((1 + zeta) % p, -1, p)) % p
    }
    xs_set = set(C['xs'])
    w = C['w']
    assert z_vid not in xs_set and w in xs_set and len(xs_set) == len(rem_data['vert'])
    rstar_p = rem_data['decomp']['rstar'][0]
    assert canon_to_v[orb_min_Kp(rstar_p[0], rstar_p[1])] == w
    assert {canon_to_v[orb_min_Kp(a, b)] for a, b in rem_data['vert']} == xs_set

    banned = xs_set | {z_vid}
    mate = {}; mate_vol = {}
    for u, v, phi in C['F0']:
        assert u not in banned and v not in banned and u != v
        assert u not in mate and v not in mate
        assert par_trapezio(Bbase[u], mult_vert(phi, Bbase[v], p), p) is not None
        mate[u] = v; mate[v] = u
        mate_vol[(u, v)] = phi
        mate_vol[(v, u)] = normM(pow(phi, -1, p), p)
    assert len(mate) == V - len(banned)

    def check_cyc(cyc, base_v, g_exp, need_gen):
        assert len(cyc) >= 1 and len(cyc) % 2 == 1 and cyc[0][0] == base_v and cyc[-1][1] == base_v
        verts = {base_v}
        g_prod = 1
        for i, (u, v, phi) in enumerate(cyc):
            if i > 0:
                assert u != base_v and u not in banned and u not in verts
                verts.add(u)
                assert u == cyc[i - 1][1]
            assert par_trapezio(Bbase[u], mult_vert(phi, Bbase[v], p), p) is not None
            if i % 2 == 1:
                assert mate.get(u) == v and mate_vol[(u, v)] == phi
            g_prod = normM(g_prod * phi, p)
        assert g_prod == g_exp
        assert gera_Mp(g_prod, p) if need_gen else contem_W(g_prod, p)
        return verts

    v1 = check_cyc(C['cyc1'], w, C['g1'], True)
    v2 = check_cyc(C['cyc2'], z_vid, C['g2'], False)
    assert not (v1 & v2), f"C1 e C2 compartilham vertices em p={p}!"
    return dict(p=p, V=V, rem=C['rem'], cl1=len(C['cyc1']), cl2=len(C['cyc2']))


def main():
    args = sys.argv[1:]
    if not args:
        print("usage: verify_quotient7.py --lift cert_dir p1 [p2 ...] | --range p0 p1 log cert_dir [min_full]")
        sys.exit(2)

    if args[0] in ('--levanta', '--lift'):
        pasta = args[1]
        ok = 0
        for ps in args[2:]:
            res = levanta_e_confere(os.path.join(pasta, f'cert_{int(ps)}.txt'), testa_estrago=(ok < 3))
            print(f"p={res['p']} (2p={res['v']}, {res['rem']}, cl1={res['cl1']}, cl2={res['cl2']}): {res['blocos']} blocos, confA=OK confB=OK", flush=True)
            ok += 1
        print(f"CONFERE7 LEVANTAMENTO OK: {ok} sistemas SQS(2p) inteiros conferidos + teste negativo")
        return

    if args[0] in ('--faixa', '--range'):
        p0, p1 = int(args[1]), int(args[2])
        log_fn, cert_dir = args[3], args[4]
        min_full = int(args[5]) if len(args) > 5 else 223
        P = primos_7mod12(p0, p1)
        SP = set(P)
        vistos = {}; rems = Counter()
        bad_vol = []; bad_lines = []
        for ln in open(log_fn, encoding='utf-8', errors='replace'):
            c = ln.split()
            if not c or c[0].startswith('#') or len(c) < 14 or not c[0].isdigit():
                continue
            p = int(c[0]); V = int(c[1]); rem = c[2]
            q1, q2a, q2b = int(c[3]), int(c[4]), int(c[5])
            cl1, g1 = int(c[6]), int(c[7])
            cl2, g2 = int(c[8]), int(c[9])
            ok = int(c[10])
            if p not in SP:
                bad_lines.append((p, 'fora_crivo'))
                continue
            vistos[p] = ok
            if ok == 1:
                rems[rem] += 1
                if V != (p - 7) // 6 or q1 != 1 or q2a != 1 or q2b != 1 or cl1 < 1 or cl1 % 2 == 0 or cl2 < 1 or cl2 % 2 == 0:
                    bad_lines.append((p, 'campos'))
                elif not gera_Mp(g1, p) or not contem_W(g2, p):
                    bad_vol.append((p, g1, g2))
            elif p >= min_full:
                bad_lines.append((p, f'falhou({rem},{q1},{q2a},{q2b},{ok})'))

        faltando = [p for p in P if p >= min_full and p not in vistos]
        certs = sorted(
            int(f[5:-4]) for f in os.listdir(cert_dir)
            if f.startswith('cert_') and f.endswith('.txt') and f[5:-4].isdigit()
        ) if os.path.isdir(cert_dir) else []
        levantados = 0; grandes = 0
        for p in certs:
            if p0 <= p <= p1:
                fn_c = os.path.join(cert_dir, f'cert_{p}.txt')
                if p <= 500:
                    levanta_e_confere(fn_c, testa_estrago=(levantados < 3))
                    levantados += 1
                else:
                    confere_cert_grande(fn_c)
                    grandes += 1

        bom = (not faltando) and (not bad_lines) and (not bad_vol) and ((levantados + grandes) >= 2)
        print(f"Faixa {p0}..{p1}: {len(P)} primos p=7 mod 12 ({sum(1 for p in P if p >= min_full)} com p>={min_full})")
        print(f"Remendos usados: {dict(rems)}; faltando: {faltando[:10]}; ruins: {bad_lines[:10]}; vol_ruins: {bad_vol[:10]}")
        print(f"Levantamentos SQS(2p) conferidos (p<=500, confA+confB+estrago): {levantados} | Certs grandes conferidos em Python (p>500): {grandes}")
        print(f"CONFERE7 {'OK' if bom else 'FALHOU'}: {p0}..{p1}")
        sys.exit(0 if bom else 1)


if __name__ == '__main__':
    main()
