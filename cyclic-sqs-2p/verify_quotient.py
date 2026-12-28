# -*- coding: utf-8 -*-
"""Independent verifier for quotient_p11.c certificates and results.

Modes:
  1) verify_quotient.py --lift cert_dir p1 [p2 ...]
     Reads cert_{p}.txt exported by quotient_p11.c, lifts F0 + patch edges to K_p
     via the Lifted Flower Lemma, verifies the resulting perfect matching of K_p - R,
     assembles the full cyclic SQS(2p) using patch_r3_k10.json (or patch_r5_k7.json),
     and checks it in two independent ways (triple orbits and derived STS at 0),
     plus a negative test (a corrupted block must be rejected by both checks).

  2) verify_quotient.py --range p0 p1 results_file [cert_dir]
     Checks a full range [p0, p1] of primes p = 11 (mod 12):
       - independent sieve for all primes p = 11 (mod 12) in [p0, p1];
       - verifies every prime p >= 167 has a valid certificate line with q1=1, q2=1,
         ok=1 and cycle voltage g of exact order N = (p-1)/2 in M_p = F_p^x / {+-1};
       - if cert_dir is given, runs full SQS(2p) lifting verification for p <= 500
         and independent K_p-level edge/cycle verification for certificates with p > 500.
"""
import json, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PATCHES = {
    'R3': os.path.join(HERE, 'patch_r3_k10.json'),
    'R5': os.path.join(HERE, 'patch_r5_k7.json'),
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


def trapezoid_pair(t1, t2, p):
    d = t1 if sum(t1) % p == 0 else tuple((-x) % p for x in t1)
    assert sum(d) % p == 0
    for i in range(3):
        for j in range(i + 1, 3):
            a, b = d[i], d[j]
            if vert_Kp(a, -b, p) == t2:
                return (a, b)
    return None


def prime_factors(n):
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


def generates_Mp(g, p):
    N = (p - 1) // 2
    if g <= 1 or g >= p - 1:
        return False
    for q in prime_factors(N):
        r = pow(g, N // q, p)
        if r == 1 or r == p - 1:
            return False
    return True


def read_cert(fn):
    lines = [l.strip() for l in open(fn, encoding='utf-8') if l.strip()]
    hdr = lines[0].split()
    p = int(hdr[1]); V = int(hdr[3]); N = int(hdr[5]); rem = hdr[7]
    w = int(hdr[9]); nx = int(hdr[11]); xs = [int(x) for x in hdr[12:12 + nx]]
    canon = [int(x) for x in lines[1].split()[1:]]
    assert len(canon) == V
    idx = 2
    assert lines[idx].startswith('F0 ')
    nf0 = int(lines[idx].split()[1]); idx += 1
    F0 = []
    for _ in range(nf0):
        u, v, phi = map(int, lines[idx].split())
        F0.append((u, v, phi)); idx += 1
    assert lines[idx].startswith('CYC ')
    _, clen, gvol = lines[idx].split()
    clen, gvol = int(clen), int(gvol); idx += 1
    CYC = []
    for _ in range(clen):
        u, v, phi = map(int, lines[idx].split())
        CYC.append((u, v, phi)); idx += 1
    return dict(p=p, V=V, N=N, rem=rem, w=w, xs=xs, canon=canon, F0=F0, cyc=CYC, gvol=gvol)


def check_orbits(v, blocks):
    m = v // 2
    cnt = {}
    for blk in blocks:
        s = sorted(blk)
        if len(set(s)) != 4 or s[0] < 0 or s[3] >= v:
            return False
        t = sorted((x + m) % v for x in s)
        w = 1 if t == s else 2
        for o in range(4):
            x = [s[i] for i in range(4) if i != o]
            g1, g2, g3 = x[1] - x[0], x[2] - x[1], v - x[2] + x[0]
            key = min((g1, g2), (g2, g3), (g3, g1))
            nv = cnt.get(key, 0) + w
            if nv > 2:
                return False
            cnt[key] = nv
    expected = (v - 1) * (v - 2) // 6
    return len(cnt) == expected and all(val == 2 for val in cnt.values())


def check_derived_sts(v, blocks):
    m = v // 2
    pairs = set()
    for blk in blocks:
        s = sorted(blk)
        if len(set(s)) != 4 or s[0] < 0 or s[3] >= v:
            return False
        half = sorted((x + m) % v for x in s) == s
        seen_i = []
        for i in range(4):
            if half and any((s[i] - s[j]) % v == m for j in seen_i):
                continue
            seen_i.append(i)
            x = sorted((s[j] - s[i]) % v for j in range(4) if j != i)
            if x[0] == 0:
                return False
            for a, b in ((x[0], x[1]), (x[0], x[2]), (x[1], x[2])):
                if (a, b) in pairs:
                    return False
                pairs.add((a, b))
    return len(pairs) == (v - 1) * (v - 2) // 2


def lift_and_verify(fn_cert, negative_test=True):
    C = read_cert(fn_cert)
    p, V, N = C['p'], C['V'], C['N']
    assert p % 12 == 11 and V == (p - 5) // 6 and N == (p - 1) // 2
    assert generates_Mp(C['gvol'], p)

    pdata = json.load(open(PATCHES[C['rem']], encoding='utf-8'))
    K, REM = pdata['K'], pdata['REM']
    rstar_pair = pdata['decomp']['rstar'][0]
    rem_edges_pairs = pdata['decomp']['arestas']
    rstar_Kp = vert_Kp(rstar_pair[0], rstar_pair[1], p)
    rem_verts_Kp = {vert_Kp(a, b, p) for a, b in pdata['vert']}

    Bbase = [vert_Kp(1, (a - 1) % p, p) for a in C['canon']]
    assert len(set(Bbase)) == V
    w = C['w']
    h0 = next(m for m in range(1, N + 1) if mult_vert(m, Bbase[w], p) == rstar_Kp)

    M_edges = set()
    def add_e(t1, t2):
        e = (t1, t2) if t1 < t2 else (t2, t1)
        assert e not in M_edges
        M_edges.add(e)

    for u, v, phi in C['F0']:
        bu, bv = Bbase[u], Bbase[v]
        assert trapezoid_pair(bu, mult_vert(phi, bv, p), p) is not None
        for m in range(1, N + 1):
            add_e(mult_vert(m, bu, p), mult_vert(normM(m * phi, p), bv, p))

    for p1, p2 in rem_edges_pairs:
        va, vb = vert_Kp(p1[0], p1[1], p), vert_Kp(p2[0], p2[1], p)
        assert trapezoid_pair(va, vb, p) is not None
        for m in range(2, N + 1):
            add_e(mult_vert(m, va, p), mult_vert(m, vb, p))

    cyc = C['cyc']
    assert len(cyc) % 2 == 1 and cyc[0][0] == w and cyc[-1][1] == w
    pref = [1]
    for _, _, phi in cyc:
        pref.append(normM(pref[-1] * phi, p))
    assert pref[-1] == C['gvol']

    g = C['gvol']
    cur_h = normM(h0 * g, p)
    g2 = normM(g * g, p)
    for _ in range((N - 1) // 2):
        for step, (u, v, _) in enumerate(cyc):
            t1 = mult_vert(normM(cur_h * pref[step], p), Bbase[u], p)
            t2 = mult_vert(normM(cur_h * pref[step + 1], p), Bbase[v], p)
            e = (t1, t2) if t1 < t2 else (t2, t1)
            if step % 2 == 0:
                assert e not in M_edges; M_edges.add(e)
            else:
                assert e in M_edges; M_edges.remove(e)
        cur_h = normM(cur_h * g2, p)

    expected_V_Kp = (p - 1) * (p - 5) // 12
    assert len(M_edges) == (expected_V_Kp - len(rem_verts_Kp)) // 2
    used = set()
    blocks = []
    z = lambda e, i: (i % p) if ((i % p) % 2 == e) else (i % p + p)
    for t1, t2 in M_edges:
        assert t1 not in rem_verts_Kp and t2 not in rem_verts_Kp
        assert t1 not in used and t2 not in used
        used.add(t1); used.add(t2)
        a, b = trapezoid_pair(t1, t2, p)
        blocks.append((z(0, 0), z(0, a), z(0, b), z(0, a + b)))

    h = (p - 1) // 2
    for b in range(K + 1, h + 1):
        blocks.append((z(0, 0), z(1, 0), z(1, b), z(1, -b)))
    for i in range(1, h + 1):
        for j in range(max(i, K) + 1, h + 1):
            blocks.append((z(0, 0), z(0, i + j), z(1, i), z(1, j)))
    for q, t in REM:
        if q == 'H': blocks.append((z(0, 0), z(1, 0), z(0, t[0]), z(1, t[0])))
        elif q == 'T': blocks.append((z(0, 0),) + tuple(z(1, x) for x in t))
        elif q == 'Q': blocks.append((z(0, 0), z(0, t[2]), z(1, t[0]), z(1, t[1])))

    v2p = 2 * p
    assert check_orbits(v2p, blocks) and check_derived_sts(v2p, blocks)
    if negative_test:
        bad = list(blocks)
        q0 = list(bad[5])
        q0[3] = (q0[3] + 1) % v2p
        if q0[3] in q0[:3]: q0[3] = (q0[3] + 1) % v2p
        bad[5] = tuple(q0)
        assert (not check_orbits(v2p, bad)) and (not check_derived_sts(v2p, bad))
    return dict(p=p, v=v2p, rem=C['rem'], clen=len(cyc), blocks=len(blocks))


def verify_large_cert(fn_cert):
    C = read_cert(fn_cert)
    p, V, N = C['p'], C['V'], C['N']
    assert p % 12 == 11 and V == (p - 5) // 6 and N == (p - 1) // 2
    pdata = json.load(open(PATCHES[C['rem']], encoding='utf-8'))
    canon = C['canon']
    assert len(canon) == V and len(set(canon)) == V
    excl = {0, 1, p - 1, 2, (p + 1) // 2}
    Bbase = [vert_Kp(1, (a - 1) % p, p) for a in canon]
    seen_H = set()
    for a in canon:
        assert a not in excl
        ia = pow(a, -1, p); o1 = (1 - a) % p; io1 = pow(o1, -1, p)
        hmin = min(a, ia, o1, io1, (1 - ia) % p, (1 - io1) % p)
        assert hmin not in seen_H
        seen_H.add(hmin)

    xs_set = set(C['xs'])
    w = C['w']
    assert w in xs_set and len(xs_set) == len(C['xs']) == len(pdata['vert'])
    def orb_min(g1, g2):
        r = ((g1 + g2) * pow(g1, -1, p)) % p
        ir = pow(r, -1, p); o1 = (1 - r) % p; io1 = pow(o1, -1, p)
        return min(r, ir, o1, io1, (1 - ir) % p, (1 - io1) % p)
    c2v = {canon[v]: v for v in range(V)}
    rp = pdata['decomp']['rstar'][0]
    assert c2v[orb_min(rp[0], rp[1])] == w
    assert {c2v[orb_min(a, b)] for a, b in pdata['vert']} == xs_set

    mate, mvol = {}, {}
    for u, v, phi in C['F0']:
        assert u not in xs_set and v not in xs_set and u != v and u not in mate and v not in mate
        assert trapezoid_pair(Bbase[u], mult_vert(phi, Bbase[v], p), p) is not None
        mate[u] = v; mate[v] = u
        mvol[(u, v)] = phi; mvol[(v, u)] = normM(pow(phi, -1, p), p)
    assert len(mate) == V - len(xs_set)

    cyc = C['cyc']
    assert len(cyc) >= 1 and len(cyc) % 2 == 1 and cyc[0][0] == w and cyc[-1][1] == w
    intern = set(); g = 1
    for i, (u, v, phi) in enumerate(cyc):
        if i > 0:
            assert u != w and u not in xs_set and u not in intern and u == cyc[i - 1][1]
            intern.add(u)
        assert trapezoid_pair(Bbase[u], mult_vert(phi, Bbase[v], p), p) is not None
        if i % 2 == 1:
            assert mate.get(u) == v and mvol[(u, v)] == phi
        g = normM(g * phi, p)
    assert g == C['gvol'] and generates_Mp(g, p)


def primes_11mod12(p0, p1):
    n = p1 + 1
    s = bytearray([1]) * n
    s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [p for p in range(max(p0, 11), n) if s[p] and p % 12 == 11]


def main():
    args = sys.argv[1:]
    if not args:
        print(__doc__); sys.exit(2)
    if args[0] == '--lift':
        cdir = args[1]
        for idx, p in enumerate(map(int, args[2:])):
            r = lift_and_verify(os.path.join(cdir, f'cert_{p}.txt'), negative_test=(idx < 3))
            print(f"p={r['p']} (2p={r['v']}, {r['rem']}, cyc={r['clen']}): {r['blocks']} base blocks, OK")
        return
    if args[0] == '--range':
        p0, p1, res_fn = int(args[1]), int(args[2]), args[3]
        cdir = args[4] if len(args) > 4 else None
        P = primes_11mod12(p0, p1); SP = set(P)
        seen, patches = {}, Counter()
        bad, bad_vol = [], []
        for ln in open(res_fn, encoding='utf-8'):
            if not ln.strip() or ln.startswith('#'): continue
            c = ln.split()
            p, V, patch, q1, q2, clen, gvol, ok = int(c[0]), int(c[1]), c[2], int(c[3]), int(c[4]), int(c[5]), int(c[6]), int(c[7])
            if p not in SP: bad.append((p, 'not_in_sieve')); continue
            seen[p] = ok
            if ok == 1:
                patches[patch] += 1
                if V != (p - 5) // 6 or q1 != 1 or q2 != 1 or clen < 1 or clen % 2 == 0:
                    bad.append((p, 'fields'))
                elif not generates_Mp(gvol, p):
                    bad_vol.append((p, gvol))
            elif p >= 167:
                bad.append((p, 'failed'))
        missing = [p for p in P if p >= 167 and p not in seen]
        lifted = large = 0
        if cdir and os.path.isdir(cdir):
            for fn in sorted(os.listdir(cdir)):
                if not (fn.startswith('cert_') and fn.endswith('.txt')): continue
                p = int(fn[5:-4])
                if not (p0 <= p <= p1): continue
                full = os.path.join(cdir, fn)
                if p <= 500:
                    lift_and_verify(full, negative_test=(lifted < 3)); lifted += 1
                else:
                    verify_large_cert(full); large += 1
        ok_all = (not missing) and (not bad) and (not bad_vol)
        print(f"Range {p0}..{p1}: {len(P)} primes p=11 mod 12 ({sum(1 for p in P if p >= 167)} with p>=167)")
        print(f"Patches: {dict(patches)} | missing: {missing[:10]} | bad: {bad[:10]} | bad_vol: {bad_vol[:10]}")
        if cdir: print(f"Full SQS(2p) lifts verified (p<=500): {lifted} | Large certs verified (p>500): {large}")
        print(f"VERIFY {'OK' if ok_all else 'FAILED'}")
        sys.exit(0 if ok_all else 1)


if __name__ == '__main__':
    main()
