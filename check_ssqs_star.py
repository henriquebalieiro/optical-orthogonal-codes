"""Independent verifier for strictly cyclic SQS*(v) (sSQS*(v)) designs.

Usage:
    python check_ssqs_star.py file1.txt [file2.txt ...]

Checks each file (with order v taken from the trailing integer in the filename
or from an '(v,4,2)' header) directly in Z_v:
  1. Admissible congruence: v = 2 or 10 (mod 24).
  2. Strict cyclicity: every base block has 4 distinct points mod v and a full
     orbit of size v (no short orbits), and the number of distinct orbits is
     exactly (v - 1)(v - 2) / 24.
  3. Exact Steiner quadruple system: every triple {0, x, y} (1 <= x < y < v)
     appears in exactly one translated block containing 0 (equivalent by
     translation invariance to every 3-subset of Z_v lying in a unique block).
  4. Kite property (*) of Feng, Chang and Ji (JCTA 115, 2008):
     every kite block {0, v/2, a, -a} (1 <= a <= (v - 2)/4) belongs to the
     system, and every isosceles triple {0, i, 2i} and diametral triple
     {0, i, v/2} (1 <= i < v/2) is covered by a kite block orbit.
  5. Reports whether the system is also R-cyclic (-B in B for every block B).

Needs only Python 3 standard library.
"""
import glob
import os
import re
import sys


def parse_order(path, lines):
    m = re.search(r"(\d+)\.txt$", os.path.basename(path))
    if m:
        return int(m.group(1))
    if lines:
        m2 = re.search(r"\((\d+),4,2\)", lines[0])
        if m2:
            return int(m2.group(1))
    raise ValueError(f"cannot determine order v for {path}")


def check_file(path):
    raw_lines = open(path, encoding="utf-8").read().splitlines()
    v = parse_order(path, raw_lines)
    if v < 10 or v % 24 not in (2, 10):
        return False, f"{path}: order {v} is not 2 or 10 (mod 24)"

    h = v // 2
    base = []
    for line in raw_lines:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        pts = tuple(sorted(int(x) % v for x in s.split()))
        if len(pts) != 4 or len(set(pts)) != 4:
            return False, f"{path}: invalid block {pts}"
        base.append(pts)

    exp_orbits = (v - 1) * (v - 2) // 24
    if len(base) != exp_orbits:
        return False, f"{path}: {len(base)} base blocks != expected {exp_orbits}"

    zero_blocks = set()
    orbit_sigs = set()
    seen_pairs = bytearray(v * v)
    pair_count = 0
    repeated = 0

    for b in base:
        shifted_to_0 = {tuple(sorted((x - p) % v for x in b)) for p in b}
        if len(shifted_to_0) != 4:
            return False, f"{path}: short orbit detected for block {b}"
        sig = min(shifted_to_0)
        if sig in orbit_sigs:
            return False, f"{path}: duplicate orbit {sig}"
        orbit_sigs.add(sig)
        for sb in shifted_to_0:
            zero_blocks.add(sb)
            _, x1, x2, x3 = sb
            for a, c in ((x1, x2), (x1, x3), (x2, x3)):
                idx = a * v + c
                if seen_pairs[idx]:
                    repeated += 1
                else:
                    seen_pairs[idx] = 1
                    pair_count += 1

    exp_pairs = (v - 1) * (v - 2) // 2
    if repeated != 0 or pair_count != exp_pairs:
        return False, f"{path}: NOT an SQS (repeated={repeated}, pairs={pair_count}/{exp_pairs})"

    kite_0_blocks = set()
    n_kites = (v - 2) // 4
    for a in range(1, n_kites + 1):
        kb = tuple(sorted((0, h, a, v - a)))
        if kb not in zero_blocks:
            return False, f"{path}: missing kite block for a={a} ({kb})"
        for p in kb:
            kite_0_blocks.add(tuple(sorted((x - p) % v for x in kb)))

    kite_pairs = set()
    for kb in kite_0_blocks:
        _, x1, x2, x3 = kb
        kite_pairs.add((x1, x2))
        kite_pairs.add((x1, x3))
        kite_pairs.add((x2, x3))

    for i in range(1, h):
        p_diam = (i, h) if i < h else (h, i)
        if p_diam not in kite_pairs:
            return False, f"{path}: diametral triple (0, {i}, {h}) not covered by kites"
        i2 = (2 * i) % v
        if i2 != 0 and i2 != i:
            p_iso = (i, i2) if i < i2 else (i2, i)
            if p_iso not in kite_pairs:
                return False, f"{path}: isosceles triple (0, {i}, {i2}) not covered by kites"

    r_cyclic = all(tuple(sorted((-x) % v for x in zb)) in zero_blocks for zb in zero_blocks)
    return True, (
        f"order {v}: {len(base)} full orbits, 0 short orbits, "
        f"{pair_count}/{exp_pairs} triples through 0, "
        f"{n_kites} kites OK (all isosceles and diametral triples covered), "
        f"R-cyclic={'yes' if r_cyclic else 'no'}"
    )


def main():
    paths = []
    for arg in sys.argv[1:]:
        expanded = sorted(glob.glob(arg))
        paths.extend(expanded if expanded else [arg])
    if not paths:
        print("usage: python check_ssqs_star.py file1.txt [file2.txt ...]")
        sys.exit(2)
    bad = 0
    for p in paths:
        ok, msg = check_file(p)
        print(msg)
        if not ok:
            bad += 1
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
