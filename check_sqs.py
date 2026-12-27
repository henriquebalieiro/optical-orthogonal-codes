"""Check that a code of length n completes to an R-cyclic Steiner quadruple system of order n.
Usage: python check_sqs.py codes/ooc_76.txt [more files]

Blocks: all n shifts of every codeword and, when 4 divides n, the n/4 shifts of {0, n/4, n/2, 3n/4}.
Tested: every set of three points lies in exactly one block, and x -> -x sends every block to a block.
"""
import glob, re, sys
from itertools import combinations

bad = False
for path in [p for a in sys.argv[1:] for p in sorted(glob.glob(a))]:
    lines = open(path, encoding="utf-8").read().split("\n")
    n = int(re.search(r"\((\d+),4,2\)", lines[0]).group(1))
    base = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    if n % 4 == 0:
        base.append((0, n // 4, n // 2, 3 * n // 4))
    blocks = {tuple(sorted((x + t) % n for x in b)) for b in base for t in range(n)}
    seen = bytearray(n * n * n)
    steiner = all(len(set(b)) == 4 for b in blocks)
    for b in blocks:
        for x, y, z in combinations(b, 3):
            i = (x * n + y) * n + z
            steiner &= not seen[i]
            seen[i] = 1
    triples = n * (n - 1) * (n - 2) // 6
    steiner &= sum(seen) == triples
    mirror = all(tuple(sorted(-x % n for x in b)) in blocks for b in blocks)
    bad |= not (steiner and mirror)
    print(f"{path}: order {n}, {len(blocks)} blocks, {triples} triples, "
          f"{'each in exactly one block' if steiner else 'NOT a Steiner system'}; "
          f"{'equal to its mirror image' if mirror else 'NOT equal to its mirror image'}")
sys.exit(bad)
