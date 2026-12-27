"""Checks cyclic Steiner quadruple systems: python check_cyclic.py systems/*.txt
Each line of a file is one block of the system; the others come from adding 1, 2, ..., v-1 (mod v)."""
import re, sys
from itertools import combinations

bad = 0
for name in sys.argv[1:]:
    v = int(re.search(r'(\d+)\.txt$', name).group(1))
    base = [tuple(int(x) % v for x in line.split()) for line in open(name) if line.strip()]
    blocks = {tuple(sorted((x + s) % v for x in b)) for b in base for s in range(v)}
    seen = bytearray(v ** 3)
    repeated = 0
    for b in blocks:
        for x, y, z in combinations(b, 3):
            k = (x * v + y) * v + z
            repeated += seen[k]
            seen[k] = 1
    ok = all(len(set(b)) == 4 for b in blocks) and not repeated and sum(seen) == v * (v - 1) * (v - 2) // 6
    bad += not ok
    print(f'order {v}: {len(base)} base blocks, {len(blocks)} blocks, {sum(seen)} triples, ' + ('each in exactly one block' if ok else 'NOT a system'))
sys.exit(bad > 0)
