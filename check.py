"""Check (n,4,2) optical orthogonal codes. Usage: python check.py codes/*.txt

Up to n = 100 every overlap is measured, straight from the definition.
Above that the same property is tested in a faster way: two shifted codewords overlap in three or more
positions exactly when some set of three positions lies in both, so no such set may appear twice.
"""
import glob, re, sys
from itertools import combinations


def by_definition(n, words):
    full = (1 << n) - 1
    seq = [sum(1 << x for x in w) for w in words]
    turned = [[((s << k) | (s >> (n - k))) & full for k in range(n)] for s in seq]
    for i, a in enumerate(seq):
        if any(bin(a & turned[i][k]).count("1") > 2 for k in range(1, n)):
            return f"BAD: codeword {i + 1} overlaps a shift of itself"
        for j in range(i + 1, len(seq)):
            if any(bin(a & s).count("1") > 2 for s in turned[j]):
                return f"BAD: codewords {i + 1} and {j + 1} overlap too much"


def by_triples(n, words):
    seen = bytearray(n * n * n)
    for i, w in enumerate(words):
        for t in range(n):
            for x, y, z in combinations(sorted((p + t) % n for p in w), 3):
                key = (x * n + y) * n + z
                if seen[key]:
                    return f"BAD: codeword {i + 1} overlaps too much with an earlier one or with itself"
                seen[key] = 1


def check(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    n = int(re.search(r"\((\d+),4,2\)", lines[0]).group(1))
    words = [tuple(map(int, l.split())) for l in lines[1:] if l.strip()]
    bound = ((n - 1) * ((n - 2) // 2) // 3) // 4
    if any(len(w) != 4 or len(set(w)) != 4 or min(w) < 0 or max(w) >= n for w in words):
        return n, len(words), bound, "BAD: a line is not four different positions"
    fault = (by_definition if n <= 100 else by_triples)(n, words)
    return n, len(words), bound, fault or ("OK, reaches the bound" if len(words) == bound else "OK, below the bound")


bad = False
for path in [p for a in sys.argv[1:] for p in sorted(glob.glob(a))]:
    n, size, bound, verdict = check(path)
    bad |= verdict.startswith("BAD")
    print(f"{path}: n={n} codewords={size} bound={bound} {verdict}")
sys.exit(bad)
