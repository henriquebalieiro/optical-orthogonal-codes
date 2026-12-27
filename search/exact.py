"""Exact search for optimal (n,4,2) optical orthogonal codes that keep a group of multipliers.

Usage: python exact.py n seconds workers g1 [g2 ...]     (g = generators of the group; 1 = no symmetry)
Needs OR-Tools (pip install ortools). Example, n = 76 with 18 multipliers:  python exact.py 76 60 4 3

Rows of the puzzle: classes of orbits of triples. Columns: classes of orbits of quadruples.
Each row is covered exactly once or left out, and the rows left out must add up to the slack of the bound.
"""
import itertools, os, sys, time
from ortools.sat.python import cp_model

n, seconds, workers = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
gens = [int(x) for x in sys.argv[4:]]
G = {1}
while True:
    H = G | {a * g % n for a in G for g in gens}
    if H == G:
        break
    G = H
G = sorted(G)
J = ((n - 1) * ((n - 2) // 2) // 3) // 4 - (n % 24 == 0)


def canon(s):
    return min(tuple(sorted((x - t) % n for x in s)) for t in s)


triple = {(a, b): canon((0, a, b)) for a in range(1, n) for b in range(a + 1, n)}
short = canon((0, n // 3, 2 * n // 3)) if n % 3 == 0 else None
row, weight = {}, []
for t in sorted(set(triple.values()) - {short}):
    if t in row:
        continue
    images = {canon([x * g % n for x in t]) for g in G}
    for u in images:
        row[u] = len(weight)
    weight.append(len(images))


def orbit_of(a, b, c):
    p = sorted((0, (b - a) % n, (c - a) % n))
    return triple[p[1], p[2]]


seen, columns = set(), []
for a, b, c in itertools.combinations(range(1, n), 3):
    if (a, b, c) in seen:
        continue
    q = canon((0, a, b, c))
    if q[1:] in seen:
        continue
    images = {canon([x * g % n for x in q]) for g in G}
    seen.update(u[1:] for u in images)
    if any(len({tuple(sorted((x + t) % n for x in u)) for t in range(n)}) < n for u in images):
        continue  # a short orbit is not a codeword
    covered = [orbit_of(*c3) for u in images for c3 in itertools.combinations(u, 3)]
    if short in covered or len(set(covered)) < len(covered):
        continue
    columns.append((sorted(images), sorted({row[x] for x in covered})))

slack = sum(weight) - 4 * J
m = cp_model.CpModel()
x = [m.NewBoolVar("") for _ in columns]
left = [m.NewBoolVar("") for _ in weight]
through = [[] for _ in weight]
for i, (_, rows) in enumerate(columns):
    for e in rows:
        through[e].append(x[i])
for e in range(len(weight)):
    m.AddExactlyOne(through[e] + [left[e]])
m.Add(sum(w * v for w, v in zip(weight, left)) == slack)
m.Add(sum(len(c[0]) * v for c, v in zip(columns, x)) == J)
for d in range(1, n // 2 + 1):  # parity of the left-out triples at each distance
    if n % 3 == 0 and d == n // 3:
        continue
    terms = {}
    for y in range(1, n):
        if y != d:
            e = row.get(triple[tuple(sorted((d, y)))])
            terms[e] = terms.get(e, 0) + 1
    m.Add(sum(c * left[e] for e, c in terms.items()) == 2 * m.NewIntVar(0, 4 * slack, "") + n % 2)

s = cp_model.CpSolver()
s.parameters.max_time_in_seconds, s.parameters.num_workers, s.parameters.random_seed = seconds, workers, 7
start = time.time()
result = s.Solve(m)
print(f"n={n} bound={J} multipliers={len(G)} rows={len(weight)} columns={len(columns)} slack={slack}: "
      f"{s.StatusName(result)} in {time.time() - start:.0f} s")
if result in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    code = sorted(w for i, c in enumerate(columns) if s.Value(x[i]) for w in c[0])
    name = f"found_{n}_{len(G)}.txt"
    with open(name, "w", newline="\n") as f:
        f.write(f"# optimal ({n},4,2) optical orthogonal code, {len(code)} codewords; "
                f"each line = the 4 pulse positions modulo {n}\n")
        f.writelines(" ".join(map(str, w)) + "\n" for w in code)
    print("written to", os.path.abspath(name) if os.path.dirname(name) else name)
