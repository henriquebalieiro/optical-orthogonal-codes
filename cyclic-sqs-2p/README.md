# Cyclic Steiner quadruple systems of orders 2p and 4p, p ≡ 3 (mod 4)

[Português](README.pt-BR.md) · [Main page of the repository](../README.md)

**Results (29 December 2026).**

<!-- q11:resumo -->
- **All primes p ≡ 11 (mod 12) up to 10 000 000 (166 214 primes):** there is a cyclic Steiner quadruple system of order 2p and one of order 4p.
  - For 11 ≤ p ≤ 20 000, the systems are known (p = 11) or built and checked directly by [`csq2p.c`](csq2p.c) (23 ≤ p ≤ 20 000).
  - For all 166 206 primes p ≡ 11 (mod 12) with 167 ≤ p ≤ 10 000 000, [`quotient_p11.c`](quotient_p11.c) certifies conditions (Q1) and (Q2) on the quotient graph G<sub>p</sub> for the 3-vertex decomposable patch R<sub>3</sub> ([`patch_r3_k10.json`](patch_r3_k10.json)), with zero failures. By the Lifted Flower Lemma below, each certificate gives an explicit perfect matching of K<sub>p</sub> − R<sub>3</sub>, and hence a cyclic SQS(2p) and a cyclic SQS(4p). All 166 212 lines from p = 47 to 10 000 000 are in [`results_p11_1M.txt`](results_p11_1M.txt) (47 ≤ p ≤ 1 000 000), [`results_p11_1M_3M.txt`](results_p11_1M_3M.txt) (1 000 000 < p ≤ 3 000 000), [`results_p11_3M_5M.txt`](results_p11_3M_5M.txt) (3 000 000 < p ≤ 5 000 000), [`results_p11_5M_7M.txt`](results_p11_5M_7M.txt) (5 000 000 < p ≤ 7 000 000) and [`results_p11_7M_10M.txt`](results_p11_7M_10M.txt) (7 000 000 < p ≤ 10 000 000).
<!-- /q11:resumo -->
- **All primes p ≡ 7 (mod 12) up to 10 000 000 (166 182 primes, 19 ≤ p ≤ 10 000 000):** there is a cyclic Steiner quadruple system of order 2p and one of order 4p.
  - For 19 ≤ p ≤ 211, the systems are already known (p = 19, 31 from [Feng and Chang (2011)](https://doi.org/10.1002/jcd.20264), Theorem 4.6) or built and checked directly by [`csq2p.c`](csq2p.c) (43 ≤ p ≤ 211, recorded in [`results.txt`](results.txt) up to 20 000).
  - For all 166 170 primes p ≡ 7 (mod 12) with 223 ≤ p ≤ 10 000 000, [`quotient_p7.c`](quotient_p7.c) certifies conditions (Q1<sub>7</sub>), (Q2<sub>7a</sub>) and (Q2<sub>7b</sub>) on the reduced quotient graph G*<sub>p</sub> (166 169 with R<sub>3</sub> and 1 with R<sub>5</sub> at p = 1327, zero failures). All 166 182 lines from p = 19 to 10 000 000 are in [`results_p7_1M.txt`](results_p7_1M.txt) (19 ≤ p ≤ 1 000 000), [`results_p7_1M_3M.txt`](results_p7_1M_3M.txt) (1 000 000 < p ≤ 3 000 000), [`results_p7_3M_5M.txt`](results_p7_3M_5M.txt) (3 000 000 < p ≤ 5 000 000), [`results_p7_5M_7M.txt`](results_p7_5M_7M.txt) (5 000 000 < p ≤ 7 000 000) and [`results_p7_7M_10M.txt`](results_p7_7M_10M.txt) (7 000 000 < p ≤ 10 000 000).
  - Together with p ≡ 11 (mod 12) above, cyclic SQS(2p) and SQS(4p) are now certified for **every prime p ≡ 3 (mod 4) with 11 ≤ p ≤ 10 000 000** (332 396 primes).
- **Order 4p:** in all cases, a cyclic SQS(4p) follows from a cyclic SQS(2p) by the doubling construction of C. J. Cho (*On cyclic Steiner quadruple systems*, Ars Combin. 10 (1980) 123–130), since 2p ≡ 2 or 10 (mod 12).

For primes p ≡ 1 (mod 4), [H. Liu and T. Feng (2026)](https://arxiv.org/abs/2610.25951) prove that a cyclic SQS(2p) exists for every p. In Section 7 they note that the existence of cyclic SQS(2p) and SQS(4p) is not settled for all primes p ≡ 7 or 11 (mod 12). These are the primes p ≡ 3 (mod 4) treated here.

## Direct patch method (all p ≡ 3 mod 4 up to 20 000)

Write the points as Z<sub>2p</sub> = Z<sub>2</sub> × Z<sub>p</sub>, with the two halves (0, x) and (1, x).

1. The triples with points in both halves are covered by the blocks {(0,0), (0,i+j), (1,i), (1,j)} for 1 ≤ i < j ≤ (p−1)/2 and {(0,0), (1,0), (1,b), (1,−b)}, apart from a small window [−K, K] around 0.
2. The irregular triples inside one half, up to translation and sign, are the vertices of the Köhler graph K<sub>p</sub>: classes ±{a, b, c} with a + b + c ≡ 0 (mod p). Two vertices are joined when one parallelogram {0, a, b, a+b} contains both triangles. A perfect matching of K<sub>p</sub> − R gives the blocks covering all remaining same-half triples outside R.
3. When p ≡ 3 (mod 4), K<sub>p</sub> has an odd number of vertices (p−1)(p−5)/12, so it has no perfect matching. A fixed patch of blocks on the window [−K, K] replaces the window blocks and covers an odd subset R of vertices of K<sub>p</sub>, making |V(K<sub>p</sub>) \ R| even.

In [`csq2p.c`](csq2p.c), a 25-block patch on [−6, 6] covers 7 vertices R<sub>7</sub> of K<sub>p</sub>. The program finds a perfect matching of K<sub>p</sub> − R<sub>7</sub> (Karp–Sipser, then Edmonds' blossom algorithm), builds all base blocks and checks the whole system in two independent ways:

- (A) every orbit of triples of Z<sub>2p</sub> is covered exactly once;
- (B) the blocks through 0 form a Steiner triple system on the other 2p − 1 points.

Both checks reject a system with a single point changed (`csq2p 43 83 1 0 - 1`). Systems of order up to 600 are in [`systems/`](systems/) and also pass [`check_cyclic.py`](../check_cyclic.py).

## Quotient-graph method and Lifted Flower Lemma (p ≡ 11 mod 12)

The direct matching works on K<sub>p</sub>, which has O(p²) vertices. To certify large primes in O(p) time per prime, we reduce K<sub>p</sub> − R to the affine quotient graph G<sub>p</sub> = K<sub>p</sub> / M<sub>p</sub>.

### Decomposable 3-vertex patch R<sub>3</sub>

The file [`patch_r3_k10.json`](patch_r3_k10.json) gives a 57-block patch on the window [−10, 10] (one half-orbit H<sub>8</sub>, 16 blocks of type 1+3, and 40 blocks of type 2+2) that covers exactly **3 vertices** of K<sub>p</sub>:

- r* = ±{4, 15, −19},
- u<sub>1</sub> = ±{4, 6, −10} and u<sub>2</sub> = ±{6, 10, −16}, which form an **edge** e<sub>1</sub> = u<sub>1</sub>u<sub>2</sub> of K<sub>p</sub> (via the parallelogram {0, 6, 10, 16}).

For p ≥ 47 (outside finitely many small congruences), the three vertices r*, u<sub>1</sub>, u<sub>2</sub> lie in three **distinct** affine orbits w, x<sub>1</sub>, x<sub>2</sub> of G<sub>p</sub> (represented by the cross-ratio orbits of 19/4, 5/2 and 8/3 in F<sub>p</sub>). A 5-vertex decomposable patch R<sub>5</sub> on [−7, 7] ([`patch_r5_k7.json`](patch_r5_k7.json), 1 vertex + 2 edges) is included as a fallback.

### The quotient voltage graph (G<sub>p</sub>, φ)

Let p ≡ 11 (mod 12) be prime, and let M<sub>p</sub> = F<sub>p</sub><sup>×</sup>/{±1}. Then N = |M<sub>p</sub>| = (p − 1)/2 is odd and coprime to 6. Because p ≡ 2 (mod 3), there is no element ζ ∈ F<sub>p</sub> with ζ² − ζ + 1 = 0, so M<sub>p</sub> acts **freely** on V(K<sub>p</sub>) and on E(K<sub>p</sub>). The quotient multigraph G<sub>p</sub> = K<sub>p</sub> / M<sub>p</sub> has V = (p − 5)/6 vertices (an odd number). Choosing one canonical representative B(v) = ±{1, a<sub>v</sub> − 1, −a<sub>v</sub>} in each orbit v ∈ V(G<sub>p</sub>) turns K<sub>p</sub> into the derived voltage graph of (G<sub>p</sub>, φ), where each oriented edge e : u → v carries the unique voltage φ(e) ∈ M<sub>p</sub> such that B(u) is adjacent in K<sub>p</sub> to φ(e) · B(v).

### Lifted Flower Lemma

**Lemma.** Let p ≡ 11 (mod 12) be prime and let R = {r*} ∪ e<sub>1</sub> ∪ … ∪ e<sub>t</sub> ⊆ V(K<sub>p</sub>) consist of a single vertex r* and t disjoint edges e<sub>j</sub> = u<sub>j</sub>v<sub>j</sub> of K<sub>p</sub> whose 2t + 1 vertices project to distinct vertices X = {w, x<sub>1</sub>, y<sub>1</sub>, …, x<sub>t</sub>, y<sub>t</sub>} of G<sub>p</sub> (with r* in the fibre of w). Suppose that:

- **(Q1)** G<sub>p</sub> − X has a perfect matching F<sub>0</sub>;
- **(Q2)** G<sub>p</sub> − (X \ {w}) contains a simple odd F<sub>0</sub>-alternating cycle C = (w = v<sub>0</sub>, v<sub>1</sub>, v<sub>2</sub>, …, v<sub>2k</sub>, v<sub>2k+1</sub> = w) (so the edges v<sub>1</sub>v<sub>2</sub>, v<sub>3</sub>v<sub>4</sub>, …, v<sub>2k−1</sub>v<sub>2k</sub> belong to F<sub>0</sub>, or k = 0 for a loop at w) whose net voltage g = ∏<sub>i=0</sub><sup>2k</sup> φ(v<sub>i</sub> → v<sub>i+1</sub>) generates M<sub>p</sub>.

Then K<sub>p</sub> − R has a perfect matching.

**Proof.** Lift F<sub>0</sub> and the quotient edges [e<sub>1</sub>], …, [e<sub>t</sub>] to K<sub>p</sub>. Each lifted edge yields N disjoint edges in K<sub>p</sub> covering the two fibres of its endpoints, and the lift of [e<sub>j</sub>] contains the specific edge e<sub>j</sub> itself. Deleting e<sub>1</sub>, …, e<sub>t</sub> from this lift gives a perfect matching M<sub>0</sub> of K<sub>p</sub> − fibre(w) − {u<sub>1</sub>, v<sub>1</sub>, …, u<sub>t</sub>, v<sub>t</sub>}.

Write r* = h<sub>0</sub> · B(w) with h<sub>0</sub> ∈ M<sub>p</sub>. For each h ∈ M<sub>p</sub>, lifting the cycle C starting at h · B(w) produces an M<sub>0</sub>-alternating path P(h) of odd length 2k + 1 in K<sub>p</sub> joining h · B(w) to (h · g) · B(w), whose internal vertices lie only in the fibres of v<sub>1</sub>, …, v<sub>2k</sub> (hence disjoint from {u<sub>1</sub>, v<sub>1</sub>, …, u<sub>t</sub>, v<sub>t</sub>}). Consider the (N − 1)/2 paths

> P(h<sub>0</sub> g), P(h<sub>0</sub> g³), P(h<sub>0</sub> g⁵), …, P(h<sub>0</sub> g<sup>N−2</sup>).

Because g has order N in M<sub>p</sub>, the starting elements h<sub>0</sub> g<sup>2j+1</sup> (0 ≤ j ≤ (N − 3)/2) are pairwise distinct, and the endpoints {h<sub>0</sub> g<sup>2j+1</sup>, h<sub>0</sub> g<sup>2j+2</sup>} partition M<sub>p</sub> \ {h<sub>0</sub>}, i.e. fibre(w) \ {r*}. Because C is simple in G<sub>p</sub>, its internal vertices v<sub>1</sub>, …, v<sub>2k</sub> are pairwise distinct and distinct from w, so the (N − 1)/2 lifted paths are pairwise vertex-disjoint. Taking the symmetric difference of M<sub>0</sub> with the union of these (N − 1)/2 augmenting paths yields a perfect matching of K<sub>p</sub> − R. ∎

<!-- q11:pontes -->
### Bridge statistics

Over all 166 212 primes p ≡ 11 (mod 12) in [47, 10 000 000]:

- Every prime with 167 ≤ p ≤ 10 000 000 (166 206 of 166 206) satisfies (Q1) and (Q2) using R<sub>3</sub> alone.
- For every prime in this range except p = 71, the quotient graph G<sub>p</sub> has **0 bridges** when p ≡ ±2 (mod 5) (83 133 primes) and **exactly 1 bridge** when p ≡ ±1 (mod 5) (83 078 primes, corresponding to the golden-ratio vertex ρ² + ρ − 1 = 0 with a loop). For p = 71: V = 11, 2 bridges.
<!-- /q11:pontes -->

## Quotient-graph method for p ≡ 7 (mod 12)

When p ≡ 7 (mod 12), N = |M<sub>p</sub>| = (p − 1)/2 is odd and divisible by 3, and there is a unique affine orbit T(ζ) (with ζ² − ζ + 1 = 0 in F<sub>p</sub>) whose fibre V(ζ) in K<sub>p</sub> has size N/3 (stabilizer W of order 3 in M<sub>p</sub>). Removing V(ζ) yields the quotient multigraph G*<sub>p</sub> = (K<sub>p</sub> \ V(ζ)) / M<sub>p</sub> with V = (p − 7)/6 vertices (even), where z = T(−ζ) has degree 2 and its edges to V(ζ) form a 3-to-1 covering from V(−ζ) to V(ζ).

For a decomposable patch R = {r*} ∪ e<sub>1</sub> ∪ … ∪ e<sub>t</sub> projecting to X ⊆ V(G*<sub>p</sub>) \ {z} (r* in the fibre of w):

- **(Q1<sub>7</sub>)** G*<sub>p</sub> − X − {z} has a perfect matching F<sub>0</sub>;
- **(Q2<sub>7a</sub>)** G*<sub>p</sub> − (X \ {w}) − {z} has a simple odd F<sub>0</sub>-alternating cycle C<sub>1</sub> through w whose net voltage g<sub>1</sub> generates M<sub>p</sub>;
- **(Q2<sub>7b</sub>)** G*<sub>p</sub> − X − V(C<sub>1</sub>) (vertex-disjoint from C<sub>1</sub>) has a simple odd F<sub>0</sub>-alternating cycle C<sub>2</sub> through z whose net voltage g<sub>2</sub> satisfies g<sub>2</sub><sup>N/3</sup> ≢ ±1 (mod p), i.e. W ≤ H := ⟨g<sub>2</sub>⟩.

Lifting C<sub>1</sub> leaves only r* uncovered in fibre(w). In each coset cH of H (of order 3d, d odd), leaving the d consecutive shifts {c g<sub>2</sub><sup>0</sup>, …, c g<sub>2</sub><sup>d−1</sup>} uncovered gives a transversal R<sub>c</sub> of W in cH, while the remaining 2d shifts are matched in d disjoint pairs by lifted augmenting paths of C<sub>2</sub>. The union R = ⋃ R<sub>c</sub> covers every vertex of V(ζ) exactly once, yielding a perfect matching of K<sub>p</sub> − R.

Across all 166 182 primes p ≡ 7 (mod 12) in [19, 10 000 000], every prime p ≥ 223 passes with zero failures (166 169 R<sub>3</sub>, 1 R<sub>5</sub> at p = 1327). In G*<sub>p</sub> itself, p ≡ ±2 (mod 5) has **0 bridges** (83 066/83 066) and p ≡ ±1 (mod 5) has **exactly 1 bridge** (83 115/83 116; single exception p = 31, V = 4, 2 bridges).

## How to reproduce and verify

Direct method (p ≡ 3 mod 4):

```
gcc -O2 -o csq2p csq2p.c
./csq2p 19 300 1 0 systems      # builds, checks and saves systems for p up to 300
./csq2p 10001 20000 1 0         # builds and checks, without saving
```

<!-- q11:comandos -->
Quotient-graph method (p ≡ 11 mod 12):

```
gcc -O3 -o quotient_p11 quotient_p11.c
for r in 0 1 2 3 4 5 6 7; do ./quotient_p11 47 1000000 8 $r --bridges --cert certs 500 --cert-stride 2500 > part_$r.txt & done; wait
sort -n part_*.txt > results_p11_1M.txt; rm part_*.txt
python verify_quotient.py --range 47 1000000 results_p11_1M.txt certs
for r in 0 1 2 3 4 5 6 7; do ./quotient_p11 1000001 3000000 8 $r --bridges --cert certs 0 --cert-stride 6000 > part_$r.txt & done; wait
sort -n part_*.txt > results_p11_1M_3M.txt; rm part_*.txt
python verify_quotient.py --range 1000001 3000000 results_p11_1M_3M.txt certs
for r in 0 1 2 3 4 5 6 7; do ./quotient_p11 3000001 5000000 8 $r --bridges --cert certs 0 --cert-stride 10000 > part_$r.txt & done; wait
sort -n part_*.txt > results_p11_3M_5M.txt; rm part_*.txt
python verify_quotient.py --range 3000001 5000000 results_p11_3M_5M.txt certs
for r in 0 1 2 3 4 5 6 7; do ./quotient_p11 5000001 7000000 8 $r --bridges --cert certs 0 --cert-stride 10000 > part_$r.txt & done; wait
sort -n part_*.txt > results_p11_5M_7M.txt; rm part_*.txt
python verify_quotient.py --range 5000001 7000000 results_p11_5M_7M.txt certs
for r in 0 1 2 3 4 5 6 7; do ./quotient_p11 7000001 10000000 8 $r --bridges --cert certs 0 --cert-stride 15000 > part_$r.txt & done; wait
sort -n part_*.txt > results_p11_7M_10M.txt; rm part_*.txt
python verify_quotient.py --range 7000001 10000000 results_p11_7M_10M.txt certs
```

Each range runs in 8 processes. The odd-cycle search uses a pseudo-random generator with a fixed seed whose state carries over from one prime to the next inside each process, so the two cycle columns depend on how the range is split: with another split, a few primes get a different cycle, equally valid. The published files start with a 3-line header, which `verify_quotient.py` skips.
<!-- /q11:comandos -->

`verify_quotient.py` runs an independent prime sieve, re-checks that every reported cycle voltage has exact order (p − 1)/2 in M<sub>p</sub>, lifts every certificate with p ≤ 500 into a full SQS(2p) checked by both triple orbits and derived STS at 0 (with a negative test on a corrupted block), and independently verifies every K<sub>p</sub>-edge and cycle condition for sampled certificates in each range.

Quotient-graph method (p ≡ 7 mod 12):

```
gcc -O3 -o quotient_p7 quotient_p7.c
for r in 0 1 2 3 4 5; do ./quotient_p7 19 1000000 6 $r --pontes --cert certs7 500 --cert-stride 2500 > part7_$r.txt & done; wait
sort -n part7_*.txt > results_p7_1M.txt; rm part7_*.txt
python verify_quotient7.py --range 19 1000000 results_p7_1M.txt certs7
for r in 0 1 2 3 4 5; do ./quotient_p7 1000001 3000000 6 $r --pontes --cert certs7 0 --cert-stride 6000 > part7_$r.txt & done; wait
sort -n part7_*.txt > results_p7_1M_3M.txt; rm part7_*.txt
python verify_quotient7.py --range 1000001 3000000 results_p7_1M_3M.txt certs7
for r in 0 1 2 3 4 5; do ./quotient_p7 3000001 5000000 6 $r --pontes --cert certs7 0 --cert-stride 10000 > part7_$r.txt & done; wait
sort -n part7_*.txt > results_p7_3M_5M.txt; rm part7_*.txt
python verify_quotient7.py --range 3000001 5000000 results_p7_3M_5M.txt certs7
for r in 0 1 2 3 4 5; do ./quotient_p7 5000001 7000000 6 $r --pontes --cert certs7 0 --cert-stride 10000 > part7_$r.txt & done; wait
sort -n part7_*.txt > results_p7_5M_7M.txt; rm part7_*.txt
python verify_quotient7.py --range 5000001 7000000 results_p7_5M_7M.txt certs7
for r in 0 1 2 3 4 5; do ./quotient_p7 7000001 10000000 6 $r --pontes --cert certs7 0 --cert-stride 15000 > part7_$r.txt & done; wait
sort -n part7_*.txt > results_p7_7M_10M.txt; rm part7_*.txt
python verify_quotient7.py --range 7000001 10000000 results_p7_7M_10M.txt certs7
```

`verify_quotient7.py` performs an independent prime sieve, re-checks the orders of g<sub>1</sub> and g<sub>2</sub>, lifts every certificate with p ≤ 500 into a full SQS(2p) including the exact V(ζ) ↔ V(−ζ) matching (checked by both triple orbits and derived STS at 0, with negative tests), and independently verifies sampled certificates with p > 500 directly in K<sub>p</sub>.

## What is still open

An analytic proof of the quotient-graph conditions for all sufficiently large primes p ≡ 11 and p ≡ 7 (mod 12) would settle cyclic SQS(2p) and SQS(4p) for all primes.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI:** developed with Claude (Anthropic) and Antigravity (Google), under the author's direction.
