# Cyclic Steiner quadruple systems of orders 2p and 4p, p ≡ 3 (mod 4)

[Português](README.pt-BR.md) · [Main page of the repository](../README.md)

**Result (28 December 2026).** For every prime p ≡ 3 (mod 4) with 11 ≤ p ≤ 20 000 there is a cyclic Steiner quadruple system of order 2p and one of order 4p.

- For 23 ≤ p ≤ 20 000, p ≠ 31, the program [`csq2p.c`](csq2p.c) builds a cyclic SQS(2p) and checks it in two independent ways. [`results.txt`](results.txt) has one line for each prime p ≡ 3 (mod 4) from 19 to 20 000: 1131 systems.
- The orders 22, 38 and 62 (p = 11, 19, 31) were already known: they are not among the open orders of [Feng and Chang (2011)](https://doi.org/10.1002/jcd.20264), Theorem 4.6.
- The order 4p follows from the order 2p by the doubling construction of C. J. Cho (*On cyclic Steiner quadruple systems*, Ars Combin. 10 (1980) 123–130), which applies because 2p ≡ 2 or 10 (mod 12).

For primes p ≡ 1 (mod 4), [H. Liu and T. Feng (2026)](https://arxiv.org/abs/2610.25951) prove that a cyclic SQS(2p) exists for every p. In their Section 7 they note that the existence of cyclic SQS(2p) and SQS(4p) is not settled for all primes p ≡ 7 or 11 (mod 12). These are exactly the primes p ≡ 3 (mod 4) treated here.

## How the systems are built

Write the points as Z<sub>2p</sub> = Z<sub>2</sub> × Z<sub>p</sub>, with the two halves (0, x) and (1, x).

1. The triples with points in both halves are covered by the blocks {(0,0), (0,i+j), (1,i), (1,j)} for 1 ≤ i < j ≤ (p−1)/2 and {(0,0), (1,0), (1,b), (1,−b)}, apart from a small window around 0.
2. The triples inside one half, up to translation and sign, are the vertices of the Köhler graph K<sub>p</sub>. Two vertices are joined when one parallelogram {0, a, b, a+b} contains both triangles. A perfect matching of K<sub>p</sub> gives the blocks {0, a, b, a+b} that cover these triples.
3. When p ≡ 3 (mod 4), K<sub>p</sub> has an odd number of vertices, so it has no perfect matching. A fixed patch of 25 blocks, the same for every p and listed in the program, replaces the blocks of the window and covers exactly 7 vertices of K<sub>p</sub>. This makes the number of vertices left even.

So **a cyclic SQS(2p) exists whenever K<sub>p</sub> minus these 7 vertices has a perfect matching.** The program finds the matching (Karp–Sipser, then Edmonds' blossom algorithm), writes down all the base blocks and checks the whole system. For p = 19 and p = 31 the matching misses 2 vertices; for every other prime in the range it is perfect.

## How it is checked

Each system is checked twice, by different parts of the code:

- (A) every orbit of triples of Z<sub>2p</sub> is covered exactly once;
- (B) the blocks through 0 form a Steiner triple system on the other 2p − 1 points. For a cyclic system this is the same as being a Steiner quadruple system.

Both checks reject a system with a single point changed (`csq2p 43 83 1 0 - 1` does this test). The systems of order up to 600 are in [`systems/`](systems/), one base block per line, and they also pass the checker of the main repository, [`check_cyclic.py`](../check_cyclic.py).

```
gcc -O2 -o csq2p csq2p.c
./csq2p 19 300 1 0 systems      # builds, checks and saves the systems for p up to 300
./csq2p 10001 20000 1 0         # builds and checks, without saving
```

Each output line gives p, 2p, the number of base blocks, the vertices left out of the matching (0 = perfect matching), check A and check B (1 = passed), and the time in seconds.

## What is still open

A proof that K<sub>p</sub> minus these 7 vertices has a perfect matching for every prime p ≡ 3 (mod 4), p ≥ 23, p ≠ 31, would settle the cyclic SQS(2p) and SQS(4p) for all primes. The computation above supports it up to 20 000.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI:** developed with Claude (Anthropic), under the author's direction.
