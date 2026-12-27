# Optimal optical orthogonal codes and cyclic Steiner quadruple systems

[Leia em português](README.pt-BR.md)

This repository gives two things, as plain lists that anyone can check:

- (n, 4, 2) optical orthogonal codes with the largest possible number of codewords, for the lengths **47, 53, 65, 76, 92 and 95**;
- cyclic Steiner quadruple systems equal to their mirror image, for the orders 4p with **p = 7, 11, 19, 23, 31, 43, 47, 59, 67 and 71**.

An optical orthogonal code lets several devices share one optical fibre at the same time. A cycle has `n` time slots, and each device gets its own pattern of 4 light pulses. Any two patterns, and any pattern and a shifted copy of itself, overlap in at most 2 slots, so a receiver can tell them apart. Codes of this family are also used to tell fibre sensors apart ([2015](https://doi.org/10.1117/12.2194995), [2016](https://doi.org/10.7149/opa.49.1.17)).

## The codes

The number of patterns cannot pass the Johnson bound, `floor(floor((n-1)*floor((n-2)/2)/3)/4)`. All the codes here reach it.

| n | codewords (= bound) | found | file | symmetry imposed in the search |
|---|---|---|---|---|
| 47 | 84 | 2026-12-27 | [`codes/ooc_47.txt`](codes/ooc_47.txt) | none |
| 53 | 108 | 2026-12-27 | [`codes/ooc_53.txt`](codes/ooc_53.txt) | none |
| 65 | 165 | 2026-12-27 | [`codes/ooc_65.txt`](codes/ooc_65.txt) | 3 multipliers |
| 76 | 231 | 2026-12-27 | [`codes/ooc_76.txt`](codes/ooc_76.txt) | 18 multipliers |
| 92 | 341 | 2026-12-27 | [`codes/ooc_92.txt`](codes/ooc_92.txt) | 22 multipliers |
| 95 | 360 | 2026-12-27 | [`codes/ooc_95.txt`](codes/ooc_95.txt) | 6 multipliers |

### What was known

Lemma 6.6 of J. Chen, L. Ji and Y. Li ([arXiv:1511.09289](https://arxiv.org/abs/1511.09289), [journal version](https://doi.org/10.1007/s10623-017-0409-6)) sums up the lengths from 7 to 100, using earlier work of [W. Chu and C. J. Colbourn (2004)](https://doi.org/10.1016/s0012-365x(03)00266-8) and others. The bound is reached except for 9, 12, 13, 24, 48, 72 and 96, and possibly except for 22 lengths: 45, 47, 53, 55, 59, 60, 65, 66, 69, 71, 76, 77, 81, 83, 84, 85, 89, 91, 92, 95, 97 and 99.

Four of the 22 follow from later Steiner quadruple systems with one fixed point: 45 and 91 from [M. Kiermaier, V. Krčadinac and A. Wassermann (2025)](https://arxiv.org/abs/2509.23483), 85 and 97 from [Y. Shmalo (December 2026)](https://zenodo.org/records/25679866).

The lengths in the table are among the other 18. In a search of the literature on 27 December 2026 we found no earlier code that reaches the bound for them. If you know of one, please open an issue and it will be cited here.

Cyclic Steiner quadruple systems with 76 and 92 points were already known: Theorem 1.1 of [T. Feng and Y. Chang (2011)](https://doi.org/10.1002/jcd.20264) quotes them from A. Hartman and K. T. Phelps (1992). Such a system gives a code that reaches the bound only when it has no half orbit, that is, no block {0, a, n/2, n/2 + a}. The systems given here have none.

## The Steiner quadruple systems

A Steiner quadruple system of order n is a collection of blocks of four points such that every three of the n points lie in exactly one block. It is cyclic when x → x + 1 preserves it, and R-cyclic when x → −x preserves it too.

For n = 4p, each code below, together with the short orbit of {0, p, 2p, 3p}, is an R-cyclic Steiner quadruple system of order 4p without half orbits.

| p | order 4p | codewords | found | file |
|---|---|---|---|---|
| 7 | 28 | 29 | 2026-12-27 | [`codes/ooc_28.txt`](codes/ooc_28.txt) |
| 11 | 44 | 75 | 2026-12-27 | [`codes/ooc_44.txt`](codes/ooc_44.txt) |
| 19 | 76 | 231 | 2026-12-27 | [`codes/ooc_76.txt`](codes/ooc_76.txt) |
| 23 | 92 | 341 | 2026-12-27 | [`codes/ooc_92.txt`](codes/ooc_92.txt) |
| 31 | 124 | 625 | 2026-12-27 | [`codes/ooc_124.txt`](codes/ooc_124.txt) |
| 43 | 172 | 1211 | 2026-12-27 | [`codes/ooc_172.txt`](codes/ooc_172.txt) |
| 47 | 188 | 1449 | 2026-12-27 | [`codes/ooc_188.txt`](codes/ooc_188.txt) |
| 59 | 236 | 2291 | 2026-12-27 | [`codes/ooc_236.txt`](codes/ooc_236.txt) |
| 67 | 268 | 2959 | 2026-12-27 | [`codes/ooc_268.txt`](codes/ooc_268.txt) |
| 71 | 284 | 3325 | 2026-12-27 | [`codes/ooc_284.txt`](codes/ooc_284.txt) |

H. Liu and T. Feng ([arXiv:2610.25951](https://arxiv.org/abs/2610.25951), October 2026, Section 7) write that it would be interesting to determine the orders of R-cyclic systems, particularly the orders 4p for primes p ≡ 7 or 11 (mod 12). The table has such primes only.

Theorem 4.6 of [Feng and Chang (2011)](https://doi.org/10.1002/jcd.20264) lists the 13 orders up to 200 for which the existence of a cyclic system was still open: 94, 104, 118, 134, 136, 142, 152, 154, 158, 166, 182, 184 and 188. Order 104 was given later by [T. Dobson, T. Feng, D. F. Holt, P. R. J. Östergård and S. Wang](https://zenodo.org/records/16902245). Order 188, the last one on that list, is given here.

## Check them

```
python check.py codes/*.txt
python check_sqs.py codes/ooc_76.txt codes/ooc_188.txt
```

`check.py` measures the overlaps between codewords. `check_sqs.py` builds every block, looks at every set of three points, and compares the system with its mirror image. Both need nothing beyond Python 3.

## How they were found

`search/ooc.c` is a local search that covers the orbits of triples with orbits of quadruples, with an optional group of multipliers. `search/exact.py` writes the same puzzle for an exact solver (OR-Tools CP-SAT). The two checking programs were written separately.

For n = 4p the group imposed has the p − 1 multipliers m such that m ≡ 1 (mod 4) exactly when m is a square modulo p. For example, `python exact.py 188 900 4 11` gives order 188.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI,** under the author's direction: Claude (Anthropic) wrote the programs, ran the searches, found the codes and the systems, and wrote this text.

Licence: MIT.
