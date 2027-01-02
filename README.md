# Optimal optical orthogonal codes and cyclic Steiner quadruple systems

[Leia em português](README.pt-BR.md)

**See it move:** https://henriquebalieiro.github.io/optical-orthogonal-codes/

This repository gives two things, as plain lists that anyone can check:

- (n, 4, 2) optical orthogonal codes with the largest possible number of codewords, for the lengths **47, 53, 65, 76, 92 and 95**;
- cyclic Steiner quadruple systems equal to their mirror image, **for every possible order from 10 to 2020**: 336 orders, among them 154 and 188. Each one also gives an optimal (n, 4, 2) code;
- cyclic Steiner quadruple systems of orders **94, 118, 134, 136, 142, 152, 158, 166, 182 and 184**, where no system can be equal to its mirror image. They are in the folder [systems](systems), one block per line; the other blocks come from adding 1, 2, …, v − 1 (mod v).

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

A Steiner quadruple system of order n is a collection of blocks of four points such that every three of the n points lie in exactly one block. It is cyclic when x → x + 1 preserves it, and R-cyclic when x → −x preserves it too. An R-cyclic system can exist only when n ≡ 2, 4, 10 or 20 (mod 24) ([Chang, Fan, Feng, Holt and Östergård, 2017](https://doi.org/10.1002/jcd.21530)).

**[`search/mirror_sqs.c`](search/mirror_sqs.c) builds one for each of these orders from 10 to 2020, without a gap.** The largest takes a few seconds. [`mirror_orders.csv`](mirror_orders.csv) lists the 336 orders with the number of codewords. The base blocks with a full orbit always form an optimal (n, 4, 2) code; when 4 divides n, the system also has the short orbit of {0, n/4, n/2, 3n/4}.

These orders are given in full:

| order n | codewords | found | file |
|---|---|---|---|
| 28 | 29 | 2026-12-27 | [`codes/ooc_28.txt`](codes/ooc_28.txt) |
| 44 | 75 | 2026-12-27 | [`codes/ooc_44.txt`](codes/ooc_44.txt) |
| 76 | 231 | 2026-12-27 | [`codes/ooc_76.txt`](codes/ooc_76.txt) |
| 92 | 341 | 2026-12-27 | [`codes/ooc_92.txt`](codes/ooc_92.txt) |
| 124 | 625 | 2026-12-27 | [`codes/ooc_124.txt`](codes/ooc_124.txt) |
| 154 | 969 | 2026-12-27 | [`codes/ooc_154.txt`](codes/ooc_154.txt) |
| 172 | 1211 | 2026-12-27 | [`codes/ooc_172.txt`](codes/ooc_172.txt) |
| 188 | 1449 | 2026-12-27 | [`codes/ooc_188.txt`](codes/ooc_188.txt) |
| 236 | 2291 | 2026-12-27 | [`codes/ooc_236.txt`](codes/ooc_236.txt) |
| 268 | 2959 | 2026-12-27 | [`codes/ooc_268.txt`](codes/ooc_268.txt) |
| 284 | 3325 | 2026-12-27 | [`codes/ooc_284.txt`](codes/ooc_284.txt) |

### What was known about the systems

- H. Liu and T. Feng ([arXiv:2610.25951](https://arxiv.org/abs/2610.25951), October 2026) prove for which orders there is a cyclic system in which every block is a shift of its own mirror image: besides n ≡ 2, 4, 10 or 20 (mod 24), every odd prime factor of n must be ≡ 1 or 5 (mod 12). This covers 188 of the 336 orders. In Section 7 they write that it would be interesting to determine all the orders of R-cyclic systems, particularly the orders 4p for primes p ≡ 7 or 11 (mod 12).
- The other 148 orders have a prime factor ≡ 7 or 11 (mod 12). For them some blocks have to come in pairs {B, −B}, and between 1 and 5 pairs were enough.
- Theorem 4.6 of [Feng and Chang (2011)](https://doi.org/10.1002/jcd.20264) lists the 13 orders up to 200 for which the existence of a cyclic system was still open. This is the state of that list, from a search of the literature on 27 December 2026:

| order | cyclic system |
|---|---|
| 104 | from the data of [T. Dobson, T. Feng, D. F. Holt, P. R. J. Östergård and S. Wang (2025)](https://zenodo.org/records/16902245), with a cyclic system of order 52 on the even points and its shift on the odd points |
| **154** | **here, 27 December 2026** |
| **188** | **here, 27 December 2026** |
| **94, 118, 134, 136, 142, 158, 166, 182** | **here, 27 December 2026** |
| **152, 184** | **here, 28 December 2026** |

With this, every order v ≡ 2 or 4 (mod 6) up to 200 has a cyclic system, except 8, 14 and 16, where none exists. If you know of an earlier source for any of these orders, please open an issue and it will be cited here.

**New, 29 December 2026: orders 2p and 4p up to 10 000 000.** There is a cyclic system of order 2p and one of order 4p for **every prime p ≡ 3 (mod 4) with 11 ≤ p ≤ 10 000 000** (332 396 primes, zero failures): all 166 214 primes p ≡ 11 (mod 12) (certified via the quotient graph and the Lifted Flower Lemma) and all 166 182 primes p ≡ 7 (mod 12) (19 ≤ p ≤ 10 000 000). The proof of the lemma, programs, results and independent checks are in [`cyclic-sqs-2p/`](cyclic-sqs-2p/).

**New, 28 December 2026: order 686.** A cyclic Steiner quadruple system of order 686 = 2 · 7³ (19 523 base blocks, 13 392 435 blocks, 53 569 740 triples, verified by `check_cyclic.py`) is in [`systems/sqs_686.txt`](systems/sqs_686.txt).

**New, 28 December 2026: strictly cyclic sSQS\*(2pq) for primes p, q ≡ 3 (mod 4).** Every R-cyclic system of order `v ≡ 2` or `10 (mod 24)` is automatically a strictly cyclic `sSQS*(v)` (no short orbits, and all `(v − 2)/4` kite blocks `{0, v/2, a, −a}` present, as in [Feng, Chang and Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003)). This covers all **168** such orders in `mirror_orders.csv` (including **45** divisible by primes `≡ 3 mod 4`, of which **37** have order `2pq` from `98` to `1978`), yielding new infinite product families via Feng–Chang–Ji (2008) and Liu–Feng (2026). All 17 explicit systems for `pq ≤ 500` (`v = 98` to `994`), verified independently by `check_ssqs_star.py` and `check_cyclic.py`, are in [`ssqs-star/`](ssqs-star/).

**New, 2 January 2027: `sSQS*(2pq)` up to `pq ≤ 1600` (and `43² = 1849`), `K_p − T(−2)` up to 25 000 000 for ALL `p ≡ 3 (mod 4)` (and 30 000 000 for `p ≡ 11 mod 12`), and `CSQS(14p)` up to `v = 4102`.** Explicit universal `K₄` bridge pieces reduce both `p ≠ q` and `p = q` to `K_p − T(−2)`, closing **62/62** `sSQS*(2pq)` for all `p, q ≡ 3 (mod 4)` with `pq ≤ 1600` (`56/56` distinct `p ≠ q`) plus `6/6` squares `m = p² ≤ 1849` (`v = 98` to `3698`, up to `8.42 billion` triples, zero failures) and certifying `K_p − T(−2)` for **856 240 primes `p ≡ 3 (mod 4)`**: all **464 548** primes `p ≡ 11 (mod 12)` in `[47, 30 000 000]` (**464 547 / 464 548** `T2`, unique exception `p = 59`, zero failures for `71 ≤ p ≤ 29 999 999`) and all **391 692** primes `p ≡ 7 (mod 12)` in `[43, 25 000 000]` (**391 686 / 391 692** `T2`, 6 small exceptions `< 163`, zero failures for `163 ≤ p ≤ 24 999 967`) — covering **every prime `p ≡ 3 (mod 4)` in `[43, 25 000 000]`** (`783 167` primes, `783 160` `T2`, zero failures `≥ 163`). All **29/29** cyclic `SQS(14p)` for `p ≡ 1 (mod 4) ≤ 300` (`v = 70` to `4102`, up to `11.50 billion` triples for `p = 293`) are also verified. Summaries (`summary_f2_pq_1600.json`, `summary_f2_pq_1300.json`, `summary_f3_14p_300.json`, `summary_f3_14p_200.json`), `results_f2_p11_*.txt`, `results_f2_p7_*.txt`, `quotient_f2_p11.c`, `quotient_f2_p7.c`, and the fast C bitset verifier `confere_ciclico_fast.c` are in [`ssqs-star/`](ssqs-star/).

## Check them

```
python check.py codes/*.txt
python check_sqs.py codes/ooc_154.txt codes/ooc_188.txt
python check_cyclic.py systems/*.txt
python check_ssqs_star.py codes/ooc_154.txt ssqs-star/systems/*.txt
```

`check.py` measures the overlaps between codewords. `check_sqs.py` builds every block, looks at every set of three points, and compares the system with its mirror image. `check_cyclic.py` does the same count for the files in `systems`, without the mirror image. `check_ssqs_star.py` verifies strict cyclicity (no short orbits), exact triple coverage through `0`, and all kite blocks for `sSQS*(v)` systems. All four need nothing beyond Python 3.

To build any other order and check it:

```
cc -O2 -o mirror_sqs search/mirror_sqs.c
./mirror_sqs 308 ooc_308.txt
python check_sqs.py ooc_308.txt
```

## Proved in Lean

The folder [`lean/`](lean) proves with Lean 4, without any extra library:

- the bound: for every `n`, no (n, 4, 2) code has more words than the bound allows;
- that the codes of lengths 47, 53, 65, 76, 92 and 95 are codes and reach the bound;
- that the systems of orders 28, 44, 76, 92, 124, 154, 172, 188, 236, 268 and 284 are cyclic Steiner quadruple systems equal to their mirror image, and that each one gives a code that reaches the bound;
- that the systems of orders 94, 118, 134, 136, 142, 152, 158, 166, 182 and 184, in the folder [systems](systems), are cyclic Steiner quadruple systems.

## How they were found

`search/ooc.c` is a local search that covers the orbits of triples with orbits of quadruples, with an optional group of multipliers. `search/exact.py` writes the same puzzle for an exact solver (OR-Tools CP-SAT). The two checking programs were written separately.

`search/mirror_sqs.c` uses Köhler's graph. The blocks {0, d, −d, n/2} are forced. Every remaining triple, taken up to shifts and mirror image, is a vertex, and every block {x, x+a, x+b, x+a+b} is an edge, so most of the system is a maximum matching. The vertices left over sit in components with an odd number of vertices, and pairs {B, −B} join these components.

The systems of order 4p with p = 7, 11, 19, 23, 31, 43, 47, 59, 67 and 71 were found first, with the p − 1 multipliers m such that m ≡ 1 (mod 4) exactly when m is a square modulo p. For example, `python exact.py 188 900 4 11` gives order 188.

## How to cite

> Henrique Balieiro. *Optimal optical orthogonal codes and cyclic Steiner quadruple systems up to order 200.* Zenodo, 2026.
> https://doi.org/10.5281/zenodo.25712435

The code and data of this repository are archived there too.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI:** developed with Claude (Anthropic) and Antigravity (Google), under the author's direction.

Licence: MIT.
