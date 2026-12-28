# Strictly cyclic SQS*(2pq) for primes p, q ≡ 3 (mod 4)

[Leia em português](README.pt-BR.md) | [Back to main repository](../README.md)

This folder provides explicit **strictly cyclic SQS\*(v)** systems (denoted `sSQS*(v)` in [Feng, Chang and Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003) and [Liu and Feng (2026)](https://arxiv.org/abs/2610.25951)) of order `v = 2pq` for all 17 products `pq ≤ 500` of primes `p, q ≡ 3 (mod 4)` (`v = 98` to `994`).

## Definition and why it matters

For `v ≡ 2` or `10 (mod 24)`, a cyclic Steiner quadruple system on `Z_v` is called an **`sSQS*(v)`** (equivalently, a strictly cyclic `G*(v/2, 2, 4, 3)` design) if:

1. Every block orbit under `x → x + 1` has full length `v` (no short orbits; there are `(v − 1)(v − 2)/24` base blocks, forming a perfect `(v, 4, 2)` optical orthogonal code); and
2. Every isosceles triple `{j, j + i, j + 2i}` and every diametral triple `{j, j + i, j + v/2}` (`1 ≤ i < v/2`) lies in the translation orbit of a kite block `{0, v/2, a, −a}` (`1 ≤ a ≤ (v − 2)/4`).

Every R-cyclic `SQS(v)` with `v ≡ 2` or `10 (mod 24)` is automatically an `sSQS*(v)` (by the same argument as Corollary 6.1 and Remark 6.3 of [Liu and Feng (2026)](https://arxiv.org/abs/2610.25951): since `4 ∤ v`, negation forces all kite blocks `{0, v/2, a, −a}` and excludes any short orbit). In particular, all **168** orders with `v ≡ 2` or `10 (mod 24)` in [`../mirror_orders.csv`](../mirror_orders.csv) (up to `v = 2020`) are `sSQS*(v)`, including **45** orders divisible by primes `p ≡ 3 (mod 4)` (**37** of the form `v = 2pq` from `98` to `1978`), as well as [`../codes/ooc_154.txt`](../codes/ooc_154.txt).

By the recursive product theorem of [T. Feng, Y. Chang and L. Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003) (see also Theorem 6.4 of [Chen, Ji and Li (2017)](https://arxiv.org/abs/1511.09289)):

> If `sSQS*(2m)` and `sSQS*(2n)` exist, then `sSQS*(2mn)` exists (more generally, a cyclic `G*(m, 2, 4, 3)` yields a cyclic `G*(m, 2g, 4, 3)` for every odd `g`).

Previously, infinite families of `sSQS*(2m)` in the literature came from S-cyclic systems, which require every odd prime divisor of `m` to be `≡ 1` or `5 (mod 12)` ([Liu and Feng, 2026](https://arxiv.org/abs/2610.25951)). (For `v = 98 = 2 · 7²`, an optimal `(98, 4, 2)`-OOC — i.e., an `sSQS(98)` — was already known from Chu–Colbourn (2004) / Feng–Chang–Ji (2008); `v = 154 = 2 · 7 · 11` was still open even for ordinary cyclic SQS until December 2026.) Combining the 37 factors `pq ∈ {49, 77, 121, ..., 989}` with [Liu and Feng (2026)](https://arxiv.org/abs/2610.25951) immediately yields new infinite families of `sSQS*(2M)`, perfect `(2M, 4, 2)`-OOCs, and cyclic `SQS(2M)` / `SQS(4M)` divisible by primes `≡ 3 (mod 4)`.

## Explicit systems included (`pq ≤ 500`)

| order v = 2pq | pq | base blocks (= full orbits) | kites | file |
|---|---|---|---|---|
| 98 | 7 · 7 | 388 | 24 | [`systems/ssqs_98.txt`](systems/ssqs_98.txt) |
| 154 | 7 · 11 | 969 | 38 | [`systems/ssqs_154.txt`](systems/ssqs_154.txt) |
| 242 | 11 · 11 | 2 410 | 60 | [`systems/ssqs_242.txt`](systems/ssqs_242.txt) |
| 266 | 7 · 19 | 2 915 | 66 | [`systems/ssqs_266.txt`](systems/ssqs_266.txt) |
| 322 | 7 · 23 | 4 280 | 80 | [`systems/ssqs_322.txt`](systems/ssqs_322.txt) |
| 418 | 11 · 19 | 7 228 | 104 | [`systems/ssqs_418.txt`](systems/ssqs_418.txt) |
| 434 | 7 · 31 | 7 794 | 108 | [`systems/ssqs_434.txt`](systems/ssqs_434.txt) |
| 506 | 11 · 23 | 10 605 | 126 | [`systems/ssqs_506.txt`](systems/ssqs_506.txt) |
| 602 | 7 · 43 | 15 025 | 150 | [`systems/ssqs_602.txt`](systems/ssqs_602.txt) |
| 658 | 7 · 47 | 17 958 | 164 | [`systems/ssqs_658.txt`](systems/ssqs_658.txt) |
| 682 | 11 · 31 | 19 295 | 170 | [`systems/ssqs_682.txt`](systems/ssqs_682.txt) |
| 722 | 19 · 19 | 21 630 | 180 | [`systems/ssqs_722.txt`](systems/ssqs_722.txt) |
| 826 | 7 · 59 | 28 325 | 206 | [`systems/ssqs_826.txt`](systems/ssqs_826.txt) |
| 874 | 19 · 23 | 31 719 | 218 | [`systems/ssqs_874.txt`](systems/ssqs_874.txt) |
| 938 | 7 · 67 | 36 543 | 234 | [`systems/ssqs_938.txt`](systems/ssqs_938.txt) |
| 946 | 11 · 43 | 37 170 | 236 | [`systems/ssqs_946.txt`](systems/ssqs_946.txt) |
| 994 | 7 · 71 | 41 044 | 248 | [`systems/ssqs_994.txt`](systems/ssqs_994.txt) |

## Independent verification

All 17 systems (as well as `../codes/ooc_154.txt`) have been checked independently by two separate Python 3 programs using only the standard library:

```
python ../check_ssqs_star.py systems/*.txt ../codes/ooc_154.txt
python ../check_cyclic.py systems/*.txt
```

`check_ssqs_star.py` verifies exact triple coverage through `0`, full orbit length `v` for every base block (zero short orbits), presence of all `(v − 2)/4` kite blocks `{0, v/2, a, −a}`, direct coverage of all isosceles and diametral triples by kites, and R-cyclicity. `check_cyclic.py` checks every triple in `Z_v` by brute force.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI:** developed with Claude (Anthropic) and Antigravity (Google), under the author's direction.

Licence: MIT.
