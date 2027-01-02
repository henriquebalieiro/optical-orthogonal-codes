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

## Extension to `pq ≤ 1600`, `m = p² ≤ 1849`, and `K_p − T(−2)` up to 15 000 000 (all `p ≡ 3 mod 4`) (31 December 2026)

Two explicit universal `K₄` bridge pieces reduce **both** `p ≠ q` and `p = q` to the same quotient graph `K_p − T(−2)` (removing the single degree-2 vertex `T(−2)` of `K_p`):

- **Distinct primes `p ≠ q` (`p, q ≡ 3 mod 4`, `p, q ≥ 7`):** by CRT in `Z_{pq}`, `(a, b, c, x) = ((1 mod p, 2 mod q), 1, (1 mod p, −1 mod q), (2 mod p, 1 mod q))` hits `T(−2)` in both `P_p` and `P_q` and removes two vertices in `P_{pq}`.
- **Prime squares `p = q` (`m = p²`, `p ≥ 7`):** `(a, b, c, x) = (−2, 1, p − 1, 1 + 2p) (mod p²)` hits `T(−2)` in `P_p` and removes three vertices in `P_{p²}`.

Additional verified datasets in this folder:

- **`summary_f2_pq_1600.json` & `summary_f2_pq_1300.json`:** summary of all **62/62** strictly cyclic `sSQS*(2pq)` for `p, q ≡ 3 (mod 4)` with `pq ≤ 1600` (`56/56` distinct `p ≠ q`) plus `6/6` squares `m = p² ≤ 1849` (`m ∈ {49, 121, 361, 529, 961, 1849}`, `v = 98` to `3698`, zero failures), independently checked by derived `STS(0)` verification and the fast C bitset verifier [`confere_ciclico_fast.c`](confere_ciclico_fast.c) (up to `2 105 411 924` blocks and `8 421 647 696` triples for `v = 3698`).
- **`results_f2_p11_5M.txt`, `results_f2_p11_5M_10M.txt`, `results_f2_p11_10M_12M5.txt`, `results_f2_p11_12M5_15M.txt`, `results_f2_p11_15M_16M.txt`, `results_f2_p11_16M_17M.txt`, `results_f2_p11_17M_18M.txt`, `results_f2_p11_18M_19M.txt`, `results_f2_p11_19M_20M.txt`, `results_f2_p11_20M_25M.txt`, `results_f2_p11_25M_30M.txt` & `quotient_f2_p11.c`:** continuous quotient sweep of `K_p − T(−2)` for all **464 548** primes `p ≡ 11 (mod 12)` in `[47, 30 000 000]` (`464 547` certified `T2`, unique exception `p = 59`, **zero failures for `71 ≤ p ≤ 29 999 999`**): `87 133` in `[47, 5M]`, `79 079` in `(5M, 10M]`, `38 429` in `(10M, 12.5M]`, `38 097` in `(12.5M, 15M]`, `15 146` in `(15M, 16M]`, `14 972` in `(16M, 17M]`, `15 062` in `(17M, 18M]`, `14 935` in `(18M, 19M]`, `14 895` in `(19M, 20M]`, `73 727` in `(20M, 25M]`, and `73 073` in `(25M, 30M]` (updated 2 January 2027).
- **`results_f2_p7_5M.txt`, `results_f2_p7_5M_10M.txt`, `results_f2_p7_10M_15M.txt`, `results_f2_p7_15M_18M.txt`, `results_f2_p7_18M_19M.txt`, `results_f2_p7_19M_20M.txt`, `results_f2_p7_20M_21M.txt`, `results_f2_p7_21M_22M.txt`, `results_f2_p7_22M_25M.txt` & `quotient_f2_p7.c`:** continuous quotient sweep of `K_p − T(−2)` for all **391 692** primes `p ≡ 7 (mod 12)` in `[43, 25 000 000]` (`391 686` certified `T2`, 6 small exceptions `< 163`: `43, 67, 79, 127, 139, 151`, **zero failures for `163 ≤ p ≤ 24 999 967`**): `87 180` in `[43, 5M]`, `79 000` in `(5M, 10M]`, `76 505` in `(10M, 15M]`, `45 255` in `(15M, 18M]`, `14 894` in `(18M, 19M]`, `14 848` in `(19M, 20M]`, `14 897` in `(20M, 21M]`, and `14 827` in `(21M, 22M]`, and `44 286` in `(22M, 25M]`. Together, **783 167 primes `p ≡ 3 (mod 4)`** are covered (`783 160` certified `T2`, all primes `p ≡ 3 mod 4` in `[43, 25 000 000]`, zero failures `≥ 163`).
- **`summary_f3_14p_300.json` & `summary_f3_14p_200.json`:** summary of all **29/29** cyclic `SQS(14p)` for primes `p ≡ 1 (mod 4) ≤ 300` (`v = 70` to `4102`, zero failures, up to `2 873 809 925` blocks and `11 495 239 700` triples for `p = 293`), checked by `confere_ciclico_fast.c` and derived `STS(0)`.

## Authorship

**Author:** Henrique Balieiro, who started and directed the project.

**Use of AI:** developed with Claude (Anthropic) and Antigravity (Google), under the author's direction.

Licence: MIT.
