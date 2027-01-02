# Sistemas estritamente cíclicos SQS*(2pq) para primos p, q ≡ 3 (mod 4)

[Read in English](README.md) | [Voltar ao repositório principal](../README.pt-BR.md)

Esta pasta traz sistemas **estritamente cíclicos SQS\*(v)** (denotados `sSQS*(v)` em [Feng, Chang e Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003) e [Liu e Feng (2026)](https://arxiv.org/abs/2610.25951)) de ordem `v = 2pq` para todos os 17 produtos `pq ≤ 500` de primos `p, q ≡ 3 (mod 4)` (`v = 98` até `994`).

## Definição e importância

Para `v ≡ 2` ou `10 (mod 24)`, um sistema cíclico de quádruplas de Steiner em `Z_v` é chamado de **`sSQS*(v)`** (equivalentemente, um design `G*(v/2, 2, 4, 3)` estritamente cíclico) se:

1. Toda órbita de bloco sob `x → x + 1` tem tamanho completo `v` (nenhuma órbita curta; há `(v − 1)(v − 2)/24` blocos-base, formando um código óptico ortogonal `(v, 4, 2)` perfeito); e
2. Todo trio isósceles `{j, j + i, j + 2i}` e todo trio diametral `{j, j + i, j + v/2}` (`1 ≤ i < v/2`) está na órbita de translação de um bloco-pipa `{0, v/2, a, −a}` (`1 ≤ a ≤ (v − 2)/4`).

Todo `SQS(v)` R-cíclico com `v ≡ 2` ou `10 (mod 24)` é automaticamente um `sSQS*(v)` (pelo mesmo argumento do Corolário 6.1 e da Observação 6.3 de [Liu e Feng (2026)](https://arxiv.org/abs/2610.25951): como `4 ∤ v`, a negação força todos os blocos-pipa `{0, v/2, a, −a}` e exclui qualquer órbita curta). Em particular, todas as **168** ordens com `v ≡ 2` ou `10 (mod 24)` em [`../mirror_orders.csv`](../mirror_orders.csv) (até `v = 2020`) são `sSQS*(v)`, incluindo **45** ordens divisíveis por primos `p ≡ 3 (mod 4)` (**37** da forma `v = 2pq` de `98` até `1978`), bem como [`../codes/ooc_154.txt`](../codes/ooc_154.txt).

Pelo teorema recursivo de produto de [T. Feng, Y. Chang e L. Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003) (veja também o Teorema 6.4 de [Chen, Ji e Li (2017)](https://arxiv.org/abs/1511.09289)):

> Se existem `sSQS*(2m)` e `sSQS*(2n)`, então existe `sSQS*(2mn)` (mais geralmente, um `G*(m, 2, 4, 3)` cíclico produz um `G*(m, 2g, 4, 3)` cíclico para todo `g` ímpar).

Antes deste trabalho, as famílias infinitas de `sSQS*(2m)` na literatura vinham de sistemas S-cíclicos, que exigem que todo fator primo ímpar de `m` seja `≡ 1` ou `5 (mod 12)` ([Liu e Feng, 2026](https://arxiv.org/abs/2610.25951)). (Para `v = 98 = 2 · 7²`, um código `(98, 4, 2)`-OOC ótimo — isto é, um `sSQS(98)` — já era conhecido de Chu–Colbourn (2004) / Feng–Chang–Ji (2008); `v = 154 = 2 · 7 · 11` seguia em aberto até para SQS cíclico comum até dezembro de 2026.) Combinando os 37 fatores `pq ∈ {49, 77, 121, ..., 989}` com [Liu e Feng (2026)](https://arxiv.org/abs/2610.25951), obtêm-se imediatamente novas famílias infinitas de `sSQS*(2M)`, de códigos `(2M, 4, 2)`-OOC perfeitos e de `CSQS(2M)` / `CSQS(4M)` divisíveis por primos `≡ 3 (mod 4)`.

## Sistemas explícitos incluídos (`pq ≤ 500`)

| ordem v = 2pq | pq | blocos-base (= órbitas cheias) | pipas | arquivo |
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

## Conferência independente

Todos os 17 sistemas (assim como `../codes/ooc_154.txt`) foram conferidos de forma independente por dois programas separados em Python 3, usando apenas a biblioteca padrão:

```
python ../check_ssqs_star.py systems/*.txt ../codes/ooc_154.txt
python ../check_cyclic.py systems/*.txt
```

O `check_ssqs_star.py` confere a cobertura exata dos trios que passam por `0`, o tamanho completo `v` de toda órbita (zero órbitas curtas), a presença de todos os `(v − 2)/4` blocos-pipa `{0, v/2, a, −a}`, a cobertura direta de todos os trios isósceles e diametrais pelas pipas e a propriedade R-cíclica. O `check_cyclic.py` confere todos os trios em `Z_v` por força bruta.

## Extensão até `pq ≤ 1600`, `m = p² ≤ 1849` e `K_p − T(−2)` até 15 000 000 (todo `p ≡ 3 mod 4`) (31 de dezembro de 2026)

Duas peças `K₄` universais explícitas reduzem **tanto** `p ≠ q` **quanto** `p = q` ao mesmo grafo quociente `K_p − T(−2)` (removendo o único vértice `T(−2)` de grau 2 em `K_p`):

- **Primos distintos `p ≠ q` (`p, q ≡ 3 mod 4`, `p, q ≥ 7`):** por CRT em `Z_{pq}`, `(a, b, c, x) = ((1 mod p, 2 mod q), 1, (1 mod p, −1 mod q), (2 mod p, 1 mod q))` atinge `T(−2)` em `P_p` e em `P_q`, e remove dois vértices de `P_{pq}`.
- **Quadrados primos `p = q` (`m = p²`, `p ≥ 7`):** `(a, b, c, x) = (−2, 1, p − 1, 1 + 2p) (mod p²)` atinge `T(−2)` em `P_p` e remove três vértices de `P_{p²}`.

Dados adicionais verificados nesta pasta:

- **`summary_f2_pq_1600.json` e `summary_f2_pq_1300.json`:** resumo de todos os **62/62** `sSQS*(2pq)` estritamente cíclicos para `p, q ≡ 3 (mod 4)` com `pq ≤ 1600` (`56/56` distintos `p ≠ q`) mais `6/6` quadrados `m = p² ≤ 1849` (`m ∈ {49, 121, 361, 529, 961, 1849}`, `v = 98` até `3698`, zero falhas), conferidos de forma independente pelo `STS(0)` derivado e pelo verificador rápido em C com bitset [`confere_ciclico_fast.c`](confere_ciclico_fast.c) (até `2 105 411 924` blocos e `8 421 647 696` trios em `v = 3698`).
- **`results_f2_p11_5M.txt`, `results_f2_p11_5M_10M.txt`, `results_f2_p11_10M_12M5.txt`, `results_f2_p11_12M5_15M.txt`, `results_f2_p11_15M_16M.txt`, `results_f2_p11_16M_17M.txt`, `results_f2_p11_17M_18M.txt`, `results_f2_p11_18M_19M.txt`, `results_f2_p11_19M_20M.txt`, `results_f2_p11_20M_25M.txt`, `results_f2_p11_25M_30M.txt` e `quotient_f2_p11.c`:** varredura quociente contínua de `K_p − T(−2)` para todos os **464 548** primos `p ≡ 11 (mod 12)` em `[47, 30 000 000]` (`464 547` certificados `T2`, única exceção `p = 59`, **zero falhas para `71 ≤ p ≤ 29 999 999`**): `87 133` em `[47, 5M]`, `79 079` em `(5M, 10M]`, `38 429` em `(10M, 12,5M]`, `38 097` em `(12,5M, 15M]`, `15 146` em `(15M, 16M]`, `14 972` em `(16M, 17M]`, `15 062` em `(17M, 18M]`, `14 935` em `(18M, 19M]`, `14 895` em `(19M, 20M]`, `73 727` em `(20M, 25M]` e `73 073` em `(25M, 30M]` (atualizado em 2 de janeiro de 2027).
- **`results_f2_p7_5M.txt`, `results_f2_p7_5M_10M.txt`, `results_f2_p7_10M_15M.txt`, `results_f2_p7_15M_18M.txt`, `results_f2_p7_18M_19M.txt`, `results_f2_p7_19M_20M.txt`, `results_f2_p7_20M_21M.txt`, `results_f2_p7_21M_22M.txt`, `results_f2_p7_22M_25M.txt` e `quotient_f2_p7.c`:** varredura quociente contínua de `K_p − T(−2)` para todos os **391 692** primos `p ≡ 7 (mod 12)` em `[43, 25 000 000]` (`391 686` certificados `T2`, 6 exceções pequenas `< 163`: `43, 67, 79, 127, 139, 151`, **zero falhas para `163 ≤ p ≤ 24 999 967`**): `87 180` em `[43, 5M]`, `79 000` em `(5M, 10M]`, `76 505` em `(10M, 15M]`, `45 255` em `(15M, 18M]`, `14 894` em `(18M, 19M]`, `14 848` em `(19M, 20M]`, `14 897` em `(20M, 21M]` e `14 827` em `(21M, 22M]` e `44 286` em `(22M, 25M]`. Juntas, as duas classes cobrem **783 167 primos `p ≡ 3 (mod 4)`** (`783 160` certificados `T2`, todos os primos `p ≡ 3 mod 4` em `[43, 25 000 000]`, zero falhas `≥ 163`).
- **`summary_f3_14p_300.json` e `summary_f3_14p_200.json`:** resumo de todos os **29/29** `CSQS(14p)` para primos `p ≡ 1 (mod 4) ≤ 300` (`v = 70` até `4102`, zero falhas, até `2 873 809 925` blocos e `11 495 239 700` trios para `p = 293`), conferidos por `confere_ciclico_fast.c` e `STS(0)` derivado.

## Autoria

**Autoria:** Henrique Balieiro, que iniciou e conduziu o projeto.

**Uso de IA:** desenvolvido com o Claude (Anthropic) e a Antigravity (Google), sob a direção de quem assina.

Licença: MIT.
