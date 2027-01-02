# Códigos ópticos ortogonais ótimos e sistemas cíclicos de quádruplas de Steiner

[Read in English](README.md)

**Veja funcionando:** https://henriquebalieiro.github.io/optical-orthogonal-codes/

Este repositório traz duas coisas, em listas simples que qualquer pessoa pode conferir:

- códigos ópticos ortogonais (n, 4, 2) com o maior número possível de palavras, para os comprimentos **47, 53, 65, 76, 92 e 95**;
- sistemas cíclicos de quádruplas de Steiner iguais à própria imagem no espelho, **para todas as ordens possíveis de 10 a 2020**: 336 ordens, entre elas 154 e 188. Cada um também dá um código (n, 4, 2) ótimo;
- sistemas cíclicos de quádruplas de Steiner de ordens **94, 118, 134, 136, 142, 152, 158, 166, 182 e 184**, em que nenhum sistema pode ser igual à própria imagem no espelho. Estão na pasta [systems](systems), um bloco por linha; os outros blocos saem somando 1, 2, …, v − 1 (mod v).

Um código óptico ortogonal deixa vários aparelhos usarem a mesma fibra óptica ao mesmo tempo. Um ciclo tem `n` posições no tempo, e cada aparelho recebe o seu próprio desenho de 4 pulsos de luz. Dois desenhos quaisquer, e um desenho e uma cópia deslocada dele mesmo, coincidem em no máximo 2 posições, e por isso o receptor consegue separar um do outro. Códigos dessa família também são usados para distinguir sensores em fibra ([2015](https://doi.org/10.1117/12.2194995), [2016](https://doi.org/10.7149/opa.49.1.17)).

## Os códigos

O número de desenhos não passa do limite de Johnson, `floor(floor((n-1)*floor((n-2)/2)/3)/4)`. Todos os códigos daqui chegam a ele.

| n | palavras (= limite) | achado em | arquivo | simetria imposta na busca |
|---|---|---|---|---|
| 47 | 84 | 2026-12-27 | [`codes/ooc_47.txt`](codes/ooc_47.txt) | nenhuma |
| 53 | 108 | 2026-12-27 | [`codes/ooc_53.txt`](codes/ooc_53.txt) | nenhuma |
| 65 | 165 | 2026-12-27 | [`codes/ooc_65.txt`](codes/ooc_65.txt) | 3 multiplicadores |
| 76 | 231 | 2026-12-27 | [`codes/ooc_76.txt`](codes/ooc_76.txt) | 18 multiplicadores |
| 92 | 341 | 2026-12-27 | [`codes/ooc_92.txt`](codes/ooc_92.txt) | 22 multiplicadores |
| 95 | 360 | 2026-12-27 | [`codes/ooc_95.txt`](codes/ooc_95.txt) | 6 multiplicadores |

### O que já se sabia

O Lema 6.6 de J. Chen, L. Ji e Y. Li ([arXiv:1511.09289](https://arxiv.org/abs/1511.09289), [versão da revista](https://doi.org/10.1007/s10623-017-0409-6)) resume os comprimentos de 7 a 100, a partir de trabalhos anteriores de [W. Chu e C. J. Colbourn (2004)](https://doi.org/10.1016/s0012-365x(03)00266-8) e de outros. O limite é atingido, exceto para 9, 12, 13, 24, 48, 72 e 96, e possivelmente para 22 comprimentos: 45, 47, 53, 55, 59, 60, 65, 66, 69, 71, 76, 77, 81, 83, 84, 85, 89, 91, 92, 95, 97 e 99.

Quatro dos 22 saem de sistemas de Steiner posteriores com um ponto fixo: 45 e 91 de [M. Kiermaier, V. Krčadinac e A. Wassermann (2025)](https://arxiv.org/abs/2509.23483), 85 e 97 de [Y. Shmalo (dezembro de 2026)](https://zenodo.org/records/25679866).

Os comprimentos da tabela estão entre os outros 18. Em uma busca na literatura em 27 de dezembro de 2026, não achamos nenhum código anterior que chegue ao limite para eles. Se você conhece algum, abra uma issue e ele será citado aqui.

Sistemas cíclicos de quádruplas de Steiner com 76 e 92 pontos já eram conhecidos: o Teorema 1.1 de [T. Feng e Y. Chang (2011)](https://doi.org/10.1002/jcd.20264) cita os dois a partir de A. Hartman e K. T. Phelps (1992). Um sistema desses só dá um código que chega ao limite quando não tem meia órbita, ou seja, nenhum bloco {0, a, n/2, n/2 + a}. Os sistemas daqui não têm nenhuma.

## Os sistemas de quádruplas de Steiner

Um sistema de quádruplas de Steiner de ordem n é uma coleção de blocos de quatro pontos em que cada três dos n pontos estão em exatamente um bloco. Ele é cíclico quando x → x + 1 o preserva, e R-cíclico quando x → −x também o preserva. Um sistema R-cíclico só pode existir quando n ≡ 2, 4, 10 ou 20 (mod 24) ([Chang, Fan, Feng, Holt e Östergård, 2017](https://doi.org/10.1002/jcd.21530)).

**O [`search/mirror_sqs.c`](search/mirror_sqs.c) constrói um para cada uma dessas ordens de 10 a 2020, sem pular nenhuma.** A maior leva poucos segundos. O [`mirror_orders.csv`](mirror_orders.csv) lista as 336 ordens com o número de palavras. Os blocos-base de órbita completa sempre formam um código (n, 4, 2) ótimo; quando 4 divide n, o sistema também tem a órbita curta de {0, n/4, n/2, 3n/4}.

Estas ordens estão aqui por inteiro:

| ordem n | palavras | achado em | arquivo |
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

### O que já era conhecido sobre os sistemas

- H. Liu e T. Feng ([arXiv:2610.25951](https://arxiv.org/abs/2610.25951), outubro de 2026) provam para quais ordens existe um sistema cíclico em que cada bloco é um deslocamento da própria imagem no espelho: além de n ≡ 2, 4, 10 ou 20 (mod 24), todo fator primo ímpar de n precisa ser ≡ 1 ou 5 (mod 12). Isso cobre 188 das 336 ordens. Na Seção 7 eles escrevem que seria interessante determinar todas as ordens dos sistemas R-cíclicos, principalmente as ordens 4p para primos p ≡ 7 ou 11 (mod 12).
- As outras 148 ordens têm um fator primo ≡ 7 ou 11 (mod 12). Nelas, alguns blocos precisam vir em pares {B, −B}, e de 1 a 5 pares bastaram.
- O Teorema 4.6 de [Feng e Chang (2011)](https://doi.org/10.1002/jcd.20264) lista as 13 ordens até 200 em que a existência de um sistema cíclico ainda estava em aberto. A situação dessa lista, por uma busca na literatura em 27 de dezembro de 2026, é esta:

| ordem | sistema cíclico |
|---|---|
| 104 | pelos dados de [T. Dobson, T. Feng, D. F. Holt, P. R. J. Östergård e S. Wang (2025)](https://zenodo.org/records/16902245), com um sistema cíclico de ordem 52 nos pontos pares e o deslocamento dele nos ímpares |
| **154** | **aqui, 27 de dezembro de 2026** |
| **188** | **aqui, 27 de dezembro de 2026** |
| **94, 118, 134, 136, 142, 158, 166, 182** | **aqui, 27 de dezembro de 2026** |
| **152, 184** | **aqui, 28 de dezembro de 2026** |

Assim, toda ordem v ≡ 2 ou 4 (mod 6) até 200 tem um sistema cíclico, menos 8, 14 e 16, em que não existe nenhum. Se você conhece uma fonte anterior para alguma dessas ordens, abra uma issue e ela será citada aqui.

**Novo, 29 de dezembro de 2026: ordens 2p e 4p até 10 000 000.** Existe um sistema cíclico de ordem 2p e um de ordem 4p para **todo primo p ≡ 3 (mod 4) com 11 ≤ p ≤ 10 000 000** (332 396 primos, zero falhas): todos os 166 214 primos p ≡ 11 (mod 12) (certificados pelo grafo quociente e pelo Lema da Flor Levantada) e todos os 166 182 primos p ≡ 7 (mod 12) (19 ≤ p ≤ 10 000 000). A prova do lema, os programas, os resultados e as conferências independentes estão em [`cyclic-sqs-2p/`](cyclic-sqs-2p/README.pt-BR.md).

**Novo, 28 de dezembro de 2026: ordem 686.** Um sistema quádruplo de Steiner cíclico de ordem 686 = 2 · 7³ (19 523 blocos-base, 13 392 435 blocos, 53 569 740 trios, conferido por `check_cyclic.py`) está em [`systems/sqs_686.txt`](systems/sqs_686.txt).

**Novo, 28 de dezembro de 2026: sSQS\*(2pq) estritamente cíclicos para primos p, q ≡ 3 (mod 4).** Todo sistema R-cíclico de ordem `v ≡ 2` ou `10 (mod 24)` é automaticamente um `sSQS*(v)` estritamente cíclico (sem órbitas curtas e com todos os `(v − 2)/4` blocos-pipa `{0, v/2, a, −a}`, como em [Feng, Chang e Ji (2008)](https://doi.org/10.1016/j.jcta.2008.03.003)). Isso cobre todas as **168** ordens desse tipo em `mirror_orders.csv` (incluindo **45** divisíveis por primos `≡ 3 mod 4`, das quais **37** têm ordem `2pq` de `98` a `1978`), gerando novas famílias infinitas por produto via Feng–Chang–Ji (2008) e Liu–Feng (2026). Todos os 17 sistemas explícitos para `pq ≤ 500` (`v = 98` a `994`), conferidos de forma independente por `check_ssqs_star.py` e `check_cyclic.py`, estão em [`ssqs-star/`](ssqs-star/README.pt-BR.md).

**Novo, 2 de janeiro de 2027: `sSQS*(2pq)` até `pq ≤ 1600` (e `43² = 1849`), `K_p − T(−2)` até 25 000 000 para TODO `p ≡ 3 (mod 4)` (e 30 000 000 para `p ≡ 11 mod 12`), e `CSQS(14p)` até `v = 4102`.** Peças `K₄` universais explícitas reduzem tanto `p ≠ q` quanto `p = q` a `K_p − T(−2)`, fechando **62/62** `sSQS*(2pq)` para todos os `p, q ≡ 3 (mod 4)` com `pq ≤ 1600` (`56/56` distintos `p ≠ q`) mais `6/6` quadrados `m = p² ≤ 1849` (`v = 98` até `3698`, até `8,42 bilhões` de trios, zero falhas) e certificando `K_p − T(−2)` para **856 240 primos `p ≡ 3 (mod 4)`**: todos os **464 548** primos `p ≡ 11 (mod 12)` em `[47, 30 000 000]` (**464 547 / 464 548** `T2`, única exceção `p = 59`, zero falhas para `71 ≤ p ≤ 29 999 999`) e todos os **391 692** primos `p ≡ 7 (mod 12)` em `[43, 25 000 000]` (**391 686 / 391 692** `T2`, 6 exceções pequenas `< 163`, zero falhas para `163 ≤ p ≤ 24 999 967`) — cobrindo **todo primo `p ≡ 3 (mod 4)` em `[43, 25 000 000]`** (`783 167` primos, `783 160` `T2`, zero falhas `≥ 163`). Todos os **29/29** `CSQS(14p)` para `p ≡ 1 (mod 4) ≤ 300` (`v = 70` a `4102`, até `11,50 bilhões` de trios para `p = 293`) também estão verificados. Os resumos (`summary_f2_pq_1600.json`, `summary_f2_pq_1300.json`, `summary_f3_14p_300.json`, `summary_f3_14p_200.json`), `results_f2_p11_*.txt`, `results_f2_p7_*.txt`, `quotient_f2_p11.c`, `quotient_f2_p7.c` e o verificador rápido em C com bitset `confere_ciclico_fast.c` estão em [`ssqs-star/`](ssqs-star/README.pt-BR.md).

## Como conferir

```
python check.py codes/*.txt
python check_sqs.py codes/ooc_154.txt codes/ooc_188.txt
python check_cyclic.py systems/*.txt
python check_ssqs_star.py codes/ooc_154.txt ssqs-star/systems/*.txt
```

O `check.py` mede as coincidências entre as palavras. O `check_sqs.py` monta todos os blocos, olha cada conjunto de três pontos e compara o sistema com a imagem dele no espelho. O `check_cyclic.py` faz a mesma conta para os arquivos da pasta `systems`, sem a imagem no espelho. O `check_ssqs_star.py` confere a ciclicidade estrita (zero órbitas curtas), a cobertura exata dos trios passando por `0` e todos os blocos-pipa de sistemas `sSQS*(v)`. Os quatro só precisam do Python 3.

Para construir qualquer outra ordem e conferir:

```
cc -O2 -o mirror_sqs search/mirror_sqs.c
./mirror_sqs 308 ooc_308.txt
python check_sqs.py ooc_308.txt
```

## Provado em Lean

A pasta [`lean/`](lean) prova com o Lean 4, sem nenhuma biblioteca extra:

- o limite: para todo `n`, nenhum código (n, 4, 2) tem mais palavras do que o limite permite;
- que os códigos de comprimento 47, 53, 65, 76, 92 e 95 são códigos de verdade e chegam ao limite;
- que os sistemas de ordem 28, 44, 76, 92, 124, 154, 172, 188, 236, 268 e 284 são sistemas cíclicos de quádruplas de Steiner iguais à própria imagem no espelho, e que cada um dá um código que chega ao limite;
- que os sistemas de ordem 94, 118, 134, 136, 142, 152, 158, 166, 182 e 184, na pasta [systems](systems), são sistemas cíclicos de quádruplas de Steiner.

## Como foram achados

O `search/ooc.c` é uma busca local que cobre as órbitas de trios com órbitas de quádruplas, com um grupo opcional de multiplicadores. O `search/exact.py` escreve o mesmo quebra-cabeça para um resolvedor exato (OR-Tools CP-SAT). Os dois programas de conferência foram escritos à parte.

O `search/mirror_sqs.c` usa o grafo de Köhler. Os blocos {0, d, −d, n/2} são obrigatórios. Cada trio que falta, a menos de deslocamento e espelho, é um vértice, e cada bloco {x, x+a, x+b, x+a+b} é uma aresta; assim, quase todo o sistema é um emparelhamento máximo. Os vértices que sobram ficam em componentes com número ímpar de vértices, e pares {B, −B} ligam essas componentes.

Os sistemas de ordem 4p com p = 7, 11, 19, 23, 31, 43, 47, 59, 67 e 71 foram achados primeiro, com os p − 1 multiplicadores m em que m ≡ 1 (mod 4) exatamente quando m é um quadrado módulo p. Por exemplo, `python exact.py 188 900 4 11` dá a ordem 188.

## Como citar

> Henrique Balieiro. *Optimal optical orthogonal codes and cyclic Steiner quadruple systems up to order 200.* Zenodo, 2026.
> https://doi.org/10.5281/zenodo.25712435

O código e os dados deste repositório também estão guardados lá.

## Autoria

**Autoria:** Henrique Balieiro, que iniciou e conduziu o projeto.

**Uso de IA:** desenvolvido com o Claude (Anthropic) e a Antigravity (Google), sob a direção de quem assina.

Licença: MIT.
