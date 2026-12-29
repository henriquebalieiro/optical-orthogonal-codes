# Sistemas quádruplos de Steiner cíclicos de ordens 2p e 4p, p ≡ 3 (mod 4)

[English](README.md) · [Página principal do repositório](../README.pt-BR.md)

**Resultados (29 de dezembro de 2026).**

<!-- q11:resumo -->
- **Todos os primos p ≡ 11 (mod 12) até 10 000 000 (166 214 primos):** existe um sistema quádruplo de Steiner cíclico de ordem 2p e um de ordem 4p.
  - Para 11 ≤ p ≤ 20 000, os sistemas já eram conhecidos (p = 11) ou foram montados e conferidos diretamente pelo [`csq2p.c`](csq2p.c) (23 ≤ p ≤ 20 000).
  - Para todos os 166 206 primos p ≡ 11 (mod 12) com 167 ≤ p ≤ 10 000 000, o programa [`quotient_p11.c`](quotient_p11.c) certifica as condições (Q1) e (Q2) no grafo quociente G<sub>p</sub> para o remendo decomponível de 3 vértices R<sub>3</sub> ([`patch_r3_k10.json`](patch_r3_k10.json)), sem nenhuma falha. Pelo Lema da Flor Levantada abaixo, cada certificado dá um emparelhamento perfeito explícito de K<sub>p</sub> − R<sub>3</sub>, e portanto um SQS(2p) e um SQS(4p) cíclicos. Todas as 166 212 linhas de p = 47 a 10 000 000 estão em [`results_p11_1M.txt`](results_p11_1M.txt) (47 ≤ p ≤ 1 000 000), [`results_p11_1M_3M.txt`](results_p11_1M_3M.txt) (1 000 000 < p ≤ 3 000 000), [`results_p11_3M_5M.txt`](results_p11_3M_5M.txt) (3 000 000 < p ≤ 5 000 000), [`results_p11_5M_7M.txt`](results_p11_5M_7M.txt) (5 000 000 < p ≤ 7 000 000) e [`results_p11_7M_10M.txt`](results_p11_7M_10M.txt) (7 000 000 < p ≤ 10 000 000).
<!-- /q11:resumo -->
- **Todos os primos p ≡ 7 (mod 12) até 10 000 000 (166 182 primos, 19 ≤ p ≤ 10 000 000):** existe um sistema quádruplo de Steiner cíclico de ordem 2p e um de ordem 4p.
  - Para 19 ≤ p ≤ 211, os sistemas já eram conhecidos (p = 19, 31 de [Feng e Chang (2011)](https://doi.org/10.1002/jcd.20264), Teorema 4.6) ou foram montados e conferidos diretamente pelo [`csq2p.c`](csq2p.c) (43 ≤ p ≤ 211, registrados em [`results.txt`](results.txt) até 20 000).
  - Para todos os 166 170 primos p ≡ 7 (mod 12) com 223 ≤ p ≤ 10 000 000, o programa [`quotient_p7.c`](quotient_p7.c) certifica as condições (Q1<sub>7</sub>), (Q2<sub>7a</sub>) e (Q2<sub>7b</sub>) no grafo quociente reduzido G*<sub>p</sub> (166 169 com R<sub>3</sub> e 1 com R<sub>5</sub> em p = 1327, sem nenhuma falha). Todas as 166 182 linhas de p = 19 a 10 000 000 estão em [`results_p7_1M.txt`](results_p7_1M.txt) (19 ≤ p ≤ 1 000 000), [`results_p7_1M_3M.txt`](results_p7_1M_3M.txt) (1 000 000 < p ≤ 3 000 000), [`results_p7_3M_5M.txt`](results_p7_3M_5M.txt) (3 000 000 < p ≤ 5 000 000), [`results_p7_5M_7M.txt`](results_p7_5M_7M.txt) (5 000 000 < p ≤ 7 000 000) e [`results_p7_7M_10M.txt`](results_p7_7M_10M.txt) (7 000 000 < p ≤ 10 000 000).
  - Juntando com p ≡ 11 (mod 12) acima, SQS(2p) e SQS(4p) cíclicos estão agora certificados para **todo primo p ≡ 3 (mod 4) com 11 ≤ p ≤ 10 000 000** (332 396 primos).
- **Ordem 4p:** em todos os casos, o SQS(4p) cíclico sai do SQS(2p) cíclico pela construção do dobro de C. J. Cho (*On cyclic Steiner quadruple systems*, Ars Combin. 10 (1980) 123–130), pois 2p ≡ 2 ou 10 (mod 12).

Para os primos p ≡ 1 (mod 4), [H. Liu e T. Feng (2026)](https://arxiv.org/abs/2610.25951) provam que existe SQS(2p) cíclico para todo p. Na Seção 7 eles observam que a existência de SQS(2p) e SQS(4p) cíclicos não está resolvida para todos os primos p ≡ 7 ou 11 (mod 12). São exatamente os primos p ≡ 3 (mod 4) tratados aqui.

## Método direto com remendo (todos os p ≡ 3 mod 4 até 20 000)

Escreva os pontos como Z<sub>2p</sub> = Z<sub>2</sub> × Z<sub>p</sub>, com as duas metades (0, x) e (1, x).

1. Os trios com pontos nas duas metades são cobertos pelos blocos {(0,0), (0,i+j), (1,i), (1,j)} para 1 ≤ i < j ≤ (p−1)/2 e {(0,0), (1,0), (1,b), (1,−b)}, menos numa janela pequena [−K, K] em volta do 0.
2. Os trios irregulares dentro de uma metade, a menos de translação e sinal, são os vértices do grafo de Köhler K<sub>p</sub>: classes ±{a, b, c} com a + b + c ≡ 0 (mod p). Dois vértices se ligam quando um paralelogramo {0, a, b, a+b} contém os dois triângulos. Um emparelhamento perfeito de K<sub>p</sub> − R dá os blocos que cobrem todos os trios restantes fora de R.
3. Quando p ≡ 3 (mod 4), K<sub>p</sub> tem número ímpar de vértices (p−1)(p−5)/12, então não tem emparelhamento perfeito. Um remendo fixo de blocos na janela [−K, K] troca os blocos da janela e cobre um subconjunto ímpar R de vértices de K<sub>p</sub>, deixando |V(K<sub>p</sub>) \ R| par.

No [`csq2p.c`](csq2p.c), um remendo de 25 blocos em [−6, 6] cobre 7 vértices R<sub>7</sub> de K<sub>p</sub>. O programa acha o emparelhamento perfeito de K<sub>p</sub> − R<sub>7</sub> (Karp–Sipser e depois o algoritmo das flores de Edmonds), escreve todos os blocos-base e confere o sistema inteiro de dois jeitos independentes:

- (A) cada órbita de trios de Z<sub>2p</sub> é coberta exatamente uma vez;
- (B) os blocos que passam pelo 0 formam um sistema triplo de Steiner nos outros 2p − 1 pontos.

As duas conferências recusam um sistema com um único ponto trocado (`csq2p 43 83 1 0 - 1`). Os sistemas de ordem até 600 estão em [`systems/`](systems/) e passam também no [`check_cyclic.py`](../check_cyclic.py).

## Método do grafo quociente e Lema da Flor Levantada (p ≡ 11 mod 12)

O emparelhamento direto trabalha em K<sub>p</sub>, que tem O(p²) vértices. Para certificar primos grandes em tempo O(p) por primo, reduzimos K<sub>p</sub> − R ao grafo quociente afim G<sub>p</sub> = K<sub>p</sub> / M<sub>p</sub>.

### Remendo decomponível de 3 vértices R<sub>3</sub>

O arquivo [`patch_r3_k10.json`](patch_r3_k10.json) traz um remendo de 57 blocos na janela [−10, 10] (uma meia órbita H<sub>8</sub>, 16 blocos 1+3 e 40 blocos 2+2) que cobre exatamente **3 vértices** de K<sub>p</sub>:

- r* = ±{4, 15, −19},
- u<sub>1</sub> = ±{4, 6, −10} e u<sub>2</sub> = ±{6, 10, −16}, que formam uma **aresta** e<sub>1</sub> = u<sub>1</sub>u<sub>2</sub> de K<sub>p</sub> (pelo paralelogramo {0, 6, 10, 16}).

Para p ≥ 47 (fora um número finito de congruências pequenas), os três vértices r*, u<sub>1</sub>, u<sub>2</sub> caem em três órbitas afins **distintas** w, x<sub>1</sub>, x<sub>2</sub> de G<sub>p</sub> (representadas pelas órbitas de razão cruzada de 19/4, 5/2 e 8/3 em F<sub>p</sub>). Um remendo decomponível de 5 vértices R<sub>5</sub> em [−7, 7] ([`patch_r5_k7.json`](patch_r5_k7.json), 1 vértice + 2 arestas) entra como reserva.

### O grafo quociente com voltagens (G<sub>p</sub>, φ)

Seja p ≡ 11 (mod 12) primo e M<sub>p</sub> = F<sub>p</sub><sup>×</sup>/{±1}. Então N = |M<sub>p</sub>| = (p − 1)/2 é ímpar e coprimo com 6. Como p ≡ 2 (mod 3), não existe ζ ∈ F<sub>p</sub> com ζ² − ζ + 1 = 0, de modo que M<sub>p</sub> age **livremente** em V(K<sub>p</sub>) e em E(K<sub>p</sub>). O multigrafo quociente G<sub>p</sub> = K<sub>p</sub> / M<sub>p</sub> tem V = (p − 5)/6 vértices (número ímpar). Escolhendo um representante canônico B(v) = ±{1, a<sub>v</sub> − 1, −a<sub>v</sub>} em cada órbita v ∈ V(G<sub>p</sub>), K<sub>p</sub> é exatamente o levantamento de (G<sub>p</sub>, φ), onde cada aresta orientada e : u → v carrega a única voltagem φ(e) ∈ M<sub>p</sub> tal que B(u) é adjacente em K<sub>p</sub> a φ(e) · B(v).

### Lema da Flor Levantada

**Lema.** Seja p ≡ 11 (mod 12) primo e seja R = {r*} ∪ e<sub>1</sub> ∪ … ∪ e<sub>t</sub> ⊆ V(K<sub>p</sub>) formado por um vértice r* e t arestas disjuntas e<sub>j</sub> = u<sub>j</sub>v<sub>j</sub> de K<sub>p</sub> cujos 2t + 1 vértices se projetam em vértices distintos X = {w, x<sub>1</sub>, y<sub>1</sub>, …, x<sub>t</sub>, y<sub>t</sub>} de G<sub>p</sub> (com r* na fibra de w). Suponha que:

- **(Q1)** G<sub>p</sub> − X tem um emparelhamento perfeito F<sub>0</sub>;
- **(Q2)** G<sub>p</sub> − (X \ {w}) contém um ciclo ímpar simples F<sub>0</sub>-alternante C = (w = v<sub>0</sub>, v<sub>1</sub>, v<sub>2</sub>, …, v<sub>2k</sub>, v<sub>2k+1</sub> = w) (isto é, as arestas v<sub>1</sub>v<sub>2</sub>, v<sub>3</sub>v<sub>4</sub>, …, v<sub>2k−1</sub>v<sub>2k</sub> pertencem a F<sub>0</sub>, ou k = 0 para um laço em w) cuja voltagem total g = ∏<sub>i=0</sub><sup>2k</sup> φ(v<sub>i</sub> → v<sub>i+1</sub>) gera M<sub>p</sub>.

Então K<sub>p</sub> − R tem emparelhamento perfeito.

**Prova.** Levante F<sub>0</sub> e as arestas quocientes [e<sub>1</sub>], …, [e<sub>t</sub>] para K<sub>p</sub>. Cada aresta levantada dá N arestas disjuntas em K<sub>p</sub> cobrindo as duas fibras das suas pontas, e o levantamento de [e<sub>j</sub>] contém a própria aresta e<sub>j</sub>. Retirar e<sub>1</sub>, …, e<sub>t</sub> desse levantamento deixa um emparelhamento perfeito M<sub>0</sub> de K<sub>p</sub> − fibra(w) − {u<sub>1</sub>, v<sub>1</sub>, …, u<sub>t</sub>, v<sub>t</sub>}.

Escreva r* = h<sub>0</sub> · B(w) com h<sub>0</sub> ∈ M<sub>p</sub>. Para cada h ∈ M<sub>p</sub>, levantar o ciclo C a partir de h · B(w) produz um caminho M<sub>0</sub>-alternante P(h) de comprimento ímpar 2k + 1 em K<sub>p</sub> ligando h · B(w) a (h · g) · B(w), cujos vértices internos ficam apenas nas fibras de v<sub>1</sub>, …, v<sub>2k</sub> (portanto disjuntos de {u<sub>1</sub>, v<sub>1</sub>, …, u<sub>t</sub>, v<sub>t</sub>}). Considere os (N − 1)/2 caminhos

> P(h<sub>0</sub> g), P(h<sub>0</sub> g³), P(h<sub>0</sub> g⁵), …, P(h<sub>0</sub> g<sup>N−2</sup>).

Como g tem ordem N em M<sub>p</sub>, os inícios h<sub>0</sub> g<sup>2j+1</sup> (0 ≤ j ≤ (N − 3)/2) são dois a dois distintos, e as pontas {h<sub>0</sub> g<sup>2j+1</sup>, h<sub>0</sub> g<sup>2j+2</sup>} particionam M<sub>p</sub> \ {h<sub>0</sub>}, ou seja, fibra(w) \ {r*}. Como C é simples em G<sub>p</sub>, os vértices internos v<sub>1</sub>, …, v<sub>2k</sub> são dois a dois distintos e distintos de w, logo os (N − 1)/2 caminhos levantados são dois a dois vértice-disjuntos. A diferença simétrica de M<sub>0</sub> com a união desses (N − 1)/2 caminhos aumentantes é um emparelhamento perfeito de K<sub>p</sub> − R. ∎

<!-- q11:pontes -->
### Estatística de pontes

Entre todos os 166 212 primos p ≡ 11 (mod 12) em [47, 10 000 000]:

- Todo primo com 167 ≤ p ≤ 10 000 000 (166 206 de 166 206) satisfaz (Q1) e (Q2) usando apenas R<sub>3</sub>.
- Para todo primo da faixa exceto p = 71, o grafo quociente G<sub>p</sub> tem **0 pontes** quando p ≡ ±2 (mod 5) (83 133 primos) e **exatamente 1 ponte** quando p ≡ ±1 (mod 5) (83 078 primos, correspondendo ao vértice da razão áurea ρ² + ρ − 1 = 0 com laço). Para p = 71: V = 11, 2 pontes.
<!-- /q11:pontes -->

## Método do grafo quociente para p ≡ 7 (mod 12)

Quando p ≡ 7 (mod 12), N = |M<sub>p</sub>| = (p − 1)/2 é ímpar e divisível por 3, e existe uma única órbita afim T(ζ) (com ζ² − ζ + 1 = 0 em F<sub>p</sub>) cuja fibra V(ζ) em K<sub>p</sub> tem tamanho N/3 (estabilizador W de ordem 3 em M<sub>p</sub>). Retirar V(ζ) dá o multigrafo quociente G*<sub>p</sub> = (K<sub>p</sub> \ V(ζ)) / M<sub>p</sub> com V = (p − 7)/6 vértices (par), onde z = T(−ζ) tem grau 2 e suas arestas para V(ζ) formam um recobrimento 3-para-1 de V(−ζ) sobre V(ζ).

Para um remendo decomponível R = {r*} ∪ e<sub>1</sub> ∪ … ∪ e<sub>t</sub> projetando-se em X ⊆ V(G*<sub>p</sub>) \ {z} (r* na fibra de w):

- **(Q1<sub>7</sub>)** G*<sub>p</sub> − X − {z} tem um emparelhamento perfeito F<sub>0</sub>;
- **(Q2<sub>7a</sub>)** G*<sub>p</sub> − (X \ {w}) − {z} tem um ciclo ímpar simples F<sub>0</sub>-alternante C<sub>1</sub> por w cuja voltagem total g<sub>1</sub> gera M<sub>p</sub>;
- **(Q2<sub>7b</sub>)** G*<sub>p</sub> − X − V(C<sub>1</sub>) (vértice-disjunto de C<sub>1</sub>) tem um ciclo ímpar simples F<sub>0</sub>-alternante C<sub>2</sub> por z cuja voltagem total g<sub>2</sub> satisfaz g<sub>2</sub><sup>N/3</sup> ≢ ±1 (mod p), isto é, W ≤ H := ⟨g<sub>2</sub>⟩.

Levantar C<sub>1</sub> deixa apenas r* descoberto na fibra(w). Em cada coclasse cH de H (de ordem 3d, d ímpar), deixar os d deslocamentos consecutivos {c g<sub>2</sub><sup>0</sup>, …, c g<sub>2</sub><sup>d−1</sup>} descobertos dá um transversal R<sub>c</sub> de W em cH, enquanto os 2d deslocamentos restantes são casados em d pares disjuntos pelos caminhos aumentantes levantados de C<sub>2</sub>. A união R = ⋃ R<sub>c</sub> cobre cada vértice de V(ζ) exatamente uma vez, produzindo um emparelhamento perfeito de K<sub>p</sub> − R.

Entre todos os 166 182 primos p ≡ 7 (mod 12) em [19, 10 000 000], todo primo p ≥ 223 passa sem nenhuma falha (166 169 R<sub>3</sub>, 1 R<sub>5</sub> em p = 1327). Em G*<sub>p</sub>, p ≡ ±2 (mod 5) tem **0 pontes** (83 066/83 066) e p ≡ ±1 (mod 5) tem **exatamente 1 ponte** (83 115/83 116; exceção única p = 31, V = 4, 2 pontes).

## Como reproduzir e conferir

Método direto (p ≡ 3 mod 4):

```
gcc -O2 -o csq2p csq2p.c
./csq2p 19 300 1 0 systems      # monta, confere e grava os sistemas para p até 300
./csq2p 10001 20000 1 0         # monta e confere, sem gravar
```

<!-- q11:comandos -->
Método do grafo quociente (p ≡ 11 mod 12):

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

Cada faixa roda em 8 processos. A busca do ciclo ímpar usa um gerador pseudoaleatório de semente fixa, cujo estado passa de um primo para o seguinte dentro de cada processo; por isso as duas colunas do ciclo dependem de como a faixa é dividida: com outra divisão, alguns primos recebem outro ciclo, igualmente válido. Os arquivos publicados começam com um cabeçalho de 3 linhas, que o `verify_quotient.py` ignora.
<!-- /q11:comandos -->

O `verify_quotient.py` faz um crivo independente de primos, reconferindo que cada voltagem de ciclo tem ordem exata (p − 1)/2 em M<sub>p</sub>, levanta cada certificado com p ≤ 500 para o SQS(2p) inteiro (conferido pelas órbitas de trios e pelo STS derivado em 0, com teste negativo em bloco alterado), e verifica independentemente as arestas de K<sub>p</sub> e o ciclo para certificados amostrados em cada faixa.

Método do grafo quociente (p ≡ 7 mod 12):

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

O `verify_quotient7.py` faz um crivo independente de primos, reconfere as ordens de g<sub>1</sub> e g<sub>2</sub>, levanta cada certificado com p ≤ 500 para o SQS(2p) inteiro incluindo o emparelhamento exato V(ζ) ↔ V(−ζ) (conferido pelas órbitas de trios e pelo STS derivado em 0, com teste negativo), e verifica independentemente os certificados amostrados com p > 500 diretamente em K<sub>p</sub>.

## O que ainda falta

Uma prova analítica das condições do grafo quociente para todo primo p ≡ 11 e p ≡ 7 (mod 12) suficientemente grande resolveria os SQS(2p) e SQS(4p) cíclicos para todos os primos.

## Autoria

**Autoria:** Henrique Balieiro, que iniciou e conduziu o projeto.

**Uso de IA:** desenvolvido com o Claude (Anthropic) e a Antigravity (Google), sob a direção de quem assina.
