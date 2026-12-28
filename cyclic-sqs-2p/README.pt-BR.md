# Sistemas quádruplos de Steiner cíclicos de ordens 2p e 4p, p ≡ 3 (mod 4)

[English](README.md) · [Página principal do repositório](../README.pt-BR.md)

**Resultado (28 de dezembro de 2026).** Para todo primo p ≡ 3 (mod 4) com 11 ≤ p ≤ 20 000 existe um sistema quádruplo de Steiner cíclico de ordem 2p e um de ordem 4p.

- Para 23 ≤ p ≤ 20 000, p ≠ 31, o programa [`csq2p.c`](csq2p.c) monta um SQS(2p) cíclico e o confere de dois jeitos independentes. [`results.txt`](results.txt) tem uma linha para cada primo p ≡ 3 (mod 4) de 19 a 20 000: 1131 sistemas.
- As ordens 22, 38 e 62 (p = 11, 19, 31) já eram conhecidas: não estão entre as ordens em aberto de [Feng e Chang (2011)](https://doi.org/10.1002/jcd.20264), Teorema 4.6.
- A ordem 4p sai da ordem 2p pela construção do dobro de C. J. Cho (*On cyclic Steiner quadruple systems*, Ars Combin. 10 (1980) 123–130), que vale porque 2p ≡ 2 ou 10 (mod 12).

Para os primos p ≡ 1 (mod 4), [H. Liu e T. Feng (2026)](https://arxiv.org/abs/2610.25951) provam que existe SQS(2p) cíclico para todo p. Na Seção 7 eles observam que a existência de SQS(2p) e SQS(4p) cíclicos não está resolvida para todos os primos p ≡ 7 ou 11 (mod 12). São exatamente os primos p ≡ 3 (mod 4) tratados aqui.

## Como os sistemas são montados

Escreva os pontos como Z<sub>2p</sub> = Z<sub>2</sub> × Z<sub>p</sub>, com as duas metades (0, x) e (1, x).

1. Os trios com pontos nas duas metades são cobertos pelos blocos {(0,0), (0,i+j), (1,i), (1,j)} para 1 ≤ i < j ≤ (p−1)/2 e {(0,0), (1,0), (1,b), (1,−b)}, menos numa janela pequena em volta do 0.
2. Os trios dentro de uma metade, a menos de translação e sinal, são os vértices do grafo de Köhler K<sub>p</sub>. Dois vértices se ligam quando um paralelogramo {0, a, b, a+b} contém os dois triângulos. Um emparelhamento perfeito de K<sub>p</sub> dá os blocos {0, a, b, a+b} que cobrem esses trios.
3. Quando p ≡ 3 (mod 4), K<sub>p</sub> tem um número ímpar de vértices, e então não tem emparelhamento perfeito. Um remendo fixo de 25 blocos, o mesmo para todo p e listado no programa, troca os blocos da janela e cobre exatamente 7 vértices de K<sub>p</sub>. Assim o número de vértices que sobra fica par.

Então **existe SQS(2p) cíclico sempre que K<sub>p</sub> sem esses 7 vértices tem emparelhamento perfeito.** O programa acha o emparelhamento (Karp–Sipser e depois o algoritmo das flores de Edmonds), escreve todos os blocos-base e confere o sistema inteiro. Para p = 19 e p = 31 sobram 2 vértices; para todos os outros primos do intervalo o emparelhamento é perfeito.

## Como é conferido

Cada sistema é conferido duas vezes, por partes diferentes do código:

- (A) cada órbita de trios de Z<sub>2p</sub> é coberta exatamente uma vez;
- (B) os blocos que passam pelo 0 formam um sistema triplo de Steiner nos outros 2p − 1 pontos. Para um sistema cíclico, isso é o mesmo que ser um sistema quádruplo de Steiner.

As duas conferências recusam um sistema com um único ponto trocado (`csq2p 43 83 1 0 - 1` faz esse teste). Os sistemas de ordem até 600 estão em [`systems/`](systems/), um bloco-base por linha, e passam também no conferidor do repositório principal, [`check_cyclic.py`](../check_cyclic.py).

```
gcc -O2 -o csq2p csq2p.c
./csq2p 19 300 1 0 systems      # monta, confere e grava os sistemas para p até 300
./csq2p 10001 20000 1 0         # monta e confere, sem gravar
```

Cada linha da saída dá p, 2p, o número de blocos-base, os vértices que ficam fora do emparelhamento (0 = emparelhamento perfeito), as conferências A e B (1 = passou) e o tempo em segundos.

## O que ainda falta

Uma prova de que K<sub>p</sub> sem esses 7 vértices tem emparelhamento perfeito para todo primo p ≡ 3 (mod 4), p ≥ 23, p ≠ 31, resolveria os SQS(2p) e SQS(4p) cíclicos para todos os primos. A conta acima confirma isso até 20 000.

## Autoria

**Autoria:** Henrique Balieiro, que iniciou e conduziu o projeto.

**Uso de IA:** desenvolvido com o Claude (Anthropic), sob a direção de quem assina.
