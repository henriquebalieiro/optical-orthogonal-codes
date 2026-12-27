# The proofs in Lean

[Português abaixo](#as-provas-em-lean)

Four things are proved here with [Lean 4](https://lean-lang.org), with nothing beyond Lean itself:

- [`Ooc/Bound.lean`](Ooc/Bound.lean): an (n, 4, 2) optical orthogonal code `C` has `12 * |C| ≤ (n - 1) * ⌊(n - 2) / 2⌋`, for every `n`;
- `Ooc/Code….lean`: for each length listed there, a code that reaches this limit, so it is as large as possible;
- `Ooc/Sqs….lean`: for each order listed there, a cyclic Steiner quadruple system. Any three points lie in exactly one block, and the mirror image of every block is a block. Each system also gives a code that reaches the limit;
- `Ooc/Csqs….lean`: for each order listed there, a cyclic Steiner quadruple system, without the mirror condition. Some of its words are their own shift by n/2, so they give only n/2 blocks.

The definitions to read are `IsCode`, at the top of [`Ooc/Bound.lean`](Ooc/Bound.lean), `IsSQS`, at the top of [`Ooc/Sqs.lean`](Ooc/Sqs.lean), and `IsCSQS`, at the top of [`Ooc/Csqs.lean`](Ooc/Csqs.lean).

To check everything, install Lean with [elan](https://github.com/leanprover/elan) and run, in this folder:

```
lake build
```

It takes a few minutes. The theorems depend only on the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`); `#print axioms Ooc.sqs154` shows them.

---

# As provas em Lean

Quatro coisas estão provadas aqui com o [Lean 4](https://lean-lang.org), sem nada além do próprio Lean:

- [`Ooc/Bound.lean`](Ooc/Bound.lean): um código óptico ortogonal (n, 4, 2) `C` tem `12 * |C| ≤ (n - 1) * ⌊(n - 2) / 2⌋`, para todo `n`;
- `Ooc/Code….lean`: para cada comprimento da lista, um código que chega a esse limite, ou seja, o maior possível;
- `Ooc/Sqs….lean`: para cada ordem da lista, um sistema cíclico de quádruplas de Steiner. Três pontos quaisquer estão em exatamente um bloco, e a imagem de cada bloco no espelho é um bloco. Cada sistema também dá um código que chega ao limite;
- `Ooc/Csqs….lean`: para cada ordem da lista, um sistema cíclico de quádruplas de Steiner, sem a condição do espelho. Algumas das suas palavras são o próprio deslocamento por n/2, então dão só n/2 blocos.

As definições que importa ler são `IsCode`, no começo de [`Ooc/Bound.lean`](Ooc/Bound.lean), `IsSQS`, no começo de [`Ooc/Sqs.lean`](Ooc/Sqs.lean), e `IsCSQS`, no começo de [`Ooc/Csqs.lean`](Ooc/Csqs.lean).

Para conferir tudo, instale o Lean pelo [elan](https://github.com/leanprover/elan) e rode, nesta pasta:

```
lake build
```

Leva alguns minutos. Os teoremas dependem só dos três axiomas padrão do Lean (`propext`, `Classical.choice`, `Quot.sound`); `#print axioms Ooc.sqs154` mostra isso.
