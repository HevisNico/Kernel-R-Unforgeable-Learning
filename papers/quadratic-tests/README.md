# Random group-product local functions fool quadratic tests

A self-contained paper, with full proofs, of Proposition 3.2‴D of
[`HOST-MAP.md`](../../learning-manufacture/last-gate/HOST-MAP.md): on random 4-regular hosts, the
group-product map F_H fools every test of degree at most two over F_p, with error exp(−Ω(n)),
whenever p does not divide |G^ab|. When p divides |G^ab|, a linear test distinguishes.

- [`main.pdf`](main.pdf): the paper.
- [`main.tex`](main.tex): the source. To build it, run `pdflatex main.tex` three times; the
  bibliography is inline.

The local lemmas of Section 3 are checked in Lean (`learning-manufacture/lean/`, see Section 10.4
of the paper). The host-level arguments are on paper.

[Quadratic tests of random local functions](../boolean-quadratic-tests/README.md)
treats independently sampled rows. It gives a Boolean criterion, derives the
leading term of the mean distinguishing gap and recovers the group criterion
for this sampling model.
