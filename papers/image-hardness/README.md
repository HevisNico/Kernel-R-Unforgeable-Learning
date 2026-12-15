# The image of a random group-product map: modular lower bounds, NC¹-hardness and an erased bit

A self-contained paper, with full proofs, of the hardness side of
[`HOST-MAP.md`](../../learning-manufacture/last-gate/HOST-MAP.md) (§1.12, §1.13, §3.3″, §3.3‴ and
§3.6): membership in the image of the group-product map F_H on random simple 4-regular hosts.
For every finite group, word programs of length n^{0.193−o(1)} project into the image. For A₅ this
gives AC⁰[p] lower bounds at every prime p, for membership and for average-case inversion, and
NC¹-hardness under projections. One bit of one erased output is then studied: membership circuits
predict it with error e^{−Ω(n)}, a predictor with small error computes every function with a short
A₅ program, and on explicit designed hosts the bit on unique completions has polynomial-size
circuits iff NP ⊆ P/poly. No lower bound against NC¹, TC⁰ or P/poly is claimed.

- [`main.pdf`](main.pdf): the paper.
- [`main.tex`](main.tex): the source. To build it, run `pdflatex main.tex` three times; the
  bibliography is inline.

The companion paper is [`../quadratic-tests`](../quadratic-tests). The local lemmas and the
gadgets are checked in Lean (`learning-manufacture/lean/`, see Section 11.3 of the paper). The
host-level arguments are on paper.

## Version notes

This paper supersedes the [earlier draft](../../archive/PAPER-erased-bit.md). It corrects two points.

- **Proposition P (§7.2).** For $A_5$, the corrected constant is
  $c_2 = 1/(1.5 \cdot 92^2) \approx 7.876 \times 10^{-5}$.
  With high probability over a random simple 4-regular host, at most a fraction
  $e^{-c_2 n/2}$ of inputs have a collision or quasi-collision partner.
- **Two worlds (§8.4).** The two assignments agree on every visible output.
  Their root outputs are the identity and the cycle $(0\,4\,2)$ in the paper’s convention.
  These give bit values 0 and 1, respectively. Distinct root outputs alone would
  leave open whether the bit changes.

Theorem A gives AC⁰[p] bounds for exact image membership (§6) and average-case inversion (§7.4).
The remark at the end of §8.4 summarises a separate bound for predicting an erased bit.
For its proof, see [HOST-MAP.md](../../learning-manufacture/last-gate/HOST-MAP.md), §3.6, Theorem E2⁺.

## Related research notes

[Sixteen prefixes and one safe deletion](../../learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md)
uses the forced-variable construction to study a uniform choice of a two-gate trace.
The note gives a condition equivalent to deterministic polynomial-time SAT and
explains why the existence of a separating readout alone leaves the choice open.

[Choosing a dependence from public clauses](../../learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/public-choice.md)
recovers the unique live prefix for a family of paired flow constraints in a specified
variable order. It also gives an encoding that defeats the same local extraction rules.
