# One cut in a regular host

**Kernel R · 23 December 2026 · Research note for independent review**

[Paper, 13 pages](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Expected output](checks.txt) · [Earlier work](priority.md) · [Search record](search-log.md)

Can one fixed partition of the equations in a regular group system represent two arbitrary disjoint sets given by Boolean verifiers? This note proposes a construction answering the encoding question in [Formula rungs, Section 12](../../learning-manufacture/last-gate/FORMULA-RUNGS.md#12-open).

## The result

- [Theorem 1](paper.pdf#page=3) gives a literal projection with linear overhead into a simple 3-uniform, 4-regular $A_5$ host. The two verifiers keep their witnesses private. The host, targets and partition are independent of the input. Its incidence graph can be an edge expander, and deleting one equation restores consistency.
- [Corollary 2](paper.pdf#page=7) shows on paper that these restrictions preserve the existence question in [Spine.lean](../../learning-manufacture/lean/Spine.lean). It is equivalent to the existence of disjoint $\mathrm{NP/poly}$ languages with no $\mathrm{P/poly}$ separator. Advice for the two verifiers matters here.
- [Lemma 3 and Proposition 4](paper.pdf#page=8) treat **all** promised port states. Duplicating a deterministic circuit with opposite output requirements gives an upper bound on the full separator through a local derivation. The circuit uses the split read from the port state.
- [Corollary 5](paper.pdf#page=11) combines linear exact degree over every field, linear real threshold degree, a near-cubic De Morgan formula lower bound and linear binary circuit size on one explicit family.
- [Proposition 6](paper.pdf#page=12) changes only the target of one equation. On precisely the same incidence graph, the second system admits a separator depending on a bounded number of ports. Both systems are inconsistent, and deleting that same line repairs both.

## Interpretation

The separator must accept packing unions and reject their complements. Its values elsewhere are free. The earlier deterministic circuit used to define one restriction plays a second role in the upper bound. Equality of corresponding wires has a short local proof of inconsistency, giving a small separator beyond the displayed restriction.

The size parameter $N$ counts ports and is proportional to the number of equations. The expansion statement concerns the undirected incidence graph. The construction permits short cycles and does not guarantee unique-neighbour expansion. The lower bound for formulas is inherited from Andreev's function through the projection. No superpolynomial circuit lower bound, random-host theorem or solution of Conjecture B is claimed.

## Reproduce

With Python 3.10 or later and TeX Live, run the following in this directory.

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The script checks the finite group identities, all 64 pairs of Boolean triples, a concrete regularized host for two opposite one-bit tests, the terminal displays and the witnesses after deleting the distinguished line. It enumerates local patterns over a three-element alphabet and a separate small full promise. The small interpolation example has two lines on the same variables. It tests the inference rule independently of the regularization theorem.

The construction uses large absolute constants. The finite checks do not establish the asymptotic statements. No new Lean proof is claimed. Nicolas Breuillaud coordinates Kernel R and proposed studying designed hosts. ChatGPT (OpenAI) developed the arguments, wrote the paper and ran the checks. Independent review is pending.
