# FischPoly and the last negation

**Research note for review · 15 December 2026**

[Original note](fischpoly.pdf) · [LaTeX source](fischpoly.tex) · [Finite checks](check_fischpoly.py)

[Deterministic reductions for prime-field POLY](orbits.pdf) · [Supplement source](orbits.tex) · [Orbit checks](check_orbits.py)

For $n=2^m-1$, can the superpolynomial size bound in
[FischGap](../../../lean/notes/FischGap.md) survive one more NOT gate?
The size bound at $m-1$ NOT gates remains open. This note proposes a converse for a
specific subfamily, a constraint on the NOT outputs of small circuits and a restriction
to a single weight layer. Both papers await independent mathematical review.

## Follow-up · Can we construct the matrices deterministically?

The [supplement](orbits.pdf) proposes a deterministic polynomial-time reduction from
Circuit SAT to prime-field POLY. It aims to preserve the **exact number of satisfying
assignments** while keeping exactly $(p+3)/4$ entries in every row. It selects a
different sequence of primes satisfying the hypotheses of `fisch_poly_sharp`.
The original least-prime subsequence still uses the nonuniform argument below.

The construction assigns each variable an orbit of linear factors. Odd multiplicities
encode signed occurrences modulo three. At a root, a nonzero fourth-power test
prevents splitting a repeated factor. Two binary rank conditions force one choice
per orbit and determine the remaining auxiliary factors.

Start with **Sections 4–5 of the supplement**. Check that the same auxiliary factors
can satisfy both the root and control equations without changing any clause.
Sections 3–5 work through an example over $\mathbb F_{65\,521}$. Section 6 handles
extra symbols in the lists. Section 7 explains the deterministic prime search.
The fixed-rate variant in Section 8 allows arbitrary list sizes.

If correct, the reduction would establish NP-completeness for the selected language.
The size question at $m-1$ NOT gates still requires a general circuit lower bound.

## Reviewing the original note

**Lemma 3 on page 3** connects the three arguments. Given a product $P$ of distinct
irreducible factors, each row admits only values $y$ for which $y$ and $y+P(x)$
are squares. The proposed degree bound forces any accepted polynomial $f$ to satisfy

$$
f=A^2,\qquad f+P=C^2,\qquad (C+A)(C-A)=P.
$$

A partition of the factors then encodes an assignment. The anchor must eliminate
scalar ambiguity, and the column map must distinguish all possible integer indices,
including those with negative coefficients. These are the two soundness checks to
make before using the projection.

| Sections | Proposed result | Point to check |
| --- | --- | --- |
| 2–5 | On an explicit subsequence, a superpolynomial size lower bound at $m-1$ NOTs would be equivalent to $\mathsf{NP}\nsubseteq\mathsf{P/poly}$. | Choose the factors independently of the verifier input at a fixed length. The circuit reduction uses nonuniform constants. |
| 6–7 | Every polynomial-size circuit for this family must eventually change its NOT vector at least $n^{3/4}/(\log_2 n)^8$ times on one increasing chain of rejected inputs above the cutoff. | Check the signed indices in the OR projection and the comparison circuit on each fresh block. |
| 8 | The proposed equivalence also holds for monotone circuits required to decide POLY only on matrices with exactly $\lceil p/4\rceil$ ones in every row. | Bound the number of exceptions separately for each square test after filling the rows. |

Parity leaves $2^{m-2}+1$ possible states on the subcube with every padding bit set
to one. The chain bound falls short of that budget. Section 7 explains why counting
one drop per disjoint copy cannot close the gap.

## Reproduce the checks

From the repository root, run

~~~sh
cd learning-manufacture/last-gate/research-notes/2026-12-15-fischpoly
python3 check_fischpoly.py
python3 check_orbits.py
~~~

Use Python 3.10 or later with assertions enabled. Both scripts use the standard library.
The original checker uses fixed random seeds. It checks all 531,441 candidate interpolations in a small
example, compares the 36 monomials of a four-copy OR, and tests both odd prime
residue classes modulo four for the equal-row-weight construction. It also checks
5,526,528 circuit evaluations, 746,496 comparable input pairs and two parameter
choices. The last line should read **All finite checks passed.**

The orbit checker tests two matrices over $\mathbb F_{65\,521}$. It verifies the
character-sum margins, then enumerates all 49,152 and 73,728 normalized divisors
respectively, including every possible split of a repeated factor. It finds one
polynomial witness and zero witnesses. It also checks the fixed-rate padding, an
OR gate at orbit size nine and the selected parameters $m=52$, $p=43{,}046{,}749$,
$t=273$. The last two examples check factors and assignments without materializing
the full matrices. The last line should read **All orbit checks passed.**

To rebuild both PDFs in the same directory, run each command twice with
XeLaTeX, Noto Serif, Open Sans and Latin Modern Math installed.

~~~sh
xelatex -halt-on-error -interaction=nonstopmode fischpoly.tex
xelatex -halt-on-error -interaction=nonstopmode orbits.tex
~~~

## Relation to the Lean results

The note uses the existing lower bounds in
[FischPoly.lean](../../../lean/FischPoly.lean) and [MonoPoly.lean](../../../lean/MonoPoly.lean).
The proposed extensions have no Lean formalization. The finite checks test examples
and leave the general proofs for review. See also [Proposition C in the last-gate
notes](../../README.md) and [the slice and band arguments](../../TOPDOWN.md).
