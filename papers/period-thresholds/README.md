# How many periods detect a correspondence?

**Kernel R · 27 December 2026 · Expanded preprint for independent review**

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Surface calculation](surface.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Checks](check.py) · [Recorded output](checks.txt)

This is the expanded version of [When do twenty periods force the rest?](../twenty-periods/paper.pdf). It includes the surface calculation and the limiting amplification estimate. The earlier note remains available for readers interested only in the surface of lines.

## Main question

A cyclic cover has a generator and an averaging projector. Which one survives a deformation? For the sextic surfaces in Theorem 2, the graph of the generator ceases to be Hodge in six extra directions where the projector still has a relative algebraic representative. The number of period rows needed to detect the projector is 42 out of 84, for one suitable integral basis.

A row is the list of integrals of a frame of forms over **one** cycle. All the rows must annihilate the same subspace of forms. The threshold is optimal for the stated fixed-row test. The tests are local on marked deformation spaces except for the comparison of K3 periods.

## Guide to the results

| Pages | Result | What to check first |
| --- | --- | --- |
| 2–4 | A rank criterion for one or more moving forms | The pivot elimination and the distinction between equality of analytic germs and equality of their underlying sets |
| 5–9 | Hypersurfaces covering a weighted hypersurface with trivial canonical bundle | The cancellation in (3), the target variations on page 8 and the relative Chow projector |
| 10 | Twenty of 21 comparisons for polarised K3 surfaces | The positivity argument for an omitted isotropic direction and the use of Buskin's theorem for rational isometries |
| 11–14 | Branched and unramified double covers of curves | The general pencil on page 12 and the reduction from arbitrary real rows to odd rows on page 14 |
| 14–16 | The original twenty-period test | The two simultaneous independence conditions and the large limiting amplification for one family of bases |
| 17–22 | Proof of the surface calculation | The contraction in Appendix C, the branch relation (A5) and the dual number argument in Appendix E |
| 23–24 | Scope, verification, references and research roles | The separate inputs from prior work |

In the curve case a dimension bound can cease to be sharp. For an unramified double cover with quotient genus seven, the example in Theorem 5 needs all twelve rows. Arbitrarily close covers need only nine. The gap grows with genus.

## Reproduce the checks

Use Python 3.10 or later with only its standard library. Run from this directory.

```sh
python3 -m doctest *.py
python3 check.py | diff -u checks.txt -
sh build.sh
```

The Python commands produce no output on success. The build runs two pdfLaTeX passes with shell escape disabled. It requires TeX Live with mathpazo, helvet, lm, microtype and the standard LaTeX extra packages.

- [Projectors](projector_checks.py) compares a graded character calculation with direct reductions and the fixed point count in 29 cases through dimension twelve.
- [Sextics and K3 lattices](geometry_checks.py) computes Jacobian relations for four sextics, including three deformations away from the cyclic equation. It tests recovery of each missing coordinate on 64 model lattices using an exact complex period vector.
- [Curves](curve_checks.py) computes 4,153 prefix ranks in 924 binary models and 294 ranks in 21 elliptic examples. The binary calculations test the linear algebra of the pencil construction. No assertion is made that every split model occurs for a given curve.
- [Surface of lines](line_checks.py) and [conditioning](conditioning.py) repeat the quotient-algebra, leading-minor and interpolation calculations of the first note.

The code uses exact integer and rational operations. It does not evaluate periods of a specific geometric fibre, exhibit the optimal basis for any individual cubic, or verify the geometric arguments formally.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and proposed generalising the twenty-period test. ChatGPT (OpenAI) developed the proposed mathematics, examined sources, drafted the paper and ran the checks. Independent mathematical review is pending. No claim of priority is made.
