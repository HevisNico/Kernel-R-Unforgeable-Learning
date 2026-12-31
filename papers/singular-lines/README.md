# Can the reduced correspondence move?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 31 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Let $\Gamma$ be the reduced correspondence of multiplier seven from [Can two elliptic curves give seven?](../two-curves/paper.pdf#page=2) on the variety of lines of a very general cyclic cubic fourfold. Vary the two cubics in identical marked local slices.

[Theorem 1](paper.pdf#page=2) gives the following comparison of germs.

| Condition | Locus of pairs | Dimension |
| --- | --- | --- |
| The transported class has type $(4,4)$ | The graph $L_1=(3+\tau^*)L_2$ | 20 |
| A flat embedded family starts at the reduced subscheme $\Gamma$ | The cyclic diagonal | 10 |

The second row describes the image as a set. It includes arcs of arbitrarily high contact with the cyclic family. No product parametrisation or family of marked Jacobians is assumed on the other fibres.

## How to read the paper

- [Pages 3–9](paper.pdf#page=3) start with a line of the second type on the branch cubic threefold. One projection of the correspondence contracts a cuspidal cubic. The recovery argument checks every point of this compact curve, including the finitely many places where the projected lines meet.
- [Pages 10–13](paper.pdf#page=10) test all infinitesimal involutive motions of nonpositive weight shift on a transverse cone. The first equation leaves one extra primitive. Differentiating weight-ten relations excludes it.
- [Pages 14–18](paper.pdf#page=14) pass to all orders. A Hamiltonian vector field preserves a section of singular points in a weighted chart. The normalisation of the resulting component gives a lift of a projective line with a marked critical point.
- [Pages 19–24](paper.pdf#page=19) transfer the obstruction across a triangle. On each line $L$ of the second type, the normal quadric must restrict to a polar of the cubic. Together these conditions put the quadric in the Jacobian ideal.
- [Pages 25–26](paper.pdf#page=25) locate a necessary defect in a flat limit with the same fundamental cycle if the pair leaves the cyclic diagonal. The extra structure must reach an entire surface of pairs where both generators are cusps.
- [Pages 27–28](paper.pdf#page=27) compare functions and motions on the transverse cone with those on its complement of the vertex. Five independent functions are missing in the graded coordinate ring, one in each weight from three to seven.
- [Pages 29–30](paper.pdf#page=29) bound the generic length of the extra structure when it is supported on that surface near its general point. It is at most five, and at least two if the punctured first-order motion has a nonzero component of shift $-4$. The case of a defect along the full singular divisor is separate.

[Corollary 9](paper.pdf#page=25) gives a necessary support condition. A limit with embedded structure on this surface is still open. The argument does not decide effectivity or algebraicity for other representatives of the flat class. The degree question in [When does one rotation suffice?](../one-rotation/paper.pdf#page=22) remains open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import identities, graded, obstruction, puncture, sections

assert identities()
assert graded()[-1] == (5, 6, 4, 6, 8)
assert obstruction() == (11, 6, 18)
assert obstruction(11) == (12, 6, 19)
assert puncture() == [0, 0, 1, 1, 1, 1, 1, 0, 0, 0]
assert sections() == (6, 2)
```

## What the tests measure

The endomorphism formulas and the derivative of the weight-one primitive are checked in $\mathbf Z[\omega]$. After clearing denominators the degrees are at most seven and the code evaluates at eight distinct integers.

For the ranks, the code reduces at $1009$ with $\omega=374$. It evaluates on 64 points of the elliptic curve with nonzero coordinates and denominators. These points lift. The resulting nonzero minors give lower bounds in characteristic zero. In (6) the program computes the rank of the entire block. The independent upper bound for the first restriction map uses a first derivative at a cusp. The proof does not lift a kernel found in positive characteristic. The same test in weight eleven gives the second independent class used in Theorem 12.

The other checks give the two linear ranks on page 22, count the inversions on page 23 and test the six residue classes in the recurrence on page 28. The arguments about the full germ, the passage to all orders and the marked curves are manuscript arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
