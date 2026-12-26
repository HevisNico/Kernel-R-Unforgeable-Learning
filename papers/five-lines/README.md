# Can five lines force a map?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 31 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Mark a line on each of two smooth complex cubic fourfolds. On each side take the surface of lines meeting the mark. Suppose an integral correspondence between the surfaces carries a nonzero part of the primitive second cohomology of the varieties of lines. How small can the two projection degrees be?

[Theorem 1](paper.pdf#page=2) gives an argument that both degrees are at least five. Each cubic is very general. They may coincide, and the two marks must be very general in the product after fixing the cubics. At first degree five we recover a dominant rational map between the varieties of lines. Conversely, for a general line on the first marked surface take the five lines meeting both its image and the second mark. This gives the required correspondence. The two residual involutions account for the choices.

[Theorem 2](paper.pdf#page=3) applies the [trace criterion](../trace-core/paper.pdf#page=16) to the [period graph of multiplier seven](../two-curves/paper.pdf#page=14). At a very general point the transported class is rationally algebraic if and only if a surface in this fixed product passes the intersection test (10). The test works in every degree. At first degree five the other degree must be at least 83. [Proposition 14](paper.pdf#page=28) shows that equality would force a map of degree 49 with primitive action $-S$ and a Lagrangian surface among the images of the centres on the source.

## How to read the paper

- [Pages 4–7](paper.pdf#page=4) differentiate the four invariant two-forms on the nodal quintic. Moving one mark while keeping the cubic fixed suffices to exclude these forms from the image of the other surface.
- [Pages 8–9](paper.pdf#page=8) locate the remaining tensor in the integral lattice. Subtract the two extreme degrees and the divisor contribution from the self-intersection. The result is $616k^2$ for an integer $k$.
- [Pages 10–14](paper.pdf#page=10) move the first mark and keep the second surface fixed. The fifth two-form forces the configurations to move in at least four dimensions. When there are at most five points, the relations from the other forms force five collinear points.
- [Pages 15–16](paper.pdf#page=15) recover a line on a smooth cubic surface from the five choices of components. [Pages 17–21](paper.pdf#page=17) remove the dependence on the first mark, including a possible finite cover, and prove the converse.
- [Pages 22–24](paper.pdf#page=22) count the second degree on the graph of the map and bound it at seven. [Pages 25–28](paper.pdf#page=25) use the exceptional divisors of a resolution and the classification of primitive rational curves to exclude one of the two numerical possibilities at the bound.
- [Page 29](paper.pdf#page=29) gives examples of degrees $(5,5)$ and $(5,56)$ on a single cubic, using the identity and the rational map of Voisin respectively.

The existence of a surface passing the test at a very general point of the graph of multiplier seven remains open. Higher degrees need separate analysis.

## Reproduction

From this directory with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import variation, surface, centres

assert variation() == (40, 44, 68)
assert surface() == (16, 5, 32)
assert centres()[0] == (83, -1, 11, 43, 3456)
```

## What the tests measure

The first calculation checks two derivatives and computes three ranks over the field of 101 elements. The second runs over all 27 possible marks on a cubic surface and compares the sixteen choices from skew lines with their opposites. The program also checks the exterior square calculation, the bracket, the two middle pairings and the congruence in degree four.

The last calculation keeps both signs before imposing (26). The entries returned by `centres()[0]` are the second degree, the signed coefficient of $S$, the coefficient on the Plücker class, the coefficient on the tautological second Chern class and the middle intersection number. These are necessary data. The geometric arguments and realisation of the remaining data are outside the scope of the program.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
