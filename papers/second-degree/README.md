# Can the second degree be 83?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 29 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Suppose an integral correspondence on the two [marked surfaces](../five-lines/paper.pdf#page=2) has nonzero primitive action and first degree five. At a very general point of the period graph of multiplier seven, with independent very general marks, the previous lower bound for its second degree was 83. [Theorem 1](paper.pdf#page=2) gives an argument raising the bound to 131.

At 83 the map recovered from five lines would need a Lagrangian surface among the images of the centres. Compare the tangent bundles on a resolution. The second Chern class gives a sum of local lengths with nonnegative weights. The weight of every Lagrangian surface is zero. At 83 the other centres cannot supply the required sum.

[Theorem 2](paper.pdf#page=3) applies to any dominant rational map between the varieties of lines of two very general cubic fourfolds. The two cubics may coincide. For Plücker coefficient $u$ and primitive multiplier $m$ it gives $u^2\ge16m-15$. The identity and the self-map of Voisin attain equality. At multiplier seven the stronger estimate in [Corollary 14](paper.pdf#page=25) gives $u\ge19$.

## How to read the paper

- [Pages 4–5](paper.pdf#page=4) compare the square of a divisor with the second Chern class of the tangent bundle. The coefficient of the latter comes from the colength of a direct image and the length of a higher direct image.
- [Pages 6–9](paper.pdf#page=6) compute on the whole exceptional tree. Filter the cokernel of the differential by two divisors. The smallest degree of a summand on a moving exceptional line is read from the zeros of its differential.
- [Pages 10–16](paper.pdf#page=10) bound those zeros using the Plücker span of the image and a count with two stationary points, including a point of order two. [Page 17](paper.pdf#page=17) adds the bounds with the multiplicities of paths in the resolution.
- [Pages 18–20](paper.pdf#page=18) use the family of primitive rational curves to separate the case of an image cubic, including covers. The second degree is at least 131. Two signs are still possible at this stage.
- [Pages 21–24](paper.pdf#page=21) treat a single stationary point on a sextic. The swept surface lies in a hyperplane. Its equation there leads to three counts, for quadrics of ranks five, four and three.
- [Pages 25–26](paper.pdf#page=25) exclude the negative sign at 131 and force a divisor on the target covered by rational curves of degree nine. The map would have degree 49, primitive action $S$ and Plücker coefficient 19.
- [Page 27](paper.pdf#page=27) recovers the six-dimensional linear series of the general curve from four jet conditions. Its arithmetic genus is four. The local frames, to the orders indicated there, are part of the input.

Existence at 131 remains open. The bound assumes first degree five. The [intersection criterion](../five-lines/paper.pdf#page=8) for the presence of the primitive tensor is available without the degree assumption.

## Reproduction

From this directory with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import restrictions, bounds, equality

assert restrictions() == (29, 29, 36, 34, 34)
assert bounds(7) == (90, 60, 17, 19)
assert equality() == [(16, 6, 0), (7, 10, 0), (3, 10, 1)]
```

## What the tests measure

The five ranks concern cubic polynomials on the indicated parametrisations. The program computes them over the rationals and modulo 101. It checks the filtration count on three trees, including a blow-up at the intersection of two exceptional curves. It also checks both coefficients in the two class differences.

The entries of `bounds(7)` are $D,L$ and the successive lower bounds for $u$. The program enumerates all the data satisfying (16) and all the weighted counts at the bound. The triples are the weights $N_2,N_3,N_4$ of page 26. The tests check numerical implications. They do not prove the local or geometric arguments or produce the family of degree nine.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
