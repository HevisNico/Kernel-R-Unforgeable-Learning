# Can four graphs carry seven?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

On the Fermat cubic fourfold $X$, let $\tau$ multiply the last coordinate by a primitive cube root of unity. The correspondence $3\Delta+\Gamma_\tau$ has primitive action $S=3+\tau^*$ of multiplier seven. Its class keeps type $(4,4)$ on a [twenty-dimensional graph of periods](../two-curves/paper.pdf#page=14). Can the cycle itself move over this graph?

[Theorem 1](paper.pdf#page=2) gives a test at a single fibre. Subtract the five ambient components from an effective four-cycle on $X\times X$. Its square $N$ and pairing $R$ with the displayed cycle must satisfy $R^2=154N>0$. For a successful test the cycle must also lie on an irreducible component of the relative Chow space dominating the first slice of cubics. Finding one such cycle in any degree would settle algebraicity of all similarities of types of multiplier seven between transcendental spaces of cubic fourfolds.

[Theorem 2](paper.pdf#page=6) gives six sums of at most four projective automorphism graphs passing the numerical test. None passes the dominance test in the proposed argument. The local image in the pair of slices is the ten-dimensional cyclic diagonal. [Proposition 6](paper.pdf#page=19) recovers the five other parameters of the reduced relative Chow germ as the coordinates of a projection centre.

The result concerns six cycles on the cubic product. The [six graphs in the moduli space construction](../full-seven/paper.pdf#page=19) live on another product. Other representatives, even of the same cohomology class, remain possible.

## How to read the paper

- [Pages 2–5](paper.pdf#page=2) derive the two intersection numbers, use properness to return to the Fermat fibre and transfer an open set to other pairs via rational isometries.
- [Pages 6–9](paper.pdf#page=6) reduce the graph count to twelve diagonal rotations and separate a double diagonal in five cases.
- [Page 10](paper.pdf#page=10) uses the finite rank calculation for three spaces of symmetric tensors.
- [Pages 11–14](paper.pdf#page=11) compare the moments of three points against the fourth. The leading centred residues have coefficients $2/3$ and $-2/9$.
- [Pages 15–18](paper.pdf#page=15) exclude a mixed monomial using the third moment and separate two roots uniformly across the branch divisor.
- [Pages 19–21](paper.pdf#page=19) compare the two remaining outputs in both directions and recover the centre of projection.
- [Page 22](paper.pdf#page=22) treats a fixed Hilbert polynomial and a disc leaving the diagonal. The order bound depends on the polynomial. The [uniform bound in the preceding note](../formal-relation/paper.pdf#page=18) remains open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes with [layout.tex](layout.tex).

```python
from check import graph_sums, bundles, moments, numerical

assert graph_sums() == (22, 12, 6)
assert [row[4] for row in bundles()] == [1029, 5565, 2085]
assert moments() == ("-1", "2", "2/3", "-2/9")
assert numerical() == (234, 154)
```

## What the tests measure

The graph search uses the 22 primitive characters and counts repetitions. For the bundle calculation the program eliminates the two defining relations in each bidegree before measuring the additional rank of the contraction or of the products. The lower bounds on the last two ranks sum to 2,190, the dimension of the source of the contraction. The proof uses the calculation modulo 101. Repeating it modulo 103 and 107 gives the same ranks.

The remaining checks concern the leading scalar coefficients of the moments and two self-intersection numbers. They do not prove the local analytic arguments, the dominance criterion or the existence of a successful component.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
