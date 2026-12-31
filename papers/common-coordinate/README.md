# Must seven sheets share a coordinate?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Consider the three deck graphs on the square of a cyclic cubic fourfold. Require the special fibre to be exactly $4\Gamma_0+2\Gamma_1+\Gamma_2$ as a cycle. The two sets of projective coordinates can vary independently and finite ramification is allowed.

[Theorem 1](paper.pdf#page=2) concerns a geometrically integral generic correspondence. On its normalisation the two hyperplane bundles agree. After identification the two systems of six sections have the following possibilities.

| Dimension of their sum | Common sections | Genus above a general line |
| --- | --- | --- |
| 8 | 4 | No bound from the wedge calculation |
| 9 | 3 | No bound from the wedge calculation |
| 10 | 2 | No bound from the wedge calculation |
| 11 | 1 | At most one |

The common section can be scaled to specialise to a linear form in the five coordinates fixed by the deck group. Its relation to the two exterior coordinates on the three-index slices is open.

[Theorem 3](paper.pdf#page=17) concerns effective cycles with integral coefficients on those slices. For each of three cone sections the support must link all 27 pairs of corresponding planes. On the nonconstant arcs of [the preceding paper](../positive-graphs/paper.pdf#page=3), [Proposition 5](paper.pdf#page=21) forces an irreducible threefold over each pair of cones with special weights $w_0>w_1+w_2\ge1$. The degree over either cone is at least three. This leaves the existence of the required correspondence open.

## How to read the paper

- [Pages 3–5](paper.pdf#page=3) pull back general lines. An infinite-order difference of the bundles would leave only genus one or two.
- [Pages 6–10](paper.pdf#page=6) vary the marked ramification points of a map to an elliptic curve and recover a family of hyperplane sections. The second cubic equation then forces torsion.
- [Page 11](paper.pdf#page=11) uses the reduced central support to trivialise the remaining torsion.
- [Pages 12–16](paper.pdf#page=12) extend a finite algebra under the assumption of twelve independent sections. Specialising the rulings of its scroll gives incompatible self-intersections, $-43$ and $-133$.
- [Pages 17–20](paper.pdf#page=17) compare 27 planes with a cut of degree 21, bound the residual weights and pass to cubic surfaces.
- [Pages 21–22](paper.pdf#page=21) use five tritangent planes to exclude a component specialising to copies of a single graph.
- [Page 23](paper.pdf#page=23) gives the underlying module when there is just one common section and the line cover has genus one.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The program uses the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import frame, mixed, planes, residuals, scroll

assert scroll() == (-43, -133)
assert planes() == (3, -1, 9, 21)
assert frame()
assert (len(residuals()), len(mixed())) == (10, 7)
```

The seven triples are residual weights after removing the common components with their multiplicities in the first cut. They pass necessary tests. The program checks the arithmetic and finite configurations. The proofs of the geometric assertions require separate review.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
