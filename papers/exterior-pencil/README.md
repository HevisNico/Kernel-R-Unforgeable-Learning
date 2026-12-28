# Can the exterior pencil move?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

On the square of a cyclic cubic fourfold let $\Gamma_j$ be the graphs of the three deck rotations. The two equations vary along the [specified three-index arcs](../last-four/paper.pdf#page=10) at Fermat. The exterior coordinates of the two points in the product are independent at the outset.

[Theorem 1](paper.pdf#page=2) gives an obstruction to an effective lift with integral coefficients and either of the following exact special cycles, after any finite ramification.

$$
4\Gamma_0+2\Gamma_1+\Gamma_2,\qquad 3\Gamma_0+\Gamma_1.
$$

The result covers the direction $x_1x_2+2x_0x_2+3x_0x_1$ and a nonempty Zariski open set of directions. It uses the proposed [hyperplane bundle theorem](../common-coordinate/paper.pdf#page=2) and the [sixfold calculation](../positive-graphs/paper.pdf#page=17). The proof permits reducible cycles.

The exact special fibre matters. The [signed Chow lifts](../last-four/paper.pdf#page=3) and [larger effective lifts](../positive-graphs/paper.pdf#page=2) remain available. Existence for a different representative of the same Chow class is open.

## How to read the paper

- [Pages 3–5](paper.pdf#page=3) isolate a component of degree four or seven and identify its two hyperplane bundles.
- [Pages 6–11](paper.pdf#page=6) show that equality of even one pair of corresponding cone sections would produce a cycle on a cubic sixfold. The possible loss of degree is a multiple of three. A rank calculation excludes degrees one and four and forces the exact specialisation in degree seven.
- [Pages 12–14](paper.pdf#page=12) cut a divisor above each cone and project to two cubic surfaces. The involutions of two double covers exclude degree two.
- [Pages 15–21](paper.pdf#page=15) exclude surface correspondences with weights two and one. The determinant of the trace-free bundle, the conic pencils and seven tritangent planes give the bound of four.
- [Pages 22–23](paper.pdf#page=22) use $4+3>6$ to keep one prime surface in each cut and $4+4>7$ to identify the three surfaces. The two exterior pencils must agree. This contradicts the computation at the paired vertex.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The program uses the standard library and imports [the sixfold calculation](../positive-graphs/rank.py) from the adjacent paper. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import weights, degrees, lines, planes, sixfold

assert weights() == ((3, 1, 0), (4, 2, 1))
assert degrees() == ((4, 1), (7, 4, 1))
assert lines() == (27, 9, 10, 16)
assert planes() == (27, 36, 6)
assert sixfold() == (6, 14, 26, 40, 62, 84, 112)
```

The finite calculations check all 36 choices of seven planes over the field of seven elements. The hand argument on page 21 works in characteristic zero. The program does not certify the geometric proof.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
