# Can another cycle carry the same trace?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 29 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [All joins](joins.py)

Keep the primitive class fixed while allowing the entire special support to change. The two results concern the [three-index arcs](../last-four/paper.pdf#page=10) through Fermat. The coefficient groups matter.

| Question | Proposed result |
| --- | --- |
| [Integral multiplicities on the split cubic sixfold](paper.pdf#page=2) | The degree is at least ten, even if only the primitive cohomology class is prescribed. This holds for direction $(1,2,3)$ and on a nonempty Zariski open set, after arbitrary finite ramification. |
| [Rational coefficients on both products and the sixfold](paper.pdf#page=3) | For every nonzero direction and every rational $c\ge31/6$, effective cycles specialise in rational Chow to $A+cN$ on the products and $A_U+c h^3$ on the sixfold. |

On the products of cubic fourfolds and of cubic fivefolds the weights at $c=6$ are $(9,7,6)$. The [earlier construction](../positive-graphs/paper.pdf#page=2) gives $(14,12,11)$ with an explicit multiple. Its bound for one mixed monomial remains better. The new construction does not specify a common denominator or require literal specialisation to the graphs. The smaller Chow class with weights $(4,2,1)$ on the original products remains open.

## How to read the paper

- [Pages 4–8](paper.pdf#page=4) separate two characters of the residue functional on each component. Two images of dimension 19 in a space of dimension 64 meet only at zero. This forces a component spanning the ambient space.
- [Pages 9–16](paper.pdf#page=9) lift the rank tests, subtract each possible join of lines and exclude the last case by coordinate squaring and the residual double point formula.
- [Pages 17–21](paper.pdf#page=17) use the volume polynomial on the product of Fano surfaces. The curve functional on the blow-up prescribes multiplicities at marked pairs of lines.
- [Pages 22–25](paper.pdf#page=22) recover the middle action, use the deck average to obtain equality in rational Chow and compute the multiplicity of each exceptional component.
- [Pages 26–28](paper.pdf#page=26) give the three specialisations and show why changing the line weights alone cannot reach $c=5$ with the sufficient inequality used here.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 joins.py | diff -u ranks.txt -
python3 -m doctest check.py joins.py
sh build.sh
```

The two programs use the standard library and import [the moving equation](../positive-graphs/rank.py) from the adjacent paper. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from fractions import Fraction
from check import contacts, order, squares, tangent, ambient, limit_of_test

flat, cubes = contacts()
assert flat[0] == flat[1] == (0, 4, 4, 4, 8, 8, 12, 16)
assert order(cubes) == 59
assert squares() == (-21, -245, -3, -1)
assert tangent() < 66
assert ambient() == Fraction(31, 6)
assert limit_of_test() == 1782
```

The [first output](checks.txt) includes exact rational bounds for the tangent estimate. The [second](ranks.txt) counts all 729 joins. Both sign choices give the same distribution. The finite checks do not certify the geometric proof.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
