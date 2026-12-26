# When does the last moment raise the rank?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt)

A section of degree seven on a cubic fourfold has 52 nodes. Another section of the same degree on the same fourfold has 108. In each case the earlier evaluation columns have exactly one relation. Does it detect a primitive class on the cubic?

| Section | Nodes | Earlier rank | Final rank | Primitive directions |
| --- | ---: | ---: | ---: | ---: |
| Cubic, section through a plane | 52 | 51 | 52 | 1 |
| Cubic, section through a complete intersection | 108 | 107 | 107 | 0 |
| Three binary blocks, hyperplane | 136 | 132 | 136 | 4 |
| Fermat fourfold, hyperplane | 220 | 220 | 220 | 0 |

## The matrix

On a smooth hypersurface $F=0$ of dimension $2n$ and degree $e$, take a nodal section $G=0$ of degree $d$. At each node $z$ solve $\nabla G(z)=t_z\nabla F(z)$. Use one row per node. In group $j$, for $0\le j\le n$, evaluate all monomials of degree

$$
k_j=(j+1)e+(n-j)d-2n-2
$$

and multiply row $z$ by $t_z^j$. A negative degree contributes no columns. [Theorem 1](paper.pdf#page=2) identifies the increase at the last group with the dimension of the primitive image in the ambient variety. On a fourfold these are algebraic cycle classes.

For the 52 points, two spaces of dimensions 24 and 31 already force a nonzero pairing since $24+31>52$. The excess three bounds the rank of the pairing for one functional. The section gives one direction.

## Reading guide

- [Pages 2–4](paper.pdf#page=2) give the restriction formula, the test outside a known space and the dimension estimate using the earlier weights.
- [Pages 5–7](paper.pdf#page=5) construct a finite group of nodes in every even dimension and compare the two sections of the cubic.
- [Pages 8–11](paper.pdf#page=8) revisit the degree-seven example in [Which cycles do the nodes detect?](../nodal-cycles/README.md). An explicit hyperplane detects three directions outside the 216 root directions. Varying the root and the phase recovers 108 such directions with 36 hyperplanes. The combined lower bound of 324 uses at most 246 hyperplanes and concerns their joint image.
- [Pages 12–16](paper.pdf#page=12) prove the formula and give a first-jet version for any smooth projective variety of even dimension at least four, in sufficiently large degree.
- [Pages 17–21](paper.pdf#page=17) compare the boundary at a node with the difference of the two rulings, derive a square condition on Hessian determinants and polarise the last weight.
- [Pages 22–23](paper.pdf#page=22) state the remaining existence question and explain which calculations enter the proof. Constructing a support for a prescribed rational class of middle diagonal type remains open in general.

## Reproduction

From this directory, with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program uses only the Python standard library. For example, take the three pairs of nodes from the two quadrics on page 22 over the field of order 13.

```python
from check import moment_ranks

points = [(0,)*(2*i) + (1, y) + (0,)*(4-2*i)
          for i in range(3) for y in (5, 8)]
ratios = [1, 1, 4, 4, 6, 6]
assert moment_ranks(points, ratios, n=2, e=2, d=2, p=13) == [1, 2, 3]
```

The routine returns cumulative ranks over the supplied prime field. A rank difference after reduction alone cannot certify the difference over the complex numbers. Page 8 proves injectivity of reduction for the orbits there. Page 9 supplies both bounds for the rank 132. Page 11 uses a minor of full target size. The program takes node representatives and gradient ratios as input and does not check the geometric hypotheses for arbitrary inputs.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
