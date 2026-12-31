# What can the nodes reconstruct?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 28 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt)

At a node of a section $G=0$ on a smooth hypersurface $F=0$, write $\nabla G=t\nabla F$. Can the points determine $t$ before either equation is known?

The [earlier note](../nodal-moments/README.md) compares 52 and 108 nodes on a cubic fourfold. Each set has one relation in degree eleven. On the first set, two terminal vertices of a directed graph recover the character $u^6$ up to scale and polynomial evaluation. This determines a 37-dimensional vector space of cubics. Every smooth member admits a section with those nodes and a primitive rank of one.

## Count the missing dimensions

For $N$ points let $h_j$ be the rank of degree $j$ evaluation, zero in negative degree. On a hypersurface of dimension $2n$ and degree $e$ with a section of degree $d$, put $s=e+nd-2n-2$. A full support relation in degree $s$ gives nonnegative gaps

$$
\delta_j=N-h_j-h_{s-j},\qquad \mathcal E=\sum_j\delta_j .
$$

For the group on [page 7](paper.pdf#page=7), each gap counts characters missed by two complementary distance bounds. Four vertices each cost two extra steps. The total is eight. In both abelian families the [expanding fraction](../canonical-core/article/paper.pdf) of the undirected graphs is zero. The calculation here retains directions and a target.

| Surface in a fourfold | Total | Correction | Discriminant | Sum of product ranks |
| --- | ---: | ---: | ---: | ---: |
| Plane in a cubic | 8 | 0 | 8 | 8 |
| Linear section of a cubic | 0 | 0 | 0 | 0 |
| Quartic scroll in a quadric | 2 | 2 | 0 | 0 |
| Same scroll in a cubic | 16 | 2 | 14 | 14 |

The product ranks come from the different factorisations of a single functional. The quartic scroll in a quadric has a nonzero ratio class with zero last moment.

## Reading guide

- [Pages 2–5](paper.pdf#page=2) give the duality, the lower bound of eight on a cubic fourfold for a contributing relation and a criterion using two socle degrees.
- [Pages 6–11](paper.pdf#page=6) compute every detour in the cyclic construction and determine the compatible hypersurfaces in even dimensions at least four.
- [Pages 12–17](paper.pdf#page=12) identify the gaps with normal cohomology for smooth connected arithmetically Cohen–Macaulay surfaces. Theorem 8 gives the correction using the ambient resolution.
- [Pages 18–21](paper.pdf#page=18) recover the low degree equations of a fixed smooth support in sufficiently high degree. In a fixed degree the stated vanishings have to be checked.
- [Pages 22–26](paper.pdf#page=22) treat a candidate plane outside the hypersurface. One test uses binary forms on a larger linear space. Another uses a cone over a smooth cubic surface and gives coefficients in a basis of six primitive plane classes.
- [Pages 27–28](paper.pdf#page=27) state the remaining existence question and compare the results with earlier work. There is no general construction of a support from a rational class.

## Reproduction

From this directory, with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program uses only the Python standard library. To reproduce the first drawing and its count numerically, run

```python
from check import distances, terminal_vertices, family

steps = [(0, 1), (1, -3)]
lengths, detours, h, gaps = distances(steps, (2, 26), (1, 10))
assert terminal_vertices(lengths, steps, (2, 26)) == {(1, 4), (1, 10)}
assert gaps == {4: 1, 5: 3, 6: 3, 7: 1}
assert family(2, 2, 6) == (52, 4, 8)
```

The arguments to `family` are $n,e-1,d-1$. It returns the order, number of vertices with positive detour and total extra steps. The computation compares breadth-first distances with a separate Hilbert function from the shifts of the resolution. The rational elimination on page 23 is tested for $(n,e,r)$ equal to $(2,3,1)$, $(2,4,2)$, $(2,4,3)$, $(3,4,2)$ and $(3,5,1)$. The program does not establish smoothness, the cohomological comparisons or rationality of the example on page 25.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
