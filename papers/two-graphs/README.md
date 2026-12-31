# Can two graphs move together?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 21 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

On the square of a smooth cyclic cubic fourfold take a sheaf filtered by the structure sheaves of the diagonal and a deck graph, in any order. Suppose the multiplicities $a,b$ are positive and unequal. Can the sheaf deform on the product while the two cubics leave the common cyclic family?

[Theorem 1](paper.pdf#page=2) gives a negative answer over a formal disc. If the first departure in a slice occurs at order $n$, flat deformation through order $\lfloor(a+b+1)n/2\rfloor$ is impossible. The sheaf can leave the original support. The filtration is required only on the special fibre.

The [earlier rank test](../formal-relation/paper.pdf#page=26) covers $a>2b$ and its reverse at the first departure. The pair $(2,3)$ falls outside that range. On the primitive part $2+3T=-T^2(3+T)$, where $T$ is the deck action.

| Special fibre | First departure | Lifts through | Excluded by |
| --- | ---: | ---: | ---: |
| Split, two against one | $2k$ | $4k-1$ | $4k$ |
| Split, $d+1$ against $d$ | 2 | 3 | 4 |
| Any filtration, three against two | $n$ | Open in general | $3n$ |

The lifts in the first two rows are examples with two separate cubes in the branch equation. The exclusions apply to any smooth branch cubic. No assertion about all representatives with the same primitive action follows.

## How to read the paper

- [Pages 4–5](paper.pdf#page=4) choose a basis using minimum cycle means. An upper bound for the spread of the weights controls the loss of precision.
- [Pages 6–9](paper.pdf#page=6) pass to four multiplication levels. Apply the comparison from the earlier paper up to the two scalar equations.
- [Pages 10–11](paper.pdf#page=10) select a spectral subspace if the matrices appear too early. Its two dimensions must agree, while its traces require the original ratio.
- [Pages 12–14](paper.pdf#page=12) recover the two separate cubes and find a nonzero eigenvalue in an error whose leading coefficient must be nilpotent. Page 14 also gives the shorter test for a split sum.
- [Pages 15–16](paper.pdf#page=15) construct the lifts using multiplication and differentiation on consecutive symmetric powers.
- [Pages 17–18](paper.pdf#page=17) add the same positive number of copies of all three graphs. With split special fibre and first departure at order two, a second trace forces the square of the leading quadric to vanish in the Jacobian ring.
- [Pages 19–20](paper.pdf#page=19) extend this test to first departure at order $n$ when a leading quadric is nonzero and the matrix deviations start at order at least $h$ with $2h\le n$ and $2n<7h$. In particular four orders suffice at $n=3$. Arbitrary ramification remains open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program uses the Python standard library.

```python
from check import bound, branches, consecutive

assert consecutive(2) == (3, 2, (2, 0, -2, 1, -1))
assert bound(5, 2) == 6
assert branches(2, 1) == ((1, -3, 2), (7, 3, 1))
```

## What the tests measure

The checks cover 20 consecutive pairs of dimensions, 5,000 precision estimates, 6,560 nonempty directed bipartite weight patterns on four vertices, 2,500 triples of multiplicities and 7,600 pairs of orders for the three-graph test. They verify the mixed products, the commutator diagonal, path inequalities and two trace identities. The geometric arguments require independent review.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
