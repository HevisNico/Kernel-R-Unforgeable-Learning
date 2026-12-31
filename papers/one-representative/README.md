# Can seven sheets carry the class?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 37 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Take the [three-index arcs](../last-four/paper.pdf#page=10) through Fermat for the product of two cubic fourfolds. At zero write $\Gamma_j$ for the three graphs of the deck rotations. Keep the cohomology class of the specialisation fixed and allow its entire support to change.

[Theorem 1](paper.pdf#page=2) gives an obstruction to a geometrically integral representative for either class

$$
4[\Gamma_0]+2[\Gamma_1]+[\Gamma_2],\qquad 3[\Gamma_0]+[\Gamma_1].
$$

The result covers the direction $(1,2,3)$ and a nonempty Zariski open set of directions, allowing finite ramification. It concerns a single reduced irreducible fourfold on the geometric generic product. The earlier [exact cycle obstruction](../exterior-pencil/paper.pdf#page=2) allows reducible sums with prescribed limiting cycles. Neither argument treats arbitrary reducible representatives of a prescribed class. The [effective lifts with larger weights](../other-sums/paper.pdf#page=3) remain available.

[Theorem 2](paper.pdf#page=30) concerns two finite maps of degree three from a normal integral surface to marked smooth cubic surfaces. It excludes the transfer $2I+\tau$ with numerically equal hyperplane pulls, where the rotation permutes the 27 lines in nine tritangent triples. This part is independent of the fourfold argument.

## How to read the paper

- [Pages 3–9](paper.pdf#page=3) pass from the class to finite maps. The 27 planes over each vertex force a common prime. A double cover calculation leaves only a whole common cut or the partition $3+4$.
- [Pages 10–13](paper.pdf#page=10) use a normal surface slice. If all three cuts split, the base cycles on both sides must contain the same surface twice.
- [Pages 14–18](paper.pdf#page=14) exclude that double occurrence. On a residual threefold the orders of the two systems of coordinates force a binary form to be a constant times a cube.
- [Pages 19–25](paper.pdf#page=19) recover each of three exceptional classes from a single correspondence on the product. This part uses [the obstruction on a split cubic sixfold](../other-sums/paper.pdf#page=2).
- [Pages 26–29](paper.pdf#page=26) treat a single matching section. After accounting for the exceptional degrees, a pairing required to be 39 has absolute value at most 24.
- [Pages 30–36](paper.pdf#page=30) recover tritangent sections from numerical data on cubic surfaces.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The program uses only the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import partitions, slice_gaps, recovery, pairing, line_counts

assert partitions(7) == ((3, 4), (7,))
assert slice_gaps() == (54, 108, 216)
assert recovery() == 108
assert pairing() == (39, 24)
assert line_counts() == (27, 45, 10, 16, 5)
```

These are checks of numerical steps. The arguments about geometric cycles, resolution and specialisation require independent review.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
