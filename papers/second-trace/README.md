# Does the second trace survive?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 18 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt) · [General cubic](generic.py) · [Ranks](generic.txt)

Take the three deck graphs on the square of a smooth cyclic cubic fourfold. The [preceding paper](../two-graphs/paper.pdf#page=18) asks whether the second trace still forces the square of the leading quadric to vanish in the Jacobian ring after arbitrary ramification.

[Theorem 1](paper.pdf#page=3) gives an affirmative answer for a sheaf filtered by the graph sheaves with pairwise distinct multiplicities. Only the special fibre needs the filtration. The matrices may start moving arbitrarily early.

Let $n$ be the first departure from the common cyclic family in the slice on [page 2](paper.pdf#page=2). Write $d$ for the leading quadric on the second side and $J$ for the ideal of the five partial derivatives of the branch cubic.

| A lift through order | Necessary condition |
| --- | --- |
| $n$ | The two leading quadrics are nonzero and proportional |
| $2n$ | $d^2$ belongs to $J$ |
| $3n$ | $d^3$ belongs to $J^2$ |

[Theorem 2](paper.pdf#page=3) excludes a lift through $3n$ for a general branch cubic. It uses a finite rank calculation. For multiplicities $(3k+c,k+c,c)$ adding the same number of copies of all three graphs leaves both tests unchanged.

## How to read the paper

- [Pages 4–6](paper.pdf#page=4) separate the filtration and identify the multiplication matrices at three successive levels. A cube root of the matrix in the cubic identity makes the local frames agree. Adjoin a coordinate and get a sheaf on the product of two cubic fivefolds.
- [Pages 7–10](paper.pdf#page=7) use a residue with zero first variation in each quadric direction. Its second coefficient lies in the opposite eigenspace and detects the square.
- [Pages 11–12](paper.pdf#page=11) correct for the part of the second variation inside the filtration. Two choices of numerator eliminate the cubic change of the branch equation and give the test modulo $J^2$.
- [Page 13](paper.pdf#page=13) describes exactly which directions pass both tests at the Fermat point. Passing does not give a lift.
- [Pages 14–15](paper.pdf#page=14) show how to exclude all nonzero directions on a nonempty Zariski open set by a calculation modulo 101.
- [Pages 16–17](paper.pdf#page=16) show that the sixth power of the ideal of the common cyclic family vanishes on the fivefold comparison germ over this open set.

The result concerns the specified sheaves. A representative with the same primitive action need not give the four free modules used in the proof.

## Reproduction

From this directory with Python 3.10+, NumPy (tested with 2.3.5) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
python3 generic.py | diff -u generic.txt -
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). Only the general cubic calculation needs NumPy.

```python
from fractions import Fraction
from check import traces, example, pole

assert traces(3, 1, 0) == ((3, 1), (2, -1), (18, 36))
assert traces(5, 3, 2) == traces(3, 1, 0)
assert pole() == Fraction(1, 2)
assert example() == (0, 2)
```

## What the tests measure

The small program checks the eigenvalues for 4,096 triples, the reduction coefficients, the separation of the filtration and two Fermat examples. The second program checks smoothness at the chosen reduction, divides the quartics, and compares the resulting cubic equations with direct reduction of the cube modulo $J^2$. After including multiples of the quadrics the two sets of rows span the same space of dimension 70.

The degree-five matrix has rank 1,985 in 2,002 columns. Its 17 remaining dimensions give a compatibility matrix with 170 columns in degree six. Full column rank gives the surjectivity used in the paper. All ranks are computed with integer arithmetic. The tests do not certify the geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
