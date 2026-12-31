# What does low rank imply?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 25 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Take a smooth complex hypersurface $X$ given by $g(x)+h(y)=0$, with $m$ variables in each group and both forms of degree $d$. For a primitive rational class $\alpha$ of type $(m-1,m-1)$, pair $\alpha$ with residues of products $PQ$ of two forms of degree $d$. Write $\lambda(PQ)$ for this table.

| Hypersurface | $d$ | $m$ | Table size in a Jacobian basis | Rank for a plane | First rank allowed beyond a graph with a surviving end |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cubic tenfold | 3 | 6 | 220 | 20 | 26 |
| Quartic sixfold | 4 | 4 | 266 | 19 | 26 |

[Theorem 1](paper.pdf#page=1) gives a rational combination of algebraic cycle classes whenever the rank is at most 25. One zero suffices at any rank. Test $\lambda$ on the Hessian determinant of $g$. It generates the top of the Jacobian ring in that group alone.

If that end survives and the rank is below 26, the linear equations of the class give a graph. Two examples at rank 26 have a surviving end and no such graph. Both are algebraic. The threshold is sharp for this step of the argument.

## Reading guide

- [Pages 2–7](paper.pdf#page=2) give the table, the first nonzero trace involving the orthogonal complement, the two lower bounds and an example on a cubic.
- [Pages 8–12](paper.pdf#page=8) separate the two degrees in a period integral, compare the invariant part with a geometric join and treat a zero at one end.
- [Pages 13–15](paper.pdf#page=13) recover the graph. The multiplicity of one eigenvalue fixes the rational scale in the isometry argument.
- [Pages 16–20](paper.pdf#page=16) count ranks with the two sets of variables separated. For a real candidate with a pure cube on its plane and contact two on a cubic tenfold in the table, the projections determine a cone over a cubic of dimension four, six or eight. Theorem 9 transfers the line in both directions.
- [Pages 21–25](paper.pdf#page=21) give six rational coefficients at contact two, the quartic example at 26, scope and sources.

The test leaves a general class with a surviving end above rank 25 untreated. Theorem 1 requires the specified splitting. The cone construction in Theorem 9 allows arbitrary smooth extensions of the stated section.

## Reproduction

From this directory, with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). For the examples on pages 7, 17 and 23, run

```python
from check import direct, separation

assert direct(3, 6, 1) == [1, 7, 19, 26, 19, 7, 1]
assert direct(4, 4, -1) == [1, 5, 13, 22, 26, 22, 13, 5, 1]
assert separation(3, 2, 2, 2) == [0, 0, 1, 2, 1, 0, 0]
```

The last argument of `direct` is the relative sign of the coefficient extractions. Permuting the second group contributes a determinant sign. The program checks the examples over the rationals. The rank bounds, comparison of periods and existence of cycles are manuscript arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
