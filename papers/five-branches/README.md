# Can five branches force the mixed terms?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

At the Fermat cubic, two complementary branches in the twenty-dimensional graph of periods miss the hundred products $x_i y_j$. Every ten-plane from the [previous construction](../two-branches/paper.pdf#page=5) lies on the same quadric. We add four-planes on which the form is nondegenerate.

## How many branches suffice?

[Theorem 1](paper.pdf#page=3) uses one rank-five bundle over the product family on twelve complete branches and restricts it to the smaller unions. The branches meet pairwise only at the origin. No extra jet is attached.

| Reduced union | Ten-planes | Four-planes | What the union detects |
| --- | ---: | ---: | --- |
| $C_2$ | 2 | 0 | All first derivatives |
| $C_5$ | 4 | 1 | All quadrics and 900 of 1540 cubic dimensions |
| $C_{12}$ | 7 | 5 | All cubics |

The counts five and twelve are sharp among these two kinds of branches. [Pages 4–8](paper.pdf#page=4) explain the four-dimensional families. The comparison uses a rank-six quadratic space with two hyperbolic planes. An average under a symmetry of order three fixes the exact central Chow class before descent.

[Pages 9–13](paper.pdf#page=9) prove the two interpolation results. In degree two the cumulative ranks on the hundred missing coefficients are 55, 95 and 100. In degree three seven isotropic spaces leave precisely the twenty multiples of the common quadric by linear forms. Five spanning four-planes detect them.

## Which restrictions must be kept?

[Theorem 5](paper.pdf#page=14) chooses one new rank-five representative of the same central class $5+r\xi$. For a union $C$ and its first missing degree $d$, consider the intermediate bases between $C$ and its union with the full order $d$ neighbourhood. Each intermediate base occurs as the largest one supporting a prescribed extension from $C$.

- For $C_2$ one entire branch stays fixed. The obstruction rank can be any integer from 0 to 100.
- For $C_5$ both original branches stay fixed, including their common identification at the centre. The obstruction rank can be any integer from 0 to 640.

In each test the successful and unsuccessful choices have identical classes in the integral Grothendieck group over the union. The [triangular transitions](paper.pdf#page=16) make the obstruction explicit. [Page 18](paper.pdf#page=18) follows it through rank reduction.

## What remains open?

[Proposition 6](paper.pdf#page=20) gives a sequence of four-planes detecting every prescribed degree on sufficiently large finite sublists. One central bundle recurring on infinitely many of those individual branches would suffice for the open comparison. The proof gives no such repetition. Both the multiple and the representative may depend on the list.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes with [layout.tex](layout.tex). The program uses the Python standard library.

```python
from check import ranks, counts, reductions

assert ranks(2) == (55, 95, 100)
assert ranks(3) == (220, 440, 460)
assert ranks(3, seven=True)[-1] == 1080
assert counts() == (100, 640, 5, 12)
assert reductions() == (155, 5, (-3, 0, 0, 0, 0))
```

The ranks over the field of seven elements give lower bounds in characteristic zero. The matching upper bounds are proved in the manuscript. These checks do not certify the geometric transfers, the Chow calculation or the lifting argument.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
