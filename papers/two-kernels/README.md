# Can the two kernels move together?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

At a very general cyclic cubic fourfold the [full similarity](../full-seven/paper.pdf#page=3) of multiplier seven relates the second cohomologies of two moduli spaces of dimensions four and sixteen. The transport argument there asks for a semistable sheaf on their product. Consider two relative extension sheaves made from line objects and the universal family on the sixteenfold.

| Line object | Rank | Where the complex changes rank | Codimension |
| --- | ---: | --- | ---: |
| $F_l$ | 5 | A nonzero map from the line object to the universal object | At least 6 |
| $P_{\tau l}$ | 4 | A nonzero map from the universal object to the line object | 5 |

Two copies of the first and one of the second give rank fourteen. The normalised second character in [(10)](paper.pdf#page=13) has the prescribed mixed term and the required pure terms. It keeps its type on the full twenty-dimensional graph of periods.

[Theorem 1](paper.pdf#page=3) treats any positive multiplicities. A flat deformation of a sheaf filtered at zero by these two factors forces the two cubics to stay on the ten-dimensional cyclic diagonal. This holds over local Artin rings. The filtration is free to disappear. For the split sum every deformation on the cyclic diagonal occurs.

[Theorem 2](paper.pdf#page=3) excludes slope semistability for every product polarisation at the ratio two to one, including all positive multiples. The argument does not address other sheaves with the same second character or arbitrary rational algebraic correspondences.

## How to read the paper

- [Pages 4–6](paper.pdf#page=4) use the rank of the difference of two holomorphic forms to obtain the codimension bounds. Two skew choices give a point where the second locus projects locally finitely to the sixteenfold.
- [Pages 7–8](paper.pdf#page=7) use the two vanishing groups next to the third sheaf Ext. That sheaf remains flat in any deformation and remembers the second locus with positive weights.
- [Pages 9–11](paper.pdf#page=9) put fourteen primitive entries into the resulting intersection table. A seventh power on a divisor proves nonvanishing. Six contractions recover the deck action separately from the mixed action of the original sheaf.
- [Pages 12–13](paper.pdf#page=12) compute the second character, including the two pure parts.
- [Pages 14–15](paper.pdf#page=14) show that the singularities cannot be contained in the finite union of proper trianalytic subsets supplied by semistability.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The Python checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes with [layout.tex](layout.tex).

```python
from fractions import Fraction
from check import cokernel, contraction, lattice, mixed, ranks

assert lattice() == (5, 4, 14, 6, 42)
assert ranks() == (6, 5, 8, 10)
assert mixed() == Fraction(2, 7)
assert contraction() == 26278782566400
assert cokernel(8) == 9
```

The checks include the six Laplacians by a multinomial calculation and the last cokernel in the example with five equations $x_i-it$. They test formulas and a local model. They do not prove the geometric assertions.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
