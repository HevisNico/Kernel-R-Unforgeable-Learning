# Which directions remain at Fermat?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 20 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

At the Fermat cubic the [two previous tests](../second-trace/paper.pdf#page=13) leave two kinds of support for the leading quadric $d$. It can involve at most three indices, or its four mixed terms can form a four-cycle with one equation on their coefficients. Give the three deck graphs pairwise distinct nonnegative multiplicities. Write $n$ for the first order of departure from the common cyclic family in the [chosen slice](paper.pdf#page=2).

[Theorem 1](paper.pdf#page=3) determines the leading quadrics for the fivefold period comparison. They form the union of the ten spaces

$$
V_I=\langle x_i x_j : i,j\in I,\ i<j\rangle,\qquad |I|=3,
$$

with the origin removed. Order $4n$ excludes all four-cycles. Every nonzero direction in any $V_I$ occurs on a convergent arc, for any $n$.

[Theorem 2](paper.pdf#page=3) gives the same answer for simultaneous relative rational Chow classes on the fourfolds and the fivefolds. Over the completed disc the two classes specialise to the prescribed graph sums modulo rational equivalence. With integral coefficients the construction gives 108 times those sums. It allows subtraction.

## How to read the paper

- [Pages 4–7](paper.pdf#page=4) correct the third coefficient inside the filtration. For a smooth branch cubic write $d^2=\sum f_i a_i$ using its partial derivatives. The fourth coefficient forces $[a_i a_j x_k]$ to be symmetric in all three indices in the Jacobian ring.
- [Page 8](paper.pdf#page=8) uses the fifth, unused variable to contradict this symmetry for every four-cycle. [Page 19](paper.pdf#page=19) gives a direct check by two pole reductions.
- [Pages 9–10](paper.pdf#page=9) use the period line of a cyclic cubic threefold to choose the two equations on each three-index slice.
- [Pages 11–15](paper.pdf#page=11) lift a divisor on the product of two Fano surfaces. Two incidence calculations give a factor of 36. A degree-three map and the corresponding class on the exceptional divisor recover the full graph sum with factor 108.
- [Pages 16–18](paper.pdf#page=16) give a separate test for a split initial sheaf. When $n=2$, lifting through order four requires each multiplicity to be at most the sum of the others. For $(4,2,1)$ a path on seven vertices gives a lift through order three on a single edge.

The exclusion of four-cycles also holds for a flat lift of the filtered sheaf in the preceding paper, after any ramification. The existence of such a lift in the remaining directions is open in general. An arbitrary correspondence on the fourfolds alone need not supply the fivefold comparison.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The Python checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import cycle, incidence, path, supports

assert supports() == (51, 15)
assert cycle() == (2, 6, 4)
assert incidence() == (6, (-12, 63, 63, -12), 108)
assert path() == (1, -2, -1, 1, 2, -1, 0)
```

The 51 supports include the empty graph. The program enumerates ordered products in the fourth coefficient and checks the correction from the third. For the matrices it works over the integers with a cube root of unity, clearing denominators. A grid of four values for each variable detects all coefficients of degree at most three. These calculations do not certify the geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
