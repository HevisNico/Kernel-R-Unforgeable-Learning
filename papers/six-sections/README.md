# Can six sections carry the trace?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 22 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with the [rank-five bundle](../fixed-rank/paper.pdf#page=6) on a product of two marked surfaces. Choose seven sections after twisting. The six determinants with three columns in common give a map to a quadric. In suitable coordinates the sections satisfy

$$
q^2=a_1^2+\cdots+a_5^2 .
$$

On the open set where $q$ is nonzero take the second Chern class of the rank-two quotient. The [primitive pairing](paper.pdf#page=3) is independent of the extension of this class across the divisor, provided the divisor has smooth support. Multiplicities are allowed. At the very general cyclic pair [all six entries](paper.pdf#page=6) are linearly independent.

## Two degree questions

Fix the lower threshold $d_*$ of [page 10](paper.pdf#page=10) for the section modules. The degree of a tuple is the common twist index of its six sections.

1. On a disc with general first direction take the minimum $d(m)$ at order $m$. The central pairing must be a nonzero multiple of the prescribed relation. A [binomial identity](paper.pdf#page=7) gives $d(m)\le(m+1)d_0$. This is sharp for a fixed direction of the five numerators under the initial agreement and first-order condition of [Theorem 4](paper.pdf#page=8).
2. On [one ordinary pair for each sufficiently large prime](paper.pdf#page=13) take the minimum $\delta_p$ requiring only a nonzero primitive pairing. Each pair is reached from one very general cyclic cubic by two rational isometries. Solutions exist individually. Any solution with primitive pairing outside the prescribed rational line costs at least a constant times $p$.

[Theorem 5](paper.pdf#page=9) and [Theorem 6](paper.pdf#page=13) make either of the following conditions sufficient for algebraicity of all rational similarities of types of multiplier seven between the transcendental parts of smooth complex cubic fourfolds.

$$
\liminf_{m\to\infty}\frac{d(m)}{(\log m)^{1/4}}=0
\qquad\text{or}\qquad
\liminf_{p\to\infty,\ p\ \mathrm{prime}}\frac{\delta_p}{(\log p)^{1/4}}=0 .
$$

Conversely, that assertion implies both sequences are bounded. Neither growth estimate is established here. The cost in the [preceding paper](../fixed-rank/paper.pdf#page=8) counts sections on a fixed curve. Its exponent concerns a different minimum.

## How to read the proof

- [Pages 3–6](paper.pdf#page=3) use compact cycles away from the pole, check smoothness along two base curves and rule out the two kinds of hyperplane section.
- [Pages 7–8](paper.pdf#page=7) construct solutions without lifting the bundle and measure divisibility in a regular local ring with parameters $q,x$.
- [Pages 9–12](paper.pdf#page=9) count the coefficients in one fixed graded presentation and bound the order on a general line. The converse uses the full character in the [earlier Hilbert argument](../formal-relation/paper.pdf#page=51).
- [Pages 13–17](paper.pdf#page=13) isolate a quadratic coefficient in the conjugated action. If the assertion fails, solutions on the prescribed line of bounded degree force the translated period ball into a proper algebraic set in moduli.
- [Pages 18–20](paper.pdf#page=18) use nineteen real parameters and one radius to move the period ball. An integral change of marking gives a mesh of size $O(p^{-1/4})$ in a fixed local chart. Cauchy's estimate bounds the degree of any polynomial vanishing there from below.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program uses the Python standard library.

```python
from check import binomial, conjugation, grid, minors

assert minors() == 80
assert binomial(4) == ([1, 10, 5], [5, 10, 1])
assert conjugation() == (0, 1, 2)
assert grid(10007, 10) == 4
```

The checks use integral matrices, polynomial identities and sample rational motions in dimension six. They do not prove the geometric assertions or verify slow growth.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
