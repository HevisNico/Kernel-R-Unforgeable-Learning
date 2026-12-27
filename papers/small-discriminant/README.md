# How small can the discriminant be?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Let $X$ be a simply connected smooth complex projective variety of dimension $n\ge2$ with ample integral polarisation $H$. For a slope-stable torsion-free sheaf $E$ of rank $r\ge2$, [Theorem 1](paper.pdf#page=2) gives

$$
\big(2r c_2(E)-(r-1)c_1(E)^2\big)H^{n-2}\ge c(X,H)r^{1+1/(n-1)} .
$$

The exponent is sharp on each such variety. The constant may depend on the polarised variety.

| Dimension | Exponent for the discriminant | Maximum order of rank at cost $b$ |
| --- | --- | --- |
| 2 | $2$ | $O(b)$ |
| 3 | $3/2$ | $O(b^2)$ |
| 4 | $4/3$ | $O(b^3)$ |

Here the cost on a stable sheaf is its discriminant degree divided by its rank. [Theorem 2](paper.pdf#page=3) adds a term for the variance of the slopes. For arbitrary reflexive sheaves the rank bound then applies to the remainder after splitting off copies of a single line bundle.

## How to read the proof

- [Page 4](paper.pdf#page=4) uses Nakashima's elementary transformation on a divisor of minimum positive degree. This gives sharpness without a Picard rank hypothesis.
- [Pages 5–9](paper.pdf#page=5) combine Langer's restriction inequality with the quadratic surface estimate. We give a proof of the latter by projection onto canonical forms, using the local frame construction of a [recent AI-produced manuscript](https://hexagonmath.org/pdf/2612.00162v3).
- [Pages 10–13](paper.pdf#page=10) identify one line on the surface, extend its integral class to the ambient variety and count the copies surviving extension classes.
- [Pages 14–15](paper.pdf#page=14) bound both the size and the duration of first cohomology on the surface. The duration accounts for one power in each step up the flag.
- [Pages 16–17](paper.pdf#page=16) split a repeated summand on a formal disc even when no extension of the summand was given.

## What remains open at the Fermat cubic?

[Theorem 8](paper.pdf#page=19) gives a return test before the rank reduction of the [preceding paper](../one-multiple/paper.pdf#page=23). [Corollary 9](paper.pdf#page=22) allows arbitrary ranks and nonzero multiples in the prescribed central classes. On one fixed curve $C$ it would suffice to bound $u=h^0(C,E|_C\otimes J)$ on infinitely many of the indicated discs. The remaining rank on a disc is at most a constant times $u^2+u^6$.

The proof gives no uniform bound on $u$ for the constructed representatives. The general discriminant and splitting results are independent of this application.

## Reproduction

Run in this directory with Python 3.10+ and TeX Live.

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

```python
from check import example, flag_sum, variance

assert example(4, 10) == (286, 5435)
assert flag_sum(4, 5) == 15
assert variance((1, 1), (2, -2), (0, 0), (0, 0)) == 8
```

The program uses exact rational arithmetic for sample variance identities and checks the elementary transformations, the flag sums and the dimension loss in the pairing. It does not certify the geometric and analytic arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
