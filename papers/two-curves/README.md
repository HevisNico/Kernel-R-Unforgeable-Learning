# Can two elliptic curves give seven?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 20 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Let $X$ be a general cyclic cubic fourfold, $\tau$ its covering transformation and $F$ its variety of lines. Given a general line $m$, [Theorem 1](paper.pdf#page=2) produces sixty distinct lines $m'$ with

$$
[m']=2[m]-[\tau^2m]\qquad\text{in }\mathrm{CH}_1(X).
$$

The resulting pairs form one irreducible Lagrangian correspondence in $F\times F$. Write $p,r$ for the projections on a resolution and take $\tau^*\theta=\omega\theta$ on the holomorphic two-form. The correspondence has $r^*\theta=(3+\omega)p^*\theta$. Its projection degrees are $60$ and $2\,940$. The norm of the scalar is seven.

## How to read the paper

- [Pages 3–6](paper.pdf#page=3) cut the parabolic surface by two polars, take a generator from each elliptic component and recover the point from the two residual lines. The argument works for $a+b\omega$ of norm $n>1$ with $a+b\equiv1\bmod 3$. The degrees are $60$ and $60n^2$.
- [Pages 7–8](paper.pdf#page=7) prove the integral relation on lines and explain why fixing the tangent hyperplane at the intersection of the input line with the branch threefold would fail.
- [Pages 9–13](paper.pdf#page=9) give two distinct local calculations at seven. At least forty-five branches share one tangent space along a surface. Along another surface the normalisation has a transverse cyclic quotient of order seven with weights two and three.
- [Pages 14–16](paper.pdf#page=14) identify the entire type locus in a marked local deformation of the two cubics. On this twenty-dimensional graph the flat class is algebraic exactly when its action on the primitive space is algebraic. Any effective representative has Lagrangian components.
- [Pages 17–18](paper.pdf#page=17) exclude the same product parametrisation on the very general fibre and state the remaining question. [Page 19](paper.pdf#page=19) gives the vertical covector and a finite calculation.

The linear map on the cyclic family was already induced by a sum of graphs. What the construction adds is **one irreducible correspondence** with the required scalar on both pullbacks. No deformation of the cycle off that family is proved. The degree bound asked for in [When does one rotation suffice?](../one-rotation/paper.pdf#page=22) remains open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import degrees, elliptic, local, weights

assert degrees(3, 1) == (60, 2940)
assert elliptic()[1:] == (37, 3)
assert local()[1][:4] == [0, 0, 0, -1]
assert weights(7) == [(2, 1)]
```

## What the tests measure

On $Y_1^2=X_1^3+1$ over $\mathbb F_{67}$ the program checks the composition with the conjugate map on all 84 rational points and tests independence of the origin. Among 3,136 ordered pairs in the chart, 2,952 give skew projected lines. It verifies the plane equations and the extraction of the character in Lemma 3 on every eligible pair.

The local series on page 9 is checked through order seven for one flag. A different cubic is specified in `polars()` by 31 coefficients in descending lexicographic order in $w,x,y,z,v$, omitting the four monomials in $w,x$ alone. The following calculations use that cubic over $\mathbb F_{67}$.

1. In the graded quotient by the cubic, the Hessian determinant and the $w,x$ polars, pieces eight and nine each have dimension 60. Multiplication by $L=w+2x+y+3z+5v$ identifies them. Thus the equations have no projective solution on $L=0$, since the quotient by $L$ vanishes from degree nine onward. They cut a finite complete intersection, and the degree-eight piece identifies with the affine algebra at $L=1$.
2. Multiplying by the coordinate matrices gives length 15 after quotient by $(y,z,v)^3$. This part is supported on the specified line.
3. For $a_0=(w+5x+8y+9z+12v)/L$ and $v_0=v/L$, the two trace matrices on page 19 have ranks 50 and 45. After extending the field, each local algebra contributes the outer product of the powers of its value of $a_0$, times its length and the value of the weight. Thus the second rank requires at least 45 points off the line. Together with the length 15 these exhaust the total. The first rank requires at least five points on the line. There are at most five by the quintic restriction.

The final check compares the two dimension counts in the normalisation argument through graded degree 120 for five norms. These calculations are tests of the formulas. The general theorems are manuscript arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
