# When does reality force triple contact?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 14 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

A candidate plane on [page 25 of the earlier note](../nodal-detours/paper.pdf#page=25) gives product ranks $1,3,3,1$ on a cubic fourfold. Can the corresponding line of classes contain a nonzero rational class?

In that example the answer is no for every smooth member. For 27 intersection numbers in one normalisation, the sums of powers of orders two, four and five are $18,27,-1305/4$. The last absolute value exceeds $27\sqrt{18}$, the bound for a real list with the first two sums.

## The family

In dimension $2n\ge4$, take coordinates $x,y,z,w$ and $n-1$ pairs $(u_i,v_i)$. Assume the cubic $X=(F=0)$ is smooth with

$$
F=x^3-3pxy^2+qy^3+z^2w+w^3+cy^2z+\sum_i v_iG_i .
$$

The quadrics $G_i$ may use all variables. On the candidate plane $L=(y=w=v=0)$ the partial derivatives give a complete intersection of quadrics. The dual of its last graded piece determines a line of primitive classes. Its product ranks are the binomial coefficients of order $n+1$ throughout the family.

| Parameters | Real line | Rational line |
| --- | --- | --- |
| $p=1,\ q=29$ | No | No |
| $p=q=1,\ c=0$ | Yes | No |
| $p=7/3,\ q=6,\ c=0$ | Yes | Yes, with plane coefficients $1,2,-3$ |

Reality forces $c=0$. This gives triple contact along $L\cap(x=0)$ on the intersection of its tangent spaces. For $c=0$ the line is real or rational precisely when the roots of $T^3-3pT+q$ are proportional to real or rational numbers, respectively. Equation (5) gives the three planes and their coefficients.

## Reading guide

- [Pages 2–4](paper.pdf#page=2) give Theorem 1 and fix a single scale for all 27 intersections. Six skew lines on the surface give an invertible rational Gram matrix.
- [Pages 5–8](paper.pdf#page=5) show that the first eleven sums of powers stay fixed. The twelfth changes by $405c^6/512$.
- [Pages 9–10](paper.pdf#page=9) use positivity of squares and count the real lines in two ways. For nonzero $c$ the counts would be three and at least 24.
- [Pages 11–12](paper.pdf#page=11) give a coefficient test, the cycle and the return to the earlier example.
- [Pages 13–14](paper.pdf#page=13) give a second calculation by a resultant and state what the criterion assumes. The result requires the indicated cone section. It does not construct such a section for an arbitrary class.

## Reproduction

From this directory, with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program checks the chart, the degree 27 polynomial, the first twelve Newton sums, the square in (4), the three-plane formula and the examples. The proof of Theorem 1 is independent of the resultant calculation.

For exact inputs in $\mathbf Q(i)$ the function below returns two booleans in the order real, rational. The caller assumes smoothness of $X$.

```python
from sympy import I, Rational
from check import criterion

assert criterion(1, 29, 0) == (False, False)
assert criterion(1, 1, 0) == (True, False)
assert criterion(Rational(7, 3), 6, 0) == (True, True)
assert criterion(-Rational(7, 3), -6*I, 0) == (True, True)
```

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
