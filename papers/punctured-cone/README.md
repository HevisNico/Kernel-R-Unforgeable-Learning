# Can a defect stay on the surface?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Consider a flat family in the product of two varieties of lines, with integral general fibre and with central four-cycle the [correspondence of multiplier seven](../two-curves/paper.pdf#page=2) on a very general cyclic cubic fourfold. The central scheme may have extra structure. Its defect is the support of the kernel of the map of its structure sheaf to that of the reduced correspondence.

[Theorem 1](paper.pdf#page=2) gives a necessary condition for leaving the cyclic diagonal. The defect must contain **a singular divisor of dimension three**. [The previous paper](../singular-lines/paper.pdf#page=25) required a surface of marked pairs. It bounded the generic length by five when the defect was confined to that surface near its general point. The present argument excludes this case for every length on the component detected by the normal direction.

## How to read the paper

- [Pages 3–6](paper.pdf#page=3) recall the marked cuspidal curve and put its transverse cone in two coordinate systems. Flatness is required on the complement of the vertex in the transverse calculation.
- [Pages 7–10](paper.pdf#page=7) factor the symplectic motion of the smooth graph and select the greatest ratio of weight decrease to parameter order. Three parameters remain after ambient changes of coordinates. They have weights one, two and four.
- [Pages 11–14](paper.pdf#page=11) match the two descriptions at the cusp. A triangular calculation gives three necessary equations of weights five, six and eight. Their multiples span all 25 monomials of weight sixteen.
- [Pages 15–16](paper.pdf#page=15) give another check for the direction of shift $-4$. The kernel abscissae would have to satisfy a common cubic preserved by doubling. This fails at second order.
- [Pages 17–20](paper.pdf#page=17) recover the singular section and the two eliminated coordinates. The marked projective line lifts, so the polar obstruction of the preceding paper applies.
- [Pages 21–23](paper.pdf#page=21) analyse the remaining divisor at an ordinary cusp. The extra length on the central fibre is exactly one at the generic point. For the completed total ring, the quotient of its normalisation by the ring has length $m\ge2$. A local family realises every such $m$.

If the defect fills the singular divisor, the basis used to match the two equations may fail to lift. The examples on page 23 are local. The paper does not decide whether such a family exists along the compact correspondence or whether the transported class has a different representative. The degree question in [When does one rotation suffice?](../one-rotation/paper.pdf#page=22) remains open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import certificate, solve, doubling

assert certificate(solve()) == (33, 25, 25)
assert doubling()
```

## What the tests measure

The program works with finite Laurent series in $s,R$ and weighted monomials in $C,B,A$. It retains all indices through 19 as proved in Lemma 3. It computes the three coefficient lists from the two differential equations, including the logarithmic derivative at weight zero. The test at weight sixteen uses all monomial multiples in the three complementary weights. A maximal minor survives reduction at $997$ with $\omega=304$. All divisors used in that calculation are units at the chosen prime. This proves the rank lower bound in characteristic zero.

The separate doubling test reduces polynomials in $X,z,L,\omega$ with rational coefficients. It checks both the linear coefficient that determines $L$ and the remaining nonzero quadratic term. The last checks test the coefficients of the formal integral through $U=X^{12}$ and the cancellation in the local symplectic form. The code does not verify the geometric argument or the preceding manuscripts.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
