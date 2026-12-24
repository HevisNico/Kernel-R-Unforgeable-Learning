# How long do the periods agree?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 12 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

The [preceding paper](../two-curves/paper.pdf) uses multiplication by $3+\omega$ on two elliptic curves at a parabolic point. One way to move the construction is to smooth the two curves, joined at a point, to a genus-two curve. Its Jacobian would have to move with the required isogeny.

[Theorem 1](paper.pdf#page=2) gives agreement of the marked periods through order three. At some finite order $N\ge4$ the agreement must fail over the full local family, even if the two parameters of the new hyperplane may depend formally on all the old parameters. The argument does not determine $N$.

## How to read the paper

- [Pages 3–4](paper.pdf#page=3) deform the plane with three concurrent lines. The derivatives normal to the plane in the hyperplane must belong to a moving space of quadrics.
- [Pages 5–6](paper.pdf#page=5) normalise the curve of generators at two marked nodes and keep the third joining point in the central fibre. Changing which vertex is used gives the same Jacobian period with the central markings.
- [Page 7](paper.pdf#page=7) uses the deck action to force degrees $1,4,7,\ldots$ in the ten transverse variables. This gives agreement through degree three at the same hyperplane parameters.
- [Pages 8–10](paper.pdf#page=8) show that the incidence of a cubic fourfold and the Jacobian of a three-nodal section dominates each moduli space. It cannot be invariant on a single lift under the simultaneous rotation of infinite order.
- [Page 11](paper.pdf#page=11) pulls back a local equation to obtain a finite obstruction, and states a separate fourth order test under an extra assumption on the change of parameters.

The result concerns this family with these markings. It leaves open deformation of the correspondence as a cycle, other ways of realising its class and comparisons on smaller loci. Agreement of period coefficients up to order three by itself does not give a cycle even to that order.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import dimensions, flag, rotation
from fractions import Fraction

assert flag(37) == (28, 8)
assert flag(29) == (28, 59)
assert rotation(3, 1)[0] == Fraction(11, 7)
assert dimensions() == (22, 23, 231, 10)
```

## The example in the derivative check

Use the following terms of the cubic at the flag over the field of order 67.

$$
w^2v+w(xy+v(17z+19x+23y))+z^3-u^3+z^2(2x+3y+13v)
+z(5x^2+7xy+11y^2)+x^3+y^3 .
$$

Write the three factors as $z-\omega^i u$ at the centre. Fix the coefficient of $z$ in each. The 22 unknowns are the nine flag coefficients, two changes per factor, one scale, and six coefficients expressing the two normal quadrics. Interpolation gives ten equations for the cubic and six for each quadric. The two normal quadrics at the centre are twice and three times the average of the pair products. The check differentiates these products as well as their coefficients. With the variation $wzu$ it computes the first derivative of the determinant of the three line equations.

The determinants and traces test local formulas. They do not compute any coefficients of the genus-two period map or give the first failing order. The geometric statements are manuscript arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
