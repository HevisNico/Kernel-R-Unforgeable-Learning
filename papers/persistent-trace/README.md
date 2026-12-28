# When does the trace give a cycle?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 20 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with the [paired arcs on three indices](../last-four/paper.pdf#page=10). On any product of copies of the two cubic fourfolds take a rational class of degree $2p$ in a flat marking. Equivalently give all its pairings in complementary degrees. How long must it remain in the filtration step $p$ before one can supply a cycle?

[Theorem 1](paper.pdf#page=3) gives a sufficient order of seven on every mixed power. The test is modulo $t^8$. Its exact threshold can be one, four, six or seven. A substitution of order $n$ multiplies the threshold by $n$. The assumption on the entire arc matters.

[Theorem 2](paper.pdf#page=3) identifies the two rational parameters of the relation on the moving spaces. In direction $(1,2,3)$ each moving space has rank ten. The fixed classes of middle type have rank thirteen on each side.

| Last coefficient tested | Passing dimension in degree eight on one pair |
| --- | ---: |
| 0 | 447 |
| 1 | 367 |
| 4 | 295 |
| 6 | 231 |
| 7 and all later orders | 175 |

Of the final 175 dimensions, 169 come from products of fixed middle classes, four from the other degrees and two from the moving spaces.

## How to read the paper

- [Pages 4–6](paper.pdf#page=4) compute the span of the period coefficients. Taking the smallest space defined over the field of cube roots of unity can increase the rank at an early order.
- [Pages 7–9](paper.pdf#page=7) reduce the test to one equation on a tensor of any length. Its conjugate supplies the opposite operators. The resulting general linear group requires only pairings. The [capped test](../trace-core/paper.pdf#page=25) selects the graph and (8) gives the coefficients for a cycle.
- [Pages 10–12](paper.pdf#page=10) give relative rational Chow classes over the completed disc. One can prescribe the central Chow classes of the individual surfaces with persistent cohomology and the graph sums used in the construction. The general conclusion concerns cohomology. It does not prescribe arbitrary cycles on the product.
- [Theorem 4](paper.pdf#page=13) gives the integral factor 972 in degree eight on any pair $B_i(b)=x_3^3+x_4^3$ with smooth cubic surfaces $B_i=0$. The periods need not be matched.
- [Pages 15–19](paper.pdf#page=15) return to the full period graph of multiplier seven. First derivatives in all directions decide persistence. A nonzero algebraic tensor in odd numbers of primitive entries on each side, fewer than 22 entries in total, would give the desired algebraic relation. At higher orders the test uses the component invariant under simultaneous reflection. We have no such construction for the very general pair.

The cycles here allow subtraction. The [obstruction to one integral representative](../one-representative/paper.pdf#page=2) concerns a different requirement.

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
from check import alternating, brackets, determinant, factors, ranks

assert determinant() == Fraction(680, 73222472421)
assert ranks((1, 2, 3))[-1] == (7, 175)
assert brackets() == (1, 4, 9, 16, 25)
assert factors() == (18, 108, 972)
assert alternating() == 319200
```

The program checks the determinant as a polynomial, compares ranks for 124 nonzero integer triples and tests the contraction formulas. The finite calculations do not certify the geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
