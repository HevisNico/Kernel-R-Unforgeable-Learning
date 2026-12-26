# Can the rank stay at five?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 23 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with the [primitive relation of multiplier seven](../formal-relation/paper.pdf#page=2) on two cubic fourfolds. On the product of the two marked surfaces the preceding construction gives a bundle at each prescribed order. The rank and the twist used to generate sections could both depend on that order.

[Theorem 2](paper.pdf#page=4) represents every integral rank-zero class on this fourfold as a rank-five bundle minus five trivial summands. The successive additions and quotients have ranks 8, 4, 11, 4, 8 and 5.

The cancellation holds in the Grothendieck group. A digit sum construction gives rank $d+1$ in relative dimension $d$ over the local bases of Lemma 1. For the specific primitive class, [Corollary 3](paper.pdf#page=6) fixes the rank at five and the coefficient at three at every finite order. A pure character as in (2) requires a multiple of three. Rank four remains open.

## What is left to bound?

Fix one complete intersection curve $C$ of genus 4915 on the central product and one line bundle $J$ of degree 4914 without sections. At order $m$ take the minimum $u(m)$ of

$$
h^0(C,E_0|_C\otimes J)
$$

over rank-five bundles on the whole jet with central character $5-kT_0$ for any nonzero integer $k$. The number of sections is the nullity of a square restriction matrix. Trivial summands contribute zero.

[Theorem 4](paper.pdf#page=8) gives $u(m)\ge1701$. Below 1890 the coefficient must have absolute value three and the two ends of the slope filtration have rank one. The construction on page 4 itself can give arbitrarily high counts by increasing the twist.

[Theorem 5](paper.pdf#page=12) makes boundedness of $u(m)$ equivalent to algebraicity of all the similarities of multiplier seven in [the Fermat test](../fermat-test/paper.pdf#page=2). It would suffice that $u(m)/(\log m)^{1/16}$ tend to zero along an unbounded sequence of orders. Neither bound is established here. An explicit sufficient order for a given section bound is far too large to test directly.

## How to read the paper

- [Pages 3–6](paper.pdf#page=3) give the two rank reductions and distinguish the integral identity from the condition on the central character.
- [Pages 7–11](paper.pdf#page=7) use prescribed volume forms and the two mixed curvature minors to bound instability from below. Restriction then gives the nullity estimate.
- [Pages 12–14](paper.pdf#page=12) bound cohomology on a hyperplane flag. Summing the higher groups before each restriction gives exponent eight for the number of summands needed later.
- [Pages 15–18](paper.pdf#page=15) use a relative resolution of the diagonal. Differentials and homotopies give quadratic equations. An effective Nullstellensatz bounds the order on a general line if no component through the central point dominates the first slice.
- [Pages 19–21](paper.pdf#page=19) recover the primitive action from the sixth character on the product of the varieties of lines. In the successful case a separate effective cycle on the Fermat product has both extreme multidegrees zero. None of its components can be a graph.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex). The program uses the Python standard library.

```python
from check import short, slopes, order, cycle

assert short() == (8, 4, 11, 4, 8, 5)
assert slopes() == (27, 1701, 1890)
assert len(str(order(1701)[1])) == 328
assert cycle() == (7812, -616, 2464)
```

## What the tests measure

The tests use exact powers, exterior products, partitions of the two signs, the recurrence for the upper estimate and the multidegrees of the incidence cycle. The 328 digits are those of the exponent in (9) at a sample input. No jet of that order is constructed. The programs do not establish the analytic or geometric claims.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
