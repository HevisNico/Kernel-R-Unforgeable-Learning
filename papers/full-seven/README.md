# Can seven act on the whole space?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 42 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with a cyclic cubic fourfold and its automorphism $\tau$ of order three. In the [graph of periods](../two-curves/paper.pdf#page=14), $S=3+\tau^*$ carries the second primitive period line to the first. Its multiplier is seven. We ask for a rational algebraic correspondence inducing this map when the two cubics move apart.

[Proposition 5](paper.pdf#page=19) gives a calculation with six graphs. For each ordered pair of distinct powers of $\tau$, take the two corresponding lines and the whole two-dimensional space of extensions of their objects. This gives a rational map from the fourfold of lines to a moduli space of dimension sixteen. Its graph carries two primitive actions, in degrees two and four. Keeping both of the required types forces the original cyclic eigenspace condition for a single graph.

For combinations of the graphs there is exactly one direction that survives away from the eigenperiods. In the order of the first power $i=0,1,2$ the coefficients are

| Second power | 0 in the first slot | 1 in the first slot | 2 in the first slot |
| --- | ---: | ---: | ---: |
| $i+1$ modulo three | 18 | 1 | −19 |
| $i-1$ modulo three | 7 | −21 | 14 |

The action on primitive second cohomology is $54 S^\dagger$. The entire signed class stays of type $(16,16)$. It is algebraic on the starting pair. [Equation (8)](paper.pdf#page=26) identifies algebraicity of the continued class with the original question, which remains open.

## How to read the paper

- [Pages 2–5](paper.pdf#page=2) extend the similarity to the full second cohomology of two manifolds of different dimensions. A primitive diagonal and the polarised Fujiki formula allow passage back to the original cubics.
- [Pages 6–11](paper.pdf#page=6) give a sufficient condition on the starting pair. A slope semistable sheaf with specified first and second Chern classes would give algebraicity throughout the graph. A vector bundle stable on a general fibre of one projection would suffice with the same Chern data. The elementary bundle in (4) has a destabilising summand.
- [Pages 12–18](paper.pdf#page=12) construct a rational map birational onto its image, recover the first line and compute the two actions. The degree-four action cuts the twenty parameters down to ten even to first order.
- [Pages 19–26](paper.pdf#page=19) impose five linear conditions on six coefficients. The converse tests all the generators from a universal family, including their products and possible corrections on curves.
- [Pages 27–37](paper.pdf#page=27) rule out the covering family required at the [previous degree bound](../second-degree/paper.pdf#page=26). Under the independent very general marking and nonzero primitive action hypotheses the second degree is at least 143 if the first is five. Attainment remains open.
- [Pages 38–40](paper.pdf#page=38) give a separate test without a bound on either degree. One integer specifies the Hilbert polynomial. A positive value of the [incidence pairing](../trace-core/paper.pdf#page=19) detects a successful surface. There is no bound here for the first successful integer.

## Reproduction

From this directory with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import lattice, signed, rulings, degrees

assert lattice() == (7, 14, 42, 10)
assert signed() == (18, 1, -19, 7, -21, 14)
assert max(row[-1] for row in rulings()) == 34
assert degrees() == (143, 152)
```

## What the tests measure

The first tuple gives the index on the distinguished lattice, the square of the new moduli vector, the square of its polarisation and the divisor pullback coefficient. The five rows in the output use the order of the six graphs in the table. The program recovers their integral kernel by elimination over the rationals. It checks the bounds for pencils, the two maps from the ruling, the cubic conditions and the degree congruence. It expands the Hilbert polynomial independently of the incidence coefficient. The tests do not establish the geometric arguments or the existence of a sheaf in Theorem 2.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
