# Can the trace recover the core?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 25 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Given two polarised cohomology rings, how much can be recovered from intersections with a four-cycle in the product? For the [correspondence of multiplier seven](../two-curves/paper.pdf#page=2) and its flat class, one symmetric form on second cohomology suffices. The input is the table of pairings after two cuts by the sum of the Plücker classes. Its 46 by 46 matrix has rank 24. The projections of its radical give two primitive spaces and, with one sign reversed, their identification.

[Theorem 2](paper.pdf#page=3) gives the common algebra on a resolution of an integral representative. Its dimensions in the five even degrees are 1, 22, 253, 22 and 1. When both Picard numbers are one, each dominant component of any effective rational representative gives exactly the same algebra. [Theorem 12](paper.pdf#page=22) dispenses with the prescribed correspondence. Under its hypotheses, one primitive relation against all primitive tests forces twenty-two. The form then determines the multiplier.

## How to read the paper

- [Pages 2–6](paper.pdf#page=2) define the trace, locate the primitive graph and explain why equality of pullbacks holds component by component. The integral case at a special period uses a surface through a prescribed curve.
- [Pages 7–9](paper.pdf#page=7) recover the three remaining moments. The determinant on the polarisation plane excludes an extra direction in the radical.
- [Pages 10–12](paper.pdf#page=10) compute both transfers. The return has three eigenspaces of dimensions 299, 24 and 1. Testing the last two rules out any larger common algebra.
- [Pages 13–15](paper.pdf#page=13) compare the construction with [A canonical core for local expansion](../canonical-core/article/paper.pdf). The projector is independent of the order in which the components are used. A capped optimisation locates it. A deck transformation shows which information is lost on taking the return.
- [Pages 16–20](paper.pdf#page=16) give a separate test for rational algebraicity at very general periods. A surface with mixed Plücker degree indivisible by nine would suffice. Two incidences of lines give a necessary and sufficient test even when the degree is divisible by nine. The test uses intersection products with all excess contributions.
- [Page 21](paper.pdf#page=21) improves the uniform estimate by three congruences. [Pages 22–23](paper.pdf#page=22) recover a similarity directly from an unknown effective cycle, with no prescribed multiplier.
- [Page 24](paper.pdf#page=24) recovers the graph itself as the unique maximiser of a single capped test on the direct sum. The stability bound holds also for mixtures of costs.

The [local result at the original cycle](../seven-sheets/paper.pdf#page=16) leaves open other representatives. The present paper recovers a cohomological identification. It supplies no surface passing the incidence test at a very general point of the twenty-dimensional graph.

## Reproduction

From this directory with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import returns, polar_test, lattice_gap, decode_test

assert tuple(map(sum, zip(*returns()))) == (299, 24, 1)
assert polar_test() == -2519424
assert lattice_gap()[0] == 216
assert decode_test()
```

## What the tests measure

The program constructs the pure pairings and the mixed table in all five degrees with symbolic moments. It solves separately for both transfers and compares their products with the three claimed blocks. It also checks both entries of the joint operator in Proposition 13. It also checks the two determinants, the two numerical minima and the incidence contraction. The latter predicts zero on a product of curves and 179,625,600 on the specified cut at the cyclic pair.

The function `recover(b, q1, q2)` takes the section matrix in the order $g_1,V_1,g_2,V_2$ and the two primitive Gram matrices. It returns the identification, multiplier and three moments, leaving the moments unspecified at multiplier one. The tests include a change of identification and a perturbation of a single entry. The inputs are formal. The program does not certify geometric realisation or count incidences independently.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
