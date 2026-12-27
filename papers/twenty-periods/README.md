# When do twenty periods force the rest?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 15 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search record](search-log.md) · [Exact checks](check.py) · [Conditioning](conditioning.py) · [Recorded output](checks.txt)

## The question

A plane through a marked line on a cubic fourfold can cut the cubic in three lines. Exchanging the other two gives an involution on the surface of lines meeting the marked line. Which small deformations of that surface retain the involution?

For a general marked pair, fix an appropriate integral basis of the 37 invariant cycles and transport it locally. If a single nonzero holomorphic two-form has zero periods on **any twenty** of these cycles, it vanishes on all 37 and the involution extends. **Each choice of nineteen** allows a transverse deformation with precisely those nineteen periods zero. The form may vary with the surface.

The count concerns cycles. One row records the five integrals of a frame of forms over a given cycle. The test asks whether the chosen rows have a common nonzero vector in their kernel. The optimality claim applies to this test with fixed flat cycles.

## Reading guide

- **Pages 2–5.** Theorem 1 describes the analytic germs for every row count. The class of the canonical divisor illustrates why the choice of basis matters. The proof uses the period differential, an integral change of basis and elimination of four coefficients of the form.
- **Pages 6 and 13.** Corollary 3 bounds the distance to the marked family. Proposition 5 gives the limiting amplification factor for this particular sequence of bases. A large integral change of basis can make the exact test very sensitive to small errors.
- **Pages 7–11.** The surface calculation builds on [Can twenty dimensions suffice?, pp. 3–10](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f665355760840738a40ab8fad6ac64ca31075a07/papers/fifty-two/paper.pdf#page=3). Equation (9) identifies the one-dimensional kernel of the tangential derivative evaluation. The reconstruction in Section 10 works over the dual numbers.
- **Pages 12 and 14–15.** An example gives an exact check of the jet ranks. The closing comparison separates the local recognition theorem from known results on the quotient surface and the previous Kernel R calculation.

## Reproduce the checks

Run the following commands in this directory with Python 3.10 or later. They use only the standard library.

```sh
python3 -m doctest check.py conditioning.py
python3 check.py | diff -u checks.txt -
```

A successful run produces no differences. The checks cover four calculations.

| Calculation | Expected result |
| --- | --- |
| Multiplication by the Jacobian in the quotient algebra of Section 11 | Rank 16 and determinant 16,319,393,361,186,048 |
| Section spaces and odd first jets | Ranks 14, 16, 16, 15 and 31 |
| Leading terms in (4) | 502 small cases and two degree-maximising samples of degrees 132 and 340 |
| Limiting interpolation problem | 7,820 small-grid evaluations, 24 entries of a limiting matrix and an exact maximum row sum of 2,911,599,583,035,391 on the 37-point grid |

The last check maximises each Lagrange weight by fixing its node and choosing the largest available factors on either side. The same endpoint configuration attains all twenty maxima. A separate Newton calculation gives the same value.

These computations do not evaluate the periods of a specific cubic, select a basis for a given surface or certify the geometric proof.

## Build the paper

Run `sh build.sh` with pdfLaTeX and a TeX Live installation including mathpazo, helvet, lm, microtype and the standard LaTeX extra packages. The script runs twice with shell escape disabled and checks the final log for overfull boxes and unresolved references.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed the literature, drafted the paper and wrote and ran the checks. The geometric proofs await independent review. No priority claim or formal verification is asserted.
