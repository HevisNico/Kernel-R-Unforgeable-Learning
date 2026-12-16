# The NP-completeness of Andreev’s problem

**Nicolas Breuillaud** · Kernel R · Preprint for review · 16 December 2026

[Paper (PDF, 12 pages)](Andreev.pdf) · [LaTeX source](Andreev.tex) · [Python checks](check_andreev.py) · [Expected output](expected.txt) · [Discussion in PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99)

Given an explicit $p\times p$ Boolean matrix, let $A_x$ contain the marked entries of row $x$. Does a polynomial $f$ of degree less than $t$ over $\mathbb F_p$ satisfy $f(x)\in A_x$ for **every** $x$? Equivalently, does the full-length Reed–Solomon code meet the product of the lists?

## Results

The preprint answers the NP-hardness question in [Potukuchi, FSTTCS 2019, Section 1](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). A deterministic reduction from Circuit SAT keeps the prime polynomial in the circuit size, including the cost of writing the entire matrix. It gives a bijection between satisfying inputs and admissible polynomials. Decision is **NP-complete** and counting is **#P-complete** in each of two regimes.

| Theorem | Dimension $t$ | Lists |
| --- | --- | --- |
| 1 · Equal sizes | $O(n^2)$ for a circuit of size $n$ | Exactly $(p+3)/4$ values in every row, with $p\equiv 1\pmod{12}$ |
| 2 · Fixed rate | $\lfloor \rho p\rfloor$ for any fixed rational $0<\rho<1$ | Sizes may vary. Some rows force zero. |

Section 2 compares the explicit input with the [PolyAgree reduction of Goldreich, Rubinfeld and Sudan](https://doi.org/10.1137/S0895480198344540). The prime in that construction can be exponentially large in the input length.

## Reading the proof

Two square conditions turn the polynomial into an unordered factorization. The factors record variable choices. Cubic characters encode clauses, and quadratic characters force all copies of a variable to agree. The construction uses **one orbit of control points per variable**.

The proof is on paper. Independent review is particularly useful at three steps.

- **Section 7** proves that a single orbit can increase all required ranks simultaneously.
- **Section 8** shows that every satisfying assignment has a unique completion after fixing the reference bit.
- **Section 9** rules out every extra symbol used to equalize the list sizes.

The [earlier orbit construction](../../learning-manufacture/last-gate/research-notes/2026-12-15-fischpoly/orbits.pdf) grew out of the [FischPoly notes](../../learning-manufacture/last-gate/research-notes/2026-12-15-fischpoly/README.md). The Lean results there concern circuit bounds. The unrestricted size bound with $m-1$ NOT gates remains open.

## Reproduce Section 11

Run from this directory with Python 3.10 or later and assertions enabled. The script uses only the standard library.

~~~sh
python3 check_andreev.py > actual.txt
diff -u expected.txt actual.txt
~~~

For examples A and B the checker exhausts 12,288 and 18,432 normalized divisors, respectively. It finds one polynomial for A and none for B. It also checks the padding at rate $2/3$. For C, C+2, OR9 and OR27 it tests the ranks and enumerates block assignments. Adding two unused variables to C multiplies the count by four. The larger cases avoid allocating the full matrix.

## Build the paper

Use XeLaTeX with Noto Serif, Open Sans, Latin Modern Math and Latin Modern Mono. The bibliography is included in the source.

~~~sh
xelatex -no-shell-escape -halt-on-error Andreev.tex
xelatex -no-shell-escape -halt-on-error Andreev.tex
~~~
