# Can the three graphs move effectively?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt) · [Period matrix](rank.py) · [Ranks](ranks.txt)

On a cyclic cubic write $A=3\Gamma_0+\Gamma_1$ and $N=\Gamma_0+\Gamma_1+\Gamma_2$ for the deck graphs. The sum $N$ is the pullback of a projective diagonal. Adding $cN$ changes the class in the Chow group and leaves the primitive action unchanged.

The [preceding paper](../last-four/paper.pdf#page=3) gives a signed lift in every direction on three indices at Fermat. [Theorem 1](paper.pdf#page=2) gives effective lifts with the following specialisations on both the fourfold and fivefold products.

| Leading quadric | Multiplicities in rational Chow | Multiplier giving integral cycles and equality in integral Chow |
| --- | --- | --- |
| Any nonzero direction on at most three indices | $(14,12,11)$ | 3780 |
| A single mixed monomial | $(6,4,3)$ | 18 |

The cycles are horizontal over the completed disc. The special fibre can have different support from the sum of graphs.

The smaller sum $(4,2,1)$ remains open on the original products. [Theorem 2](paper.pdf#page=3) excludes an integral lift preserving the actual sum of planes in the auxiliary cubic sixfold construction for the specified arc on a nonempty open set of directions. The conclusion persists under finite ramification.

## How to read the paper

- [Pages 4–6](paper.pdf#page=4) separate the two terms in the blow-up formula and check when each operation preserves effectiveness.
- [Pages 7–11](paper.pdf#page=7) use a divisor on two curves of genus 46 and the 27 lines of a cubic surface. The Euler characteristic is 6525. The smallest remaining hyperplane coefficient is 360.
- [Pages 12–13](paper.pdf#page=12) replace the curves of genus 46 by an elliptic product for one edge. A divisor of square two suffices.
- [Pages 14–15](paper.pdf#page=14) show that the construction by pairs of lines requires $4+3c\ge 5\sqrt7+6$. This lower bound concerns the specified method.
- [Pages 16–20](paper.pdf#page=16) explain how the sixfold would give literal graph sums and calculate the period pairing on quadrics. The determinant coefficient at order 84 is nonzero modulo 1009.
- [Pages 21–23](paper.pdf#page=21) treat singular images as well as embeddings. The required self-intersection is $-21$. The double point formula gives a lower bound of $-1$.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 rank.py | diff -u ranks.txt -
python3 -m doctest check.py rank.py
sh build.sh
```

Both programs use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import riemann_roch, scroll
from rank import arc, pairing, rank, toeplitz

assert riemann_roch() == (1290, 6525)
assert scroll() == (-1, -21)
M = pairing(*arc())
assert rank(toeplitz(M, 6)) - rank(toeplitz(M, 5)) == 28
```

The rank calculation uses only the first six orders. The proof on page 20 explains why these suffice and why the nonzero determinant coefficient lifts. The checks do not certify the geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
