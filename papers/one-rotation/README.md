# When does one rotation suffice?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 28 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Take a smooth complex cubic tenfold given by

$$
x_0^3+f(x_1,\ldots,x_5)+h(y_1,\ldots,y_6)=0 .
$$

[Theorem 1](paper.pdf#page=2) gives rational combinations of algebraic cycles for all rational classes of type $(5,5)$. The second cubic is arbitrary subject to smoothness. More generally, for a sum of two cubics in six variables each or two quartics in four variables each, it suffices to have a rational action of a primitive cube root of unity preserving the types on **one** transcendental part. The action need not come from a change of variables.

## How to read the paper

- [Pages 3–5](paper.pdf#page=3) recover a rational map from the invariant part. The restriction to the top of the first Jacobian ring determines the map between the transcendental parts.
- [Pages 6–9](paper.pdf#page=6) move the two periods independently into the ball of cyclic cubic fourfolds. The proof uses a cubic fivefold on each side and a partial trace on an elliptic curve.
- [Pages 10 and 18](paper.pdf#page=10) give multiplier two examples. No rational isometry of types exists between their transcendental spaces. Both cubic equations can be chosen outside the cyclic family.
- [Pages 11–17](paper.pdf#page=11) give a rank reduction with no action hypothesis. For a nonzero transcendental map $\phi$, put $t=\dim T_g$ and $e=[\mathbb Q(\phi^\dagger\phi):\mathbb Q]$. After averaging, the central rank is at most $D-t/e+2$. Algebraic changes of model and an algebraic correction attain this bound with invertible mixed blocks.
- [Pages 19–24](paper.pdf#page=19) give a smooth period graph through the Fermat point, a sequence on it and a test by degrees. [Pages 25–26](paper.pdf#page=25) give a variant over a totally real field when $t/e\ge5$.

| Sum | Table size $D$ | Mixed block sizes, up to transpose | Rank at $t=20$, $e=1$ after transport |
| --- | ---: | --- | ---: |
| Cubic tenfold | 220 | 90 | 202 |
| Quartic sixfold | 266 | 64, 100 | 248 |

The same two ranks occur without the action in Theorem 1. Those ranks alone do not decide algebraicity.

## The open test at seven

On the sequence (7), every sampled class is algebraic. Let $d_j$ be the least degree of an effective five-cycle detecting the end. [Theorem 13](paper.pdf#page=22) equates boundedness of $d_j$ on an infinite subsequence with algebraicity of all multiplier-seven similarities of types between transcendental spaces of cubic fourfolds. The argument works for each fixed positive norm from $\mathbb Q(\sqrt{-3})$.

[Theorem 14](paper.pdf#page=23) gives a lower bound $c\,2^j$ for the degree of an effective cycle whose projected map lies **outside** the prescribed rational line. This leaves the uniform bound on the line open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The program uses the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import certificate, isotropic, weights

assert isotropic(3) == (3, [(90, 297515)])
assert isotropic(4) == (4, [(64, 610600), (100, 453319)])
assert certificate(3, 18)[-1] == 202
assert certificate(4, 18)[-1] == 248
assert certificate(3, 20)[-1] == 200
assert weights(5) == (10626, 5)
```

The three nonzero determinants are part of the proof of Lemma 7. The checks on the projection examples, the rational forms and the sample weights illustrate separate arguments. The program does not construct the cycles, verify the geometric transport or bound $d_j$.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
