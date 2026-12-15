# Quadratic fooling for parity selectors

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](selector_check.py) · [Expected output](selector_results.txt)

One public row reads a centre bit and two disjoint lists of $a$ other bits from a common uniform seed. The centre selects which parity to return. Over $\mathbb F_2$ the predicate is

$$
P=(1+z)(x_1+\cdots+x_a)+z(y_1+\cdots+y_a).
$$

Rows are independent uniform ordered injections. Tests are arbitrary output polynomials of degree at most two and may depend on all public rows.

## Result

For every fixed integer $a\ge4$ and fixed $0<s<2-3/(2a+2)$, the largest acceptance gap from uniform tends to zero in probability when $m\le n^s$.

| Parity length | Input slots | Sufficient range |
| --- | --- | --- |
| 4 | 9 | $s<17/10$ |
| 5 | 11 | $s<7/4$ |
| 9 | 19 | $s<37/20$ |

For example, the nine-input selector fools quadratic tests at $m=\lfloor n^{8/5}\rfloor$. This is the example in Section 10 of [Quadratic fooling up to the three-halves exponent](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/786bd46b8c7d189e0d3c0998a03d7765a0588b0f/papers/quadratic-fooling-three-halves/main.pdf), where the earlier separation property fails.

The [general degree-two classification](../quadratic-predicates-subquadratic-lengths/README.md#the-classification) subsequently extended convergence for these selectors to every fixed $0<s<2$ at $m=\lfloor n^s\rfloor$. The sharp transition for lengths approaching $n^2$ remains outside this fixed-power result, as does the full classification in [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/).

## Proof

- Section 2 counts forests of required incidences, allowing repeated positions and multiple edges supplied by a single row.
- Sections 3 and 4 lift a bounded-rank correction on the quadratic monomials first. Quartic coefficients then eliminate all interactions between different free centres. The mixed correction can now be lifted using only the affine rows.
- Section 5 uses cubic coefficients twice. Between the two comparisons the proof returns to the original seed distribution to retain a positive lower bound on the phase mean.
- Section 6 controls the remaining rank using private parity positions and proves vanishing bias for all linear tests.

## Reproduction

Run these commands in this directory with Python 3.10 or later and pdfLaTeX with the packages listed in the source.

~~~sh
python3 -I -B selector_check.py > actual.txt
diff -u selector_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The Python checks use only the standard library and exact arithmetic. They exercise finite identities and incidence counts. The asymptotic arguments have not been formalised in Lean.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../RESEARCH.md#credits) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
