# Quadratic fooling up to the three-halves exponent

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](threshold_check.py) · [Expected output](threshold_results.txt)

A public host specifies which seed bits enter each output. The same fixed Boolean predicate is evaluated on each independent ordered list of distinct positions. The test may depend on the entire host. The manuscript studies the largest acceptance gap from uniform over output polynomials of degree at most two over $\mathbb F_2$.

## Classification

Let $k$ count the distinct slots appearing in nonlinear monomials of the predicate. Let $\tau$ be the least weight of a nonzero Walsh coefficient of its sign. For example, $\tau\ge3$ means that the predicate stays balanced after any two or fewer inputs are fixed.

- **Theorem A** gives the criterion $m=o(n^{\tau/2})$ for $k\ge3$ throughout $m=o(n^{3/2}\sqrt{\log n})$. The nonlinear terms may intersect arbitrarily.
- **Theorem B** classifies every fixed predicate for $m=o(n^{3/2})$, including the transition window for affine predicates. For $n=o(m)$ in this range, the criterion is non-affinity and $\tau\ge3$.
- **Theorem C** classifies the endpoint $m\sim n^{3/2}$. The criterion is $k\ge3$ and $\tau\ge4$. For $k=2$ the largest quadratic gap equals $3/4$ with probability tending to one.

In all three statements, convergence of the largest quadratic gap to zero is equivalent to convergence of the largest linear gap to zero. For non-affine predicates with $\tau\le3$ the criterion $m=o(n^{\tau/2})$ holds at every length.

## A selector at the threshold

Over $\mathbb F_2$, consider

$$
P=(1+z)(x_1+\cdots+x_a)+z(y_1+\cdots+y_a).
$$

All nonlinear terms contain the selector bit. For $a=4$ the predicate fools quadratic tests at $m\sim n^{3/2}$. For $a=3$ it fools them exactly for $m=o(n^{3/2})$. At $m\sim c n^{3/2}$ with $c>0$, the probability that the largest **linear** gap equals $1/8$ tends to $1-\exp(-12c^2)$. Corollary 7.1 proves this last assertion by counting overlaps of two rows.

## Scope and dependencies

This gives a partial answer to [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/). It covers all powers $m=\lfloor n^s\rfloor$ with $0<s\le3/2$. For general predicates with $\tau\ge4$, higher powers and the transition at smaller positive coefficients of $n^{3/2}$ for a single product remain outside the classification.

Proposition 10.1 shows that the separation property used to lift a matrix correction fails for sufficiently large multiples of $n^{3/2}\sqrt{\log n}$. The proposition concerns the method and gives no distinguishing test.

The proof of Theorem A includes the matrix completion, the passage from a biased phase to an exact identity, the restriction to a small set of rows and the rank estimate. The single-product case of Theorem B uses [Quadratic tests of random local functions, Theorem B](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049/papers/boolean-quadratic-tests/main.pdf). The affine case uses [Goswami's finite-size scaling theorem](https://arxiv.org/abs/1610.07431). The additional joint limit statement in Section 7 uses [Quadratic bias without exact relations in random local functions, Theorem B](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cf0a45a0a3a1d67006a7bef9ecce458bf2d5ae33/papers/quadratic-bias-and-joint-responses/main.pdf).

## Reproduction

Run these commands from this directory with Python 3.10 or later and a TeX installation providing pdfLaTeX and the packages listed in the source.

~~~sh
python3 -I -B threshold_check.py > actual.txt
diff -u threshold_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The Python program uses only the standard library and exact arithmetic. It checks finite identities and enumerates small configurations. The asymptotic probability estimates are proved in the manuscript. The proofs have not been formalised in Lean.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
