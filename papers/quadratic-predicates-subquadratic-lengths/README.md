# Quadratic predicates at subquadratic lengths

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](rank_check.py) · [Recorded output](rank_results.txt)

## The classification

Let $P$ be a fixed Boolean predicate of degree two. Each output applies $P$ to an independent uniform ordered list of distinct positions in the same uniform $n$-bit word. Write $k$ for the number of distinct slots appearing in the quadratic monomials of $P$, and $\tau$ for the least weight of a nonzero Walsh coefficient of its sign.

For $m=\lfloor n^s\rfloor$ with $s>0$ fixed, the largest acceptance gap over all quadratic output tests goes to zero in probability exactly when

$$
s<\min\{2,(k+1)/2,\tau/2\}.
$$

The same condition holds for linear tests. Both maxima are taken after the host is revealed.

Theorem A proves the upper bound when $k\ge3$, $\tau\ge4$ and $m\le n^{2-\delta}$ for any fixed $\delta>0$. It makes no disjointness assumption on the products. Theorem B combines this result with the collision and dimension obstructions and the single-product and low Walsh cases of [Quadratic fooling up to the three-halves exponent](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/786bd46b8c7d189e0d3c0998a03d7765a0588b0f/papers/quadratic-fooling-three-halves/main.pdf).

## Examples

Let $L_j$ be the parity of $j$ extra bits disjoint from the other slots. Each of the following predicates fools every quadratic test at all fixed exponents $0<s<2$.

- $L_3+uv+uw+vw$
- $L_3+v+u(v+w)$
- $L_4+uv+wx$
- $L_4+(u+v)(w+x)$
- $L_4+u(v+w+x)$
- The selector between two disjoint four-bit parities, previously treated up to $s<17/10$ in [Quadratic fooling for parity selectors](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/7fe094880727183f04e244b2ad887610cf1901ef/papers/quadratic-fooling-parity-selectors/main.pdf).

## Proof

Two repeated triples may have identical quadratic parts. Section 2 replaces the dependent coordinates by affine combinations and proves that independence survives taking the quotient by their linear parts. Section 3 classifies the cancellations of degree-four coefficients. The argument follows a minimal collection of interacting pairs and counts positions shared by their rows. Sections 4 and 5 transfer a bounded-rank correction from monomials to outputs. Section 6 rules out the remaining interactions outside small groups using cubic terms. Sections 7 and 8 control rows made affine under restriction and recover the rank of the original test.

## Scope

This gives a partial answer to [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/). The classification covers every predicate of degree exactly two at fixed powers. For example, $L_4+uv$ has the same least Walsh weight as the examples above and has a lower threshold of $3/2$. The argument leaves a gap for lengths approaching $n^2$ faster than any fixed power below two, including $n^2/\log n$. Predicates of higher degree require additional arguments.

## Reproduction

Run these commands from this directory using Python 3.10 or later and pdfLaTeX with the packages listed in the source.

~~~sh
python3 -I -B rank_check.py > actual.txt
diff -u rank_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The Python program uses only the standard library. It tests 6,092,216 four-row configurations on three active slots and 2,568,065 three-row configurations on four active slots. It computes the kernel over the binary field of the matrix of fourth-degree coefficients. Fixed-seed checks also cover larger configurations and 8,800 hosts with the full linear parts. The finite computations check local identities. The asymptotic proofs have not been formalised in Lean.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
