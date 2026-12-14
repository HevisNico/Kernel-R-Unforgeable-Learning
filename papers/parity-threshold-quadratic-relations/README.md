# When parity tests miss quadratic relations

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](threshold_check.py) · [Recorded output](threshold_results.txt)

## One predicate, three lengths

Each output applies the same predicate to an independent uniform ordered list of distinct positions in a common uniform seed of length $n$. The lists are public. Let $D_r$ be the largest absolute difference in acceptance probability between this output and a uniform word, over all tests of degree at most $r$ over $\mathbb F_2$.

Consider the following predicate on eleven bits.

$$
P=x_1+x_2+x_3+x_4+x_5+z_1z_2+z_3z_4+z_5z_6.
$$

The entries are limits in probability for $m=\lfloor cn^2\rfloor$.

| $c$ | Parity gap $D_1$ | Quadratic gap $D_2$ | Result |
| ---: | ---: | ---: | --- |
| $1/5$ | $0$ | $0$ | [Earlier convergence bound, Theorem C](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cf0a45a0a3a1d67006a7bef9ecce458bf2d5ae33/papers/quadratic-bias-and-joint-responses/main.pdf) |
| $1/3$ | $0$ | $1/2$ | Theorem A |
| $1/2$ | $1/2$ | $3/4$ | Theorems B and C |

At $c=1/3$, for each fixed $0<\gamma<1/3$, both $D_1$ and $|D_2-1/2|$ are at most $2^{-n^\gamma}$ with high probability. Gaussian elimination finds a quadratic test that is constant on the image and has gap tending to $1/2$. Requiring all the independent relations simultaneously accepts at most a $2^{-\Omega(m)}$ fraction of uniform words.

## The threshold

Let $D\ge2$ be the degree of the predicate. Suppose the $b\ge D+1$ monomials of degree $D$ are pairwise disjoint and every nonzero Walsh coefficient of the sign has weight greater than $2D$. Write $\lambda$ for the positive limit of $m/\binom nD$, and $\alpha_b$ for the classical $b$-XORSAT threshold defined in Section 2.

- For $\lambda<\alpha_b$, every nontrivial output parity has a vanishing gap, with a bound of the form $2^{-n^\gamma}$ for some $\gamma>0$.
- For $\sqrt{2/\binom{2D}{D}}<\lambda<\alpha_b$, the optimal quadratic gap tends to $1/2$.
- For $\lambda>\alpha_b$, the parity and quadratic gaps equal $1/2$ and $3/4$ respectively with high probability.

The proof bounds the probability that a sum of a positive fraction of the rows of a sparse binary matrix has small Hamming weight. The exponential error bound survives conditioning the top monomials in every row to use distinct seed positions. A matching argument then treats parities that are biased even though their top part does not vanish.

## Scope of the dichotomy

For any map of bounded degree with sufficiently small parity gap, Section 6 characterises tests with gap close to $1/2$. They are precisely the nonconstant quadratic polynomials that are constant on the image. Smaller gaps can still persist. With specially chosen lists, the eleven-bit predicate at $m=\lfloor n^2/5\rfloor$ can have $D_1\to0$, $D_2\to1/4$ and no exact relation. This construction concerns deterministic hosts.

The result gives a partial answer to [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/). The [fixed power classification](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/7f9d74435e77a7e5ec763b4bdbf3217a676af5cd/papers/quadratic-predicates-subquadratic-lengths/main.pdf) for degree-two predicates does not extend unchanged to constant multiples of $n^2$. The sharp quadratic threshold for the eleven-bit example is still unknown. Combining [the earlier obstruction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/309c61de8a346d0383af47373b5e4f87fa4b3a49/papers/quadratic-tests-at-positive-density/main.pdf) and the convergence bound above with this paper gives the following for $m\sim cn^2$.

- For $0<c\le0.230371$, the quadratic gap vanishes.
- For $0.282630\le c<\alpha_3/2$, the quadratic gap tends to $1/2$ while the parity gap vanishes.
- For $c>\alpha_3/2$, the quadratic gap equals $3/4$ with high probability.

Here $0.45896763830<\alpha_3/2<0.45896763835$. The quadratic transition between the first two ranges and the behaviour at the parity threshold remain open.

## Reproduction

Run these commands from this directory using Python 3.10 or later and pdfLaTeX with the packages listed in the source.

~~~sh
python3 -I -B threshold_check.py > actual.txt
diff -u threshold_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The Python program uses only the standard library. It brackets three thresholds by rational arithmetic and checks the derivative identity, the Walsh coefficients, the deletion rule on 531,441 allocations, the round index on 729 trees and the chosen-list construction at its smallest size. The asymptotic proofs have not been formalised in Lean.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
