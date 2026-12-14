# Sharp parity bias in random local functions

**Nicolas Breuillaud** · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](bias_check.py) · [Recorded output](bias_results.txt)

## How small can the largest parity bias be?

Each of $m$ outputs applies a common predicate to an independent uniform ordered list of $d$ distinct positions in the same uniform $n$-bit word. The lists are public. After seeing them, a test chooses a nonempty set $I$ of outputs and sums them over $\mathbb F_2$. Write

$$
\beta_I=\left|\mathbb E_x(-1)^{\sum_{i\in I}F_i(x)}\right|,\qquad
\mathcal B=\max_I\beta_I,\qquad J=-\log_2\mathcal B,\qquad K=\min_{\beta_I>0}|I|.
$$

The largest parity acceptance gap is $\mathcal B/2$. Every set of fewer than $K$ outputs is jointly uniform. A larger $J$ means a smaller maximum bias.

At $m=\lfloor n^2/3\rfloor$ and every fixed $d\ge10$, Theorem B determines the optimal exponent among all predicates of degree at most two.

$$
\max_{\deg P\le2} J(P)=n^{\gamma_d+o(1)},\qquad
\gamma_d=1-\frac{2}{\lfloor4(d-3)/5\rfloor}
$$

The exponent converges in probability over the random lists. The proof gives an explicit construction and two universal obstructions. A short dependency among Walsh masks yields a biased parity. A small set of seed positions can also make many outputs affine after restriction. Both bounds are needed.

## The optimal leading constant at eleven slots

Theorem A gives the sharper answer at $d=11$. Write $L=z_1+\cdots+z_5$, $z_6=y_3$ and $u_i=x_i+y_i$. Compare the two predicates

$$
\begin{aligned}
 P &= L+x_1y_1+x_2y_2+x_3y_3,\\
 Q &= L+z_6+x_1+x_2+u_1u_2+(u_1+u_2)x_3.
\end{aligned}
$$

The following first-order estimates hold in probability at $m=\lfloor n^2/3\rfloor$. Constants are rounded.

| Predicate | First biased support $K$ | Negative log bias $J$ | Largest quadratic acceptance gap |
| --- | ---: | ---: | ---: |
| $P$ | $0.386746\,n^{1/3}$ | $1.160237\,n^{1/3}$ | $1/2$ |
| $Q$ | $0.194478\,n^{2/3}$ | $0.194478\,n^{2/3}$ | $1/2$ |

The leading constant for $Q$ is $e(3/2)^{1/3}/16$. Up to slot permutations and complementation of the output, the only quadratic predicates attaining this leading constant are $Q$ and $Q+x_3$. The general construction of Theorem B achieves the same exponent here with a smaller constant, $e(3/4)^{1/3}/16$. Section 8.5 explains the factor $2^{1/3}$ and the role of the two minimum-weight masks of $Q$.

The [earlier separation result](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/b7b428bf06bb0900524f3e68c74ef55c1dbffea0/papers/parity-threshold-quadratic-relations/main.pdf) established that the parity gap of $P$ vanishes while the quadratic gap tends to $1/2$. Here $J=3K$ with high probability for $P$, and the biased parities on exactly $K$ outputs are precisely the maximisers. The paper includes the arguments it needs from the earlier work, with attribution.

## Other results and limits

- **Theorem C** determines the leading constants for $K$ and $J$ for a parity on $a\ge5$ slots plus $b\ge3$ disjoint products in the stated range of lengths. At $a=2b+2$ the best parity starts using a linear number of outputs even though the first biased support remains sublinear.
- **Theorem D** determines $K$ for a fixed predicate of any degree with least nonzero Walsh weight $a\ge3$ when $n^{2a/(a+2)}=o(m)$ and $m=o(n^{a/2})$. For the parity predicate this is the minimum distance of the code with independent uniform weight-$a$ columns in its parity check matrix.
- **Theorem E** gives a Poisson approximation for the counts near the first biased support for five linear slots and disjoint products. For $P$ above it gives $K=(e\,3^{2/3}/5^{5/3})n^{1/3}+(\log n)/9+O_{\Pr}(1)$, with natural logarithm.

The optimality statements concern the random-list model with a common predicate. The constant at eleven slots is for $m=\lfloor n^2/3\rfloor$. The paper leaves the general quadratic-test problem in [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/) open, including the sharp transition for the quadratic gap at smaller densities.

## Theorem D and earlier work

The parity specialisation uses the fixed-column-weight ensemble studied by [Litsyn and Shevelev, Section VI](https://doi.org/10.1109/18.992777). Two precedents are particularly close.

- [Feige, Kim and Ofek, Appendix B.2](https://www.wisdom.weizmann.ac.il/~feige/Microsoft0407/witness.pdf) obtain two-regular witnesses with the same leading number of edges at $a=3$, $m\sim n^{7/5}/6$ in the independent-edge model.
- [Babakhani et al., Theorem C.14](https://arxiv.org/abs/2610.40941) give the same first-moment constant for even covers by first fixing the level at $m=Cn^{a/2}$ and then taking large levels.

Theorem D controls both sides of the typical minimum when the support size grows with $n$ and $m/n^{a/2}\to0$. For a general Boolean predicate, $w$ nonzero Walsh coefficients at minimum weight change the threshold by $w^{-2/(a-2)}$.

## Why the Poisson comparison converges slowly

For $P$ at $m=\lfloor n^2/3\rfloor$, let $M_t$ be the number of possible supports times the probability of bias for one specified support **conditional on its product endpoints being distinct**. The table compares $M_t$ with the moving Poisson mean $\lambda_t$ of Theorem E at the two integers around $y=T+(\log T)/3$.

| $n$ | Lower $t$ | $M_t/\lambda_t$ | Upper $t$ | $M_t/\lambda_t$ |
| ---: | ---: | ---: | ---: | ---: |
| $10^8$ | 181 | 1.02114 | 182 | 1.06338 |
| $10^9$ | 388 | 1.00578 | 389 | 1.02418 |
| $10^{10}$ | 835 | 1.00693 | 836 | 1.01628 |
| $10^{11}$ | 1797 | 1.00362 | 1798 | 1.00803 |

Section 7.1 proves that $\log(M_t/\lambda_t)=(\log T)^2/(12T)+O(\log T/T)$ in this window. It gives the same expansion for the unconditional mean. The last column of the [full output](bias_results.txt) uses the finite-size approximation $\widetilde\lambda_t$ whose relative error is $O(1/T)$. These rates concern first moments only.

The program counts the odd positions in two halves of the support. Conditional on their sizes the two odd sets are independent and uniform, so their probability of matching is explicit. Both rounding directions of 32-digit decimal arithmetic give the same eight displayed decimal places for each conditional mean. Through $10^8$ the program also checks the enclosures against full integer counts. The Poisson predictions and ratios use floating point.

## Reproduction

Run these commands from this directory using Python 3.10 or later and pdfLaTeX with the packages listed in the source.

~~~sh
python3 -I -B bias_check.py > actual.txt
diff -u bias_results.txt actual.txt
export SOURCE_DATE_EPOCH=1797206400
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

The standard-library program checks the Walsh spectra, the graph and cover bounds, the eleven-slot classification, threshold inequalities and the derivative identity. It enumerates 33,866 labelled graphs on two to six vertices, checks 45 overlap cases, 32,768 block matrices, 19,840 restrictions and 185,318 lists for the conditional counting formula. The finite checks do not certify the asymptotic proofs, which have not been formalised in Lean.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
