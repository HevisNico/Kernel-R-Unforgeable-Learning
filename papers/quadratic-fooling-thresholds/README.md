# Two sharp thresholds for quadratic tests of random local functions

**Nicolas Breuillaud** · [Paper · 20 pages](main.pdf) · [LaTeX source](main.tex) · [Finite checks](criterion_check.py) · [Recorded results](criterion_results.txt)

Each of $m$ outputs applies a fixed Boolean predicate to an independent uniform ordered list of distinct positions in one uniform $n$-bit seed. After seeing all the lists $H$, an observer chooses any quadratic polynomial in the outputs over $\mathbb F_2$. Write $D_2(H)$ for the maximum absolute acceptance gap from uniform.

[Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks when this gap vanishes. The paper gives two explicit thresholds and a general criterion in terms of finite counts.

## Sharp thresholds

All displayed inputs are distinct within one row. All sums are over $\mathbb F_2$. The results apply to arbitrary sequences of positive output lengths.

| Predicate | Necessary and sufficient condition for $D_2(H)\to0$ in probability | Proof |
| --- | --- | --- |
| $x_1+x_2+\mathrm{Maj}_3(z_1,z_2,z_3)$ | $m=o(n^{3/2})$ | Theorem A, Sections 1 and 3 |
| $x_1+x_2+x_3+x_4+\sum_{j=1}^b z_{2j-1}z_{2j}$ for fixed $b\ge4$ | $m=o(n^2)$ | Theorem B, Sections 1 and 4 |

For the first predicate this includes $m=\lfloor n^{7/5}\rfloor$ and $m=\lfloor n^{3/2}/\log n\rfloor$. For four products it includes $m=\lfloor n^2/\log n\rfloor$. The sufficient direction of Theorem B holds for any fixed number of parity positions at least four.

**Why a triangle helps.** Majority on three bits is the sum of the three pairwise products. Section 3 compares all private edges of a row with those of one common reference row. A mutual interaction between two ordinary triangles then forces an adjacency or intersection for every pair of edges. This reduces the number of candidate pairs enough to work with two parity positions.

**Why there is no logarithmic loss for disjoint products.** Once the fourth-degree coefficients vanish, a high-rank test would force a long sequence of rows. An ordinary step restricts the next two edges to the six ordered partitions of a four-set. A step allowing a wider choice requires an extra position in the exposed set. Section 4.4 counts the paths uniformly over the possible tests.

## Relation to earlier work

The [companion paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049/papers/boolean-quadratic-tests/main.pdf) handles Tri-Sum-And and gives earlier bounds from parity positions and top monomials. Its three-label criterion does not apply to the triangle above. For four parity positions and four products its degree bound reaches $n^2/\lceil\log n\rceil^{1200}$. For the majority example its short-stretch theorem covers $m=\lfloor n^{1+\epsilon}\rfloor$ with fixed $0<\epsilon<1/10$.

Section 1.3 distinguishes quadratic tests over $\mathbb F_2$ from parity tests and low-degree real statistics. It also compares the random lists here with designed hosts and explains why results for sums of independent sources do not apply directly. Section 5.3 relates the finite criterion to the derivative approximations of Bogdanov and Viola and of Kaufman, Lovett and Porat.

## A criterion for all predicates

Theorem C constructs integers $b_j(P,n)$ from the predicate and seed length alone. For every fixed Boolean predicate $P$,

$$
D_2(H)\xrightarrow{\Pr}0 \quad\Longleftrightarrow\quad
\text{for each fixed integer } j\ge2,\ \ m(n)<b_j(P,n)\ \text{eventually}.
$$

Section 5 counts sets of rows by testing linear dependence, membership in lists of biased seed polynomials, and the rank of a solution to a binary linear system. For fixed $j$, arity $d$ and degree $D\ge2$, the deterministic time bound is $2^{O_{d,j}(n^{2D-1})}$. Corollary 5.1 gives a numerical approximation to the expected gap with additive error at most $3/(4\max(2,\lceil\log n\rceil))$.

The counts can be expensive to estimate asymptotically. For instance, for **five** parity positions and four disjoint products, Theorem B proves convergence for $m=o(n^2)$ and Proposition 5.2 forces gap at least $1/4$ with high probability at $m\sim0.288n^2$. Theorem C of [Quadratic tests of random local functions at the degree bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/309c61de8a346d0383af47373b5e4f87fa4b3a49/papers/quadratic-tests-at-positive-density/main.pdf) gives convergence for $m\le0.1901824n^2$, including $m=\lfloor n^2/10\rfloor$. By removing dependent quartic equations, that paper obtains a gap of at least $1/2-2^{-\Omega(n^2)}$ with high probability at $m\sim0.287640n^2$. For five parity bits and three products, the corresponding coefficients are $0.2175834$ and $0.282630$. The sharp transition constant remains open.

The [joint response analysis](../quadratic-bias-and-joint-responses/README.md#density-bounds) raises the sufficient coefficients for five parity bits to $0.230371$ for three products and $0.202850$ for four. See [the eleven-bit example](../parity-threshold-quadratic-relations/README.md#scope-of-the-dichotomy) for the corresponding parity and quadratic gaps.

## Reproducibility

Run the following commands in this directory with Python 3.10 or later. The program uses only the standard library and exact arithmetic. The recorded run used Python 3.12.16.

~~~sh
python3 -I -B criterion_check.py > actual.txt
diff -u criterion_results.txt actual.txt
~~~

| Calculation | Coverage |
| --- | --- |
| Incidence counts and the additive estimate | 12,950 row subsets for XOR-AND, with a direct search over the quadratic tests. The largest observed approximation error is $1/8$. |
| Cyclic six-input predicate | All 64 seeds and 1,024 quadratics up to a constant. The optimal gap is $3/16$, compared with $7/64$ below rank four. |
| Rank and reconstruction | 180,800 subspace and offset pairs, and all 32,768 triples of five-bit directions for a one-error check. |
| Triangle restrictions | 528 cross graphs and 101,150 restrictions with private edges and zero quadratic sum. |
| Disjoint products | 423 slot patterns in the deletion lemma and 265,720 local patterns in the continuation argument. |

The program tests finite identities. It builds the small lists directly and checks the reconstruction step separately. The probability bounds and the asymptotic arguments have not been formalised in Lean.

To rebuild the PDF, use TeX Live with pdfLaTeX, Latin Modern and Charter. The bibliography is inline.

~~~sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
~~~

[Documentation licence](../../LICENSE-docs.md)
