# When the sign matters

**Kernel R · 24 December 2026 · Research article for independent review**

*Fractional separation and a magnetic test*

[Article, 16 pages](article/paper.pdf) · [Annotated review, 7 pages](review/paper.pdf) · [Finite checks](check.py) · [Recorded output](checks.txt) · [Search log](search-log.md)

Start a magnet with all spins up. A field pointing down earns a credit. A field pointing up costs just as much. Each site earning credit has to retain a high probability of pointing up. Can paying for support increase the net score?

[The opening page](article/paper.pdf#page=1) explains how the gain can approach a factor of two on graphs where every site has three neighbours. The first-order response to a weak field is the same in both experiments.

## Where the factor two comes from

At cutoff $k$, give each connected piece $A$ of at most $k$ vertices a nonnegative weight $x_A$. Minimize the sum of the weighted edge boundaries divided by twice the graph order.

| Cost | Load at every vertex | Dual vertex prices |
| --- | --- | --- |
| Fractional cover $F_k$ | At least one | Nonnegative |
| Fractional partition $P_k$ | Exactly one | Signed |

Take the supremum of each cost over a bounded-degree family at every cutoff, then let the cutoff grow. [Theorem 1](article/paper.pdf#page=2) gives connected cubic examples with $\theta=1$ and

$$
0<c_F\le c_P\le 2c_F,\qquad c_P>(2-\varepsilon)c_F
$$

for any prescribed $\varepsilon>0$. The degree bound stays three. The family depends on $\varepsilon$.

- [Page 3](article/paper.pdf#page=3) shows the cover on a triangle. One star per vertex of a complex pays for its facets exactly and for its chambers with excess.
- [Page 4](article/paper.pdf#page=4) uses local vanishing of top homology to count the chambers whose facets are all present. In dimension two with $q=13$, the resulting bounds before degree reduction are $F_M\le21/34$ and $P_k\ge11/17$ for a fixed $M$ and cutoffs $k$ tending to infinity.
- [Page 5](article/paper.pdf#page=5) replaces each site by cycles. Rounding the terminals pays separately for a change in cut size and a change in signed price.

## The graphing statement

[Theorem 2](article/paper.pdf#page=6) proves both dual formulas for graphings and gives the same sharp factor on atomless cubic graphings. For the exact marginal of [Lovász, (27)](https://arxiv.org/pdf/1709.03179v2#page=14), the limiting formula needs signed prices. Restricting to nonnegative prices gives the fractional cover value. This supplies a counterexample to [Theorem 16 as stated in arXiv v2](https://arxiv.org/pdf/1709.03179v2#page=19). The [comparison of normalizations](review/paper.pdf#page=2) refers only to that version.

The criterion for vanishing cost and [the support argument](review/paper.pdf#page=4) survive. [Separating graphs and graphings](../separation/README.md) already treats the difference at a prescribed piece size. Its question about the best limiting ratio of integral cost to exact fractional cost remains open here.

## How to read the magnetic test

[Theorem 3](article/paper.pdf#page=9) uses independent rate-one heat-bath clocks, unit ferromagnetic bonds and fields chosen separately at each site. At a positive field cap $h$ the allowed intervals are $[0,h]$ and $[-h,h]$. Scores are net field per vertex. The reliability requirement is marginal at each site under adverse field.

Choose the best graph and field at each deadline. Send the deadline to infinity, then the inverse temperature to infinity. The two scores at cap $D$ are $2c_F$ and $2c_P$. Both have right derivative $\theta$ at zero cap.

- [Pages 10–13](article/paper.pdf#page=10) give the entropy comparison, the repair of overlapping cut constraints and the treatment of neutral spins.
- [Proposition 5](article/paper.pdf#page=14) gives error bounds uniform over families. After the time limit, $\beta h\to\infty$ suffices for both normalized scores to converge to $\theta$ as $h\downarrow0$.
- [Proposition 6](article/paper.pdf#page=15) gives trees of maximum degree three where unrestricted joint convergence fails for signed fields. [Page 6 of the review](review/paper.pdf#page=6) works through the constants at tolerance $1/4$.

## Reproduction

From the repository root run

~~~sh
sh papers/when-the-sign-matters/test.sh
sh papers/when-the-sign-matters/article/build.sh
sh papers/when-the-sign-matters/review/build.sh
~~~

Both source directories contain a layout and a two-pass pdfLaTeX build with shell escape disabled. Use a recent TeX Live installation and Python 3 with its standard library. The test compares the output to [checks.txt](checks.txt).

The [check guide](review/paper.pdf#page=7) distinguishes exhaustive finite tests, exact arithmetic and floating-point tree recursion. The large complexes enter through the theorem of Lubotzky and Meshulam. The tests do not generate those quotients or certify the limiting arguments. Proofs await independent review. There is no Lean formalization or claim of historical priority. Research roles and AI use appear on the last page of each document.
