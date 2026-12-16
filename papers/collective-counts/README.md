# When local counts determine a population

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 19 pages)](counts.pdf) · [LaTeX source](counts.tex) · [Finite checks](check_counts.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

Suppose different tables count observations of the same population. No individual row is identified across the tables. **When do these counts force a unique population of complete rows?**

## Recovering the population

A pin $A$ specifies the letters at a few positions. For up to $2d$ positions, we have nonnegative integer counts $n(A)$ that agree when we sum out positions. The total is $M$. Make one real matrix indexed by all pins of size at most $d$,

$$
K_d[A,B]=n(A\cup B),
$$

using zero for conflicting assignments. A population gives a positive semidefinite matrix because the entries count intersections of sets of rows.

[**Theorem 1, pages 1–5**](counts.pdf#page=1) proves a converse for small totals. If $K_d$ is positive semidefinite and $M<2^{d+1}$, the counts determine exactly one multiset of $M$ full words. Even allowing arbitrary nonnegative real weights gives the same answer. The number of distinct words equals the rank of the matrix.

For example, consistent counts through order four with a positive semidefinite $K_2$ determine a unique population when the total is at most seven. A count of one identifies a row across all the tables. Removing all such rows by an orthogonal projection makes the remaining moment matrix flat. Commuting projections recover the residual support and integer coefficients recover the multiplicities.

With the promise established, the algorithm reads counts through order $d+1$. It follows a smallest positive part of any split until a complete word is determined. It then subtracts that word with its multiplicity and repeats. The query bound is polynomial in the population size. Obtaining the tables or checking the matrix can be expensive.

## A rare observation can certify a genuine coloring

[**Theorem 3, page 5**](counts.pdf#page=5) uses consistency and integrality alone. Suppose equal colors across each edge have count zero. A pin on $s\le2d-2$ vertices with

$$
0<n(A)<2^{2d-1-s}
$$

has a proper extension. Conditional strict majorities give a coloring when every vertex has one. Otherwise, specifying a color at a vertex with no strict majority at least halves the remaining count.

## A large population and a false prediction

[**Theorem 4, page 6**](counts.pdf#page=6) gives an explicit family of triangle-free graphs. All proper 3-colorings satisfy $C=D$. The colorings have rank $N-1$ over the three-element field. We can supply the exact total $M$ in binary and a polynomial-size set of distinct genuine colorings attaining that rank.

There is also a second family of counts on sets of up to a fixed positive fraction of the $N$ vertices.

| Test | True counts | Alternative counts |
| --- | --- | --- |
| Common integer total | $M$ | $M$ |
| Overlap consistency and positive moment matrix | Yes | Yes |
| Exact frequencies through order three on every set avoiding at least one endpoint | Yes | Yes |
| Uniform conditional rule given a region's boundary within an observed set | Yes | Yes |
| Probability that $C,D$ disagree | 0 | $1/8$ |
| Global law on the given graph | Yes | Impossible |

Every alternative table counts all proper colorings of a graph with the same total, differing by a bounded number of edge edits away from the positions in that table. The choice of graph may depend on the observed set. No global distribution on the original graph can give those tables.

### Proof guide

1. [Pages 7–8](counts.pdf#page=7) move one parity defect along a path outside the observed edges. A cut calculation gives one positive matrix across all observations.
2. [Pages 9–12](counts.pdf#page=9) use the four neighbors from [One missing pair in a 3-coloring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c948549e2680be083b1ab8313d51fb3aa03485c/papers/one-missing-pair/pair.pdf#page=2) and the counted switch of [Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf#page=7). Both versions have the same total number of colorings.
3. [Pages 13–14](counts.pdf#page=13) track the at most 16 source signs used per output position. This permits many positions in a single moment calculation even when the observation includes internal checks.
4. [Pages 15–16](counts.pdf#page=15) retain a basis and sample the true law on triples. The sampling method from [The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf#page=9) is extended to dependent linear forms.
5. [Page 17](counts.pdf#page=17) proves the upper bound $1/8$ under the uniform endpoint rule and gives a mixture with separation exponentially close to it that reserves all the counts witnessed by the supplied rows.

## Reproduction and limits

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_counts.py > actual.txt
diff -u expected.txt actual.txt
~~~

The standard-library tests include all 192 consistent binary pair tables on three positions with total one, two or three. They reconstruct 357 generated ternary populations, check 190 extensions on a seven-cycle, and test 386 parity tables on the ten edges of the complete graph on five vertices. The tests verify finite components, including the selector and switch. The asymptotic construction has large constants and is not built in full.

To rebuild the paper with TeX Live and Latin Modern, run

~~~sh
pdflatex -no-shell-escape -halt-on-error counts.tex
pdflatex -no-shell-escape -halt-on-error counts.tex
pdflatex -no-shell-escape -halt-on-error counts.tex
~~~

The main review points are the simultaneous removal of count-one rows, the integrality argument, the locality of changed edges and the comparison of observed auxiliary coordinates. The paper does not claim an optimal population threshold for each $d$. It gives no general algorithm for computing the counts from a graph. No Lean formalization or priority claim is included. Independent review is pending. P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the proofs, checker and manuscript from the proposed question.
