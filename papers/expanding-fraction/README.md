# The expanding fraction

**Kernel R · 23 December 2026 · Research article for independent review**

*Hyperfiniteness, hidden information and local codes*

[Article, 11 pages](article/paper.pdf) · [Annotated review, 16 pages](review/paper.pdf) · [Finite checks](check.py) · [Recorded output](checks.txt) · [Search log](search-log.md)

Could you tell whether a film of blinking lights was running backwards if every small group looked equally plausible in either direction? The [first page](article/paper.pdf#page=1) connects this question to hidden memory and local codes.

The [definition and example](article/paper.pdf#page=2) compare two graphs with twelve vertices, fifteen edges and the same degree sequence. Cutting either into pieces of at most three vertices costs seven edges. The largest selection that expands through triples at threshold one has eight vertices in one graph and twelve in the other. These are finite scores. Theorem 1 shows how large a difference can persist as the graphs grow.

## What the paper proves

For a degree bound $D\ge3$ put $\lambda_D=(D-2)/2$. For a family of finite hosts take the supremum of each cost per vertex at piece size $K$, then let $K$ grow. Denote the limits for fractional covers, fractional partitions and integral partitions by $c_F,c_P,c_S$. [Theorem 1](article/paper.pdf#page=4) gives

$$
0\le c_F\le c_P\le c_S\le\lambda_D\theta .
$$

At zero fractional cover cost the expanding fraction vanishes. At any common cost $0<c\le\lambda_D$, every $t$ in $[c/\lambda_D,1]$ is attained as $\theta$.

For fixed $D,c$, the sequences for different $t$ consist of connected graphs with the same degree counts at each index. For every $K\ge1$ and each $X$ in $\{F,P,S\}$,

$$
\sup_{j\ge3} X_K(G_j)=\lim_{j\to\infty} X_K(G_j)=c+\frac{1}{K}.
$$

- [Page 5](article/paper.pdf#page=5) gives a regular base with long divisible cycles. At $K\le j$ the forest lower bound and an exact partition certify the same optimum in all three problems.
- [Page 6](article/paper.pdf#page=6) covers the initial terms as well. If the cycle system has $r$ cycles on $m$ original vertices, the expanded order $n$ satisfies $cn\ge\lambda_Dm+r$. This pays for the last, possibly incomplete piece of each cycle. Moving subdivision vertices between a long chain and short paths changes the expanding fraction.
- [Page 9](article/paper.pdf#page=9) specializes the construction to $D=3$ and $c=1/4$. The same three cost curves allow every expanding fraction from one half to one.

Individual costs for $K>j$ and rooted neighbourhood laws can differ. The result concerns splitting the host by cutting edges. Balanced vertex separators of the check connectivity graph are a separate quantity.

## Reading across the project

[Pages 2–3](article/paper.pdf#page=2) connect small-scale expansion, the non-hyperfinite mass of a local limit, and the derivative of a capped boundary-weight optimum. [Pages 7–9](article/paper.pdf#page=7) apply earlier project results on hidden information and on local classical and stabilizer codes under their stated hypotheses. Growing distance and optimization over fixed finite radii are essential. [Pages 10–11](article/paper.pdf#page=10) give the points of comparison and the sources for the rate formulas.

The [review](review/paper.pdf) separates earlier definitions and proof techniques from the precise claims that need scrutiny. Two examples distinguish the expanding fraction from [Tserunyan’s hyperfinitizing vertex-price](review/paper.pdf#page=3) and [uniform metric sparsification in the sense of Chen, Tessera, Wang and Yu](review/paper.pdf#page=14). The review gives [a derivation of the scalar identity](review/paper.pdf#page=4) from boundary weights and marked limits. It compares [finite location](review/paper.pdf#page=6), [separator and coding results](review/paper.pdf#page=9), and [information rates](review/paper.pdf#page=12). The [search record](search-log.md) has 42 groups and 75 query strings. See [the evidence limits](review/paper.pdf#page=16) before attributing priority.

## Reproduction

From this directory use Python 3.10 or later with assertions enabled and a recent TeX Live installation with the packages listed in each layout.tex.

~~~sh
sh test.sh
sh article/build.sh
sh review/build.sh
~~~

Both build scripts run pdfLaTeX twice with shell escape disabled. The two source directories are self-contained. The finite checks use only the Python standard library. The recorded run used Python 3.12.16.

- The script exhausts the 4,096 vertex subsets of each twelve-vertex graph, computes integral costs by dynamic programming and verifies matching rational primal and dual certificates. It checks the capped weights separately.
- On 44 additional instances it checks all 154,984 connected sets through the specified cutoffs and verifies the path partitions. These graphs use explicit small bases.
- On 90 further examples with one to three cycles it checks the rounding and the actual cut count of the constructed partition at every size from one through the graph order, 14,472 cases in total. For large pieces these are upper bounds. The code only asserts the exact formula through the guaranteed cutoff.

Finite calculations cannot establish the limiting arguments, the operational theorems or priority. There is no Lean formalization of this article. Independent review is pending. Research roles and AI use are stated on the last page of each document.
