# Separating graphs and graphings

**Kernel R · 22 December 2026 · Research manuscript for independent review**

[Paper, 11 pages](article/paper.pdf) · [LaTeX](article/paper.tex) · [Prior work and search notes](search-notes.md) · [Check output](checks.txt)

Suppose two networks look identical around a uniformly chosen vertex, at every finite radius. Can it still cost more to cut one of them into finite pieces, even as the size bound grows without limit? [Theorem 5](article/paper.pdf#page=6) gives two graphings for which the answer is yes. Their common local geometry is the line graph of the 10-regular tree. Each vertex of this line graph represents a tree edge. Two such vertices are adjacent when the corresponding edges meet.

The fractional costs agree and tend to 4. In one realization we lift exact partitions into balls. In the other, any comparably efficient partition would force a large set of tree vertices with very few internal edges. A spectral estimate rules it out. The limiting integral cost is at least $4+1/30$ there. Already the fractional cost for pieces of size at most 910 is only $4+5/910$.

## Map to the questions

The reference is [Lovász, Section 5, arXiv v2](https://arxiv.org/pdf/1709.03179v2#page=21). We charge an undirected cut edge once, as in his finite equation (3). For graphings this corresponds to half the symmetric ordered edge measure. See [page 3](article/paper.pdf#page=3) for the conversion.

| Question | Statement in the paper | Where to check |
| --- | --- | --- |
| 1. Can the logarithm be removed? | $F_k\le P_k\le S_k\le 2F_k$ for fractional cover, fractional partition and integral partition costs. This gives $S\le 2P$ in the limit. | [Exchange and cycles](article/paper.pdf#page=2), [Borel descent](article/paper.pdf#page=3) |
| 2. Can a fractional cover be made exact at no extra cost? | On a star with $d$ leaves and $k=d$, the ratio $P_k/F_k=2-2/d$. Its supremum is 2. | [Four vertices](article/paper.pdf#page=1), [general proof](article/paper.pdf#page=2) |
| 3. Does unlimited enlargement suffice? | The Bernoulli example has $S>P_{910}>P$. A locally equivalent graphing has $S=P$. | [Accounting](article/paper.pdf#page=7), [obstruction](article/paper.pdf#page=8), [tiling](article/paper.pdf#page=9) |

The two sharp finite ratios are separate. The cycles keep degree two, and the stars use increasing degree. The optimal ratio in the limiting graphing inequality remains undetermined here.

## What this says about the expanding fraction

A partition is stable when carving any allowed connected set out as a new block cannot lower its cost. [Theorem 3](article/paper.pdf#page=4) recovers $\theta$ from the fraction of vertices near the cut edges of **any** stable partition. First increase the block limit at fixed radius, then increase that radius. [Theorem 4](article/paper.pdf#page=5) recovers the [canonical core](../canonical-core/README.md) in measure on a graphing. In [two finite sequences](article/paper.pdf#page=10) the local limit and $\theta=1$ agree, yet the integral costs stay apart. The order of the two limits for finite sequences is essential.

The proofs use different ingredients. The local move is already in [Gupta et al., Lemma 18](https://arxiv.org/pdf/1804.01366v2#page=14). The capped program and the positive support come from the earlier project work. The line-graph obstruction uses a separate counting argument. See [the comparison](search-notes.md) before attributing novelty.

## Reproduction

From this directory, in an environment with Python 3.10 or later, NumPy and SciPy, run

~~~sh
sh test.sh
~~~

The script runs the two programs with assertions enabled and compares their output to [checks.txt](checks.txt). The reference run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0.

- [check.py](check.py) enumerates all simple labelled graphs on one through five vertices, all block limits up to the number of vertices and all partitions into permissible connected sets. For each of 5,405 graph and size pairs, HiGHS proposes four primal and dual solutions. Rational arithmetic checks feasibility and equal objectives for covers and exact partitions with and without a dual cap of two. It checks (2) at $a=2,b=2/3$, and (1) and the spatial argument for each of 12,043 stable partitions, with expansion threshold one and radii zero through the graph order. It also checks all 42 integer partitions of ten and the numerical margins.
- [check_tiles.py](check_tiles.py) constructs the three finite models with radii one through three, orients Euler tours and checks the five generator permutations. It counts adjacent edge pairs directly for each tiling and for a modified partition with mixed groups. It checks 73,810 reduced words in the finite construction through length five, the first-moment formula at four sizes, and the deletion bound.

For the PDF use TeX Live with the packages in [layout.tex](article/layout.tex), then run

~~~sh
sh article/build.sh
~~~

The script runs pdfLaTeX twice with shell escape disabled and checks the log. The sources and the compiled PDF are included.

## Review status

The tests concern finite calculations. They cannot establish Borel measurability, convergence, the spectral argument, the asymptotic random graph construction or originality. There is no Lean formalization or independent mathematical review of this manuscript. Research roles and AI use are stated on [page 11](article/paper.pdf#page=11).
