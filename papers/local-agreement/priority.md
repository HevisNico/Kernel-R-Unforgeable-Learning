# Prior work and scope of the claims

Kernel R · 23 December 2026

[Paper](paper.pdf) · [Search notes](search-log.md) · [Checks](checks.txt)

## The closest comparisons

| Source | Result used for comparison | Scope in this note |
|---|---|---|
| [Newman and Sohler, Theorems 3.1 and 3.3](https://cs.haifa.ac.il/~ilan/online-papers/hyperfinite_sicomp.pdf#page=6) | Similar rooted neighbourhood frequencies imply approximate isomorphism on hyperfinite classes. This gives testability for all properties under a hyperfinite promise. | The zero case. We start from an arbitrary family and quantify the remaining error. |
| [Elek, Theorems 4 and 5](https://arxiv.org/pdf/1204.0449#page=4) | Equipartition of statistically close graphs and the comparison of a hyperfinite input to an arbitrary bounded-degree graph of the same order. | The one-sided comparison convention and matching small components are precedents. |
| [Pogorzelski, Sections 2–3](https://arxiv.org/pdf/1304.0945#page=5) | Strong convergence via neighbourhood disagreement under relabelling, including disjoint copies to compare sizes. | Our inputs have equal order. We increase the radius of agreement after taking the worst discrepancy left by local statistics. |
| [Fichtenberger, Peng and Sohler, Theorem 3.2](https://arxiv.org/pdf/1811.02937#page=8) | Canonical testers use rooted frequency information for bounded-degree graphs. | Corollary 3 uses this principle. We include the elementary transcript comparison for the two errors in the paper. |
| [Angel, Hutchcroft, Nachmias and Ray, proof of Theorem 3.2](https://arxiv.org/pdf/1501.04677) | Removal of small-boundary components using percolation. | This is the source of the coin procedure. |
| [Erdős and Sachs](https://users.renyi.hu/~p_erdos/1963-16.pdf) | Existence of regular graphs of arbitrarily large girth. | We use these families for the optimal coefficient, with isolated vertices to vary the density. |

## Internal precedents

[How much irreversibility can local observations miss?](https://zenodo.org/records/25321004) introduces the expanding fraction through a question about unknown dynamics on a given graph. [A canonical core for local expansion](../canonical-core/article/paper.pdf) identifies the limiting mass and provides the stopped removal comparison used on page 3. Those arguments are independent of the graph testing application here. The present proof uses the finite definition and repeats the needed removal estimate.

## Claims to scrutinise

1. The equality between the expanding fraction and the worst limiting discrepancy under one bijection. The upper bound also gives a common induced region with arbitrarily small boundary density. The lower bound compares a witness against copies of slowly growing earlier graphs.
2. The two edit inequalities in Theorem 1, including the factor $1-2/D$ under the normalisation $Dn$. The upper bound retains a tree in each matched cell of the second kind. Both inequalities can be sharp for the same family. The example with subdivisions rules out an edit formula based on $\theta$ alone.
3. The finite estimate in Theorem 2 and its order of quantifiers. The two input graphs need not belong to a common hyperfinite family.

The testability argument is included to explain the operational meaning of the discrepancy. We make no priority claim for the ingredients or the resulting statements. The search did not settle whether an equivalent quantitative theorem appears in another formulation.
