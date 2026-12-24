# Prior work and scope

Kernel R · 23 December 2026

[Paper](paper.pdf) · [Reading guide](README.md) · [Search notes](search-log.md)

The size of the giant and its excess are classical. The question here is whether those single-graph statistics govern **optimal comparisons of two independent inputs**, including the location of disagreement and the radius needed to observe it. No priority claim is made.

## External precedents

| Source | Relevant result or method | Role here |
|---|---|---|
| [Janson, Corollary 1.5](https://arxiv.org/pdf/math/0609802) | Probability of simplicity for the configuration model. | The limiting probability for cubic graphs is $\exp(-2)$. This allows conditioning on simplicity. |
| [Janson, Theorem 3.9](https://arxiv.org/pdf/0804.1656#page=13) | Bond percolation with a prescribed degree sequence. | Supplies the giant size. Its vertex and edge formulas also yield the leading cycle rank of the giant. |
| [Krivelevich, Lubetzky and Sudakov](https://arxiv.org/abs/1803.11553) | Sharp percolation asymptotics on regular high-girth expanders. | Related geometric estimates in a different model. We use Janson for the random inputs. |
| [Ding, Kim, Lubetzky and Peres](https://arxiv.org/abs/0906.1839) | The barely supercritical Erdős–Rényi giant has a description using long geometric paths. | A precedent for the length scale. Theorem 3 uses the split distribution of the percolated cubic tree to bound neighbourhood agreement. |
| [Aldous and Lyons](https://arxiv.org/pdf/math/0603062#page=11) | Unimodularity, ends and invariant amenability. Finite random weak limits obey the mass-transport principle. | [Pages 11–12](paper.pdf#page=11) count directed paths in a marked local limit. The orientation may be chosen using both entire inputs. |
| [Lovász](https://doi.org/10.1016/j.jctb.2024.08.001) | Convergence of normalised matroid rank under bounded-degree local convergence. | Subtracting $(n-c)/n$ from the edge density gives normalised cycle rank. [Page 5](paper.pdf#page=5) gives the tree formula and a finite pruning bound. |
| [Newman and Sohler](https://doi.org/10.1137/120890946) and [Elek](https://arxiv.org/abs/1204.0449) | Local frequencies and global matching in hyperfinite graph families. | The argument on [page 6](paper.pdf#page=6) matches pieces using local marks. For the edge upper bound it suffices to control the number of pieces. |
| [D'Ascenzo and Michielan](https://arxiv.org/abs/2610.41735) | For independent unthinned regular graphs of fixed degree at least three, the maximum overlap has leading term $n$ and surplus of order $n/\log n$. The upper bound counts common cores. | This is a close precedent for [page 8](paper.pdf#page=8). Our count only rules out linear common cycle rank. It applies after independent thinning. |

## Internal precedents

[A canonical core for local expansion](../canonical-core/article/paper.pdf) gives the finite witness definition and the limiting interpretation of the expanding fraction. [Can one bijection match the local views?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/b8e80846191bc6827578b86773b8b45470d96d7c/papers/local-agreement/paper.pdf) relates this mass to the worst limiting vertex discrepancy. Its normalisation for edges divides by $Dn$. The present note reports insertions plus deletions divided by $n$.

## Questions for independent review

1. Does a previous comparison theorem already give both worst discrepancies for arbitrary bounded-degree tree limits, including the edge coefficient $\mathbb E[(I(o)-2)_+]$?
2. For independent percolated inputs, scrutinise the bound on common rank under **all** bijections and the passage from few component splits to the symmetric difference estimate (7).
3. In the proof of Theorem 3, check that the orientation argument is uniform over optimisers. Branch spacings have their original law conditional on a branch at the root. No independence of the orientation from those spacings is assumed.
4. Is the scale of the radius in Theorem 3 known for this particular comparison? The constants in the two bounds are far apart. An exact constant, a limiting profile and a result with $p$ varying with $n$ remain open in this note.
