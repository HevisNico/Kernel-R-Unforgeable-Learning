# Literature search log

Kernel R · 20 December 2026

[Related work and review questions](priority.md) · [References in the paper](paper.pdf#page=37)

The search targeted prior results that might already give the sensor thresholds or the two separations. It covered the Kernel R repository, public preprints and bibliographic records. The query descriptions below group closely related searches. This is a targeted comparison, with no claim of exhaustiveness.

| Topic and terms | Sources located | Relevance to check |
| --- | --- | --- |
| Kernel R, cycle basis, short cycles, sensors, inference, expanding fraction | [Research guide](../../RESEARCH.md), [sampling](../memory-and-sampling/memory.tex), [inference](../local-arrow-of-time/inference.tex), [graph limits](../local-arrow-of-time/capacity.tex), [shared randomness](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/145) | Prior cycle filtration, meanings of the loss and order of limits |
| Signed switching, shortest maximal cycle basis, Moore bound for irregular graphs | [Zaslavsky](https://people.math.binghamton.edu/zaslav/Oldcourses/581.F14/course-notes.pdf#page=62), [Chickering et al.](https://doi.org/10.1016/0020-0190\(94\)00231-M), [Alon et al.](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf) | Classical invariants and path counting |
| Spin synchronization, information percolation, homology-changing transitions | [Abbe and Boix](https://arxiv.org/abs/1806.03227), [Polyanskiy and Wu](https://arxiv.org/abs/1806.04195), [Woolls and Pryadko](https://arxiv.org/abs/2011.02603) | Erasure comparison, cycle rank after percolation and effects of quotienting |
| High girth, regular trees, entropy, reconstruction, broadcast surveys and near-critical expansions | [Abbe et al.](https://arxiv.org/abs/2101.12601), [Yu and Polyanskiy](https://arxiv.org/abs/2211.15242v2), [perturbation theory](https://people.lids.mit.edu/yp/homepage/data/isit2021_bot_crit.pdf) | Checked the nontrivial initialization and exceptional case in Theorem 1 of the cavity recursion paper |
| Planted factor graphs, weak recovery, mutual information, logarithmic observation width | [Coja-Oghlan et al.](https://arxiv.org/abs/2007.07494), [Mossel et al.](https://arxiv.org/abs/2406.15957) | Distinguish random ensembles from a worst case over all bounded-degree graphs |
| Tensor prices, local equivalence, normalized joint probability matrix, principal inertia components | [OpenAI](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026), [Calmon et al.](https://arxiv.org/abs/1704.00820) | Keep separate the rank of the observed table and the singular value in an auxiliary experiment |
| Whitney 2-isomorphism, 3-connected graphs, cycle matroids, hyperfiniteness, deletion of edges, short cycles | [Oxley, Section 5.3](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=159), [Elek](https://arxiv.org/abs/math/0608474), [Lovász](https://arxiv.org/abs/2311.03868), [Borbényi et al.](https://arxiv.org/abs/2605.16152v2) | Cycle preservation, rigidity and the separate hypothesis about hyperfinite subgraphs in the measurable setting |
| Regular graphs of large girth, prescribed order, edge switching | [Erdős and Sachs](https://users.renyi.hu/~p_erdos/1963-16.pdf) | Standard existence arguments for the converse in Theorem 17 |

Further checks should look for equivalent statements about bounded-size decomposition under cycle-preserving bijections and entropy formulas for deterministic locally tree-like graphs. The search did not settle priority for these formulations.
