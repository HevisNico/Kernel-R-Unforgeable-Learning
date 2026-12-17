# Related work and assumptions

[Back to the paper](memory.pdf) · [Proof guide](README.md)

## Which information measure is being used?

Samuel Sattath, [ITs, a structure sensitive information theory](https://arxiv.org/abs/cs/0607010) (2006). See [Theorem 1.3.5](https://arxiv.org/pdf/cs/0607010#page=9) for the branch-length formula and [Theorem 1.4.3](https://arxiv.org/pdf/cs/0607010#page=13) for a coding theorem. Our distance on the support is the minimum possible largest Hamming step along a path. With its merge radii as heights, summing the entropies of the components is precisely Sattath's ultrametric entropy. His coding model prices decisions in a tree whose leaves represent symbols. Here the generator runs separate trees for output positions on the same independent fair tape.

Benjamin Allen, Mark Kon and Yaneer Bar-Yam, [A New Phylogenetic Diversity Measure Generalizing the Shannon Index and Its Application to Phyllostomid Bats](https://doi.org/10.1086/600101) (2009). Their phylogenetic entropy gives a related sum weighted by branch lengths and descendant mass. We use a hierarchy determined by the output support. There is no evolutionary assumption.

The memory experiment uses elementary finite-state convergence within each component. It describes what survives **after** mixing at a given move radius. It does not specify how quickly equilibrium is reached. The connected example on page 21 is one reason the distinction matters.

## Local generation and codes

- Emanuele Viola, [New Sampling Lower Bounds via the Separator](https://doi.org/10.4230/LIPIcs.CCC.2023.26) (2023). Background on sampling with decision forests and cell probes. Our charge is the sum of expected adaptive path lengths, with no free shared state.
- Yaroslav Alekseev, Mika Göös, Konstantin Myasnikov, Artur Riazanov and Dmitry Sokolov, [ECCC TR25-177](https://eccc.weizmann.ac.il/report/2025/177/). Their permutation problem uses uniform random input cells from an alphabet of size $n$. In our training application a restricted family of compatible permutations is sampled from binary randomness.
- Arya Mazumdar, Venkat Chandar and Gregory W. Wornell, [Update-Efficiency and Local Repairability Limits for Capacity Approaching Codes](https://arxiv.org/abs/1305.3224). For a linear encoder a single input change affects the weight of the corresponding generator vector. Our linear cost is the sum of these weights. The optimization in Theorem 1 permits arbitrary adaptive trees implementing any generator of the target distribution, including redundant randomness.
- J. D. Horton, [A Polynomial-Time Algorithm to Find the Shortest Cycle Basis of a Graph](https://doi.org/10.1137/0216026) (1987). The minimum-weight basis algorithm and the cycle-space optimization are classical. Corollary 5 interprets their value as a local sampling optimum.

## Probabilistic ingredients

- Leonard Gross, [Logarithmic Sobolev Inequalities](https://doi.org/10.2307/2373688) (1975). Page 11 proves the required cube inequality from the two-point inequality and tensorization. Natural logarithms enter only through this estimate and the conversion from bits.
- David A. Levin, Yuval Peres and Elizabeth L. Wilmer, [Markov Chains and Mixing Times, first edition](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf#page=196), Example 13.19 and Theorem 13.20. The spectral gap argument for an induced chain uses harmonic extension. We apply the same extension to label indicators, use entropy on the successful subset, then sum across scales and charge changes to complete excursions. The proof in the paper is self-contained.

## Repository sources at the revisions used

| Source | Use in the paper | Dependency |
| --- | --- | --- |
| [#109, replay, pp. 2–3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/621d290730676c863a89f272bf5ef4d24777584b/papers/randomized-boolean-branching-programs/shifted-tables/replay.tex) | Parent planes, recorded rank and the one-dimensional kernel. | Theorem 10 proves its statement for arbitrary partial tables directly. In the one-dimensional case a known outcome leaves at most $k+1$ additional parity answers. The sharp example only addresses general recorded subsets. |
| [#117, direct sampling, Sections 9–10](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e715a2da813c01371b0368cdcc8ef45175d96733/papers/training-order-mixing/sampling.tex) and [training orders](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e715a2da813c01371b0368cdcc8ef45175d96733/papers/training-order-mixing/training-orders.tex) | Section 20 applies (19) to whole names indexed by time. | The application assumes connectivity, the exceptional mass, label separation and the upper bound from those drafts. Equation (19) itself is independent. The companion also gives tail and circuit results outside the scope here. |
| [#123, adaptive cuts](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3c867967286aea89e88c8fde823114483aafec9d/papers/middle-bit-fbdd/main.tex) and [first crossings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3c867967286aea89e88c8fde823114483aafec9d/papers/middle-bit-fbdd/six-fifths.tex) | Motivates checking every depth under an adaptive choice and accounting for merged paths. | Theorem 8 uses prefix masses and a separate bound at nodes. It imports no multiplication estimate and makes no claim about the exponent for computing the middle bit. |
| [#124, conditional laws, Sections 6–7 and 11](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/39aada94df1759c8746cffee4832577176779322/papers/trace-complexity/disclosures.tex) | The affine representation, block involution and fixed-log visit encoding in Section 17. | The comparison (18) holds independently. For the indicated affine questions the comparison applies to every feasible rank. A basis of a different subspace may be required at each leaf. |

## Scope of the literature check

Searches through 17 December 2026 included “ultrametric entropy”, “phylogenetic entropy”, “linear code sampling decision forests”, “minimum weight generator basis”, “update efficiency”, “average sensitivity average depth parity” and “harmonic extension induced chain”. The aim was to check the identity of the measure, distinguish sampling models and identify standard arguments. Terminology differs across these literatures. This is a targeted comparison and establishes no priority claim for the proposed results.
