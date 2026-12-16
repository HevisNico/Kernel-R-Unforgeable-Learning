# Reset experiments, third moments and coloring

[Paper](reset.pdf) · [Search log](searches.csv) · [Finite checks](check_reset.py)

The comparisons below are scoped to this observation model. The searches on 16 December 2026 do not establish priority.

## Separate draws

Sampling independent uniform symbols with one linear relation is a standard way to obtain independence of all proper subsets. The experiment here imposes the relation on colors at one hidden vertex. It lifts the symbols to full colorings by symmetry, so deleting any one complete draw gives the product law.

The row-index comparison on p. 10 conditions on the equality pattern of three indices and averages over distinct rows. For the general context see [Diaconis and Freedman on finite exchangeability](https://statistics.stanford.edu/technical-reports/finite-exchangeable-probability). Our symmetry is relabeling **row indices**. It does not impose an ordering symmetry on the slots. The three pattern weights here follow from the pairwise uniform marginals.

## Identifying the phase matrix

[Anandkumar et al.](https://jmlr.org/papers/v15/anandkumar14b.html) study moment tensors for latent variable models. [Oeding, Robeva and Sturmfels](https://arxiv.org/abs/1504.08049) study symmetric tensors decomposed into frames. [Bandeira et al.](https://arxiv.org/abs/1712.10163) study recovery from invariants under group actions. These provide context for the use of low-order moments and for the distinction between exact identification and estimation from samples.

In Theorem 4 the columns are those of one real positive semidefinite matrix $G$ with diagonal one. The observed tensor is the sum of their cubes, scaled by the number of vertices. Linear dependence and repetitions are allowed. The flattening recovers the range because squaring a ternary character conjugates it. After compression to that range, the logarithm of the relative positive definite matrix annihilates the whitened tensor under the infinitesimal action. Contraction against the whitened random phases gives the trace comparison. This identifies the specific matrix among the positive semidefinite solutions of minimum trace. It says nothing about the uniqueness of arbitrary decompositions of a symmetric tensor.

## Graphs and observations

[Martín](https://arxiv.org/abs/1104.0510) studies implicit relations under precoloring constraints. [Greenwell and Lovász](https://doi.org/10.1007/BF01886093) study product coloring. The short argument on p. 7 for the direct product of two triangles is included for completeness. The chain of triangles allows all the common colorings to come from one factor and exactly six rare colorings from the other. The estimates on pp. 8–9 use the independent coordinates of the uniform anchor to cancel mixed terms. The final testing argument uses standard divergence and concentration inequalities.

[One missing pair in a 3-coloring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c948549e2680be083b1ab8313d51fb3aa03485c/papers/one-missing-pair/pair.pdf) and [When local counts determine a population](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf) study observations within a population. Here the reader observes one position per draw under a specified joint law across draws. The model assumes an actual population. The sample lower bounds would cease to apply if the reader received the labeled graph.

## Four-position integer tables

[When local counts determine a population, Theorem 1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf#page=1) guarantees a unique population through mass seven at order four under consistency, integrality, nonnegativity and positivity of the degree-two matrix. It also recovers the support size from rank. [Laurent](https://ir.cwi.nl/pub/11668/11668D.pdf) discusses the flat extension principle. The cube at mass eight has eight distinct rows but the matrix has rank seven.

The appendix extends existence and uniqueness through mass nine. For integer tables the elementary square in Appendix A also gives entrywise nonnegativity for mass below 24. This last number is an exact threshold only for that positivity implication.

After reduction, the columns at mass eight have the local balance of a binary orthogonal array of strength two. See [Sloane's directory of orthogonal arrays](https://neilsloane.com/oadir/index.html) for the standard design objects. Here we start only from separate tables. At mass nine the reduction subtracts one common pattern without assuming there is already any realization. A three-index eigenvalue test proves the remaining moment matrix positive. The resulting signed Gram relations force agreement with one cube even on sets of columns outside the chosen coordinates.
