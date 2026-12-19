# Priority review for the common limit theorem

**Search date — 17 December 2026** · [Article](capacity.pdf) · [Theorem 1](capacity.pdf#page=5) · [Search strings](search-queries.md) · [Earlier literature notes](related.md)

## Assessment

Several individual parts of the argument have direct precedents. **The search did not identify a statement equivalent to (7), or a result from which all its constants and quantifiers follow directly.** The most specific claim worth reviewing is that the *same number* gives the largest invisible time asymmetry, the largest invisible memory, the ambiguity of the entropy rate, the cost of predicting the next word at each positive Rényi order, and the achievable rate of codes defined by bounded-radius checks.

The physical claim also stands alone. With independent final flips of rate $p$, its value in bits per site and transition is

$$
\theta(\mathcal G)\,(1/2-p)\log_2((1-p)/p).
$$

For the upper bound, two-frame symmetry on every small panel suffices. For sharpness one can require every moving observer with the same width budget to see independent fair bits throughout a movie of any length. This gap between the hypothesis of the bound and the strength of the example makes the result testable against more than one line of earlier work.

The search supports circulating a proposed proof for review. It does not certify first discovery, priority of publication, or correctness. The assessment concerns [the new article](capacity.pdf). The separate diamond-norm and path-algorithm results in this directory would require their own priority reviews.

## What counts as a match?

An earlier result giving just one row below would already narrow the corresponding claim, even with no mention of the other rows. A different name for the graph parameter would be immaterial if the formulas were equivalent.

| Claim tested | Comparison required | Closest results located |
| --- | --- | --- |
| Maximum hidden time asymmetry | Bounded-degree family supplied in advance, locally symmetric stationary pair laws, independent final flips, matching coefficient with long adaptive coin records | Lynn et al. [1–2], Ehrich [5], Aguilera et al. [6], Maes et al. [8], Nishiyama and Hasegawa [9] |
| Maximum one-step memory and entropy-rate ambiguity | Per-site maximum at *arbitrary* panel laws for entropy-rate ambiguity, attained even at the independent fair record | Csóka et al. [14], the Ornstein–Weiss example discussed by Gaboriau and Seward [17] |
| Operational prediction cost | Worst conditional Rényi divergence of a predictor given exact small-panel data, normalized by $1-H_\alpha(p)$ for every fixed $\alpha>0$, including infinity | Nakiboğlu [21], Yağlı et al. [22] |
| Density of locally constrained codes | One binary symbol per given vertex, arbitrary bounded-radius checks, minimum distance tending to infinity, full fraction in (5) with no logarithmic loss | Sipser and Spielman [18], Baspin [20], limited independence via expanders [19] |
| Zero set and quantitative fraction | Small-set expansion in an induced subgraph up to a growing cutoff, supremum of its vertex fraction, then expansion constant decreasing to zero | Schramm [12], Elek [13], local coordination [15–16] |

The table numbers refer to the numbered bibliography on [pages 19–20](capacity.pdf#page=19). The theorem takes a supremum over finite radii **after** the sensor width limit at each fixed radius. At fixed radius a graph may fall strictly below the outer supremum. The graph and the mechanism can vary with the sensor budget. A single finite chain cannot have nonzero divergence and simultaneously pass experiments that include observation of its entire state.

## The closest comparisons

### Irreversibility and hierarchy of observables

1. **Lynn, Holmes, Bialek and Schwab [1–2].** [Short paper, Fig. 1](https://arxiv.org/pdf/2112.14721#page=3) and [long paper, Fig. 4](https://arxiv.org/pdf/2203.01916#page=6). XOR already exhibits time asymmetry invisible at pair order. The hierarchy is an important precursor. That example does not settle how large a signal can remain invisible on arbitrary prescribed networks as the number of observed sites grows. The present model updates synchronously. A statement that the mere existence of hidden higher-order irreversibility is new would be incorrect.
2. **Luppi et al. [3] and Aguilera and Kolchinsky [4].** See the [information decomposition](https://arxiv.org/abs/2308.05664) and [kinetic Ising application](https://artemyk.github.io/assets/pdf/papers/Aguilera_2023_QuantifyingHigherOrderEP.pdf). They give different ways to assign irreversibility to higher orders. Equation (7) optimizes over unknown mechanisms subject to an observation experiment.
3. **Ehrich [5].** [Masked states of a Markov process](https://arxiv.org/pdf/2105.08803). Optimizing over mechanisms compatible with incomplete dynamics is a direct precedent. The masked-state inference problem seeks a lower bound. Our question fixes a site geometry and evaluates the largest signal that escapes observation.
4. **Aguilera, Ito and Kolchinsky [6].** [PRL](https://doi.org/10.1103/xgkj-dxzh) and [open manuscript, Eq. (2)](https://arxiv.org/pdf/2505.10444#page=2). The minimization defining the bound in our Corollary 5 is theirs. Zero means that the reverse law meets the specified constraints. Our contribution here is the sharp maximum of the true rate among systems passing those local constraints, including when imposed at every horizon.
5. **Cheng, Bao and Hou [7].** Their [abstract](https://arxiv.org/abs/2604.25749) states convergence under ideal conditions with increasingly dense observations. Extra temporal depth and extra simultaneous spatial access are different resources. The coin construction remains indistinguishable as the former increases.
6. **Maes, Redig and Verschuere [8].** [Local fluctuation theorems](https://arxiv.org/pdf/cond-mat/0106639) use space-time boundary terms. That idea is established. Here the interior product is exact given the old frame, with an explicit cost for omitted sites. The finite estimate (10) also bounds the interior of the residual region via an independently resampled ideal bit.
7. **Other thermodynamic bounds [9–10].** [Nishiyama and Hasegawa](https://arxiv.org/abs/2306.15251) use dynamical activity and rate ratios. [Liang and Pigolotti](https://arxiv.org/abs/2308.14497) use cycle affinity. Their inputs and bounded observables differ from the locally measured two-frame total variation in (10). The physical interpretation of dissipation is outside the present statistical model.
8. **Seif, Hafezi and Jarzynski [11].** [Trajectory classification and likelihood](https://arxiv.org/pdf/1909.12380#page=2). The likelihood rule is classical. Our Corollary 6 separates spatial access during training from complete observation at test time. The two candidate systems have opposite labels and equal divergence.

### Hyperfiniteness, local randomness and prescribed networks

- **Schramm [12] and Elek [13].** [Hyperfinite graph limits](https://arxiv.org/abs/0711.3808) and [Elek, Proposition 2.2](https://arxiv.org/pdf/1204.0449#page=5). The latter records Kaimanovich's isoperimetric criterion for graphings. Removing small sets with small boundary is closely related to that argument. The finite proof that (5) vanishes exactly for hyperfinite families is included for clarity. This review makes no separate priority claim for the definition of (5), the removal argument or the zero set.
- **Hutchcroft, Rospuskova and Tamuz [15] and Peretz and Kraizberg [16].** [Local coordination](https://arxiv.org/abs/2602.12571) relates locally correlated behavior to amenability, and [the entropy bound, Theorem 3.2](https://arxiv.org/abs/2606.01963) sharpens a quantitative implication. These are close precedents for the idea that a local task can characterize graph amenability. Their task encourages neighboring outputs to agree. Our examples make arbitrary small sets of next outputs mutually independent given the input.
- **Csóka, Harangi and Virág [14].** [Entropy and expansion](https://arxiv.org/abs/1811.09560) already treats random variables built from overlapping independent seed sets. Their entropy inequalities and the [Ornstein–Weiss factor discussed in 17](https://arxiv.org/abs/1509.02482) supply two reasons to compare global source entropy with local output data. We require exact uniformity on all small subsets of a specified finite graph, with a matching normalized rate and independent final noise.

### Codes and minimax prediction

- **Baspin [20] is the strongest coding comparison located.** [Section 5, definitions 17–18, Proposition 19 and proof](https://arxiv.org/pdf/2309.16411#page=11) treat spaces admitting a local embedding of a bounded-degree expander. The construction on pages 12–13 routes a Tanner graph via immersion, obtaining a dimension and distance bound of order at least $n a^2/(\Delta^2\log n)$ for expansion $a$ and degree bound $\Delta$. The comparison is delicate. That statement retains information on both dimension and distance at a given scale. Our proof lets the radius grow with the required slack, fixes it before the width limit, and gives rate approaching the selected fraction at distance greater than $\lfloor K/C\rfloor$. On a bounded-degree expander one can take $K=\lfloor n/2\rfloor$. This does not optimize the rate at a specified check radius or specified relative distance.
- **Sipser and Spielman [18] and Dodis, Lovett and Wichs [19].** [Expander codes](https://cs.yale.edu/homes/spielman/Research/expanders.html) and [local high-independence hashing](https://eccc.weizmann.ac.il/report/2026/059/) give precedent for sparse checks and exact projections. The duality between independent rows and minimum distance is elementary. Our graph need not itself be a lossless bipartite expander. The matrix is supported in bounded neighborhoods of the given graph. Selection of its entries is existential.
- **Nakiboğlu [21] and Yağlı, Altuğ and Verdú [22].** [Rényi capacity and center](https://arxiv.org/abs/1608.02424) and [minimax Rényi redundancy](https://arxiv.org/abs/1701.01103) give the decision-theoretic background. The finite translation argument in Section 13 is a standard symmetry calculation. The content of (7) is the information radius of the family left after local training, and its equality after normalization to the geometric fraction.

## What changed inside this repository?

The comparison point is [the preceding version of PR 126](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/931f8725c28bda4802bdeafadb5805cb0fd00e16/papers/local-arrow-of-time). The two earlier drafts are sources of arguments in this manuscript.

| Earlier argument | Additional step in this paper |
| --- | --- |
| [Qualitative criterion and prescribed-graph construction](arrow.pdf#page=11) | Measure the fraction retained at every expansion threshold. Pack triples across nearly the entire region. Lose arbitrarily few rows while suppressing all short dependencies. |
| [Low source rate and time-direction training](inference.pdf#page=16) | Estimate the reverse log likelihood using distance to the source subspace. This matches the upper constant from independent resampling at a single site. |
| [Spatial restriction of the MaxEnt bound](arrow.pdf#page=7) | Compute the largest possible true divergence when that bound returns zero, including zero at all horizons. |
| [Log prediction on general networks](arrow.pdf#page=5) | Use translated kernels that agree on all locally accessible experiments. Match the upper and lower bounds on the full Rényi information radius. |

## How the search was done

The [query log](search-queries.md) records nine Consensus searches, 16 search strings submitted to arXiv literature search and 122 web search strings. The nine Consensus searches returned 449 records, or 374 distinct record identifiers. Counts include off-topic results. Distinct identifiers may represent the same work in different versions. These are retrieval counts, not counts of papers read in full.

The search covered local fluctuation theorems, partial observations, kinetic models, time reversal as a classification task, graph limits, graphings, factors of independent random seeds, local coordination, codes with prescribed geometry, limited independence and minimax redundancy. Candidate results were compared on the observation protocol, fixed versus variable range, the choice of graph, permitted randomness, the optimized functional and the leading constant. The closest sources above link to the relevant statements or examples where available.

When a full primary text was accessible, targeted passages were checked for the claims most likely to overlap, especially the XOR example, the MaxEnt optimization, Kaimanovich's criterion, local coordination and the expander embedding bound. Several comparisons rely on abstracts or publication records. The citation graph endpoint in Consensus required a paid plan. Targeted searches by author, title and identifier supplemented the review. There was no exhaustive forward citation export, translation of the non-English literature or search of unpublished work. Recent indexing gaps are possible. No manuscript was submitted to a journal or sent to external reviewers.

## Questions for independent review

- Is the fraction in (5) known under a different name, with an existing operational interpretation in terms of normalized code rate or finite entropy?
- Is there an embedding argument already giving the rate in (7) for arbitrary prescribed graphs with expansion only through a growing cutoff? In particular, check the dependence of the radius on the accuracy and the distinction between the host size and the number of active sites.
- Does an existing upper bound on irreversible Markov dynamics imply (10) directly from two-frame panel asymmetry? The proof uses a fresh ideal bit in the reverse cross entropy, and only the distribution of observable local pairs in the comparison step.
- Can a prior theorem on conditional information radii yield the same answer when all adaptive observations are supplied? The hard family shares an entire observation experiment, including the stationary input law.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
