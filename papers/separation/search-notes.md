# Prior work on separation and local expansion

**Kernel R · 22 December 2026 · Targeted review for [Separating graphs and graphings](article/paper.pdf)**

## Assessment

The strongest candidate for a distinct contribution is the persistent gap in Theorem 5, together with the second realization and the finite sequences. Two realizations of one transitive unmarked geometry have different limiting integral costs even though they have the same fractional values. The proof uses a specific constraint on the ten incident edges at each tree vertex. The spectral estimate used after that step is classical.

There is a substantial prior result for Question 1. The finite exchange argument is already in Gupta et al. The finite upper bound follows by summing their inequality against a fractional cover. We would not claim a new finite approximation method. The stable-cut formulation is useful because it gives a pointwise nonnegative certificate, a measurable construction and a way to locate the expanding region.

I found no direct earlier statement of the sharp cover gap on stars, the stable-cut neighborhood formulas, or the pair of limiting examples in the material checked below. The star computation is elementary and especially liable to have been known informally. This was a targeted search. It does not certify priority, current open status or correctness.

## The exact target and the units

The [journal record](https://doi.org/10.1007/s10474-020-01065-y) identifies László Lovász, *Hyperfinite graphings and combinatorial optimization*, Acta Mathematica Hungarica 161, 516–539 (2020). All theorem numbers and questions in this note refer to [arXiv v2](https://arxiv.org/abs/1709.03179v2), especially [Section 5, page 21](https://arxiv.org/pdf/1709.03179v2#page=21). We have not assumed the wording is identical across editions.

- Equations (3), (5) and (8) give integral, fractional partition and fractional cover costs on finite graphs. Each undirected cut edge costs one before division by the vertex count. In Sections 1.2 and 1.4 the symmetric measure on ordered pairs counts both directions. Equation (27) retains a half in the fractional objective. We display all graphing comparisons in consistent undirected units. If a reader uses the full symmetric measure only for the integral side, the upper bound becomes $4P_k$, with the same removal of the logarithm.
- Section 3.2 mentions equality for covers just after (27). When the measure on pieces is required to be a probability, domination of its probability marginal forces equality. The finite cover in (8) can have excess total mass in the corresponding measure. Our graphing cover allows any finite positive measure. The exact partition still uses a probability. One can carry the finite star obstruction to identical disjoint copies on an atomless base.
- The finite dual in (21) has nonnegative variables. The equality-constrained primal has a signed dual, as in Theorem 15. We keep the programs separate. Our inequalities do not require inferring a fixed-size nonnegative optimizer from the signed dual or invoking the passage to Theorem 16.
- Question 3 concerns the infimum over arbitrarily large size bounds. A gap at one fixed size would leave that question unresolved. Lovász already points to Example 21.12 of *Large Networks and Graph Limits* for fixed-size noninvariance in Section 1.4. This reference is through his article. The argument here establishes a uniform obstruction at every size and compares it with a single fractional size of 910.

## Closest comparisons by argument

| Source | Relevant result or method | Consequence for the manuscript |
| --- | --- | --- |
| [Gupta, Lee, Li, Manurangsi and Włodarczyk, Lemma 18 and Section 4](https://arxiv.org/pdf/1804.01366v2#page=14) | A new piece can be carved out of a partition. Their proof compares restored and newly cut edges and sums over an optimal partition. They also reduce separation variants to uniform metric labeling. | The same exchange already gives the inequality behind (1). The nonnegative half cut-degree allows summation against covers and passage to graphings. |
| [Kleinberg and Tardos, Section 3](https://www.cs.cornell.edu/home/kleinber/focs99-mrf.pdf) | Factor-two randomized rounding for uniform metric labeling. | With connected sets as permitted labels, exact fractional partitions induce label distributions. The independent-clock calculation on page 11 also treats excess cover mass directly. |
| [Schramm, Theorem 1.2](https://arxiv.org/abs/0711.3808) and [Lovász, Theorems 11–12 and Corollary 13](https://arxiv.org/pdf/1709.03179v2#page=14) | Quantitative hyperfiniteness under changes of rooted law in Schramm, fractional invariance and logarithmic transfer for locally equivalent graphings in Lovász. | Our factor-two transfer concerns identical rooted laws and the same size bound. It does not establish a uniform stability theorem for nearby laws. |
| [Elek, Proposition 2.2 and Theorem 3](https://arxiv.org/abs/1204.0449), [Hatami, Lovász and Szegedy](https://arxiv.org/abs/1205.4356) | Hyperfinite graphings, local and local-global comparisons. | The two examples here have full non-hyperfinite core. The distinction between local information and measurable partitions is well established. The numerical separation of limiting costs is the issue. |
| [Elek, Section 7](https://arxiv.org/abs/2008.10595) and [Elek and Timár, Section 2](https://arxiv.org/abs/2308.14554) | Fractional partitions, inner vertex boundaries, weighted and strong hyperfiniteness, distributions over vertex separators. | These are close in language. The objective here is average edge boundary with a fixed component-size constraint. |
| [Lyons and Nazarov, Proposition 3.3](https://arxiv.org/abs/0911.0092) and [Conley and Kechris](https://doi.org/10.4171/GGD/179) | Independence and spectral bounds on Bernoulli actions. | The estimate on split vertices is standard. Equation (5) forces a large set with few internal edges from a low-cost partition of a line graph. |
| [Janson](https://arxiv.org/abs/math/0609802) and [McKay, Wormald and Wysocka](https://doi.org/10.37236/1819) | Positive limiting probability of simplicity in the fixed-degree pairing model and a short-cycle law conditional on simplicity. | Together with the elementary independent-set first moment these give the higher-cost finite sequence. |
| [Kernel R, A canonical core for local expansion](../canonical-core/README.md) and [earlier manuscript, pages 49–53](../cycle-observations/paper.pdf#page=49) | The expanding fraction, peeling, capped boundary constraints, propagation of nonnegative weights and the core. | The new observable under consideration is the neighborhood of all cut endpoints of an arbitrary stable partition. Theorem 4 includes a direct proof on a graphing. |

## Search record

The search combined web search, full-text arXiv search, citation lists, source inspection and targeted repository searches. It covered both exact identifiers and terms that omit the author's name.

**Forward citations.** The [OpenAlex citing-works view](https://openalex.org/works?filter=referenced_works:W3038213030) showed five items for the journal record in this session. These were *Strong almost finiteness*, [Qualitative graph limit theory](https://arxiv.org/abs/1812.07511), [Flows on measurable spaces](https://arxiv.org/abs/2008.10101), *Uniform hyperfiniteness* and the Kernel R core paper. The last is internal. Different versions can have different citation records. The list is a set of leads, not a census.

**Other terminology.** Searches combined “fractional separation”, “separation number”, “k-splitting”, “k-edge separator”, “logarithmic factor”, “fractional cover”, “integrality gap”, “local search”, “locally equivalent”, “line graph”, “invariant Cheeger constant”, “Bernoulli graphing”, “FIID” and “independent sets”. Additional screening included [graphing matroids](https://arxiv.org/abs/2311.03868), [cycle matroids](https://arxiv.org/abs/2406.08945), [clusters in factor of IID percolations](https://arxiv.org/abs/2512.07740), [partition oracles for minor-free graphs](https://arxiv.org/abs/2605.23509) and [local coordination](https://arxiv.org/abs/2602.12571). These checks were targeted at relevant passages. We did not reproduce every proof.

**GitHub.** Global code searches included the title, arXiv number, DOI suffix, “hyperfinite graphings” with “separator”, “separation number” with “graphings”, “fractional cover” with “graphings” and “Lovasz”, and “Bernoulli graphing” with “line graph”. Results included project files, bibliographies, perfect matching problems and an external use of the target theorem. The public [SauersML claim at revision 8e2f929](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/fpbs-local-equivalence-separator-rounding.md) uses the logarithmic transfer bound. Its [supporting note](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/fpbs-separator-rounding-reference.md) explicitly discusses the convention. This demonstrates use of the older result, which is not evidence that no improvement exists. Indexed code, issues and commit messages only give partial coverage.

**Zenodo.** Site-restricted web searches were supplemented with the public record search on Zenodo. The following record queries returned no matches in the session.

~~~text
"hyperfinite graphings"
"1709.03179" OR "10.1007/s10474-020-01065-y" OR ("graphings" AND ("fractional partition" OR "separation number" OR "fractional separation" OR "hyperfinite"))
"graphing" AND ("hyperfiniteness" OR "fractional separator" OR "Lovász")
~~~

Metadata searches can miss terms inside PDFs, other languages, renamed versions, unindexed uploads and unpublished work. This review does not warrant describing the questions as still open everywhere, or the results as the first solutions. The paper is a research proposal for independent checking. No external posting accompanies this review.
