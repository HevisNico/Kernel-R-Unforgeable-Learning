# Priority and proof review

29 December 2026 · [Full review, five pages](priority.pdf) · [Review source](priority.tex) · [Manuscript, revision 2](paper.pdf) · [Reproduction](README.md)

## Assessment

The strongest candidate for a distinct contribution is the equivalence in Theorem 1. Insisting on a particular robust recovery law on **all** graph families forces a stochastic channel to be a randomly refined group difference with a uniform prior. The exact law of a triangle and the known hidden cardinality determine whether the channel belongs to that class. Theorem 4 adds a separate claim about channels that already convey absolute information.

The search found related rigidity and inference theorems. It identified no source that proved this whole equivalence under the same information order. This targeted comparison cannot establish priority. A reduction to an earlier theorem would matter even if that theorem used different terminology.

## Comparison by claim

| Prior work | Overlap and remaining question |
| --- | --- |
| [Aczél, Belousov and Hosszú (1960)](https://doi.org/10.1007/BF02020630), as discussed by [Zaslavsky, pp. 35–37](https://people.math.binghamton.edu/zaslav/Tpapers/amq.pdf), and [Johnson and Vojtěchovský](https://arxiv.org/abs/math/0701716) | Generalized associativity and group division are classical. See page 2 of the review for the explicit substitution. The stochastic reduction starts without Latin tables. |
| [Chen et al., §2](https://doi.org/10.3390/e23030323) and [Li, Proposition 6](https://arxiv.org/abs/2205.11461) | Extremal information constraints can encode Latin squares and force group structure. Compare the shared three-state experiment with the seven-variable Fano–non-Fano conditions. |
| [Renou and Beigi](https://arxiv.org/abs/2202.00905), [Boreiri et al., Theorem 1](https://arxiv.org/abs/2207.08532) and [Boreiri et al., Result 1](https://doi.org/10.22331/q-2025-08-27-1830) | Rigidity and approximate parity rigidity have direct binary precedents. The weak-sign example keeps exact parity in one coordinate while leaking information through another. |
| [El Alaoui and Montanari, Theorem A](https://arxiv.org/abs/1904.03313) and [Foster, Sridharan and Reichman](https://proceedings.mlr.press/v84/foster18a.html) | Pair observations, sparse side information and graph inference. Compare the ordered adversarial value in Theorem 4 and its residual-uncertainty weights. |
| [Abbe et al.](https://doi.org/10.4171/MSL/6), [Lerman and Shi](https://arxiv.org/abs/1912.11347) and [Bandeira, Singer and Spielman](https://arxiv.org/abs/1204.3873) | Synchronization and spectral transport have established methods. Theorem 2 learns local transports with a separate reading mask. |
| [Makarychev and Makarychev](https://arxiv.org/abs/0903.0367), [Bafna et al.](https://arxiv.org/abs/2006.09969) and [Ghoshal and Louis](https://arxiv.org/abs/2205.11328) | Permutation constraints relate to expansion and corruption. The objective here is to recover the specific hidden assignment on the recall sites. |
| [Ho and Nguyen](https://doi.org/10.1214/16-EJS1105) and [Heinrich and Kahn](https://arxiv.org/abs/1504.03506) | Statistical rates depend on the mixture model. The claim to examine is the uniform channel bound with its rounding step, followed by the matching fixed-alphabet testing example. |
| [Lovász](https://arxiv.org/abs/1709.03179) and [Kernel R, A canonical core for local expansion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/main/papers/canonical-core/article) | The geometry and the expanding fraction are antecedents. Earlier Kernel R manuscripts supplied the unsigned objective and the binary sparse-reference experiment. |

## Requested independent checks

1. Try to derive the stochastic reduction on pages 4–8 from earlier rigidity or quasigroup results, including the shared coordinate convention.
2. Check the exchange of risks, mask independence, diagonal update and two-sided normalization on pages 10–18.
3. Check the order of quantifiers and the single subsequence used for all radii on pages 18–21. A pentagon exposes an invalid shortcut.
4. Check whether approximate rigidity for other latent models implies the total-variation bound on pages 22–24 with no dependence on the report alphabet.
5. Keep three statistical questions separate on pages 25–30. They concern testing separated alternatives, comparing two specified channels, and estimating a discontinuous limiting value.

The attached review gives the scope of the search and qualifications on each comparison. AI assisted this internal review. No independent peer assessment is implied.
