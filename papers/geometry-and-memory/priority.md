# Priority and proof review

For the 30 December 2026 preprint, see [Certification from one network](#certification-from-one-network) and [the article, pp. 32–34](bridge.pdf#page=32).

29 December 2026 · [Parent review, five pages](priority.pdf) · [Review source](priority.tex) · [Manuscript, revision 2](paper.pdf) · [Reproduction](README.md)

## Assessment of the parent draft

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

## Companion paper

[What can cycles tell us about memory?](cycles.pdf) · [Guide to the extensions](cycles.md)

The original five-page priority review concerns revision 2 of the parent. The following comparisons supplement it. The additional search covered common information, products of stochastic matrices, comparison of statistical experiments, weighted graph homomorphisms, permutation characters, tables of marks, graph synchronization and determinant-based information measures.

| Sources | Scope of the comparison |
| --- | --- |
| [Gács and Körner](https://cs-web.bu.edu/faculty/gacs/papers/commoninf.pdf), [Touri and Nedić](https://arxiv.org/abs/1102.0244) and [Rahaman](https://arxiv.org/abs/1701.06205) | Shared functions, products of stochastic matrices and preserved operator algebras have prior theories. The partition here must be transported by every observed letter, including after arbitrary sequences. |
| [Blackwell](https://doi.org/10.1525/9780520411586-009) and [El Alaoui and Montanari](https://arxiv.org/abs/1904.03313) | Values of decisions and local estimation on graphs are established themes. The specific statement to examine is the common lower envelope over graph families at a fixed expanding fraction and the specified information order. |
| [Cai and Govorov, Theorem 3.1 and Corollary 3.2](https://arxiv.org/abs/1909.03693) | Weighted homomorphism counts identify twin-free targets given unrestricted test graphs. Compare the extraction of a quotient from simple cycles and internally disjoint paths on graphs of degree at most three. |
| [Buser, Conway, Doyle and Semmler, p. 8](https://arxiv.org/abs/1005.1839) and [Tables of Marks](https://docs.gap-system.org/doc/ref/chap70_mj.html) | The Fano point/line actions and subgroup fixed-point counts are established. The comparison here uses exact report probabilities and an explicit graph with six vertices. |
| [Abbe and Boix](https://arxiv.org/abs/1806.03227) and [Xu et al.](https://arxiv.org/abs/1909.03388) | Compare information percolation and determinant-based information measures with the paired bare-path and attached-path argument for a uniform discrepancy. |

The most important open review questions are whether the log-score infimum follows from a known comparison theorem with these quantifiers, whether the same quotient was previously extracted from bounded-degree report laws, and whether the uniform gap holds under weaker hypotheses. The search did not settle priority.

## Temporal reconstruction

[Can a network be read from its changes alone?](movie.pdf) · [Reading guide](movie.md)

This search covered hidden Markov identification, dynamic block models, blind topology inference, edge incidence, graph reconstruction and product noise. It supplements the original priority review, which predates both companion papers.

| Prior work | Distinction to check |
| --- | --- |
| [Gassiat, Cleynen and Robin](https://arxiv.org/abs/1306.4657) | Finite hidden chains can be identifiable from short windows under full transition rank and linear independence of emission laws. Here simultaneous complementation of all binary states can preserve the entire conditional emission law. Full model identification would be stronger than the recovery of incidence. |
| [Becker and Holzmann](https://arxiv.org/abs/1811.00934) | Dynamic stochastic block models already combine evolving vertex labels and conditionally independent pair reports. Compare the indexing of those reports by given vertex pairs with the unknown endpoints in this draft. |
| [Schaub, Segarra and Tsitsiklis](https://arxiv.org/abs/1905.09107) and [Großmann et al.](https://doi.org/10.1007/s41109-023-00542-x) | Inferring graph structure from dynamics is a broad, established problem. These examples observe nodes. Here the columns represent relations between hidden sites and the site processes are independent. |
| [Blais, O’Donnell and Wimmer](https://www.cs.cmu.edu/~odonnell/papers/product-dists.pdf) | The orthogonal decomposition and resampling spectrum in (1) are established tools. The proposed application to check is the pair and triple test, especially the zero product exception. |
| [Zelinka](https://dml.cz/handle/10338.dmlcz/126313) and the Whitney theorem discussed there | Reconstructing a graph once edge incidence is available has a long history. This paper must infer that relation and decide which pairwise adjacent triples share a centre, with column identities preserved. |

Priority is unresolved. The strongest comparisons still needed concern exact two-lag identification with unknown incidence, the agreement of entire two-frame laws across opposite expanding fractions, the constrained trace limit, and the conversion from path correlations to a transported quotient. A search for a prior proof of each separate statement would be more informative than a search for the full combination.

The common-rate calculation, the heterogeneous four-frame test and the sink-swap obstruction are internal mathematical results under review. The log-score interpretation relies on the earlier papers. The numerical checks are finite examples. They cannot establish novelty or replace review of the proofs.

## Pooled totals and chronology

[Can a network survive the loss of its clock?](clock.pdf) · [Guide to the three experiments](clock.md)

The targeted search included inverse counting statistics, aggregate Markov data, graph inference, dynamic network observations, noisy seriation, dependency graphs and reconstruction from line graphs. The original five-page priority review concerns the parent paper.

| Prior work | Specific comparison |
| --- | --- |
| [Bruderer et al.](https://arxiv.org/abs/1311.2673) | Counting statistics can inform reconstruction of generators. The present input consists of finite-duration moment pairs of one sum of local reports. The target is a graph underlying an independent product process. |
| [Bernstein and Sheldon](https://proceedings.mlr.press/v51/bernstein16.html) | Population-level counts at successive times permit estimation of Markov parameters. The first experiment also pools over time and assumes a separate moment pair for each duration. |
| [Schaub, Segarra and Tsitsiklis](https://arxiv.org/abs/1905.09107) | Recovery of statistical network structure from observations at nodes has substantial precedent. Here observations refer to relations, with neither endpoint supplied. |
| [Whitney as discussed by Zelinka](https://dml.cz/handle/10338.dmlcz/126313) | The line graph determines an unlabelled root with a classical exception. The extra issue here is extracting contacts from fourth moments and resolving the exception. The full placement of numerical labels can fail. |
| [Féray](https://arxiv.org/abs/1605.03836) and [Exoo and Jajcay](https://ftp.gwdg.de/pub/EMIS/journals/EJC/Surveys/ds16.pdf) | Connected cumulant contributions and the availability of high-girth regular graphs are established tools. The comparison to check is the agreement through arbitrary prescribed moment order for families of opposite expanding fractions. |
| [Cheshire and Issartel](https://arxiv.org/abs/2603.15336) | Seriation is an established inverse problem. In the shuffled-frame experiment all pair costs are derived from the same histories. The proposed lower bound controls the information per group uniformly in group size, even for deterministic balanced channels. |

Priority is open. The strongest grounds for further review are the pooled fourth-moment identity as an inverse graph statistic, the common-rate obstruction, and the uniform information bound. Prony reconstruction, the use of a minimum spanning tree and the Fourier inversion inequality are standard. The draft does not claim that any of those individual methods is new.

## Certification from one network

[When can one network certify a memory law for all networks?](bridge.pdf) · [Source](bridge.tex) · 30 December 2026

The 34-page preprint includes the result on balanced cycle hints, the universal stability criterion, the sharp degree coefficient and the experimental analysis. The earlier five-page PDF above addresses the parent draft. This section records additional comparisons and the strongest objections to the integrated argument.

### Scope of the priority search

We compared theorem statements and proofs across graph homomorphisms, quasigroups, matroid representations, network rigidity, synchronization, information percolation, Potts cut counts, expansion, dynamic identification and statistical testing. Searches included full-text arXiv queries and backward citation tracing. No examined source gives the whole sequence of implications with the same shared channel, hidden directions, independent slot recodings and order of play. A negative search result cannot establish worldwide priority. The claims below are scoped to this model.

### Algebra, identification and near equality

| Prior evidence | Direct comparison |
| --- | --- |
| [Matúš (1999), Proposition 3.1](https://doi.org/10.1016/S0012-365X(99)00004-7), as restated in [Matúš and Ben-Efraim (2020), Lemma 2.9](https://www.kybernetika.cz/content/2020/5/934/paper.pdf#page=6) | After contraction of the cycle the six partitions form M(K₄). The independent changes of coordinates in the older theorem can leave a twisting coset. See page 32 for the reduction. |
| [Drápal, Propositions 5.1–5.3](https://doi.org/10.1007/s00025-009-0370-4), [Gowers and Long, Proposition 1.4](https://arxiv.org/abs/1904.08732), [Li, Proposition 16](https://arxiv.org/pdf/2205.11461#page=9) | Isotopy and normalizing cosets are classical. Li's composition test gives the twisted abelian transitive triangle directly. |
| [Kühne and Yashfe, Theorem 4.6](https://arxiv.org/abs/2206.03465), [Yashfe, Theorems 36–37](https://arxiv.org/abs/2509.06302) | Group actions and composition can already be recovered from appropriate dependence constraints in partial Dowling geometries. |
| [Zaslavsky, Theorem 4.1](https://people.math.binghamton.edu/zaslav/Tpapers/amq.pdf), [Rybnikov and Zaslavsky](https://arxiv.org/abs/math/0210052), [ten Cate, Kolaitis and Kristjánsson, Lemma 2.2](https://doi.org/10.4230/LIPIcs.MFCS.2025.34) | Connectivity, gains and the algebraic-length test precede this work. The last source restates Corollary 1.17 of Hell and Nešetřil. The sharp obstruction here requires directions hidden in the experiment. |
| [Renou and Beigi](https://arxiv.org/abs/2202.00905), [Boreiri et al., Theorem 1](https://arxiv.org/abs/2207.08532) and [Result 1](https://arxiv.org/abs/2311.02182) | Independent-source rigidity and approximate parity rigidity have direct precedents. The unknown partition, arbitrary finite refinements and shared group coordinate need separate treatment. |
| [Nasser and Telatar, Lemma 8](https://arxiv.org/abs/1311.3123), [Nasser, Lemmas 2 and 5](https://arxiv.org/abs/1810.10821), [Green, Manners and Tao, Proposition 1.3](https://arxiv.org/abs/2306.13403) | Small conditional entropy growth and near-subgroup structure. Page 34 shows explicitly how the known abelian difference case follows in part from entropic Ruzsa distance. |
| [James et al.](https://arxiv.org/abs/1702.01831), [Johnson et al., Definition 2.1](https://arxiv.org/abs/2210.01883), [Huang et al.](https://proceedings.mlr.press/v80/huang18c.html), [Becker and Holzmann, Theorem 1](https://arxiv.org/abs/1811.00934) | Sufficient statistics, the positive-pair Gram kernel and two-view identification have precedents. Group differences have repeated diagonal emission laws, violating the linear independence assumption in the indexed dynamic block result. |
| [Weber and Robinson](https://doi.org/10.1002/cyto.a.23030), [Matusita and Motoo](https://www.ism.ac.jp/editsec/aism/pdf/007_3_0137.pdf), [Berend and Kontorovich](https://arxiv.org/abs/1205.6711), [Abraham, Naulet and Gassiat](https://arxiv.org/abs/2106.12936) | The matching objective is a sum of F1 scores. Empirical distance bounds and weak hidden Markov signatures are established. The comparison here uses the exact value of this objective for a refresh pair, a uniform local bound, and the complete scrambled movie for the lower bound. |

### The one-bit jump and universal discrepancy

| Prior evidence | Direct comparison |
| --- | --- |
| [Parent, p. 25](paper.pdf#page=25) and [cycles, Theorems 1, 3 and 4](cycles.pdf) | The unbalanced path jump, persistent partition, lower envelope, endpoint reduction for normalized guessing and repeated triangles all appear earlier in this project. The new jump keeps balance, adjoint symmetry and persistent rank. The new discrepancy uses a logarithmic residual information budget. |
| [Globerson et al., second stage](https://proceedings.mlr.press/v37/globerson15.pdf), [Foster et al., Model 1](https://proceedings.mlr.press/v84/foster18a/foster18a.pdf) | Weak external hints can resolve a common sign by voting. In (9) every edge is individually silent at either endpoint. Odd cycles manufacture weak hints. The vote itself is elementary. |
| [El Alaoui and Montanari, Theorems B and C](https://arxiv.org/abs/1904.03313), [Abbe and Boix](https://arxiv.org/abs/1806.03227), [Polyanskiy and Wu, Theorems 1 and 2](https://arxiv.org/abs/1806.04195) | The regular graph information budget and bond comparisons are precedents. The conditional form of the second percolation theorem controls only additional information from pins. The honest term A must be retained. |
| [Arora, Barak and Steurer, Lemma 5.2](https://www.dsteurer.org/paper/subexpug.pdf), [Kolla](https://arxiv.org/abs/1102.2300), [Chen et al.](https://arxiv.org/abs/1512.05405), [Elek, Proposition 2.2](https://arxiv.org/abs/1204.0449) | The lift, rank comparison, rounding, sampled projection and low-boundary peeling have precedents. The order of attack and private sampling determines when the variance estimate applies. |
| [Marcus, Spielman and Srivastava, Theorem 5.5](https://arxiv.org/abs/1304.4132), [Chen, Suh and Goldsmith, Appendix G](https://yuxinchen2020.github.io/publications/PairwiseIR_TIT.pdf), [Carlson et al., Lemma 18(1)](https://arxiv.org/abs/2204.01923) | Regular expanders and the cut count with exponent 2ℓ/D are known. Applying that count to errors under independent rank projections gives the degree coefficient in this game. |
| [First and Kaufman, Section 6](https://arxiv.org/abs/2208.01776) | The edge quotient formulation is closely related. Two rank-m projections here have kernels whose intersection has dimension at least a−2m > 0. Disjointness assumptions on consecutive kernels would fail. |

### Questions for independent review

1. Can the weighted rounding argument be derived directly from a known theorem for arbitrary balanced channels without specifying a group in advance?
2. Check the exchange of graph size with pin and damage limits, the oracle conditional entropy budget, and the conversion of majority accuracy to log score.
3. Check that the degree sharpness union covers matrix replacements as well as right-hand-side replacements. The witness chooses a finite alphabet before taking game limits and varies it across examples.
4. Can one estimate A itself from restricted probe laws? The discrepancy formula leaves this question open. A small calibration deficit alone does not control A.
5. The confidence implementation and the exponent-optimal test are different procedures. Audit the fixed coding, independent restarts, known letter count and unconditional abstention guarantee.

### Corrections made during the joint review

- The agreement result on page 18 of the parent concerns recall indicators. It does not assert uniqueness of chosen origins.
- The forgetting statement on page 1 of the cycle paper specifies forward paths.
- Page 6 of the clock paper explicitly excludes edge and constant bases before applying the three-clique argument. The proposed exponent list does not represent every two-site subset. The algorithm already excluded the corresponding bases.
- The clock paper specifies which letter permutations are allowed and distinguishes composition along two forward edges from the pure source-to-sink graph on which that composition is unobservable.
