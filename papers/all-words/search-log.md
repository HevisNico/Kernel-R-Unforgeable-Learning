# Search record

**Updated 1 January 2027 · Targeted comparison for independent review**

## Inside Kernel R

Reviewed the circuit convention and quantifiers of [Spine.lean](../../learning-manufacture/lean/Spine.lean) and the host in [One cut in a regular host](../one-cut/paper.tex). The links in the manuscripts use revision `242e223`. The circuit definitions and the earlier paper agree with the files on the submission base `6562e70`. Compared the projected example and the finite-field contraction at [revision a64e893 of the earlier submission](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a64e8937dd8a2e47e05fe205cd8c973974dd74da/papers/two-projections/paper.tex). That submission has its own search record on width and degree.

## External literature

- Looked up nonabelian flows on maps and cyclic products on surfaces. [Goodall, Krajewski, Regts and Vena](https://arxiv.org/pdf/1610.04486) treat finite-group flows and tensions on maps. The use of rotations and noncommuting products has an established setting.
- Checked the graph existence statement in [Interlacing Families IV](https://arxiv.org/pdf/1505.08010), Theorem 1.1. The proof here uses the sum of three perfect matchings on parts of equal size. It allows multiplicities.
- Checked the bounded-width group program reference for [Barrington's theorem](https://doi.org/10.1016/0022-0000(89)90037-8). The paper includes the short commutator construction used for the projection.
- Searched for gate elimination, input fanout, and isolated acceptances. Compared the circuit basis and the elimination setting with [On the Limits of Gate Elimination](https://doi.org/10.4230/LIPIcs.MFCS.2016.46). The companion gives a bound for one membership family, with no comparison to records for other functions or bases.
- Looked up inversion complexity, Markov decrease, the negation-limited inverter of Fischer and bitonic sorting. Consulted [a summary of the classical results](https://web.vu.lt/mif/s.jukna/ftp/last.pdf), [the discussion of inverter constructions](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1054-8.pdf) and the [NIST entry on bitonic sorting](https://xlinux.nist.gov/dads/HTML/bitonicSort.html).
- Searched for expander CNFs, DNNFs, approximate knowledge compilation and rectangle covers. Compared [Bova et al.](https://arxiv.org/abs/1411.1995) and [de Colnet and Mengel](https://ijcai.org/proceedings/2020/254). The distinction between decomposability and determinism, the distribution and the error denominator all matter.
- Searched for connected vertex sets under degree constraints and site percolation. The counting argument in Sections 18–20 derives both numerical bounds directly from the probability of one specified component and the number of line completions.

## Supplement on the promise

- Compared [Krivelevich and Nenadov](https://arxiv.org/abs/2503.06826) on universal minors in expanders. Section 5 gives the embedding argument it needs, including a forbidden set and a connected remainder with a movable defect.
- Checked the formula measure and the composition with parity in [Tal, TR14-048, revision 1, Lemma 7.1](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/). Section 9 uses the lemma with a fixed table, a shared implementation of the table and a projection that can avoid the most used ports. The separate parity calculation in Section 15 uses the classical formula rectangle argument.
- Compared [Jukna on Boolean read-$k$ circuits](https://arxiv.org/abs/2207.08701). The quantifier in Section 10 ranges over all formal trees, including inconsistent trees. Small degree in one monomial per prime implicant is a different condition.
- Checked [Zwick's lower bound for unate binary gates](https://doi.org/10.1137/0220032) for the final zero-residue test in Section 15. Complements are free throughout the elimination argument.

## Shared gates and their values

- Compared [the hidden-action formalization](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/172), the separation between possible histories and recovered answers in [the influence paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173) and the component argument in [the two-step paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/174), in particular its Lemma 4. The new proof uses records of actual gate values and the ability to exchange parts of inputs in a rectangle. No result on optimization is used as a circuit lower bound.
- Checked the [formula rectangle argument](https://users.math.cas.cz/~hrubes/NonuniformNotes.pdf) and [work on treewidth after removing inputs](https://sites.cs.ucsb.edu/~daniello/papers/boundedTreewidthCircuitSatSODA18.pdf). The edge count here works within each fixed transcript prefix. The width argument uses a separate family of equality projections on the same physical blocks.
- Checked [Tal, TR14-048, revision 1, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/) for the independent random restriction estimate and compared the stages to [Impagliazzo and Kabanets](https://www2.cs.sfu.ca/~kabanets/papers/Fourier-final-CC.pdf). The repeated source occurrences in the concentration proof require a bound on the change of a sum, even when the terms are dependent.
- Compared average-case formula lower bounds of [Komargodski, Raz and Tal](https://doi.org/10.1137/15M1048045) and [Bogdanov, Theorem 1(3)](https://doi.org/10.4230/LIPIcs.ICALP.2018.22). The exponent and parameter dependence have precedents. The note needs a linear-size implementation at each scale, with independent data tables, and gives its own proof for that choice.

## Proofs of individual answers

- Checked Definitions 1 and 2, the parameters in (1), and Lemma 15 of [Chengyao Xiao and Leyu Huang, arXiv:2612.38952](https://arxiv.org/pdf/2612.38952), submitted 23 December 2026. The note uses the preprint's bound on the number of inputs with one suitable accepting walk. The translation from a proof with small components, the tag construction and the block upper bound require their own arguments. No independent formal verification of the preprint is claimed.
- Checked the linear encoding statement in [Daniel A. Spielman, Theorem 19](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf). Section 5 supplies a separate existence proof for a binary encoder with linear circuit size, sufficient rate and distance.
- Checked [Marcus, Spielman and Srivastava, Theorem 5.5](https://arxiv.org/pdf/1304.4132) for the sequence of simple cubic bipartite expanders from two-lifts of the complete bipartite graph on parts of size three. The new graph completion and contact placement are in Sections 16 and 17.

## Gate identities and values

- Revisited [Xiao and Huang, Section 4](https://arxiv.org/pdf/2612.38952) for the segment lengths, minority branch argument, eight filters and use of three disjoint coordinate sets. Sections 23–26 of the joint note allow nonzero diagonal matrices of bounded rank in place of unrestricted splicing. The proof uses products of rows for the multiplicity estimate and conditional mutual information for the last counting step.
- Compared [Amarilli et al. on knowledge compilation and width](https://pierre.senellart.com/publications/amarilli2019connecting.pdf). Whole-class checks in Sections 11–15 allow hidden variables and depend on the pair of gate identities and their observed values. Section 27 imposes a separate restriction on multiplication gates.
- Checked the [small-set expansion estimate in O'Donnell, Chapter 9](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf). With bit-flip probability $p$, the correlation parameter is $1-2p$. Section 16 applies the estimate to each individual signed pair and then truncates the entropy sum.

## Grouping and simultaneous questions

- In [the grouping paper of #175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f222e0db2fac1cd4020c4928d85cbb05c5de11dc/papers/recursive-timing/paper.tex) a common apparatus serves several possible trees. In [the recognition paper, Section 5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f222e0db2fac1cd4020c4928d85cbb05c5de11dc/papers/recursive-timing/recognise.tex), a shuffle changes the available arrangement information. These observations motivated fixing the circuit before the grouping. No numerical threshold from those models is used.
- Used [the return comparison of #177, pages 4–6](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01ccd2ec320c5ffe348b90a1633a363a7daf986d/papers/return-continuity/continuity.tex) for the independent exchange and the exact relative entropy identity. Compared [Corollary 11 in #173](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a01b1781cc746a4477a15ae530973d94900dfa15/papers/opposite-influence/paper.tex) on selecting answers to several requests given a common record.
- Compared random projections as used in [Rossman, Servedio and Tan](https://arxiv.org/abs/1504.03398). The comparison matrices here retain single changes from before the identification. The count of a sublist of first changes does not require the grid or branching-program bound in the earlier notes.
- Checked the [weighted set cover argument](https://www.cs.ucr.edu/~neal/publication/Young16SetCover.pdf) and [Chvátal's paper](https://pages.cs.wisc.edu/~cs787-1/Chvatal.pdf). Section 19 gives the short harmonic sum proof used for question supports. Compared [Bukh and Cox on the fractional Haemers bound](https://arxiv.org/abs/1802.00476). The parameter here assigns fractional weights to subsets of a specified support, using exact-support rank as their cost.

## Minimum size and the quantifier over circuits

- Revisited the single-use argument in [the proof of Theorem C](promise.pdf#page=19) and the [companion](circuits.pdf#page=4). Compared [Carmosino, Dang and Jackman, *Minimal XOR Circuits: The One True Shape is a Binary Tree*](https://mcsp.work/opt-xor-shape.pdf) on optimal circuits for parity with free NOT. The additive argument in the eighth note keeps a disjoint, possibly partial question. It does not invoke a classification of optimizers.
- Checked the [first-change count and grouping condition](grouping.pdf#page=9) and the cost of the earlier [two-version decoder](grouping.pdf#page=10). The new proof uses a single copy of the old circuit. The comparison of hosts programs the packing verifier defined on [the whole port cube](paper.pdf#page=2).

## Changing support and counting unlabelled partitions

- Checked [the membership hypothesis and native slices](../../learning-manufacture/lean/Spine.lean) against the verifier on all incidence and target bits. Compared the [two types of master readings in the host paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a64e8937dd8a2e47e05fe205cd8c973974dd74da/papers/two-projections/paper.tex) with the [ternary verifier and the all-display conventions](promise.tex). The two extra split edges keep the original total balanced before the permutation.
- Revisited [the proof of the piece bound](grouping.pdf#page=5), [the decoder](beyond.pdf#page=5) and [the parity lemma](beyond.pdf#page=14). The proof at equality counts partitions without labels. The sampling estimate is derived by counting catalogues without replacement. No classification of minimum circuits is assumed.

## Counting prefixes and routing positions

- Compared [the first discrepancy argument](switches.pdf#page=15) with the earlier [sublist bound](grouping.pdf#page=6). At equality a prefix determines all the classes that it touches. The new lower bound permits old positions to reappear on either side while testing one raw port at a time.
- Used [Tutte's perfect matching criterion, Theorem 1](https://courses.grainger.illinois.edu/cs598csc/sp2010/Lectures/Lecture7.pdf) on the quotient by equal classes. The routing argument uses the classical [Beneš network](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-spring-2015/mit6_042js15_textbook.pdf#page=392). The switching count and controls are specified in the text.
- The [sparse column criterion](routing.pdf#page=23) depends on Corollaries 4 and 9 of the switching note. The examples on parity are tests of the relaxed counting rule. The equivalence does not supply the required superpolynomial growth.

The search covers selected sources and terminology. It does not certify priority. See [the review guide](priority.md) for proof dependencies and the remaining questions.
