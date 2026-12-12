# Source map and verification boundaries

The comparison baseline is [main at 64e7f2b](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/64e7f2bb84b50684bb14f01a73b940dff6add9b5), after [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59). See the [increment table](README.md) for overlap. This collection adds research notes and reproducible evidence without extending the scope of any audited Lean module.

The [audit of the reductions](frontier-audit.md) records the revisions used for the image paper and the sixteen-prefix argument. It compares their promises with the [common list for the initial letters](affine-decoders.md) and the [public challenge](one-public-challenge.md). The audit identifies open implications and adds no new lower bound.

## Prediction, inversion and common lists

The [sparse-pivot reduction](sparse-pivots.md) combines the two free positions in [Choosing initial letters](choosing-initial-letters.md) with the dense decoding argument of [A shortcut in Section 7](section-7.md). It uses the deterministic cut approximation in [Alon and Naor, §3](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf#page=7). The [common-list argument](prediction-lists.md) extends the cut to signed weights and studies a different test from the rank condition in [Finite lists](finite-lists.md).

[Swap comparisons](swap-comparison.md) uses the [eligible promise](indicator-support.md) and the multiplication table in [the prediction checks](checks/check_prediction.py). The extra pass keeps the word fixed. Its change bits are unavailable to a predictor on the original array. The simultaneous incidence and voting estimates are paper arguments.

The [certificate bound](pivot-certificates.md) adapts [Global prediction](global-prediction.md) to balanced cells and uses [Harsha and Srinivasan, Corollary 14](https://arxiv.org/pdf/1604.08121#page=8) for shallow Boolean circuits. Only the extension in §5 assumes the quadratic estimate from [Eight or nine differences](differences.md). The [shared check](checks/check_prediction_lists.py) covers finite examples. All three manuscripts are research arguments for independent review.

[Affine decoders](affine-decoders.md) adapts the binary group difference argument of [Global prediction](global-prediction.md) to simultaneous answers. It uses [Choosing initial letters](choosing-initial-letters.md) for uniqueness and the propagation bounds. Section 10 uses [Sparse pivots](sparse-pivots.md) to pass from exact flags to inversion. The [finite check](checks/check_affine_decoders.py) tests group identities, small closures and hashing. The random-host bounds and the reduction to a common list require mathematical review.

[One public challenge](one-public-challenge.md) uses [Choosing initial letters](choosing-initial-letters.md) for identifiability and replay, [Affine decoders](affine-decoders.md) for cancellation and list counting, and [Sparse pivots](sparse-pivots.md) for the implication to a prescribed pivot. The decoding argument uses polynomial interpolation over a binary extension field and binary character orthogonality. The [program](checks/check_public_challenge.py) checks small examples of interpolation, mask averaging, feedback and the group algebra. It does not settle the unrestricted test in equation (1).

[Threshold votes](threshold-votes.md) uses the sign case of [Global prediction, §§2–3](global-prediction.md) on the eligible promise. Its class selectors use [Bazzi's theorem in Razborov's proof, Theorem 1](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf). The comparison of scores with unrestricted coefficients and the error bound are proposed arguments for review. The [checks](checks/check_threshold_votes.py) use exact integer restrictions and numerical singular value and moment calculations.

## Mask threshold

[The seven-factor threshold](mask-threshold.md) is a follow-up to sections 9 and 15–18 of [Nine slots and one exact loss](nine-slots-and-one-exact-loss.md). The [finite check](checks/slots/check_threshold.py) covers the algebra and the independent guard example. The host hypothesis and the asymptotic claims remain paper arguments.

## Editorial scope

- The English dossier supplies the nine notes and the manuscripts for increments 24–32. The notes synthesize seven French papers. The [additional proof details](notes/proof-details.md) expand selected arguments in English. The paper names below are source identifiers, not paths in this checkout. The English synthesis does not reproduce every paragraph of the French originals.
- [What row order costs a binary inverter](swap-price.md) is the English treatment of the separate swap manuscript. It retains all nine sections, the 31 displayed formulas and the equation numbering used by [One fixed bit](one-fixed-bit.md).
- [Checking the last implication](last-implication.md) presents the content of the eight-page audit in English Markdown, organized by the original pages. Its reported sample averages are distinguished from the independent geometric calculation. [Choosing the initial letters](choosing-initial-letters.md) extends the audit with a host-dependent schedule and a local deduction lower bound.
- The fixed-bit and initial-letter notes have their executable appendices in [checks](checks/README.md). Historical increment manuscripts have local links, normalized formatting and updated reproduction pointers. The raw archives, duplicate French copies, PDF container and packaging logs are omitted. No claim of priority or transfer of authorship is intended.

## Five subsequent manuscripts

The five English manuscripts below continue the investigation on the nine-letter host. The repository editions preserve the argument and equation numbering, clarify assumptions in the statements and link to runnable checks. The accompanying proof notes record the mathematical review and identify extensions separately. All remain open to independent review.

| Manuscript | Editorial scope and proof notes |
|---|---|
| [Section 7](section-7.md) | Continues §7 of [Checking the last implication](last-implication.md). The [joint supplement](proofs/prediction.md) follows the uniform quantifiers and the conversion to a global score. |
| [Global prediction](global-prediction.md) | Specifies finite residue answers and total response rules for each frozen message. The [joint supplement](proofs/prediction.md) explains why exact real remainders would change the problem. |
| [Quadratic certificates](quadratic-certificates.md) | Fixes the prime, the verifier after choosing a certificate, the extension off the promise and the binary field for XOR circuits. The [supplement](proofs/quadratic-certificates.md) derives the proposed $4/7$ exponent. |
| [State production](state-production.md) | Makes the actual producer budget, fixed message length and binary message basis explicit. The [supplement](proofs/state-production.md) adds results on linear outputs and approximation with one fewer gate. |
| [Parity repair](parity-repair.md) | Gives a deterministic argument for exact recovery. Parts II–III of the [supplement](proofs/parity-repair.md) propose error counts, sharper bounds for specified supplied functions and lower bounds on witness lists. |

The prediction program uses the random streams specified in the global prediction manuscript. The companion scripts mentioned in the quadratic, production and repair manuscripts were absent from the source material. Their [independent implementations](checks/README.md) use fresh cases. The finite results in these editions refer to the included programs. The proof notes point to these same scripts to avoid duplicate executable appendices.

## Arbitrary overlaps in conjunctions

[Arbitrary overlaps](arbitrary-conjunctions.md) develops the restriction proof of [Sharing conjunctions](shared-conjunctions.md) using the closure method of [Constant cover, §8](constant-cover.md) and the coefficient extraction of [Batch interactions, §4](batch-interactions.md). The tree counts surviving terms across two consecutive levels. The [checks](checks/check_arbitrary_conjunctions.py) include a failure with non-nested inverse dependencies, the common product with fresh outside rows and the prefix control on two sets of bits. The asymptotic induction and its application to loss require independent mathematical review.

[Shared products](shared-products.md) adapts the closure in [Constant cover, §8](constant-cover.md) by filtering supports before taking all final singleton cells. The gate checks use [Exponential sparsity, §5](exponential-sparsity.md). Only the fraction estimate in §6.5 uses [Pivot certificates, §2](pivot-certificates.md). Appendix A uses the common anchor of [Sharing conjunctions](shared-conjunctions.md) with a different hypothesis on extensions. Appendix B proves its comparison on the formal cube separately. The [checks](checks/check_shared_products.py) include supports after fixing cells, independent representatives for affine projections, output substitutions and a majority control. The gate count concerns shared products of raw affine forms. The general circuit results concern costs of descriptions.

[Two closures](two-closures.md) uses the expansion and mixed differences of [Sharing conjunctions, §3](shared-conjunctions.md) with two distinct closure parameters. The term count and the additive row polynomial extend [Arbitrary overlaps](arbitrary-conjunctions.md). Its §8.2 supplies the application to representations on negatives. The [finite checks](checks/check_two_closures.py) examine the individual steps. The contraction and its asymptotic budget require independent review.

[Joint tests](joint-tests.md) combines the list argument of [Two closures](two-closures.md) and the filtering argument of [Shared products, §2](shared-products.md). It uses the chronological simulation of [Arbitrary overlaps, §8.2](arbitrary-conjunctions.md) and the output substitution in [Shared products, Appendix A](shared-products.md). Section 7 extracts pair matchings with distinct outside names if the neighborhood selection fails. The [finite checks](checks/check_joint_tests.py) test the individual steps. The asymptotic transfer and the implication for an output change require independent review.

[Production paths](production-paths.md) specializes [Joint tests, Theorem 1](joint-tests.md) to singleton witnesses and combines the substitution in [Shared products, §A.6](shared-products.md) with the nonterminal gate count in [State production, §1](state-production.md). Its control uses the product of sums from [Two closures, §7](two-closures.md), allowing descriptions on the negatives to use unrelated rows. The [checks](checks/check_production_paths.py) compare reverse expansions with truth tables and exercise weighted terms and both gate patterns.

[A second term](second-term.md) uses the forcing difference and the two closure parameters of [Joint tests, §2](joint-tests.md). It applies the chronological substitution and reverse histories of [Production paths, §3](production-paths.md). The [checks](checks/check_second_term.py) test the weighted transversal argument, the count of missed endpoints and the contribution of high supports after cancellation. The host estimates and the consequences for unrestricted circuits require independent review.

## Shared conjunctions and a common list with abstention

[Sharing conjunctions in overlapping trees](shared-conjunctions.md) follows the tree example in [the occurrence bound](conjunction-volume.md). It quantifies the private differences from [Constant cover, §8](constant-cover.md) and uses a common formal input to truncate the output on the two pin laws. Its list corollary uses the gain and circuit conventions of [A common list for all pivots](prediction-lists.md) with the added sign condition in §7. The [checks](checks/check_shared_conjunctions.py) include several overlapping trees and a failure of the endpoint test. They do not certify the asymptotic transfer.

## Arbitrary row predicates

[Counting tests in conjunctions with arbitrary row predicates](conjunction-volume.md) adapts the interpolation and chronological gate check of [Exponential sparsity](exponential-sparsity.md). The bound on occurrences uses a choice of frozen positions at each scale and deletion of long conjunctions on the selected lists. The [finite checks](checks/check_conjunction_volume.py) include a case where freezing order changes the final set, a rank calculation and a shared tree. The lower bound for the occurrence count and its rank extension are paper arguments.

## Support of one-hot indicators

[How many public indicators must reach the pivot?](indicator-support.md) starts from the three-cycle collision and the degree calculation in [Parity repair](parity-repair.md). It treats fixed sets of individual equality indicators, with separate bounds for ordinary binary gates and production after preprocessing. The [finite checks](checks/check_indicator_support.py) reuse the group operations in [the parity checks](checks/check_parity_repair.py). The counting argument applies to the eligible promise and stops at linear size.

## One-gate losses, masking and covers

The three manuscripts use the same nine-letter host. Their [independent programs](checks/README.md) test finite consequences. The original companion scripts were unavailable. Each supplement separates the verification of the manuscript's argument from proposed extensions. The input hashes below precede the editorial changes.

| Manuscript | Scope of this edition | Checks and extensions |
|---|---|---|
| [One gate](one-gate.md) | Clarifies the host sampling convention and restricts the old decoder in §6 to eligible inputs. The source reported 73 deletions and 510 nonempty losses in 1,800 transitions. The fresh sample has 976 deletions and 315 nonempty losses. | [Binary transitions and balanced cubes](checks/check_one_gate.py) and [proof notes](proofs/one-gate.md) |
| [Loss and masking](loss-and-masking.md) | Specifies consistency on the public row alphabet and marks the later refutation of the sufficient condition in §7. The original exponent is $4/7$. The $2/3$ extension is separate. | [Gram correction, replays and selection](checks/check_loss_and_masking.py) and [proof notes](proofs/loss-and-masking.md) |
| [Cover counterexample](cover-counterexample.md) | The title identifies the affected manuscript. The finite comparison uses an explicit seven-output code and a fair target bit for the two-cubic example. The original $64/63$ lower bound and the proposed exact optimum $7/6$ are distinguished. | [Conditioning and finite covers](checks/check_cover_counterexample.py) and [proof notes](proofs/cover-counterexample.md) |

The condition ruled out is a uniform upper bound on the minimum weight of a sound nonnegative cover for each loss. A bound that permits exceptional mass remains open. The counterexample does not refute the earlier [prediction reduction](section-7.md).

## Short traces, exceptional addresses and a constant cover

These three editions preserve the numbered equations and distinguish two ways of using independent slots. The manuscript *Concentrating the loss at one AND gate*, cited as [F] in the constant-cover note, was unavailable for this collection. The [earlier one-gate paper](one-gate.md) is a different manuscript. Both cover arguments state their common 28-slot premise in §2. Its proof remains outside the scope of the checks.

| Manuscript | Editorial scope | Independent checks |
|---|---|---|
| [Eight or nine differences](differences.md) | English translation of the $5/7$ proposal. The [supplement](proofs/differences.md) reviews the two pivot procedures, then proposes fixed-row and prediction-list extensions. | [Layouts, pivots, compensation and fibers](checks/check_differences.py) |
| [Exceptional addresses](exceptional-addresses.md) | English edition of the long-address argument. Section 7 now conditions the balanced atom count on injectivity from §8.1. Section 9 retains the finite-list criterion with all negatives. | [Interpolation, mixed differences, packing and counting](checks/check_exceptional_addresses.py) |
| [Does a constant number of losses suffice?](constant-cover.md) | English translation of the repeated-table argument and the separate degree theorem. Theorem A is conditional. Theorem B uses neither [F] nor a phase comparison. | [Repeated lists, closure, reverse assignment and two-loss families](checks/check_constant_cover.py) |

The companion programs cited in these three inputs were unavailable. The [run record](checks/README.md) reports independent implementations and their actual sample sizes. The two cover papers give alternative derivations with different parameters. Their equation numbers and constants are local to each paper.

## Exact loss, finite lists and batch interactions

The four editions retain the source equation numbers. The extra observations required for the two conditional reductions must work for one fixed prefix. The referenced manuscript [F] remains unavailable, and the [supplement](proofs/two-losses.md) shows why the ordinary transfer premise alone does not establish this strengthening.

| Manuscript | Treatment in this edition | Programs |
|---|---|---|
| [Two losses](two-losses.md) | The proposed extension of [F] in §2.2 is labeled as an assumption. The supplement gives a smaller sufficient premise, a finite separation and a local rank argument. | [Original program](checks/check_two_losses.py) and [independent transfer test](checks/check_transfer.py) |
| [One exact loss](one-exact-loss.md) | English translation of the decoder and gluing argument. Section 3.2 counts a basis of unary functions, one indicator per symbol. Its span permits arbitrary unary functions while the list length stays polynomial. | [Decoder, gluing and cubic tests](checks/check_exact_loss.py) |
| [Two finite lists](finite-lists.md) | English translation of the minimax and sampling proofs, strict variant and synchronized list construction. Section 5.1 specifies the nonuniform scope of the reverse implication. | [Rank, thresholds and routing](checks/check_finite_lists.py) |
| [One host, one trace and two different outcomes](batch-interactions.md) | The synthetic population in §9 and the relabeling on the actual host in §11 are distinct. Section 12 reports independent checks on the augmented group algebra, closure systems, rectangles and Boolean examples. | [Independent batch tests](checks/check_batches.py) |

The two programs from the four-entry archive ran before and after translation of names, comments and messages. The computed counts agreed. The two-loss program is unchanged apart from its filename. The separate batch program named in the manuscript was unavailable. The original enumeration of 32,833 support families and 1,116 mixed differences is a source report only. The new seven-row example tests 16 closure classes and eight systems with 99 columns each. See the [run record](checks/README.md) for all finite tests.

## Exponential sparsity on two balanced slices

[Exponential sparsity for the true pivot](exponential-sparsity.md) preserves the 13 numbered equations of the English manuscript. The edition specifies the asymptotic size restriction, explains why the empty dictionary allows a zero cutoff and makes the $n/240$ consequence of (10) explicit. The deterministic bound concerns the number of conjunctions. The zero-loss example with a linear number of products in §7.2 uses a random host.

The original program `check_kernel_r_sparsity.py` was unavailable. The [independent implementation](checks/check_sparsity.py) uses its own seeded family sample. It records 3,522 reduction steps on 1,500 families. The 5,558 steps in the source refer to the original sample. The 1,225-leaf enumeration also tests a degree-four monomial beyond the interpolation range.

## Adaptive batch queries and 60 labels

Both English manuscripts retain their section and equation numbering. The first editions were checked with independent programs. The batch extension supplies both original companion programs. The [run record](checks/README.md) lists both sets of results.

| Manuscript | Editorial scope | Checks |
|---|---|---|
| [Adaptive queries to whole batches](adaptive-batch-queries.md) | Section 3 describes the omission argument without conditioning on rejection. Section 6.1 makes the growth condition $\ln B=o(n)$ explicit for distinct samples. The simultaneous test requires control of all terminal quadratic readouts. | [Greedy omission, repairs, product fibers and corners](checks/check_adaptive_queries.py) |
| [A 60-way control on the original host](relabeled-pin.md) | Sections 2–3 concern the explicit trace for $L$. Section 6 separates the orbit count for $L_*$, the reweighted cell laws and the conditional compiler assertion. The exact counts within each side of the true binary test are stated explicitly. | [Readout, signatures of the triple difference, weights and conjugation](checks/check_relabeled_pin.py) |

## Polynomial batch interaction and the multiscale example

The English batch extension contains six manuscripts, five programs and a reading guide. The [research index](README.md) incorporates the guide and the strict finite-list target. The two new manuscripts keep the original numbered equations.

| Manuscript | Scope and references | Program |
|---|---|---|
| [Polynomially many interacting batches](polynomial-batch-interaction.md) | The terminal budget applies to each summand. Sections 4–6 distinguish first visits from the disjoint defect slots and track which prescribed values enter the inverse. Section 7 applies to one detector at one positive. | [Counting, inversion and restrictions](checks/check_batch_extension.py) |
| [A multiscale counterexample](multiscale-relabeling.md) | The test family precedes the choice of label. The original, enlarged and bank families are fixed before sampling. The cell laws give exact label probabilities. The phase estimate requires the additional hypothesis of §6. | [Scale sizes, majority balls and parity coordinates](checks/check_batch_extension.py) |

The two source texts on adaptive queries and the single-scale relabeling match the earlier inputs byte for byte. Their original [adaptive](checks/check_adaptive.py) and [relabeling](checks/check_relabeling.py) programs now run alongside the independent checks above.

The English editions of [One exact loss](one-exact-loss.md) and [Two finite lists](finite-lists.md) cover the same results as the translations already here. The repository retains those translations, including the scope of the compiler assumption and the nonuniform implication of failing the list criterion. The programs `check_kernel_r_one_loss.py` and `check_kernel_r_two_lists.py` have the same computations as [the decoder tests](checks/check_exact_loss.py) and [the list tests](checks/check_finite_lists.py) after accounting for function names and messages. All five programs from the archive also ran separately.

## Switching and paired products

[Switching the hidden letters](switching-the-hidden-letters.md) measures differences on the balanced positive slice by degree in hidden positions. Its first theorem is for affine outputs. The second keeps the interaction term for free quadratic readouts. [Paired products](paired-products.md) instead measures degree in free cells or paired blocks. Its extension to batches uses the [contact estimate](polynomial-batch-interaction.md). The edition makes the closure size argument explicit before inclusion and states the degree range of the zero-loss example at the start of §7.

The companion script named in both manuscripts was unavailable. The [independent program](checks/check_switch.py) enumerates the group and performs binary elimination with both identity coordinates retained. It also checks the product set sizes and small slice and readout examples. The [run record](checks/README.md) separates the exhaustive finite lemma from the examples.

## The choice and the true pin

[The cubic identity](choice-and-the-true-pin.md) applies the two-product model from [Sixteen prefixes](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fefa5520f45de52e813e7aaa93bd3a5a25689816/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md) to four instances of the actual pivot problem. The [search](checks/check_cubic63.py) regenerated the [four polynomials](checks/cubic63.json) and [degree-two obstruction](checks/quadratic_dual63.json) byte for byte. The [independent verifier](checks/verify_cubic63.py) uses row dependencies and direct substitution. The ranks in §7 concern wire values on each slice, with different low-degree representatives allowed on the two slices.

## Dossier references

| English material | Source sections |
|---|---|
| 01 · Calibration | Increments 25 §§1–4, 6, 26 §§1–4, 6, 27 §§1–3 and 28 §§1–3. Search gap §§10–11 and oracle elimination §6. |
| 02 · Immunity and transport | Increments 29–31. Kernel-R-transport-et-bit-efface.md §§1–6. The English synthesis includes the fiber, support and acyclic extension deductions. |
| 03 · Restricted circuits | Kernel-R-RO-et-partage.md §§1–10, increment 32, Kernel-R-elimination-par-blocs(1).md §§1–10 and completion §8. |
| 04 · Completion | Kernel-R-seuil-4-et-completion(1).md §§1–7, equations (1)–(12), including the robust count, private regions and masked control. |
| 05 · Search | Kernel-R-ecart-de-recherche(1).md §§1–7, 13–14. The simultaneous-witness requirement is essential for the replacement decoder. |
| 06 · Order | The same search-gap paper §§8–12 and 15, with the Gram calculation, the conditioned measure comparison and the indexed decision control. |
| 07 · Oracle elimination | Kernel-R-eliminer-le-decideur(1).md §§1–7 and the complete program from §8. |
| 08 · Prefix observations | Kernel-R-choix-du-prefixe(1).md §§1–7 and the complete program from §8. |
| 09 · Status | Cross-paper synthesis and a short-description time–space proposal. The proposal is open. |

The French titles appear only to identify provenance. The source papers distinguish random regular hosts, augmented or structured cores, and dense iid hosts. Their guarantees do not transfer between these ensembles without a separate argument.

## Companion programs and controls

All 44 entries in the dossier checksum manifest matched before preparation. The nested increment 24 bundle supplies three imported programs (20, 21, 23), two input fixtures (21, 22), the symbolic checker and its result. The increment 20 program is also present in the separate [rank-two proposal](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57). It is included as a direct dependency so the runner works on the stated baseline without fetching another branch. No earlier manuscript from that proposal is duplicated here.

The original increment 24–30 programs regenerated all seven stored results. The embedded oracle, rounded-observation and swap programs were rerun before translating their comments and output labels. The checkout versions were then run with the rest of the [suite](checks/README.md).

Five companion files mentioned in the French sources were absent from the archive. The table distinguishes the checks reconstructed here from other tests described by the authors. Only the reconstructions in the middle column were run for these five papers.

| Unavailable original | Independent coverage in this collection | Other source-reported examples outside these runs |
|---|---|---|
| check_core.py | Three-letter fiber ranks modulo 2, 3, 5 and 7. The $A_5$ ranks are 178 throughout. For $S_3$ they are 15, 16, 16 and 16. | Triplet deletion, closure over small hosts and a pivot test on paired letters. |
| check_ro.py | Exact centered $A_5$ mixed-swap norm by a group-algebra identity. | Four-dimensional Gram matrices, three-leaf trees, partitions and dispersed rereads. |
| check_kernel_r_blocks.py | Twenty-seven Walsh/inclusion-exclusion comparisons and the exact numerical chain cutoff. | Collision witnesses, three-use selection, the Eulerian obstruction and the quadratic-sign examples. |
| check_kernel_r_completion.py | All $60^3$ masked-comparison triples, including both mask values for every fixed symbol. | Unicyclic graphs, auxiliary-neighbor deficits, marked ports, adaptive proof covers and exact chunk budgets. |
| check_kernel_r_gap.py | All word/order pairs on $A_5^3$ and $S_3^4$ and fresh two-base reconstruction tests over $A_5$ and $C_{60}$. | Reservoir generation, the 255-subset moment test, four-order detection and exhaustive balanced-bit targets. The original two-base draws reported seven ambiguous cases. The new draws yield eight. |

The audit PDF also described a program without supplying its source. Its [independent implementation](checks/check_initial_letters.py) uses a fresh matrix, words and random stream. The original simulation averages remain historical. The new tests cover algebraic identities and finite controls. All host-wide, asymptotic and complexity-theoretic conclusions are paper arguments for review.

## Input fingerprints

SHA-256 hashes identify the source versions before extraction or editing.

| Source | SHA-256 |
|---|---|
| Kernel-R-English-Research-Dossier(1).zip | 02719ab2d2a5455de1ef6a8711c173c95b5a513fb5601a266a6ab29a1a2fe2e5 |
| Kernel-R-increment-24-reproducible.zip | e6418693438f226c8696a764c4bc9058e98e9c564ad83a41bd5b43ea020d0910 |
| Kernel-R-prix-des-echanges(2).md | 050271277cd7f0a7001ff2525e873d592833f4fbec3d2be103165c23abf7bdad |
| Kernel-R-Checking-the-Last-Implication(1).pdf | 42438111c092c48e5e89f4ce079d20865409095bfc89d8f369f84a25d5bfbd1f |
| Kernel-R-Section-7(1).md | 0fcc87f899d13212e7ba841f59a794acd67d718fb1d32ba6550ef89be2b88ab0 |
| Kernel-R-Global-Prediction(1).md | b5a3fa43ccaccbd7f76bf38a4977f6297dc804c6a93ab0b74477cb19904f00a0 |
| Kernel-R-Quadratic-Certificates(1).md | 38224c95e7fc663d64f2ee7976c30008bd6da686dbb4258bf03213e250c73221 |
| Kernel-R-State-Production(1).md | 761714037f61ca53638b0ab20124f8939278a8576c7c376cd2fcfa776e66e7da |
| Kernel-R-Parity-Repair(1).md | 092df3656cbae5899bbdc5ecffd35c755feb80495cdbe13d12d194138e7985de |
| Kernel-R-One-Gate(1).md | 0adca739f81d16659872196caa8c001982207bc32b457517e0f652420e790aed |
| Kernel-R-Loss-and-Masking(1).md | b19ff73d05e8e8e4a6a691e536bf29e1da5dd11cd952a4fc8f010877ce4f40aa |
| Kernel-R-Section-7-Counterexample(2).md | 34ddeb912dc527f286b12a034c4215ab5006e08cc64d155841e26cd92122d5b8 |
| Kernel-R-Huit-ou-neuf-differences(1).md | bd02a79a17dd2379dbccd0167be3bf85e9d85d422296a6b9e948c3de8db2b3e9 |
| Kernel-R-Exceptional-Addresses(1).md | 5c9ac050c6badc14b771851247637151a8a64260ed45893d0a24d3b6bd402700 |
| Kernel-R-Couverture-constante(1).md | 7f9590372dc82730e1a69ec79dc24c9e965566864282bec383296e54c7ba798b |
| Kernel-R-Two-Losses(1).md | 23227f97ba3fea28be02deb762186258f81c484b23afdbe4a6f4804494dc1ec9 |
| check_kernel_r_two_losses(1).py | 5891adbbf9b36c6a8d659fbc9fedf2934bb2f32de808f565359fe0f601b44eb5 |
| Kernel-R-notes-et-tests(1).zip | 641188693aff7079f309d8e22ba45ec400ed211624d0fa7563ad15014372e1b8 |
| Kernel-R-Interaction-Between-Batches(1).md | 15718512ec659efdb4d64f25f0832ce42a605292d9c9c2054a79f5f1fd8bd6b7 |
| Kernel-R-Deux-listes-finies.md | 6b53b60f27705a56efc1a02297e41217a7e1f4a2c61066a74f9fbc30ed6e1453 |
| Kernel-R-Une-perte-sans-exception.md | 748aab2f6c4e5368cb17a63c841090b90c914ffafc4ae150670c2699368805c8 |
| check_kernel_r_deux_listes.py | 7511f28c81a0d2c1cade21aa73a3bcce7e57aced256987b066e8f1ef155f1ba6 |
| check_kernel_r_une_perte.py | 32403691ee75cf4c1665e6d947b2ba2bbc89b93bbca9dbeb73771aa0d3c88202 |
| Kernel-R-Exponential-Sparsity(1).md | 15826695c4d996943414faf588655f5377f3c79802a2ce75dca254e6481f6cd1 |
| Kernel-R-Adaptive-Batch-Queries(1).md | 64cf7465ed5f7a73d07c5ed780a8f3fd21f7c098865b6c85a6e09aaee6566959 |
| Kernel-R-Relabeled-Pin(1).md | 9aa4df538eadea85ba63fc4224fde398bff3e311bf16aeaafcf46309ce2aefcf |

### Batch extension inputs

The first row identifies the archive. The other rows identify its contents before editing.

| Source | SHA-256 |
|---|---|
| Kernel-R-Batch-Extension-EN(1).zip | 2a3bacbb13843c1bbc6615f6ec09e5bd2adc688a41f5b91e2219926e9f8181ba |
| Kernel-R-Adaptive-Batch-Queries.md | 64cf7465ed5f7a73d07c5ed780a8f3fd21f7c098865b6c85a6e09aaee6566959 |
| Kernel-R-Multiscale-Relabeling.md | a39f02ad052261c9a1eb9222270b576fcfd0e32864124c14a678c2a26b5f3241 |
| Kernel-R-One-Loss-No-Exceptions.md | 98d389abc629a15796e3a3fd7e9a9ae90997130006e6fc8ae7ca5ff97158b2ec |
| Kernel-R-Polynomial-Batch-Interaction.md | 1704b8790d18c53bfac5c12b018d92cafcbaa934d2f415e9822cca25505b86e1 |
| Kernel-R-Relabeled-Pin.md | 9aa4df538eadea85ba63fc4224fde398bff3e311bf16aeaafcf46309ce2aefcf |
| Kernel-R-Two-Finite-Lists.md | 8099053a5bd4ff91533f7da6eb734a75f7c551466ac719071fcebb540ff3c34e |
| README.md | e5062c0c54cb43c74c267c3fe34518ddd9aca23d3444b33b0ca616b4700aa027 |
| check_kernel_r_adaptive.py | 778237b9e1bc67a4ee92e735847973cbfaa0b4350dd731de54cfc497faf5e4e0 |
| check_kernel_r_batch_extension.py | 81440759eccac0053ce422f4abf413d119717a07a162b2b1c1230972d24b5d7b |
| check_kernel_r_one_loss.py | b74eb89b9a095974c98f5139e5d4428477c695ea605ee6b1f80d56cfd88b8057 |
| check_kernel_r_relabeling.py | 4370b692a07ca4a037ab672aa397fe389a9201cf659006dad3cf400dce3f875c |
| check_kernel_r_two_lists.py | aa0a5eb88fbb3dccd4a2e6f6bb9abadad5d641c638fa3da92647481cc73806db |

### Switching and paired-product inputs

| Source | SHA-256 |
|---|---|
| Kernel-R-Switching-the-Hidden-Letters(1).md | ad7fc4f29480f2005eb0f271d77ee935e2a1a36c4a648452ee9c6d687099df8a |
| Kernel-R-Paired-Products(1).md | ad42d1e82193fe4efb48d55980921c21fd139499a72425edd220474e34682f21 |

### Cubic identity inputs

| Source | SHA-256 |
|---|---|
| Kernel-R-Choice-and-the-True-Pin(1).md | 3699c61869ccd57aed9985b3cef129c266961909eb0568bd71e57f26f87d8895 |
| check_cubic63.py | 48bb5849edd3ced2146593c70665346f59265360fa01597107bcbd3eeedbf9a9 |
| verify_cubic63.py | c1364d368d4e78f1a45a906d1a4be7b7a3d1e8b8daa182af5d52b3b4bcf8d6b0 |
| cubic63.json | 6e5aa6c4db4bf55bf7e10d77c379cd36d9e29f3e3ac5a3e4a2baeda35f7e10fa |
| quadratic_dual63.json | 9dadfa0c4895148a75358acfc581446abc0378b17f23e5815717cb0649f6e8e4 |


## Two public reconstruction experiments

[Ordered blocks](ordered-blocks.md) uses the eligible law of [Two closures, §1](two-closures.md) and extends [single-row propagation](choosing-initial-letters.md) by equating two expressions for the same consecutive product. Its [runner](checks/ordered-blocks/run.sh) regenerates the public tables, compares the independent replay and checks the first failures of the schedule search. The scripts use finite pseudorandom fixtures.

[The selector certificate](selector-certificate.md) uses the existing [degree-four generator](checks/recovery/linear_guards.py) and [signed scrambling](checks/recovery/test_public.py) of the public recovery suite. The [verifier](checks/recovery/selector/verify.py) checks only the public CNF and certificate. The earlier solver and its inconclusive control are unchanged.

## Seven private positions and public recovery

The [first note](seven-private-positions.md), its program and its transcript occur identically in both source packages. The [second note](public-recovery-and-pivot-survival.md) extends the construction to trees. The repository editions use Markdown, local cross-references and a [combined verification guide](checks/recovery/README.md). The PDF and TeX editions duplicate the manuscripts and are omitted.

The generator in the source package has a trailing blank line beyond the pinned PR #63 file. The [local copy](checks/recovery/upstream63.py) matches the Git blob at `fefa552` exactly and retains the [license](checks/recovery/UPSTREAM-LICENSE.txt). The recovery runner checks the guard fixture and the five original transcripts. It also runs the selector certificate check above. Pinning the reference here lets the suite run on this branch alone.

| Input | SHA-256 |
| --- | --- |
| Kernel-R-Seven-Private-Positions-EN(1).zip | d2f57e0e5fcf590b4d71d399885ec9953129656125ec6da17fa2ecde51186f69 |
| Kernel-R-Public-Recovery-and-Pivot-Survival-EN(1).zip | 4053c3d66a02e7d40159f47ccc683d7d796897fb2381b4c59f5efc1425b13473 |
| Kernel-R-Seven-Private-Positions.md | 63b2bc480a8ed99f12a2978f3e9cc6d73f8e3e53f0dfa542b70c016664604017 |
| Kernel-R-Public-Recovery-and-Pivot-Survival.md | e3d9f7261b3e6645a23977d07dcf468a3344c735c1f096d50f941213b58d19d6 |
| upstream63.py | 3d086ef12442752f6487136996cbe72f88866565ad27601a9612a5e73a86d70e |


## Nine slots and one exact loss

The [repository edition](nine-slots-and-one-exact-loss.md) preserves the 21 sections and the equation numbering of the English Markdown manuscript. It links the [compiler suite](checks/slots/README.md) and points to §18 for the quantifiers in (22). The accompanying PDF and TeX editions duplicate the paper.

The [six-slot supplement](six-pulse-slots.md) and [additional check](checks/slots/check_six.py) are separate extensions. The compiler now accepts six pulse slots and retains the original default of nine. The decoder and coordinate tests accept both counts. The five original transcripts remain unchanged. The sixth transcript records the additional rank and execution checks. The code does not construct the full public tables of Theorems 3 and 4.

| Original input | SHA-256 |
| --- | --- |
| Kernel-R-Nine-Slots-and-One-Exact-Loss-EN(1).zip | 73d6b27216a84e060f13819efba64683a3235d959408ae458a112e2a00ca3cbb |
| Kernel-R-Nine-Slots-and-One-Exact-Loss.md | 87ab588492b2329c1cb64e3d8f0402637118e08cdbf4db3f63c9b318d1514bc6 |
| check_choice.py | 789841c94f8311eb0dc82258a170c58641412bc9e648c082dec55e75739c8b4a |
| check_lifts.py | 3817b3b7be1465f55efb015d1a1ea88519a456db634dcf2810e5cf68e560bbfa |
| check_public.py | a87bb0dc9c3a6a23dd2870597fdb1b5f71c18f7e231f2448368609bfa9f0992d |
| check_ranks.py | b0fa49beaac59489aa39b8be92e198c36c660764fdc5099945eb9c9478befd34 |
| check_slots.py | c92c02a19cbbedf1ab445c72bcb5a0f3669148f5218f3dfc9fa19090cdea01d0 |
| compiler.py | ab7350b5a655bb23ed53a21c7d6287523df1c6007f530fd1a4b7cad54518307a |
| run_checks.py | 4f71b268454f2c6b8a1ce41b1b771333d805b2851f4df374f351b4dd2329096d |
