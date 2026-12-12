# Reproducing the finite checks

From the parent research directory, use Python 3.12 with NumPy. The recorded run used Python 3.12.16 and NumPy 2.3.5 on Linux. Matching these versions is useful for comparisons involving seeded sampling.

~~~sh
python3 checks/run.py
~~~

[The runner](run.py) rejects optimized mode, uses one thread for the numerical libraries and runs in a temporary directory. It copies scripts and the two symbolic input fixtures and both certificates. It does not copy the seven expected results into that directory. A failed subprocess, missing output marker or unequal JSON value stops the run. The scripts need no network access. The historical increment programs, if run directly, write results beside the script or in the current directory.

For the [common prediction list](../prediction-lists.md), [sparse-pivot decoder](../sparse-pivots.md) and [parity estimate](../pivot-certificates.md), run `python3 -B checks/check_prediction_lists.py` from the research directory. It imports the group table from [the prediction program](check_prediction.py). All averages in the hash check enumerate 256 affine hashes and 128 quadratic signs. The program checks finite identities and does not implement the asymptotic cut optimization or search for hard lists.

For [swap comparisons](../swap-comparison.md), run `python3 -B checks/check_swap_comparison.py`. The [recorded results](swap_comparison_results.txt) cover a balanced word, the centralizers and the cyclic control. The comparison run evaluates the hidden word twice.

For [affine decoders](../affine-decoders.md), run `python3 -B checks/check_affine_decoders.py` from the same directory. It uses the group table from [the prediction program](check_prediction.py). Its closure test uses triples on five positions. The nine-position random-host estimates and the unrestricted list problem are outside this finite check.

For [one public challenge](../one-public-challenge.md), run `python3 -B checks/check_public_challenge.py` from the same directory. It uses the group table from [the prediction program](check_prediction.py), a 16-element field for the decoding examples and exact fractions for the mask checks.

## Results of the validation run

| Program or range | What passed |
|---|---|
| Increment 20, 21 and 23 programs | Standalone runs of the three support modules also imported by increment 24. |
| Increments 24–30 | Seven regenerated results agreed with the [reference JSON](expected/). A separate byte comparison of the source programs' output also matched all seven files. |
| [Compressed calls](check_compressed_oracle_calls.py) | 37,800 $S_3$ query inputs with 900 accepted and 2,624 $C_2$ inputs with 644 accepted. Two thousand paired paths per group, plus 180,060 $A_5$ and 288,100 $C_{60}$ phase identities. |
| [Rounded observations](check_rounded_prefix_observations.py) | 278,040 windows, 149,520 residue vectors, 61,600 decision inputs with 6,160 accepted, and 16,016 normalization points. |
| [Swap price](check_swap_price.py) | 30,720 eight-position differences, 40,960 sign configurations, 89,376 frequencies and a positive log margin of about 0.09014. |
| [One fixed bit](check_one_fixed_bit.py) | Conjugation distance 18 and decision depth 6, 22,140 paired-offset cases, 2,336 Hankel inputs, right-translation distance 12, target multiplicities 1, 2, 0, 1 and 20 off-format inputs. |
| [Initial letters](check_initial_letters.py) | 14,880 modular erasure checks, 1,500 $A_5$ recoveries, 600 scalar tables, geometric means and three sampled useful-edge schedules. |
| [Dossier cross-checks](check_dossier.py) | $A_5$ and $S_3$ modular ranks, 1,327,104 word/order pairs, 27 block projections, 216,000 masked comparisons and 18 two-base decoding cases including 8 ambiguous cases in these draws. |
| [Local lemmas](check_local_claims.py) | 2,047 nonzero degree-at-most-two functions on four binary slots, the exact mixed-swap norm, the chain length bound and 3,360 reverse-peeling assignments. |
| [One public challenge](check_public_challenge.py) | 64 correlations, 8 repeated roots, 128 noisy tables, 18 weighted mask comparisons, ideal rank 59 through power 18 and 32,768 feedback paths. |
| [Affine decoders](check_affine_decoders.py) | 216,000 ordered star triples, rank 59 for all nine ideal powers, 24,284 generating sets across 1,024 small hosts, 256 error patterns and 4,096 linear maps. |
| [Threshold votes](check_threshold_votes.py) | A 50-term cancellation on 81 inputs, one large singular value removed, 120 binary restrictions on 60 symbols and 100 noise and fourth-moment checks. |
| [Certificates, sparse pivots and common lists](check_prediction_lists.py) | 48,620 cell patterns, nine decoding lengths, 3,600 ordered products, 120 unsigned and 100 signed cuts, 500 isolated endpoint examples, 120,000 gain configurations, 2,516 rank tests and 40 weighted laws. |
| [Section 7 and global prediction](check_prediction.py) | Six integer determinants with gcd one, cyclic ranks 49, 48 and 49 modulo 2, 3 and 5, all 245,000 letters of 5,000 words recovered given the anchor, and 144 centered multiplication identities. |
| [Quadratic certificates](check_quadratic_certificates.py) | 87,480 matrix evaluations, 300 graph cases, 409,600 affine trace tests and 120 tenfold differences over 122,880 cube corners. |
| [State production](check_state_production.py) | Exhaustive binary subspace tests through three triples, 2,097,152 quadratics up to sign, 12,800 producer/input pairs, a two-factor code and a one-gate relaxation with best success 56/64. |
| [Joint tests](check_joint_tests.py) | 131,072 table and anchor pairs, 12,800 substitutions, 29,565 neighborhood cases, 160 filtered families, 53,520 matching extensions, 5,776 products and 433 majority restrictions. |
| [Production paths](check_production_paths.py) | 663,552 weighted restrictions, 7,800 circuits, 71,104 histories with labels including 20,288 with reuse, 96 weighted rank tests and 30 combined controls. |
| [A second term](check_second_term.py) | 10,496 weighted baselines, 167,936 anchored transversals, 28,672 counts of missed endpoints and 20,410 corner comparisons after cancellation. |
| [Two closures](check_two_closures.py) | 205,379 triple differences, 65,536 closure comparisons, 96 private selections, 6,561 conjunctions and 1,787 active disagreements across 300 masks. |
| [Shared products](check_shared_products.py) | 69,584 support families, 780 conditioned families, 8,656 affine decompositions, 15,300 protected predicates, 5,192 output changes, 200 projection laws and 8,192 restriction ranks. |
| [Arbitrary overlaps](check_arbitrary_conjunctions.py) | 65,536 support families, 3,000 two-step bounds, 245,760 inverse paths, 4,845 subsets, 28,800 conditional products, 33,328 coefficient cases, 64 gate assignments and 255 prefix sums. |
| [Shared conjunctions](check_shared_conjunctions.py) | 65,535 support families, 3,416 chains, 32,400 product pairs, 5,106 smaller differences, 38,880 ternary pairs and a common core with 24 extensions. |
| [Conjunction volume](check_conjunction_volume.py) | 324 leaves, 90 balanced paths, 4,320 dense predicates, 158,844 freezing cases, 32,768 dyadic charges, 36 rank controls and 630 shared-tree windows. |
| [Indicator support](check_indicator_support.py) | All 20 shifts and their 36 generating partners, overlapping repairs through $n=108060$, three frozen indicator systems and 65,808 nonzero truth tables. |
| [Parity repair](check_parity_repair.py) | All 1,536 pattern selections and 19,683 baseline pairs, 88,560 interpolation cases, 3,000 one-gate trials, 11,520 prefix inequalities, 4,096 overlapping-row assignments, plus tree, field, support and list controls. |
| [One gate](check_one_gate.py) | Eight missing corners, 1,800 binary transitions, six balanced slices and 524,288 corners of balanced switch cubes for the cubic calculation. |
| [Loss and masking](check_loss_and_masking.py) | 4,320 compensations, 37 contracted pairs, two exact rational corrections on 6,435 words each, 512 masked replays and 993 third-row hit splits for the four-position argument. |
| [Cover counterexample](check_cover_counterexample.py) | 216,000 multiplier triples, 127 code frequencies, 2,097,152 six-bit quadratics, the two ten-bit traces, the $7/6$ cover expansion and all 1,024 three-uniform hypergraphs on five vertices. |
| [Eight or nine differences](check_differences.py) | 68 local types, 81,152 pivot histories, 432,000 ordered compensations, 64 difference cubes, local ranks, polynomial approximations and affine predictions. |
| [Exceptional addresses](check_exceptional_addresses.py) | Cubic interpolation, 32,768 selector identities, 1,024 mixed differences, 873 maximal collections, 512 layer patterns and the weighted and counting inequalities. |
| [Constant cover](check_constant_cover.py) | Blocked polynomial evaluation, repeated lists, 4,096 closure pairs, 729 reverse assignments, 2,461 maximal classes, rank 59 for triple differences and 32,768 two-loss families. |
| [Two losses](check_two_losses.py) | Address ranks 54 and 81, eight formal slices of rank 292, blocked hashes, 123 local rank comparisons and 2,046 tests of a loss-free prefix. |
| [Mixed transfer](check_transfer.py) | All 32,768 negative subsets for each of four observation lists on 16 points. The rank gap appears only for the joint list. |
| [One exact loss](check_exact_loss.py) | 32 fiber lifts, 1,568 nonzero corrections in 4,096 mixed terms, 23,808 gluing evaluations, address differences, anchored reconstruction and the cubic control. |
| [Two finite lists](check_finite_lists.py) | Exact rational inequalities, 23,841 budget and threshold pairs, 896 duality cases, hash collisions, layers, routing and eight synchronized traces. |
| [Batch interactions](check_batches.py) | Three ranks of 59, eight systems of 99 columns, 59,049 rectangles, two ranks of 37, five majority sizes and all 16,384 points of a relabeled cube. |
| [Exponential sparsity](check_sparsity.py) | 19,683 collisions, 200 translates, 1,500 intersecting families, 2,047 packet multiplicities, 126 balanced paths, 1,225 tree leaves, 2,048 anchored monomials, four signature minima and a 14-switch expansion. |
| [Adaptive queries](check_adaptive_queries.py) | 11,264 omissions, 242 nontrivial repairs, 45,056 expansion tests after repair, 27 transcripts on 23,328 cell assignments and 9,216 samples with shared corners. |
| [Relabeled pin](check_relabeled_pin.py) | 1,024 final readouts, two ranks of 37, 735 projected masses, 480 successful anchor pairs in eight free orbits, a fallback orbit and 216,000 mask evaluations. |
| [Polynomial batches and multiscale labels](check_batch_extension.py) | Three exact exponent margins, 24,494 coarsenings, 63,103 joint charges, 27 distinct inverses of order 19, 14,336 scale checks, 30 majority balls, 3,025 changes of parity coordinates and 6,144 restrictions. |
| [Adaptive queries, companion program](check_adaptive.py) | 13,328 omissions, 109 repairs, 10,104 conditional probabilities, 5,440 coupled cubes and 64 transcripts per pin. |
| [Relabeling, companion program](check_relabeling.py) | 1,024 readouts, two ranks of 37, ten majority halves, 60 translations, conditioning through six frame units and 480 pairs with trivial stabilizer. |
| [Hidden-letter switch and paired products](check_switch.py) | All 1,770 unordered pairs have rank 118. Five factors give 3,600 pairs. The small examples check interpolation through degree three, 512 affine functions and 131,072 polarization identities. |
| [Cubic search](check_cubic63.py) and [independent verification](verify_cubic63.py) | 77,184 distinct pairs, 16,800 usable pairs, four cubics with 2,743 terms in total and 16 odd lists certifying the degree-two obstruction. |

The final line of a successful run is

~~~text
Passed 67 programs, 9 JSON comparisons, 13 transcript comparisons and 1 DIMACS comparison.
~~~

## Checking the slot compiler

Run `python3 -B checks/slots/run_checks.py` from the research directory for the [seven slot and mask checks](slots/README.md) alone. Five reproduce the original [nine-slot manuscript](../nine-slots-and-one-exact-loss.md). The sixth covers the [six-slot coefficient argument](../six-pulse-slots.md). The seventh covers the [mask threshold and independent guard](../mask-threshold.md). All seven run independently with assertions enabled and compare their output against recorded transcripts.

## Replaying the ordered blocks

Run `bash checks/ordered-blocks/run.sh` from the research directory. This [separate experiment](../ordered-blocks.md) uses GNU C++17 and NumPy. It generates the input files in a temporary directory, enumerates candidate words, checks the schedules independently and compares three transcripts. It is outside the Python runner count.

## Checking public recovery and pivot survival

The [recovery suite](recovery/README.md) runs in a separate directory. It compares six program transcripts and regenerates the guard fixture. The [selector check](recovery/selector/check.py) also regenerates the degree-four example and verifies its unique live selector. To run this part alone from the research directory, use `python3 -B checks/recovery/run_checks.py`. The two branching checks compare satisfiability on small formulas. The forest and switch checks test finite identities used by the proposed proofs.

## Reproducing the cubic identity

The [cubic identity](../choice-and-the-true-pin.md) uses [four polynomials](cubic63.json) and a [dual certificate](quadratic_dual63.json). The runner regenerates both in its temporary directory and compares them with the checked-in JSON. To verify the supplied coefficients directly from the research directory, run

~~~sh
python3 -B checks/verify_cubic63.py
python3 -B checks/check_cubic63.py --check checks/cubic63.json
~~~

The first program uses row dependencies and direct substitution. The second uses column elimination. Without arguments the second program repeats the search. Adding `--write PATH --dual OTHER_PATH` saves both certificates to the two specified paths. The obstruction applies to the normalized identity in §4.

## Reproducing the paired-product calculation

~~~sh
python3 -B checks/check_switch.py
~~~

This independent implementation of [the finite lemma](../paired-products.md) keeps both identity coordinates in the two binary vectors. Even parity in each channel gives an upper bound of 118, so elimination can stop there. A separate exact count of product pairs gives 60, 284, 1,404, 2,916 and 3,600 reachable pairs at lengths one through five. At length nine every pair occurs at least 31,888,514,484 times.

The [switching argument](../switching-the-hidden-letters.md) also uses interpolation and a minimum-mass estimate. A three-letter model checks 1,563 monomials on 1,225 interpolation leaves at multiplicity four. At multiplicity two, the smallest nonzero affine support contains 6 of 30 words. The selector and polarization checks use binary examples. The asymptotic host and rank arguments require separate review.

## Reproducing the five checks from the batch extension

Run these from the research directory with Python 3.10 or later and assertions enabled. These programs use the standard library.

~~~sh
python3 -B checks/check_batch_extension.py
python3 -B checks/check_adaptive.py
python3 -B checks/check_relabeling.py
python3 -B checks/check_exact_loss.py
python3 -B checks/check_finite_lists.py
~~~

The [batch extension check](check_batch_extension.py) uses a five-slot model for coarsening and a three-letter model for inversion. It includes cases where a first visit is also a defect in the coarser partition. The two charges in the [counting argument](../polynomial-batch-interaction.md) must use distinct slots. The [multiscale argument](../multiscale-relabeling.md) uses the majority and parity tests. The last two commands run the existing English versions of the decoder and finite-list checks.

## Independent adaptive and relabeling tests

~~~sh
python3 -B checks/check_adaptive_queries.py
python3 -B checks/check_relabeled_pin.py
~~~

Both programs use the standard library. The [adaptive example](../adaptive-batch-queries.md) tests the two repairs on eight nine-slot rows. Separate three-letter models enumerate an adaptive transcript and sample both states of each difference block with shared choices across corners. The [relabeling example](../relabeled-pin.md) checks the conditional readout, exact rational reweighting and the conjugation action of $A_5$. These independent examples test finite identities. They leave the asymptotic host estimates and the conditional phase comparison to mathematical review.

## Reproducing the sparsity tests

~~~sh
python3 -B checks/check_sparsity.py
~~~

This independent implementation of the [sparsity checks](../exponential-sparsity.md) needs only the standard library. The three-letter example checks every nonconstant anchored monomial through degree three and exhibits a failure at degree four. Its 35 contributing leaves have odd parity. The seeded family experiment makes 3,522 reductions on its own sample. The original sample and script were unavailable.

## Reproducing the loss, list and batch tests

These five programs use only the standard library. Run them with assertions enabled.

~~~sh
python3 -B checks/check_two_losses.py
python3 -B checks/check_transfer.py
python3 -B checks/check_exact_loss.py
python3 -B checks/check_finite_lists.py
python3 -B checks/check_batches.py
~~~

The [transfer example](../proofs/two-losses.md) separates two abstract premises. The [batch tests](../batch-interactions.md) use an independent closure example and a Boolean version of the relabeled trace. Neither program tests the proposed compiler on an asymptotic host.

## Checking the address and degree arguments

These three programs use the standard library. Run them with assertions enabled in the same checkout. The last program imports binary field and rank operations from the address program.

~~~sh
python3 -B checks/check_differences.py
python3 -B checks/check_exceptional_addresses.py
python3 -B checks/check_constant_cover.py
~~~

The [proof supplement](../proofs/differences.md) describes the first set of experiments. The address and cover programs use independent examples, including a six-row closure test where one row initially has no private block. They test finite parts of the proofs. The 28-slot premise in both cover arguments and the random-host estimates require independent mathematical review.

## Running just the one-gate and cover checks

From the same research directory, run the three programs individually with assertions enabled. Only the first needs NumPy.

~~~sh
python3 -B checks/check_one_gate.py
python3 -B checks/check_loss_and_masking.py
python3 -B checks/check_cover_counterexample.py
~~~

These programs use fresh instances. The one-gate program compares survivors by direct negative spans and by annihilating quadratics. The masking program solves the small Gram systems over the rationals. The cover program checks the expansion and the class ranks used in the dual proof. The asymptotic host arguments require separate review.

## Running just the prediction and circuit checks

From the same research directory, the first three checks require NumPy. The remaining checks use the Python standard library and local modules. Run them in the same checkout.

~~~sh
python3 -B checks/check_prediction.py
python3 -B checks/check_quadratic_certificates.py
python3 -B checks/check_state_production.py
python3 -B checks/check_arbitrary_conjunctions.py
python3 -B checks/check_shared_products.py
python3 -B checks/check_production_paths.py
python3 -B checks/check_shared_conjunctions.py
python3 -B checks/check_conjunction_volume.py
python3 -B checks/check_indicator_support.py
python3 -B checks/check_parity_repair.py
~~~

## What these results mean

- The increment 21 exact-control and increment 22 all-moves files are **input fixtures**. The seven files under [expected](expected/) are outputs. The runner compares parsed JSON so indentation is immaterial.
- The swap checker uses floating-point tolerances for characteristic functions. The independent $A_5$ mixed-swap check uses integer coefficients in the group algebra. Its polynomial identity is explained in the [proof details](../notes/proof-details.md).
- The fixed-bit program evaluates repeated rows by exact multiplicities. The seed program samples the useful graph through its binomial count and conditional endpoint law. It does not materialize $100n^2$ physical rows. The displayed seed counts are three draws, without a claim about their rate of convergence.
- Several source papers describe programs absent from the source package. [The source map](../SOURCES.md) separates their historical results from the independent checks above. No finite run proves a typical-host asymptotic, a lower bound against all algorithms, or a class separation.
- The four prediction and circuit programs are independent implementations. The prediction check uses the specified stream for the determinants and cyclic example. For the other three checks the samples may differ from those in the manuscripts. The code exercises small instances of the proposed extensions as well.
