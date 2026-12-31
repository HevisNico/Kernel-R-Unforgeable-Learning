# Search notes for When is data influence identifiable?

**Kernel R · 31 December 2026**

[Paper](paper.pdf) · [Claim-by-claim comparison and proof review](priority.md) · [Reading guide](README.md)

## Method

The review combined public web search, full-text arXiv discovery, conference proceedings, author manuscripts and an inspection of the [earlier Kernel R results](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/6562e70cb35a038d0a7692d040db133fb84b21ba/learning-manufacture/sgd-order). We searched separately for the failure of identification, the replay convention, marginal and conditional sampling, attribution under SGD and AdamW, effects of exchanging steps, and the memory needed for a deletion. We followed up candidate titles and inspected definitions, equations or proof passages in the closest papers. The linked [review](priority.md) gives source locations and reasons for including the comparisons.

The focus was on finding earlier results that would remove or narrow a contribution. A source could count against one claim without addressing all the others. Search terms below are representative, including literal queries where available. Dates beside preprints refer to posted versions. Links without a version suffix may resolve to newer versions.

### What would count as a close match?

1. Fix the data, the order of the batch sets, initialization, schedule, all optimizer states and the one deletion rule. Vary only the internal order. Check for different signs of one fixed observable.
2. Check whether the full combinatorial count is attained by simultaneous binary decisions, and at what cost in dimension, norm, step and margin. Include constructions with an everywhere-zero gradient on the deleted row.
3. For adaptive optimizers, check whether the statement includes both moments, bias correction, weight decay and the whole remaining schedule.
4. For a uniform original permutation, distinguish conditional entropy on the **retained examples** from variation across different factual groupings.
5. For a single change of the row crossing a boundary, check the divisor, finite-step rate and dependence on width. For derivative intervals, check whether several queries share their completion.

## First sources to recheck

| Question | Passages |
| --- | --- |
| Common deletion and many targets | [Radić et al.](https://arxiv.org/pdf/2610.10519#page=4), §2, Definition 3, Theorem 3.1, Proposition 3.2 and Theorem 4.3 |
| Old groups compared with newly packed groups | [DeltaGrad](https://proceedings.mlr.press/v119/wu20b/wu20b.pdf#page=5), §3, and [Abdullah X](https://arxiv.org/pdf/2508.12220#page=5), §§3.4 and 6.2 |
| Training size and iteration offsets | [Mlodozeniec et al.](https://proceedings.nips.cc/paper_files/paper/2025/file/0e8909cae8248c98279f6cd82074aa6d-Paper-Conference.pdf#page=6), §3 |
| Fixed slots and first variation | [Hara et al.](https://proceedings.neurips.cc/paper/2019/file/5f14615696649541a025d3d0f8e0447f-Paper.pdf#page=3), Definitions 2–3, and [Bae et al.](https://papers.nips.cc/paper_files/paper/2024/file/7af60ccb99c7a434a0d9d9c1fb00ca94-Paper-Conference.pdf#page=4), equations (7)–(8) |
| Generic separation and the count | [Earlier order count](../../learning-manufacture/sgd-order/deletion.md), [precision](../../learning-manufacture/sgd-order/precision/README.md) and [small-rate expansion](../../learning-manufacture/sgd-order/resolution/orders.md) |

## Optimizer, order and attribution searches

- `"AdamW" "training data attribution" first second momentum cancellation order single example removal exact counterfactual gradient data order`
- `influence functions "batch order" same training example identical training data assignment permutation leave one out held fixed reordering examples`
- `"training order" data influence attribution deleting a single example zero gradient batch size shifting SGD noncommutativity order inside minibatch step shift`
- `sensitivity gradients SGD perturbation transposition order shuffling swap adjacent pair stability permutation convergence one epoch smooth convex single swap incremental`
- `"shared-deletion" learner SGD unlearning order of data label entropy memorization theory influence adversarial data order`
- `Gradient descent order effect leave one out minibatch influence intervals uncertainty first variation linearization bounds extrema permutation direction sample weights perturb all steps`
- `"deletion" "within-batch" gradients identical "influence" training order model signs leave one out impossibility`
- `"repacking" "deletion" influence machine learning per-example zero loss mask data order attribution shift order permutation gradient`

## Data valuation and leave-one-out searches

- `"training data attribution" retraining "batch composition" noise variation loss influence signs sign flips Bayesian data attribution`
- `"training data attribution" "leave-one-out" "order" data attribution no free lunch impossibility ambiguity counterfactual prior sample influence same trajectory`
- `"data valuation" "null player" data training influence zero gradient uncoupled dummy LOO stochastic process order Shapley`
- `"training data attribution" "batch" "order" "shifts" retraining data perturbation`
- `"trajectory specific" "counterfactual" Sgd algorithm leave one out loss "batch" order masking`
- `"training data attribution" "influence" "non-identifiability" same training trajectory different signs individual effects`
- `"training data attribution" "repacking" leave one out data removal training examples batches training instability reshuffling`
- `"training data" "identical trajectories" attribution SGD influence retraining examples same model different deletion effect gradient invariant`
- `"Leave-one-out" "data order" masking zero samples alignment reindexing influence estimates batch composition batches retraining effect data ordering SGD causal effects practice`
- `"On the complexity of data debugging for classifiers trained with stochastic gradient descent" order mini batch data removal set query arxiv DOI`
- `"training data attribution" "re-batching" leave one out retraining masking same groups data example shifts site:openreview.net`

Follow-up searches used titles and identifiers. In addition to the limits noted above, the Sweeney and LeDoux comparisons use author abstracts. The search did not establish priority. Relevant work could use terminology from data loading, debugging, causal inference or reproducibility. A prior construction with opposite signs conditional on one original trajectory under one fixed compaction rule would be especially important, even without the simultaneous decision or margin statements.

## Unlearning, replay and memory searches

Search phrases included `machine unlearning exact retraining SGD removing items batches repacking`, `"DeltaGrad" "batch" "order" delete provenance`, `"machine unlearning" "re-batching"`, `"identical trajectory" "unlearning"`, `"counterfactual" "sample order" replay SGD`, `machine unlearning coupling exact unlearning SGD total variation stability`, `machine unlearning space complexity bits ticketed unlearning`, `zero gradient deletion batch offset effect unlearning` and `"delete" "coreset" memory lower bound exact unlearning`. Relevant variants included repeated passes, cyclic batches, replay of corrected sessions, alternative optimizer states and random reshuffling. The robotics paper was inspected through an indexed copy of its arXiv text.

This search found direct precedents for the abstract obstruction and for distinguishing replay conventions. Among the checked sources, it did not locate the full conjunction of identical factual batch sets and trajectories, a single zero-gradient deletion, stable compaction and all binary patterns at fixed margin. That is a scoped search result. It cannot exclude a differently named example, a recent manuscript missing from the indexes or a short corollary of another construction.

## Counterfactual simulation and sequential updates

Searches used combinations of “counterfactual resimulation”, “posterior exogenous noise observed trajectories”, “counterfactual identifiability invertibility structural causal models”, “counterfactual coupling Gumbel-max mechanisms”, “common random numbers synchronizing variates”, “Lie bracket training order” and “counterfactual training data attribution fixed seed”. This targeted comparison leaves open priority for the precise finite construction. Neither latent uncertainty after observing a trace nor the need to specify a coupling should be advertised as new.

## Limits

This was a targeted, English-language search. We did not register a systematic-review protocol or deduplicate an entire bibliographic database. We did not exhaust workshops, preprints in other languages, theses, patents, software issue trackers or all unpublished work. Titles and abstracts helped screen scope. The comparison with Li et al. uses an indexed abstract, and the Chen et al. discussion is limited to the accessible abstract and introduction. An abstract-only comparison supports a statement about the stated objective. It cannot establish the absence of a lemma in the full paper.

The review was AI-assisted and shares the manuscript's assumptions. It is not independent peer review. Before asserting priority, obtain a separate assessment of the nearest examples, check subsequent versions and follow citations to the shared-deletion and repacking papers. The draft makes no priority claim.

## Follow-up on the uniform shuffle and exact recovery

For the expanded manuscript we also searched for work relating random batch order, conditional entropy, and exact recovery after removing one record. The following queries document that pass.

- `"training data attribution" "conditional entropy" trajectory training order permutation recovery signs SGD record exact deletion`
- `"unlearning" "permutation" "mini-batch" hidden order deletion signs shuffling retraining influence uncertainty record least squares`
- `"learning" "shared-deletion" memorization conditional Shannon entropy unlearning exact recovery probability same history maximum atom`
- `"training order" influence of data shift attribution "least squares" stochastic gradient descent deletion conditional guessing Bayes success replay signs`

This targeted search did not locate the joint classification of record identification and whole-vector recovery under the paired model on pages 14–21. Different vocabulary may conceal closer results. No priority claim is made for posterior guessing, the separable optimization on page 5 or the analytic zero argument on page 7. The search was exploratory and did not systematically cover partial identification, random permutations or coding theory.
