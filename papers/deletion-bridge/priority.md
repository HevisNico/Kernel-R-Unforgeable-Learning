# What survives an infinite log?

**Proof and prior-work review · Kernel R · 2 January 2027**

[Manuscript](paper.pdf) · [Reader's guide](README.md) · [Search notes](search-log.md)

## Assessment

The strongest candidate contribution is the combination of two claims in the same model. Under the conditional distribution of hidden permutations, the observer loses a full-dimensional Gaussian component, even given every future logged group. Under the very same observation rule one can prescribe an infinite sequence of late deletion responses and realize it with one order. The latter requires more than a positive probability of two answers separately at each horizon.

The sign result concerns a protocol. The removed example changes group boundaries, and in this regime those boundaries can outlast the direct effect of the removed row. Exact replays of a different deletion rule may have very different signs. The same scalar example yields 50% or 7.00% limiting error at batch width 32.

These are proposed results for independent review. This review was prepared by the same AI system as the paper. It is not independent validation.

## What was already known?

| Precedent | Overlap | Question left for this manuscript |
| --- | --- | --- |
| [Wang et al.](https://arxiv.org/abs/2412.09538), [Shi et al.](https://arxiv.org/abs/2510.26185) | Trajectory-specific influence and the treatment of a removed sample. Shi et al. explicitly fix the minibatch plan and denominator while masking. | What if closing a gap changes all downstream boundaries? |
| [Mlodozeniec et al., §3](https://arxiv.org/pdf/2506.12965#page=6), [Abdullah X, v2](https://arxiv.org/abs/2508.12220) | An offset in sample timing at fixed width and the distinction between preserving a plan and dense repacking. | Condition on the entire original trajectory and sets, and quantify what a matched replay still conceals. |
| [Nguyen, Seo and Oh](https://proceedings.neurips.cc/paper_files/paper/2023/hash/ca774047bc3b46cc81e53ead34cd5d5a-Abstract.html) | Attribution uncertainty under initialization and batch composition. | No uncertainty in the original initialization or membership of any batch is needed here. |
| [Radić, Singhal and Sanyal](https://arxiv.org/abs/2610.10519) | Common deletions can separate colliding training outcomes. | The observer here also has all data and aggregate trajectories. The target is a realized sign. |
| [Kernel R on order](../../learning-manufacture/sgd-order/deletion.md) and [Kernel R #173](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a01b1781cc746a4477a15ae530973d94900dfa15/papers/opposite-influence/paper.pdf) | The exact moving positions, opposite signs, one-boundary estimates, finite shuffles, first variation and conditional sampling are internal precedents. | The finite bound summed over boundaries does not give the second-order centred fluctuation law. Finite ambiguity need not survive the infinite log. |
| [Gürbüzbalaban, Ozdaglar and Parrilo](https://arxiv.org/abs/1510.08560), [Lok, Sonthalia and Rebrova](https://arxiv.org/abs/2406.03696), [Li, Xiao and Yang](https://arxiv.org/abs/2207.11755) | Ordered gradient interactions, batch permutations and Gaussian last-iterate fluctuations. | Cancellation in a pair of runs with overlapping regrouped data, the shared cut over deletion sizes and the projection on all unordered groups. |
| [Knight](https://www.numdam.org/book-part/AST_1996__236__171_0/) | Classical occupation law of bridges. Exchangeable increments give the cyclic rank proof. | Where does the bridge arise in a deletion experiment? The uniform count is an application. |
| [Schoch, Pathak and Ji](https://aclanthology.org/2026.findings-emnlp.1521/) | Selecting checkpoints to approximate attribution. | All model checkpoints are already visible. The selectable records are the sets of names crossing each boundary. |

No individual claim of novelty attaches here to indistinguishability, random-order noise, the Gaussian sign identity, a Brownian bridge in sampling, conditioning on hidden randomness, the triangular-array CLT, the exponential tilt, orthogonal projections or selection by level sets. I did not locate a previous result with the same conditional covariance, exact Bayes risk and simultaneous realization statement in this experiment. The search was selective. Priority remains open.

## Attempts to break the argument

### 1. Does a first-order Taylor expansion suffice?

The perturbation of a single boundary may disappear at first order in the step, yet about $1/h_n$ recent boundaries can contribute. A derivative with respect to a deletion weight can miss the interaction of *two* changes. Equation (8) uses the already stopped short replay as the state. Its difference from the original has forcing of order $h_i^2$ plus the step drift. The two products in (9) have equal means at **every** fixed parameter, so one can delay evaluation by one group and centre two groups back. This is the main use of independence of rows.

Check the $L^r$ argument on pages 8–10. An $O(h_n)$ displacement bound alone gives a nonlinear remainder on the target scale. The proof makes a first pass to obtain $O(h_n^{3/2})$ for all fixed even moments, then reinserts it to obtain a smaller error. The smooth step drift contributes $O(\sqrt{h_n}/n)$ before normalization. At exponent one it need not disappear after normalization.

### 2. Are the matrices right for vector losses?

Take the same hidden order for the two cuts. A crossing from a smaller prefix cannot be reversed at a larger prefix. This kills the swapped contraction in the raw covariance. Projection permits it again in the common log and contributes $C$. Checking only a scalar constant Hessian would miss both this term and the adjacent interaction. [check.py](check.py) uses two-dimensional row fields, noncommuting Hessians and all cross-size blocks. It also checks the conditional mean given the following ordered group, which implies lag cancellation.

### 3. Is the infinite-log assertion just convergence in distribution?

There are three separate issues.

1. For a fixed record the centred adjacent terms use independent permutations on disjoint groups. Local covariance concentration involves at most three consecutive groups. High moment control transfers the approximation to almost every full record.
2. A moving centre of size $\sqrt{\log n}$ may put the desired sign outside a region covered by a central limit approximation. The tilted estimate on page 14 gives an inverse-polynomial lower bound in each fixed-radius target ball. The discarded Gaussian-approximation errors must be smaller than that bound.
3. Two feasible horizons can conflict on their common history. The diameter estimate on page 15 is uniform over the entire incoming state set, including states correlated with the first positions of the window. It permits independent choices on disjoint windows. The null set of excluded logs is fixed before the choice of the target string.

There is no assertion of a positive probability for a whole prescribed infinite string. There is also no uniform lower bound on *unscaled* gaps.

### 4. Can a different schedule improve the bound?

An edge whose two ends are not both disclosed still carries its interaction cost. For deterministic schedules one can assign this nonnegative charge to a missing endpoint to get (20). Smooth filter weights allow moving the right-end cost left with $o(1)$ total error, even under frequent switches. Contiguous windows around the highest values pay only boundedly many boundary charges. [schedule.py](schedule.py) checks (19) by exhaustive conditioning and tests the finite linear coefficients, a second-moment check. Neither arbitrary bit summaries nor schedules chosen from the realized rows are covered.

### 5. Does large sign error imply large influence?

No. Exact signs can be uncertain when the full change is tiny. Under the paper's assumptions the common shift can dominate the direct signal of a training row. Page 19 gives two controls and an opposite large-width limit. Other natural regimes include interpolation, repeated epochs with correlated reuse, adaptive selection, conventional finite precision and recoverable loader seeds. The theorem supplies no empirical estimate for those regimes.
