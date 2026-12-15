# How much can a contribution change during private retraining?

**Author** — Nicolas Breuillaud

[Deletion privacy](../README.md) · [Limit theorem](frontier.md) · [Stationary case](stationary.md) · [Finite examples](finite.md) · [Training and accounting](training.md)

A frozen encoder can turn every row into one fixed vector. In a trainable network, the same example generally produces a different gradient at every optimizer step. Reusing the privacy calculation for a fixed vector would ignore these differences.

This study asks how much of the benefit of correlated noise survives when the gradients change. It gives proposed sharp bounds for a query model and an upper bound for a modified training rule. The lower bounds concern the release of unbiased estimates of the queries. They need not hold for a network that publishes only its predictions.

## Main result

There are $T$ successive fits with $H$ queries each. A row is present until a cutoff. On a common public transcript its normalized change at each active query has the form $v+\eta z_{ta}$, with a single common reference $v$, and $\|v\|,\|z_{ta}\|\le1$. Each estimate has variance at most one per coordinate. We price order-two Rényi divergence per squared change, down to arbitrarily small changes. The horizon is known.

With only a unit norm bound on each contribution change and no common reference, the optimal worst-case joint price for all queries is $TH$. With a fixed reference and no variation the price is asymptotic to $(\log T/\pi)^2$. The transition is quantified by

$$
\ell=\frac{\log T}{\pi},\qquad \frac{\eta\sqrt{TH}}{\ell}\longrightarrow\beta\in(0,\infty).
$$

At this scale the least joint price divided by $\ell^2$ converges to the unique $j>1$ solving

$$
\boxed{j-1-\log j=\beta^2.}
$$

If the covariance of the estimates at input zero must be stationary across releases, the optimum becomes $(1+\beta)^2$. For example, at $\beta=1$ the two constants are **3.146193** and **4**. Permitting time-dependent covariance reduces the asymptotic price by about 21.3% in this example. This percentage concerns privacy cost at fixed marginal variance. It predicts neither a finite-horizon improvement of that size nor an accuracy gain.

The [unrestricted theorem](frontier.md) and [stationary theorem](stationary.md) also give the simultaneous limits for privacy of a survivor, conditional privacy after removal, and the complete transcript. In a short interval, a low-dimensional subspace carries almost all the cost of the possible cutoff positions. On previous intervals the complementary subspace must still accommodate changes of either sign. Balancing these two demands yields the integral in the proof. The construction increases the variance share assigned to the reference towards later releases as the allowance for deviations is spent.

Two [finite results](finite.md) illustrate why the assumptions matter.

- At three releases and relative deviation $1/4$, optimizing the covariance in one dimension gives a strictly smaller price than is possible in two dimensions. The [algebraic certificate](exact.py) uses rational arithmetic in $\mathbb Q(\sqrt6)$.
- At 32 releases with four queries each and relative deviation $1/8$, requiring zero additional cost after removal forces price at least 50 for the full query class. The training example allows positive additional cost.

## Application to all-layer training

Each fit starts from the same public parameters. For every active record, clip its initial gradient to radius $C$. At each subsequent step clip the new gradient to the same radius and limit its displacement from that record's initial gradient to $C/8$. The reference gradients remain private. All parameter blocks, including the inputs to attention, are updated from noisy aggregate gradients. The [analysis](training.md) covers adaptive removal requests and protects replacement of an entire known row. It does not conceal who participated.

For a fixed removal schedule the entire suffix after a removal has the same unconditional law for either value of the departed record. This uses fresh optimization from the public starting point, with the specified cross-release noise. Reusing old model parameters would require a new argument. Conditioning on earlier answers changes the question.

| Observation in the ideal 32-fit mechanism | zCDP budget ceiling | Information ceiling for one row |
|---|---:|---:|
| Entire noisy transcript or its postprocessing into models | 0.106122 | 0.0383 bits |
| Additional replies given the complete noisy-gradient history at removal | 0.025512 | 0.0093 bits |

These are upper bounds for the stated mechanism with hidden randomness and exact Gaussian draws. The [rational certificate](training_certificate.txt) covers all cutoffs. Variation across optimizer steps within a release contributes to the joint cost. Only the step means contribute to future conditional cost for this covariance.

**What an observer sees matters.** The smaller conditional number requires the complete history or an invertible equivalent. The [two-output example](training.md#4-why-the-conditioning-variable-matters) shows that discarding the sign and retaining only a magnitude bin can make the worst conditional divergence unbounded on rare histories. A transcript reduced to final models retains the joint guarantee.

## Public Digits experiment

The [simulation](check_training.py) uses the same five seeded permutations of 1,797 public Digits images as the [frozen study](../models.md#4-numerical-study). Each split uses 640 public images to initialize the model, 896 in the protected role, and 261 for testing. After the initial fit, 31 successive refits each remove one ID in a fixed order. The model is deliberately small and only partially pretrained. It uses three public epochs, width nine, three attention heads, nine projected features and 1,530 trainable parameters. Its initial accuracy is not directly comparable to that of the larger, longer-pretrained frozen encoder.

All extended fits use four full-batch steps, radius $C=6$ and a step of $0.5$ times the noisy average in units of $C$. We report the mean held-out accuracy over five splits. Each noisy method uses four panels of 32 releases per split. Correlated releases are not independent replicates. The public controls use no protected-role records. The additional public steps use the bounded update without noise. Clean fits use protected-role records without noise and carry no privacy guarantee.

The noisy methods use a common nominal joint zCDP cap of $1/8$. In units of $C$ their per-coordinate noise standard deviation for the gradient **sum** is $4\sqrt{p}$.

| Method | Noise design | Price $p$ |
|---|---|---:|
| Independent with ordinary clipping | Independent at each optimizer step and release | 128 |
| Independent with bounded change | Same draws and calibration as ordinary clipping | 128 |
| Correlated with bounded change | 60% of variance from a square-root process shared across steps, 40% independent | 12 |
| One gradient | Reuse the initial gradient for all steps, with a square-root process across releases | 4.06 |

The single-gradient control equals one longer step. The paired comparisons use common Gaussian draws where specified in the code. The correlated method uses a simple finite calibration, with some slack relative to the [sharper certificate](training.md#2-a-finite-calculation-for-the-all-layer-experiment). The experiment does not implement the asymptotically optimal time-varying allocation.

| Held-out accuracy | Mean |
|---|---:|
| Public initialization | 54.79% |
| Four additional steps on the public split alone | 59.62% |
| Clean fit with ordinary clipping | 58.53% |
| Clean fit with bounded change | 59.39% |
| Independent with ordinary clipping | 55.18% |
| Independent with bounded change | 52.90% |
| Correlated with bounded change | 58.06% |
| One gradient | 56.83% |

At the common nominal cap the correlated fit exceeded its independent counterpart on all five splits by an average of 5.16 percentage points. It exceeded the single-gradient control by 1.23 points on average, with a small reversal on split 2. Under independent noise the displacement constraint reduced accuracy on every split. Four extra steps using only the public data gave the highest mean accuracy. These comparisons show no advantage over continued public training on this task. The five seeded splits overlap, so the results are descriptive.

The code checks per-example derivatives against single-image gradients in every parameter block. It also checks the mean against the original batch routine, verifies changes in all eight parameter blocks without noise, and rebuilds reference gradients solely from the surviving rows at three cutoffs per split. Real-valued privacy guarantees assume private coins. The public numerical seeds are for reproducibility only. No private records, large language models or voting systems are evaluated.

## Reproduction

Run from the parent deletion-privacy directory with assertions enabled. Tested with Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0 and scikit-learn 1.8.0. SymPy is used only for the three-release certificate.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B trainable/exact.py
python -B trainable/check_frontier.py
python -B trainable/certify_training.py
python -B trainable/check_training.py --smoke
python -B trainable/check_training.py
~~~

| Check | Recorded output |
|---|---|
| Algebraic lower and upper bounds at three releases | [exact.txt](exact.txt) |
| Integral and discrete allocations, window inequalities, stationary signs and 320 vector histories | [frontier.txt](frontier.txt) |
| Exact rational joint and conditional accounting for 32 fits | [training_certificate.txt](training_certificate.txt) |
| Short synthetic replay with a replaced input and label, using the same noise in both runs | Three affected fits followed by four identical fits after removal |
| All-layer study with public, noiseless and single-gradient controls | [training.txt](training.txt) |

The two discrete columns in the allocation check charge a window's deviation cost after or before evaluating a possible cutoff in that window. They test the normalized limiting calculation. They are not finite-$T$ privacy calibrations.

## Relation to earlier work

[Denisov et al.](https://proceedings.neurips.cc/paper_files/paper/2022/hash/271ec4d1a9ff5e6b81a6e21d38b1ba96-Abstract-Conference.html) study adaptive private linear operators. [Choquette-Choo et al.](https://proceedings.mlr.press/v202/choquette-choo23a.html) handle repeated participation and vector-valued gradients. In particular, their [Appendix H.2](https://proceedings.mlr.press/v202/choquette-choo23a/choquette-choo23a.pdf#page=29) already gives a scalar versus vector separation for a fixed operator. The finite question here is whether the separation persists after reoptimizing over all admissible mechanisms for a common reference with bounded deviations.

The construction uses the counting square root of [Fichtenberger, Henzinger and Upadhyay](https://arxiv.org/abs/2202.11205). [Dvijotham et al.](https://arxiv.org/abs/2404.16706) study efficient streaming noise generation. [The cost of time invariance in private continual counting](https://hexagonmath.org/2612.00202v1) concerns infinite Toeplitz factorizations and guarantees across stopping times. The stationary comparison here fixes the horizon and constrains the error covariance. [Nikolov and Tang](https://doi.org/10.4230/LIPIcs.ITCS.2024.85) develop Gaussian optimality for unbiased mean estimation.

[Kuang and Xia](https://arxiv.org/abs/2610.11628) study Gaussian comparison of Newton updates to matched exact retraining under bounds on approximation errors or their increments. Here the two laws arise from replacing one record under the same learner. [Kaplan et al.](https://arxiv.org/abs/2609.05329) and [Cohen et al.](https://arxiv.org/abs/2611.39725) study privacy and retroactivity. The conditional price fixes a common complete public history at the deletion decision.

The proposed contribution is the simultaneous limit region with bounded deviations, its stationary counterpart and the finite refinements above. This targeted comparison does not establish priority. The arguments await independent review.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
