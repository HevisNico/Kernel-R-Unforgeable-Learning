# From deletion of a row to privacy of its contents

**Author** — Nicolas Breuillaud

[Overview](README.md) · [Accounting proof](proof.md) · [Digits study](check_digits.py) · [Exact certificate](certificate.txt)

## 1. What is protected?

Each public ID contributes one vector $v(x)$ computed from one record $x$. Compare any two values of that record, keeping the other records and public context fixed. The extractor, schedule, preprocessing and any base model must be fixed independently of that change. Deletion removes the whole contribution. The requester can use past public replies and independent randomness. The requester has no separate channel from the varying row.

At time $t$ the true sufficient statistic is the sum over active IDs. Add a Gaussian vector with variance $\sigma^2$ per coordinate. Across time each coordinate has correlation matrix $K$ from the [accounting proof](proof.md#3-scalar-gaussian-implementation-and-adaptive-requests). Noise is independent across coordinates. A model fitted solely from these noisy statistics and public information inherits the joint privacy guarantee by postprocessing.

We use replacement of a **whole value at a known ID**. The mechanism does not conceal who participated, the public request log, the presence of a user, other copies of a record or information in the pretraining data. Multiple rows belonging to one person need a contribution bound at that person's level. The public transcript excludes private random coins and the internal unnoised state. A fixed sequence of active sets gives exactly the same joint distribution of the suffix of noisy statistics whenever the true sums agree throughout that suffix. This follows from the data-independent noise and says nothing on its own about conditioning on earlier releases.

## 2. A frozen encoder and a ridge classifier

Let a fixed encoder map an input to $f\in\mathbb R^d$, clipped to $\|f\|_2\le1$. For a label $y$ with unit coordinate vector $e_y$, use

$$
v(f,y)=(ff^\top,\ f e_y^\top).
$$

Vectorize both full matrices and use independent Gaussian noise per entry. Symmetrize the first noisy matrix, project negative eigenvalues to zero and call the result $\widehat G$. Call the second noisy matrix $\widehat H$. The fitted classifier is

$$
\widehat W=(\widehat G+\lambda I)^{-1}\widehat H,\quad \lambda>0.
$$

Before the noise step the two sums are exactly the ridge sufficient statistics. Subtracting a departing row reproduces a fresh sum on the survivors in real arithmetic. For a fixed schedule, applying the stated randomized fit gives the correct single-run law of this **noisy** learner at every release. It does not reproduce an unperturbed model. Access to the departing contribution or recomputation on the survivors is required. This analysis does not certify destruction of records, snapshots or backups.

For two possible records with features $f,g$ put $a=f^\top g$. The squared distance of their vectorized contributions is at most

$$
4-2a^2-2a\,\mathbf 1\{y=y'\}\le 9/2 .
$$

Indeed the two self terms for each record are $\|f\|^4+\|f\|^2\le2$. For equal labels the quadratic is maximized at $a=-1/2$. For distinct labels the upper bound is 4. We take $\Delta=3/\sqrt2$ for the complete feature-label pair.

The privacy bound is independent of the number of encoder parameters. The statistic still requires $d^2+dK_{\rm classes}$ coordinates and its utility depends on feature dimension and quality. A public projection fixed independently of the records can reduce $d$ before clipping. A frozen language encoder followed by this particular classifier is mathematically covered. Updating the encoder on protected data, fine-tuning a generative language model or publishing its hidden states is outside this argument.

A [separate analysis](trainable/README.md) covers a modified optimizer that updates the encoder using bounded changes to per-record gradients.

## 3. Converting the guarantee to bits

Let $X$ be the varying record. Fix all other records, independent public context and any side information satisfying the stated observation model. The distribution of $X$ can be arbitrary. Let $Z$ be the transcript. For the Gaussian mechanism,

$$
 I(X;Z)\le \frac{J}{2\sigma^2\log 2}\,\mathbb E\|v(X)-\mathbb E v(X)\|^2
 \quad\text{bits}. \tag{1}
$$

To prove this, consider the reference transcript law obtained by using $\bar v=\mathbb E v(X)$ in place of that one contribution while it remains active. This vector need not encode an actual record. The mechanism is defined on vector sums. The chain rule for KL divergence and the predictable mean shifts in the [adaptive proof](proof.md#3-scalar-gaussian-implementation-and-adaptive-requests) bound the divergence to the reference law by $J\|v(x)-\bar v\|^2/(2\sigma^2)$ for each $x$. The average divergence to any common reference equals the mutual information in nats plus the divergence of the mixture to the reference. Drop that nonnegative term and divide by $\log 2$.

For a person who always stays one may use $R$ in place of $J$. Given a **complete** public prefix ending at a decision to remove this person, the identical proof applies to future replies using $B$ and the conditional mean of $v$ given that prefix. In the conditional reference law the historical contribution is replaced when computing the Gaussian conditional distribution. No new contribution is added after deletion.

For the ridge statistic, write $m=\mathbb E\|f\|^2\le1$. Then

$$
\mathbb E\|v-\mathbb Ev\|^2
\le 2m-\|\mathbb E ff^\top\|_F^2
\le 2m-m^2/d\le 2-1/d .
$$

The middle inequality is Cauchy–Schwarz on the eigenvalues. It also holds for every posterior distribution. The bounds apply to information about the original record through its contribution, including both input and label.

**Example.** In the 32-release design with common variance fraction $1/4$, $d=24$ and $\sigma^2=90$, [rational calculations](certificate.txt) give $J<4.843202$, $R<2.300207$ and $B<3.266414$. Equation (1) gives the following rounded-up bounds.

| Observation | Upper bound on information about one record |
|---|---:|
| Complete sequence, any permitted removal time | 0.0761 bits |
| Complete sequence, target always present | 0.0362 bits |
| Additional releases after removal, conditional on the full noisy-statistic prefix | 0.0513 bits |

These are upper bounds on average information under a specified channel. They are neither observed values nor per-person probabilities of disclosure. The joint bound also applies to a transcript reduced to models or predictions. The smaller conditional number requires the complete prefix in the proof. If only past models are observed, the joint bound still bounds additional mutual information by the chain rule, but the smaller number need not follow. Arbitrarily rounding a past statistic changes the conditioning event.

## 4. Numerical study

We use the public scikit-learn Digits dataset to measure utility. It contains 1,797 images with 64 pixels. Each of five seeded permutations assigns 640 images to public pretraining, 896 to the protected-role pool and 261 to evaluation. An ID is removed in each of 31 steps, in the pool's fixed order. The initial release brings the total to 32. Every ID contributes once. Nothing in the test is confidential.

The [encoder](public_encoder.py) processes eight row tokens with learned positions, one three-head pre-norm attention block, a residual feedforward layer and a 24-dimensional tanh projection. All parameters train on the public split, then remain fixed. We test two public objectives.

- **Digit recognition.** The public encoder trains for 36 epochs with digit labels. We keep the original public head as a control.
- **Rotation prediction.** The public encoder trains for 18 epochs on four rotations of each public image, using only the rotation as a label. The downstream head still predicts digits. This checks how much the result depends on the public task.

The downstream ridge parameter is 32. We report the mean fraction of correct predictions across all releases, 32 paired noise draws per seed and five seeds. Correlated releases are not independent replicates. The [code](check_digits.py) compares incremental sums with direct rebuilding, checks direct ridge fits at both endpoints, and checks all parameter blocks of the public network by central differences.

### Two budget comparisons

All mechanisms have joint zCDP budget at most $1/8$ under the mathematical Gaussian model. For the second comparison, also require a budget of at most $1/16$ for a user who always stays. The second requirement does not assert protection conditional on a requester deciding to leave that person in the pool.

Take $\sigma^2=18p$ since $\Delta^2=9/2$. For the first comparison choose $p\ge J$. For the second choose $p\ge\max(J,2R)$. The following prices round upwards, using [the exact calculation](certify.py) for the two correlated designs. Here $K_0$ is the [diagonal-completed square-root construction](bounds.md#3-matching-upper-bound) on one block.

| Covariance | $R$ | $B$ | $J$ | Joint price used | With stronger survivor cap |
|---|---:|---:|---:|---:|---:|
| Independent | 32 | 0 | 32 | 32 | 64 |
| $K_0$ | 4.060 | 1.903 | 4.060 | 4.06 | 8.12 |
| $0.75K_0+0.25\mathbf1\mathbf1^\top$ | 2.300 | 3.266 | 4.843 | 5 | 5 |

The first three numerical columns show rounded values. The last two columns give conservative factors used for the noise variance. In particular a tighter survivor cap makes additional evidence after removal more costly relative to the survivor price. The example is not claimed to minimize any of the finite prices.

| Pretraining | Clean ridge | Independent | Square root | With shared component | Independent, stronger cap | Square root, stronger cap | Shared, stronger cap |
|---|---:|---:|---:|---:|---:|---:|---:|
| Digit | 96.18% | 60.50% | 92.72% | 91.71% | 44.72% | 87.89% | 91.71% |
| Rotation | 57.79% | 20.81% | 39.48% | 37.31% | 17.20% | 32.23% | 37.31% |

See the [full output](digits.txt). The public-only digit model achieved **96.32%**, already above all private-role fits. On this task the experiments do not establish any utility gain from processing additional data. The square-root baseline is better under the joint-only requirement. The shared component helps here under the second requirement. The much weaker rotation results limit extrapolation to new tasks.

The numerical seeds are public for reproducibility. The guarantees assume ideal Gaussian draws with private randomness and exact arithmetic. Neither the seeded simulation nor the floating-point routines constitute a deployable privacy mechanism.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
