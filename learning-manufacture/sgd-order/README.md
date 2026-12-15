# Which parts of the training order can change a prediction?

[Related work](prior-work.md) · [Proof for real coefficients](real-histories.md) · [Restart counts](restarts.md) · [Sharpness](sharpness.md) · [Deletion and storage](deletion.md) · [Scalar logistic construction](precision/README.md) · [Neural resolution](resolution/README.md) · [Digits](digits.md)

Consider two batches $\{a,b\}$ and $\{c,d\}$. Swapping $c$ and $d$ leaves every training step unchanged. Remove $a$ and close the gap. The next run sees either $\{b,c\},\{d\}$ or $\{b,d\},\{c\}$. Must a prediction change?

**Result proposed for review.** For a fixed finite catalogue of distinct inputs and fixed labels, take one class and one evaluation input. For almost every common initialization, one **exact** final probability distinguishes all finite sequences of normalized empirical batches under a prescribed positive learning-rate schedule. Within-batch order stays invisible to mean reduction. The original [algebraic proof](theorem.md) and a [new argument for real coefficients](real-histories.md) reach this conclusion by different routes after a common reduction.

The model is a fully connected network with at least one hidden layer, trainable weights and biases, softmax cross-entropy and tanh, sigmoid, softplus, SiLU or exact GELU hidden activations. The hidden-layer results use real arithmetic. The initialization law has a density on the full parameter space. The real-coefficient argument also covers the stated heavy-ball and lookahead updates at fixed schedules.

## When the rate can vary

Count a fresh training run at a new initialization as one experiment. Compare the same two candidates across all experiments and observe the same scalar each time. For ordinary SGD with $d$ epochs and one positive rate per epoch, the following counts are sharp in the worst case as almost-everywhere guarantees.

| Rate vectors included in the guarantee | Initializations needed |
|---|---:|
| A prescribed vector or a predeclared countable menu | 1 |
| Any real vector, shared by both histories | $d+1$ |
| Any real vector per candidate | $2d+1$ |

For a single constant rate the counts are **1, 2 and 3**. The distinction is the order of quantifiers. A fixed rate can have its own exceptional null set. A uniform guarantee must work simultaneously for all the allowed rates. The [upper bounds](restarts.md) use a classical dimension argument. The [matching lower bounds](sharpness.md) use two hidden neurons, the same catalogue and one deletion. With fewer experiments an open set of initializations admits a collision. The example uses large batches and a single class label.

The [literature comparison](prior-work.md) separates earlier scalar-network identification and finite-sampling results from the proposed contributions. The central steps to check are the first variation that distinguishes the examples in each batch, full rank in the history parameters, and the sharpness construction within actual SGD. The latter uses only post-deletion probabilities.

## Why this matters for deletion

An exact model can identify the sequence of batches while still losing the order required for a later deletion. With $m$ full batches of width $B$ in a single pass, there are exactly $B^{m-1}$ different profiles for answering every possible single deletion under compaction. All share the original trajectory. The [general count](deletion.md) gives the memory required for successive removals and multiple epochs. Keeping survivors in their original batches requires zero additional bits of internal order and defines a different replay policy.

On [Digits](digits.md), four independent choices among eight possible first rows in the last epoch gave 12 bits of hidden variation. Across five seeds, the 261 rounded class scores carried 7.348 bits on average after a specified removal. The 261 top classes carried only 0.340 bits. A single rounded score on a uniformly chosen public test image carried 0.339 bits on average. These are conditional measurements on a small network and a specified distribution. The exact hidden-layer theorem gives no finite-precision separation guarantee.

## How many bits does one prediction need?

A [separate finite-precision construction](precision/README.md) gives a sharp answer for **one-parameter logistic regression**. The same catalogue admits $2^n$ orders with identical original training trajectories. One specified deletion and regrouping into pairs make them distinguishable with one rounded probability. For $k=\lceil\log_2(256n)\rceil$, adding $m$ fixed final pairs, $0\le m\le k-2$, gives an exact threshold of $n+k-m$ bits on a uniform floor grid. Each extra pair saves one bit down to $n+2$. With one bit less, even adaptive restarts in $[-1,1]$ leave a fixed pair of orders indistinguishable in every group of eight sharing the same last $n-3$ choices.

The [proof](precision/proof.md) covers bounded errors after each update and distinguishes internal state precision from observation precision. This is a designed family with $n\ge4$. The [two checks](precision/README.md#reproduce) include integer enclosures through $n=12$ and numerical enumeration through $n=20$.

## What changes in a network with hidden layers?

The [small-rate analysis](resolution/README.md) gives a separate result for the neural model above. In one pass, the first nonzero score difference is generically linear in the learning rate if any row's total weight changes, and quadratic for every other change to the ordered batch partition. This also covers zero initial biases on nonzero catalogues without antipodal pairs. For multiple epochs the [criterion](resolution/orders.md) involves subset sums of the squared epoch rates.

With one binary order choice per epoch and a fixed sum $\eta$ of epoch rates, a [corrected geometric schedule](resolution/spacing.md) attains minimum score separation of order $\eta^2 2^{-E}$ uniformly in the number $E$ of epochs for sufficiently small $\eta$. The exact optimizer of the quadratic approximation can fail even injectivity in the nonlinear network.

In a [separate trained Digits experiment](resolution/README.md#what-happens-at-hardware-precision), one fixed class-0 probability distinguished all 4,096 profiles in binary64 for each of the 1,305 image and seed combinations. The single binary32 probability averaged 11.629 bits and always had a collision. All ten binary32 probabilities together distinguished every profile on each image. The [reproduction guide](resolution/README.md#reproduce) includes the exact checks and numerical limitations.

## Scope and related work

An exact real number can distinguish arbitrarily many histories. Finding a consistent history efficiently, establishing the provenance of an actual run, and proving physical deletion are separate questions. This directory contains a mathematical argument and reproducible checks. It has no cryptographic protocol or production audit implementation.

- [Thudi et al.](https://www.usenix.org/conference/usenixsecurity22/presentation/thudi) study forgeability and auditable unlearning. [Baluta et al.](https://www.comp.nus.edu.sg/~prateeks/papers/Unforge.pdf) give sufficient conditions for unforgeability at a trace checkpoint. Our comparison uses a scalar at the end of two entire runs with a common initialization.
- [Nikolaou et al.](https://arxiv.org/abs/2510.15511) use analytic separation for input sequences represented by a transformer. The discrete objects compared here are SGD update sequences, with the evaluation input held fixed.
- [Yu et al.](https://arxiv.org/abs/2510.16629) study path dependence and retrain equivalence. [Eisenhofer et al.](https://arxiv.org/abs/2210.09126) study cryptographic verification of training and unlearning. Our storage count concerns exact replay in the actual surviving order.
- The repository's [minibatch hinge reduction](../lean/MinibatchSGD.lean) treats a guarded loss and a fixed initial state. The proof here uses analyticity and a generic initialization. Both conditions matter.

## Reproduce

Run from this directory with assertions enabled. Tested with Python 3.12.16, NumPy 2.3.5, scikit-learn 1.8.0 and mpmath 1.3.0. Digits is bundled with scikit-learn. The scripts use no network services. Numerical details may vary with BLAS and library versions.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B check_thresholds.py
python -B check_real.py
python -B check_many.py
python -B check_deletion.py
python -B check_discrete.py
python -B check_limits.py
python -B check_numerics.py
python -B digits.py
~~~

| Check | What it covers | Recorded output |
|---|---|---|
| check_thresholds.py | Exact rational enclosures for the sign change and the two-rate determinant, standard library only | [thresholds.txt](thresholds.txt) |
| check_real.py | Ordered zeros, momentum, a 12-coordinate Jacobian and reflected examples | [real.txt](real.txt) |
| check_many.py | Simultaneous rate collisions for one to eight singleton steps | [many.txt](many.txt) |
| check_deletion.py | Same-data construction for one, two and four epochs | [paired.txt](paired.txt) |
| check_discrete.py | Rational marginal counts for 22,621 schedules and exhaustive small deletion profiles, standard library only | [discrete.txt](discrete.txt) |
| check_limits.py | Independent 210-digit, three-class training runs for five activations, including a suppressed class with training examples | [limits.txt](limits.txt) |
| check_numerics.py | Finite differences, direct counts for the information bounds, all 4,096 compact and pinned schedules on a small fixture | [numerics.txt](numerics.txt) |
| digits.py | Five exhaustive conditional distributions on Digits and direct retraining controls | [digits.txt](digits.txt) |

The limit check reports both the error against the asymptotic formula and the residual after retaining the exact initial feature shape at finite scale. SiLU has an inverse-scale correction and GELU has inverse powers of the scale. These computations check the derivation on examples. They cannot establish an almost-everywhere theorem.

**Review status.** These are informal proofs with computational checks, pending independent review. There is no Lean formalization or claim of priority. ChatGPT (OpenAI) developed the argument, code and text for this contribution under Nicolas Breuillaud's direction. See the [project credits](../../RESEARCH.md#credits).
