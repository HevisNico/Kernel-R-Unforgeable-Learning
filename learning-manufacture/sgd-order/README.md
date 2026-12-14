# Which parts of the training order can change a prediction?

[Proof](theorem.md) · [Deletion and storage](deletion.md) · [Digits experiment](digits.md) · [Research guide](../../RESEARCH.md)

Consider two batches $\{a,b\}$ and $\{c,d\}$. Swapping $c$ and $d$ leaves every training step unchanged. Remove $a$ and close the gap. The next run sees either $\{b,c\},\{d\}$ or $\{b,d\},\{c\}$. Must a prediction change?

**Main result, proposed for review.** For the networks below, fix one probe and one output class. For almost every common initialization, one **exact** final class probability separates all distinct finite sequences of normalized batches and learning rates. This includes repeated examples, changing batch sizes and multiple epochs. Order inside a batch remains invisible to mean reduction.

- The catalogue is fixed and finite, with distinct input vectors and fixed labels.
- The model is a fully connected network with at least one hidden layer, trainable weights and biases, softmax cross-entropy, and tanh, sigmoid, softplus, SiLU or exact GELU hidden activations.
- SGD uses exact real arithmetic and no optimizer state. Positive rates and normalized batch frequencies are algebraic, including all rationals. A [one-pass argument](theorem.md#8-an-elementary-one-pass-variant) also covers any fixed positive real rate for a common nonincreasing batch-size sequence.

The key proof step is to compare two initializations of a nearly constant hidden layer. A first-order term survives even when all hidden parameters train. Two opposite limits of the initial output bias encode a pair of cumulative quantities. Both increase weakly and their sum increases strictly by a known multiple of the learning rate. This determines the sequence of normalized updates. Analyticity then turns functional separation into an almost-everywhere statement.

## Why this matters for deletion

An exact model can identify the sequence of batches while still losing the order required for a later deletion. With $m$ full batches of width $B$ in a single pass, there are exactly $B^{m-1}$ different profiles for answering every possible single deletion under compaction. All share the original trajectory. The [general count](deletion.md) gives the memory required for successive removals and multiple epochs. Keeping survivors in their original batches requires zero additional bits of internal order and defines a different replay policy.

On [Digits](digits.md), four independent choices among eight possible first rows in the last epoch gave 12 bits of hidden variation. Across five seeds, the 261 rounded class scores carried 7.348 bits on average after a specified removal. The 261 top classes carried only 0.340 bits. A single rounded score on a uniformly chosen public test image carried 0.339 bits on average. These are conditional measurements on a small network and a specified distribution. The theorem gives no finite-precision separation guarantee.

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
python -B check_discrete.py
python -B check_limits.py
python -B check_numerics.py
python -B digits.py
~~~

| Check | What it covers | Recorded output |
|---|---|---|
| check_discrete.py | Rational marginal counts for 22,621 schedules and exhaustive small deletion profiles, standard library only | [discrete.txt](discrete.txt) |
| check_limits.py | Independent 210-digit, three-class training runs for five activations, including a suppressed class with training examples | [limits.txt](limits.txt) |
| check_numerics.py | Finite differences, direct counts for the information bounds, all 4,096 compact and pinned schedules on a small fixture | [numerics.txt](numerics.txt) |
| digits.py | Five exhaustive conditional distributions on Digits and direct retraining controls | [digits.txt](digits.txt) |

The limit check reports both the error against the asymptotic formula and the residual after retaining the exact initial feature shape at finite scale. SiLU has an inverse-scale correction and GELU has inverse powers of the scale. These computations check the derivation on examples. They cannot establish an almost-everywhere theorem.

**Review status.** This is an informal proof with computational checks, pending independent review. There is no Lean formalization or claim of priority. ChatGPT (OpenAI) developed the argument, code and text for this contribution under Nicolas Breuillaud's direction. See the [project credits](../../RESEARCH.md#credits).
