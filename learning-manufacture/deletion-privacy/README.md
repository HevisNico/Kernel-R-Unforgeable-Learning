# What can later releases add after a deletion?

**Author** — Nicolas Breuillaud

[Finite characterization](proof.md) · [Sharp estimates](bounds.md) · [Model application and experiments](models.md) · [Changing contributions](trainable/README.md) · [Research guide](../../RESEARCH.md)

Suppose a classifier is refitted after each of 31 removals. Each refit can have exactly the right distribution on the remaining data. What privacy protection do the **32 releases together** give a person who stays? Once a person leaves, can later publications add evidence about their contribution to someone who has already seen earlier versions?

These questions differ from the [order experiments in PR #89](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/89). There the unknown was the order of public examples. Here we hold all other records fixed and vary the content of one row. If a post-removal score depends only on the remaining data and a shuffle independent of the removed value, that score alone is independent of the removed value given the remaining data. It can still depend strongly on the shuffle. Conditioning on earlier publications changes the privacy question.

## Proposed result

Consider a causal release of the current sum at each of $T$ times, with an unbiased estimate of variance at most one. A user contributes a scalar until they leave. For a change of size $h$ to the contribution we bound order-two Rényi divergence by a price times $h^2$, even for arbitrarily small changes. There are two prices.

- $A$ caps the cost of the whole transcript for a user who stays.
- $B$ caps the cost of all replies after a user leaves, given the **same complete public history** through the last release in which they participated. It excludes the cost already incurred.

**No additional evidence after removal forces $A\ge T$.** Independent Gaussian noise attains equality. A fixed cap $A>1$ independent of $T$ forces the least additional price to grow as

$$
B_T(A)\sim\frac{(\log T)^2}{\pi^2(1-1/A)}.
$$

Here $\log$ is natural. The [uniform bound](bounds.md) also handles caps that grow with the number of releases. It includes a second logarithmic term for power-law caps. For two releases and $1<A\le2$ the exact price is

$$
B_2(A)=\frac{(2-A)^2}{4(A-1)} .
$$

The [finite characterization](proof.md) is a semidefinite program with $T$ matrices of order $T+1$ when auxiliary public messages are allowed. The lower bound uses likelihood-ratio increments for arbitrary causal mechanisms in the stated class. Every feasible set of inner products gives a Gaussian realization that uses only the current sum and data-independent randomness at release time. The explicit asymptotic upper bound and both endpoints need only scalar outputs. We do not claim a finite closed form for general $T$.

The lower bound concerns unbiased releases of sums. It does not apply automatically to a classifier that publishes only its predictions. The Gaussian upper bounds extend to vector sums and adaptive removal requests under [the specified interaction model](proof.md#3-scalar-gaussian-implementation-and-adaptive-requests).

## What this means for a model

For a frozen encoder and a ridge classifier, two noisy sums suffice to fit the head. We bound the change caused by replacing a complete clipped feature vector and its label. For the [32-release example](models.md#3-converting-the-guarantee-to-bits), the information about **one record** in the joint transcript is at most **0.0761 bits** under the ideal Gaussian mechanism. The calculation is uniform over distributions on that record with everything else fixed. The corresponding bound on additional information after removal is **0.0513 bits** when the complete earlier noisy statistics are public. These are mathematical upper bounds. They are not measurements of personal information in a trained language model.

We tested utility on public Digits images with a small frozen attention encoder. For each of five data splits we used 32 noise replicates and 32 successive releases. At the same joint privacy budget the square-root baseline was slightly more accurate than the model with a shared noise component. The ranking changed with a stricter cap for people who stay.

| Public training task | Independent noise | Square-root baseline | Shared component |
|---|---:|---:|---:|
| Digit classification, joint cap only | 60.50% | 92.72% | 91.71% |
| Digit classification, stronger survivor cap | 44.72% | 87.89% | 91.71% |
| Rotation prediction, joint cap only | 20.81% | 39.48% | 37.31% |
| Rotation prediction, stronger survivor cap | 17.20% | 32.23% | 37.31% |

All entries refer to downstream digit recognition. The encoder trained publicly on digits already attained 96.32% with its public head. The weaker rotation control illustrates the dependence on pretraining. See [the full protocol](models.md#4-numerical-study) for the comparison, budgets and caveats.

The number of encoder parameters does not enter the privacy proof. The dimension of its clipped output affects utility and memory. No large language model was tested. The frozen-model argument does not cover end-to-end retraining of the encoder, privacy of its own pretraining corpus, hiding membership or certification of physical erasure.

## What changes when the encoder also trains?

The [extension to trainable models](trainable/README.md) treats each user's contribution as a common reference plus a bounded change at every optimizer step. With $H$ steps in each of $T$ refits, a relative bound of order $\log T/\sqrt{TH}$ marks a transition in the worst-case joint cost of releasing the noisy queries. The [limit theorem](trainable/frontier.md) characterizes the simultaneous leading constants for all three prices at this scale. The [finite examples](trainable/finite.md) show how a scalar sensitivity calculation can underestimate the cost of vector gradients even after optimizing the covariance.

The extension includes a separate all-layer attention experiment. Its proof and calibration differ from those of the frozen classifier. The information ceilings for the frozen case do not transfer to that experiment.

## Reproduce

The [all-layer study](trainable/README.md#reproduction) has its own reproduction instructions. For the fixed-contribution results, run from this directory with assertions enabled. Tested offline with Python 3.12.16, NumPy 2.3.5 and scikit-learn 1.8.0. The Gaussian guarantees concern exact arithmetic and private randomness. The seeded numerical study is for reproducibility only.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B certify.py
python -B frontier.py
python -B check_reduction.py
python -B check_digits.py
~~~

| Check | Coverage | Recorded output |
|---|---|---|
| [Rational certificate](certify.py) | Both correlated 32-release designs, every possible last active time, and the reported information ceilings | [certificate.txt](certificate.txt) |
| [Finite bounds](frontier.py) | Conditional covariances, 168 block examples, 63 centered spectra, tridiagonal and independent controls | [bounds.txt](bounds.txt) |
| [Gaussian realization](check_reduction.py) | 96 small systems with auxiliary messages and 100 two-release examples | [reduction.txt](reduction.txt) |
| [Public utility study](check_digits.py) | [Small encoder](public_encoder.py), gradient checks, direct fits, paired noise draws and two pretraining tasks | [digits.txt](digits.txt) |

## Relation to earlier work

- [Cohen, Kohen, Nissim and Stemmer](https://doi.org/10.4230/LIPIcs.FORC.2026.17) distinguish privacy of remaining users from retraining. Their simulation-based notion asks a different question from our two divergence costs.
- [Kaplan et al.](https://arxiv.org/abs/2609.05329) combine continual privacy with retroactive updates, including linear statistics. [Cohen et al.](https://arxiv.org/abs/2611.39725), Definition 1.3, compare suffix laws without conditioning on previous outputs. For fixed streams our Gaussian construction has identical unconditional suffix laws after the streams coalesce. Our second price measures what changes when the earlier public transcript is fixed.
- [Fichtenberger, Henzinger and Upadhyay](https://arxiv.org/abs/2202.11205) supply the square-root counting construction and its leading constant. [Denisov et al.](https://proceedings.neurips.cc/paper_files/paper/2022/hash/271ec4d1a9ff5e6b81a6e21d38b1ba96-Abstract-Conference.html) study adaptive Gaussian matrix mechanisms. [Bun and Steinke](https://arxiv.org/abs/1605.02065) give the zCDP calculus.
- [Nikolov and Tang](https://doi.org/10.4230/LIPIcs.ITCS.2024.85) develop Gaussian optimality for unbiased mean estimation. Our lower bound keeps track of the time at which likelihood-ratio increments become observable. [Wang](https://proceedings.mlr.press/r16/wang18b.html) studies private linear regression and sufficient-statistic perturbation.

The proposed results include the finite characterization with public auxiliary messages, the uniform tradeoff for fixed contributions and the [limit region for changing contributions](trainable/frontier.md). The literature comparison is targeted and does not establish priority.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
