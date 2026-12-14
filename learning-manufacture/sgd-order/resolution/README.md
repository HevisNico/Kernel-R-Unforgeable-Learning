# How finely can a neural network distinguish training orders?

[Parent results](../README.md) · [First and second order](orders.md) · [Uniform spacing proof](spacing.md) · [Original Digits design](../digits.md)

Take two orders of the same training rows that give **identical original updates**. Remove the same row, preserve the order of the survivors and form fresh batches. Suppose this changes which rows train together. At what resolution can we tell their predictions apart?

The [earlier scalar construction](../precision/README.md) used specially chosen logistic-regression inputs. Here we keep the data fixed, allow fully trainable hidden layers and vary the learning rate. We also measure the effect of using standard binary32 and binary64 arithmetic. The numerical tests use specific rates and initializations.

## Proposed results

**One pass.** With a common small step scale $\eta$, the gap at one fixed class probability is generically of order $\eta$ when the total weight of some row changes and of order $\eta^2$ for every other change to the ordered batch partition. This holds for arbitrary distinct inputs and fixed labels under the initialization assumptions in [the proof](orders.md). The argument also covers initial biases set to zero when the inputs are nonzero and contain no antipodal pair. The result excludes ReLU.

**Multiple epochs.** With at least two full batches per epoch and fixed width, all ordered partitions across epochs are distinguished through degree two exactly when the squared epoch rates have distinct subset sums. This includes geometric decay by any positive rational ratio below one. At constant rate, two different histories on the same six rows can instead agree through arbitrarily many Taylor coefficients. A [recursive example](orders.md#5-constant-rates-can-postpone-separation-arbitrarily-far) gives the exact leading power.

**One order choice per epoch.** Fix two possible replay partitions with the same row weights, use them in each of $E$ epochs, and read one scalar probability. The $2^E$ histories fit in a range of length $O(\eta^2)$ when the sum of the epoch rates is $\eta$. Their minimum distance is therefore at most $O(\eta^2 2^{-E})$. We give a schedule that attains the matching lower bound for all $E$ with the **same small-rate threshold**. This implies a uniform floor-grid cost of

$$
E+2\log_2(1/\eta)+O(1)\text{ bits}\qquad(E\ge2).
$$

The hidden constant and threshold depend on the network, data, probe and initialization. This rate is a statement about one binary choice per epoch and the precision of the reported score. It does not claim that a fixed hardware format works for unbounded $E$.

## Why the schedule needs a correction

The quadratic approximation is optimized by epoch rates proportional to $2^{-i/2}$. Its squared rates give evenly spaced binary subset sums. Nevertheless the actual SGD predictions can **coincide exactly** at positive rates tending to zero as the horizon grows. The obstruction holds on an open set of initial parameters, with the collision scale allowed to depend on the start.

For squared rates proportional to $2^{-i}+\delta 2^{-\beta i}$, where $\delta>0$ and $\beta>1$, the uniform guarantee over the stated model class holds exactly when $\beta\le3/2$. The [general criterion](spacing.md#2-sharp-criterion) compares the excess of each squared rate over the sum of the later squares with both $2^{-E}$ and the cube of that rate, after normalization. The proof uses a local expansion from the first differing epoch. A Taylor estimate for the whole run would swamp the closest gaps.

## What happens at hardware precision?

### Trained classifier on Digits

We keep the [previous split, seed list, network, deletion and training rule](../digits.md). A 64–32–16–10 tanh classifier trains for eight epochs on 1,536 images, with batches of eight and rate 0.1. The first member of each of the last four batches of the last epoch can be any of eight rows. All $8^4=4,096$ choices give identical training before removal and identical replay if survivors remain in their original batches. After one removal and compaction we enumerate all 4,096 profiles, for each of five seeds. The mean test accuracy in binary32 was 97.45%.

Each row of this table concerns **one test image at a time**. For a fixed seed and publicly identified image, the only random variable is the uniform order profile. The bits are the entropy of the output under that finite distribution, averaged over 261 images and five seeds. We use the same class 0 for every image in the fixed-class comparisons. The study is exploratory and uses no held-out accuracy criterion to choose an image.

| Training arithmetic | Observation on one image | Mean bits out of 12 | Cases distinguishing all 4,096 profiles, out of 1,305 |
|---|---|---:|---:|
| binary32 | Top class | 0.00181 | 0 |
| binary32 | Probability of class 0 | 11.62916 | 0 |
| binary64 | Probability of class 0 | 12 | 1,305 |
| binary32 | All ten probabilities cast to binary16 | 10.13894 | 0 |
| binary32 | All ten binary32 probabilities | 12 | 1,305 |

The ten-component observation uses more output bits than the scalar. In particular these results show a limit of the single-score claim in binary32. The true-class binary32 probability gave 9.97310 bits on average. The earlier [coarse rounding experiment](../digits.md) used just 129 possible levels for the true-class probability and gave 0.339 bits per image.

**Margin across the two computations.** Cast the binary64 scores to binary32, and for each image and seed pool those vectors with the vectors trained in binary32. The distance between two vectors is the largest coordinate difference in ordered positive binary32 bit patterns. Compare only different order profiles. The minimum over all cases was **15 representable steps**. Consequently allowing either of these computations and perturbing each returned binary32 coordinate by at most seven representable steps still leaves disjoint sets of possible vectors. This covers the two measured implementations and a reporting tolerance. It gives no universal bound on training roundoff or untested platforms.

The [script](check_digits.py) calculates this minimum with integer comparisons. It sorts on a coordinate with the largest range and checks every pair that could beat the current bound. The initial cap of 65 cannot affect a minimum below 65. The calculation is checked against exhaustive comparisons on small arrays. Direct retraining for four choices per seed and precision agreed exactly with the batched calculation in the recorded run. The two training precisions start from the same draws cast to the indicated type. Inside-batch reduction always sorts by record ID first.

### Isolating the small-rate law

A [second experiment](check_scaling.py) uses the first 24 images of each seeded permutation, a fresh network with zero biases, the next image as probe and class 0. Repeat three batches of eight for 12 passes. Swap the first two members of the middle batch according to the bit of that pass. Remove the first row in every pass and compact. This small experiment tests the expansion at initialization, without an accuracy objective.

Each pass has two changed full batches followed by the same short batch. The script calculates the leading coefficient independently by complex-step differentiation of the mean gradients and prediction. It compares all 4,095 adjacent lexicographic score differences to their quadratic predictions. With the correction $\delta=1,\ \beta=3/2$ and $\eta=1/256$, all five runs gave ratios between 0.79 and 1.06 in binary64. At $\eta=1/16$, every seed had at least one sign disagreement, including with the correction. The proof guarantees a small-rate regime and supplies no common numerical threshold over initializations.

At $\eta=1/16$ the corrected binary32 runs gave **891 to 4,069** distinct class-0 values across seeds. All recorded binary64 runs gave 4,096. A sign disagreement with the expansion does not imply a collision. The [six-row interval test](check_exact.py) addresses the distinct claim of an exact collision in real arithmetic for the uncorrected schedule.

## Reproduce

Run from this directory. The checks are offline and use only forward training and comparisons of known, publicly specified cases. Tested with Python 3.12.16, NumPy 2.3.5 and scikit-learn 1.8.0. Floating-point counts can depend on the platform and reduction order.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B check_exact.py
python -B check_scaling.py
python -B check_digits.py
~~~

| Check | Coverage | Recorded output |
|---|---|---|
| [Integer arithmetic](check_exact.py) | Three epochs on all 216 and 27,000 histories of four and five rows respectively, five rate lists, rational Taylor coefficients through 64 constant-rate epochs, and opposite signs for seven horizons from 8 to 56 | [exact.txt](exact.txt) |
| [Small-rate experiment](check_scaling.py) | Five seeds, all 12-pass binary choices, with and without the correction | [scaling.txt](scaling.txt) |
| [Trained classifier](check_digits.py) | Five seeds, all 4,096 profiles and every test image at both precisions | [digits.txt](digits.txt) |

For the sign test the rates are $s_i=2^{p-E}2^{-i/2}$ at $p=-4$ and $p=4$. The scalar recurrence uses the same means as the proof. Directed integer calculations at scale $2^{192}$ enclose all square roots and use $|\tanh x-x|\le |x|^3/3$. Opposite signs imply a zero between the two total scales by continuity. This does not rely on equality of rounded scores.

## Relation to previous work and limits

- [Smith et al.](https://arxiv.org/abs/2101.12176) expand shuffled SGD and study implicit regularization. [Sweeney](https://proceedings.mlr.press/v306/sweeney26a.html) uses the Lie bracket to predict the benefit of one transfer order over another. [LeDoux](https://arxiv.org/abs/2603.25047) studies the learning signal carried by example order. We use the established Hessian-gradient interaction. The additional step is proving that no nonzero array of these ordered interactions vanishes identically under a fixed scalar probe for our neural model.
- Recursive cancellation with complementary Thue–Morse sequences has precedents, including [Mori et al.](https://arxiv.org/abs/2101.07065) in a different dynamical setting. The six-row example establishes the exact leading order inside supervised training.
- [Earlier comparisons](../prior-work.md) cover analytic identification and unlearning. We found no direct match for the combined scalar noncancellation proof and uniform schedule criterion in a targeted search. This is not a priority claim.

All data and training rules are public in these experiments. We vary the order of known rows. The analysis does not identify a real person's data, establish provenance or certify deletion. It supplies no typical-case guarantee for other classifiers, order distributions or adaptive optimizers.

**Review status.** Informal proofs and computational checks, pending independent review. There is no Lean formalization of these statements. ChatGPT (OpenAI) developed the argument, code and text under Nicolas Breuillaud's direction. See the [project credits](../../../RESEARCH.md#credits).
