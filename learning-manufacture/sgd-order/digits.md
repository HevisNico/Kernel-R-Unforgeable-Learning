# What remains after rounding?

[Overview](README.md) · [Theorem](theorem.md) · [Deletion policy](deletion.md) · [Code](digits.py) · [Raw output](digits.txt)

## Experiment

For each of five seeds, take the first 1,536 entries of a random permutation of the 1,797 [scikit-learn Digits](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html) examples for training and the other 261 as a public evaluation set. Divide pixels by 16. All inputs are distinct. Train a 64–32–16–10 tanh network with softmax cross-entropy, eight independently shuffled epochs, batches of eight, mean reduction and a learning rate of 0.1. All weights and biases train. Initial weights have independent centered normal draws with variance $2/(d_{\rm in}+d_{\rm out})$ and bias standard deviation 0.01. NumPy uses binary64 here.

The public context fixes everything except order within the **last four batches of the last epoch**. Each batch has an independently uniform permutation. We request deletion of the first row in the first batch of the last epoch and remove its ID in **every** epoch. We replay from the same initialization. Batches are sorted by ID just before numerical reduction, so the pre-deletion weights are identical across the hidden choices even in floating point.

With compaction within each epoch, only the first member of each of the four hidden batches can cross a boundary. This gives $8^4=4{,}096$ equiprobable profiles, or 12 bits. We enumerate one representative of each. The alternative policy keeps each surviving row in its original batch, adjusting the denominator. This makes all post-deletion predictions identical across the 4,096 profiles. Both policies use the actual size of each batch.

We compute the common prefix once per seed, then train the five affected final batches in parallel for all profiles. Four variants per seed are checked by fresh training from initialization across all eight epochs with an independent, direct batching routine. In the recorded run the maximum probability difference was zero. Separate controls check both batching policies over the entire 4,096-case grid on a smaller three-epoch schedule.

## Observations

For each evaluation image take the probability assigned to its **public ground-truth class**, rounded to the nearest multiple of $1/128$ with ties to even. This is a grid of 129 possible values. The score vector lists these 261 numbers. The label vector lists the 261 top classes from the unrounded probabilities. No probes were selected for sensitivity.

For a fixed seed, the observation $Y$ is a deterministic function of the uniform 12-bit profile $J$, so $I(J;Y)=H(Y)$. We compute the empirical frequencies over the **entire** profile space for that seed. The mean is over the five separate conditional experiments. It is not the entropy of a pooled distribution.

| Seed | Original accuracy | Pinned accuracy | Mean compact accuracy | Rounded score vector, bits | Score lower bound, bits | Label vector, bits |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 98.47% | 98.47% | 97.99% | 8.486 | 4.554 | 0.580 |
| 1 | 97.70% | 97.70% | 97.70% | 4.904 | 0.107 | 0 |
| 2 | 98.47% | 98.47% | 98.41% | 8.064 | 3.787 | 0.668 |
| 3 | 96.55% | 96.55% | 96.55% | 8.491 | 1.216 | 0 |
| 4 | 96.93% | 96.55% | 96.59% | 6.793 | 1.350 | 0.450 |
| Mean | 97.62% | 97.55% | 97.45% | 7.348 | 2.203 | 0.340 |

For **one** uniformly chosen, publicly identified image, the mean conditional information was 0.339 bits for its rounded score and 0.00181 bits for its top class. On seeds 1 and 3, even all 261 top classes together were constant. Seed 3 is a useful contrast with its 8.491 bits in rounded scores. Retaining the original batch memberships yielded zero bits for both observations in every seed.

## A lower bound that allows arbitrary bounded reporting errors

Let $s_j$ be the vector of unrounded scores computed for profile $j$. Allow any randomized public output vector $Y$ satisfying $\lVert Y-s_j\rVert_\infty\le\epsilon$ almost surely when $J=j$. Here $\epsilon=1/256$ includes the specified rounding. Define

$$
d_j=\left|\{k:\lVert s_j-s_k\rVert_\infty\le 2\epsilon\}\right|.
$$

For any observation, all profiles in its conditional support have pairwise distance at most $2\epsilon$. The size of that support is at most $d_j$ for each of its members. Taking conditional entropy and then expectation gives

$$
I(J;Y)\ \ge\ 12-\frac1{4096}\sum_{j=1}^{4096}\log_2 d_j.
$$

This is the score lower bound in the table. The code counts neighborhoods by intersecting bitsets of one-dimensional intervals. For perturbed **top classes**, a similar bound rules out pairs if some probe has different winners and both top-two gaps exceed $2\epsilon$. The raw output reports this second bound as robust_bits. Its five-seed mean was 0.214 bits.

The inequalities concern perturbations of the **computed** score vectors. They give no bound on accumulated floating-point error during training. The experiment conditions on a known prefix, shared initialization, public data and one specified request. It measures internal order only. It gives no universal leakage rate for other models, data, requests or full shuffle distributions. See [check_numerics.py](check_numerics.py) for direct neighborhood counts, finite differences of the loss and schedule controls.
