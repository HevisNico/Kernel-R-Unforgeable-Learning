# Can the same training trajectory give opposite effects under AdamW?

[Manuscript, pp. 28–34](../paper.pdf#page=28) · [Task summaries](results/summary.csv) · [Per-seed results](results/seeds.csv) · [Example histories](results/examples.csv) · [Single-boundary follow-up](results/boundary.csv)

**One pair of histories.** Both runs have the same training examples and original batches. On a causal symbol task they give the correct answer probability 63.2601%. Removing the same record gives 64.8935% in one replay and 60.3191% in the other. The difference comes from which survivor moves across a single boundary. The original weights, gradients and both AdamW moments match at every step.

From this directory, the following command reconstructs both histories, trains them and checks the signs in binary64 and binary32. It requires only Python and NumPy.

```sh
python3 -B recall/witness.py
```

## What was measured?

A run begins with a fixed set of identified records, an initialization and a shuffled plan of batch memberships for each epoch. We draw one training identifier uniformly per seed and remove it on every visit. For each of 64 possible histories we independently permute rows within every original batch. The same draw is used for both compacted replays.

| Score | Treatment of the specified row | Gradient denominator in rows |
| --- | --- | --- |
| A | Original training | 8 |
| M | Its loss has weight zero in its original slot | 8 |
| C | Delete, preserve survivor order and form consecutive batches in each epoch | 8 except for the final 7 in each epoch |
| D | Same surviving batches as C | 8 throughout |

The causal losses are also averaged over target positions per row. All divisions happen before updating either moment. Within each **formed** batch, including a replay batch, sort by ID before computing the gradient. Sorting earlier would erase precisely the information the intervention uses. There is no dropout, augmentation, cross-record attention or batch normalization. A and M each have one canonical value per seed and probe. We reuse those values across orders after checking invariance.

A probe is a held-out input. Its score is the correct class probability for Digits or the probability of the final target symbol given its prefix. A positive effect $C-A$ means that the score rises on removal. This is a measurement of one retraining policy. A recorded original stream could identify the historical answer exactly.

### The screen and its denominator

A **probe–seed pair** qualifies if at least seven of its 64 scores C are one percentage point or more above A and at least seven are one point or more below A. The five-point column raises the minimum magnitude to five points in each tail. The last column requires at least two distinct winning labels with at least seven votes each among the 64 replays. Ties use the smallest class ID.

| Setting | A accuracy | Both tails at 1 point | Rate | At 5 points | Seeds with a qualifying probe | Two frequent winners |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Digits](results/digits.csv) | 97.57% | 66 / 5,220 | 1.26% | 0 | 11 / 20 | 9 |
| [Symbol recall](results/recall.csv) | 76.17% | 343 / 2,560 | 13.40% | 39 | 14 / 20 | 211 |
| [Characters](results/characters.csv) | 16.99% | 26 / 2,560 | 1.02% | 1 | 5 / 20 | 148 |
| [Character fine-tuning](results/finetune.csv) | 28.63% | 0 / 2,560 | 0% | 0 | 0 / 20 | 21 |
| [Recall repeated in binary32](results/recall32.csv) | 76.13% | 344 / 2,560 | 13.44% | 39 | 14 / 20 | 211 |

The first four rows use binary64. The fifth uses the same recall data, plans, deletions and histories. All 343 binary64 cases also qualified in binary32. In recall, 261 of 343 cases kept the original winner in every replay. The corresponding count for Digits was 63 of 66. A change in the sign of a probability effect can occur with a stable prediction.

The primary denominator includes every held-out probe. A one-point change in both directions is arithmetically possible only if $0.01\le A\le 0.99$. This restriction leaves 2,193 Digits pairs, 2,560 recall pairs, 2,463 character pairs and 2,470 fine-tuning pairs. For example, the Digits rate among eligible pairs is 66/2,193 or 3.01%. The rates across tasks also depend on calibration and the training regime.

### Controls and uncertainty

| Setting | Both tails for C−M | Both tails for D−A | Pass both C−A and D−A | Mean absolute C−D in points |
| --- | ---: | ---: | ---: | ---: |
| Digits | 84 | 67 | 62 | 0.015 |
| Symbol recall | 515 | 356 | 300 | 0.481 |
| Characters | 35 | 26 | 24 | 0.045 |
| Character fine-tuning | 0 | 0 | 0 | 0.006 |

The thresholds here are one point on each side. Removing the position of an already masked record changes the score by C−M. With A and M fixed, C−A and C−M have identical variance over orders. An overlap is a paired diagnostic. These counts cannot apportion causality between the gradient and the position of the record.

The 64 histories share an original trajectory, and all test inputs in a split share their replayed models. We summarize at seed level. The 20 recall rates range from 0 to 57.81%, with median 7.03%. Resampling whole seed rows with replacement 20,000 times gives a descriptive 95% percentile interval for the mean of 6.45% to 21.33%. The interval reflects the given seed design and fixed catalogue. The all-zero fine-tuning bootstrap is degenerate. One fine-tuning pair had both one-point tails present but only a single qualifying positive draw.

For a separate estimand, let $l,h$ be the two qualifying tail counts for a probe. The fraction of ordered pairs of distinct draw indices giving opposite effects with this margin is $2lh/(64\cdot63)$. The mean over all recall probes was 3.67%. Seven draws in each tail is a finite-sample criterion. It does not imply a lower confidence bound of 10% on either tail.

### What changes when only one boundary can vary?

After the recall runs, we held the entire original plan fixed except for the first group following the deletion group in the earliest epoch where such a group exists. Each of its eight rows took a turn in first position, by swapping with the original first row. The script verifies that each alternative changes exactly two adjacent replay batches. All later batches, across epochs, have the same members. This exhausts the eight possible choices at that boundary.

For 211 of 2,560 probe–seed pairs in ten seeds, at least one choice on each side cleared one percentage point relative to A. With a fixed divisor, 188 did so. The 211 here and the 211 frequent-winner cases in the main recall table are unrelated counts. The eight-choice comparison uses a different rule and was exploratory.

The first passing seed and held-out index were 9 and 32. The prefix is $(3,2,2,3)$, the answer is 2 and the deleted training ID is 140. The first qualifying choices in each direction move 107 or 65 into the preceding group. In the actual-mean replays the winner stays 2 for both. [All eight choices](results/boundary_examples.csv) are supplied for the first passing probe of each qualifying seed. IDs, array positions, epochs and batch indices are zero-based throughout.

### When do these eight choices agree?

[Five schedules](recall/regimes.py) · [Per-seed counts](results/rates.csv) · [The same probe at all five rates](results/rate_witness.csv)

We retrained the original model and the eight replays at each peak. The final rate is 5% of the peak. The catalogue, split, initialization, batch plan, deletion and boundary stay fixed within each seed. The original trajectory is common to the eight choices at a given peak and changes across peaks.

For the previously selected seed 9 and test index 32, every choice raises the correct answer probability at 0.006, by 1.616 to 3.924 percentage points. At 0.012 the range runs from −2.941 to +1.633 points. Opposite signs on this subset prove ambiguity with all boundaries hidden. Agreement certifies the sign only if the other choices are known.

| Peak | A accuracy | All positive | All negative | Both tails | Remaining |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0.003 | 43.71% | 51 | 80 | 6 | 2,423 |
| 0.006 | 62.58% | 136 | 217 | 33 | 2,174 |
| 0.009 | 72.30% | 250 | 473 | 61 | 1,776 |
| 0.012 | 76.17% | 296 | 415 | 211 | 1,638 |
| 0.015 | 75.43% | 391 | 242 | 320 | 1,607 |

Each row counts 2,560 probe–seed pairs at a **one-point margin**. All eight effects must reach +1 point for the positive column or −1 point in the negative direction for the negative column. The both-tails column requires at least one choice reaching each threshold. Smaller reversals are among the remaining cases. The CSV endpoints are fractions of one. The exploratory grid gives no exact critical rate or monotonicity result.

### Can we decide identification with every internal order hidden?

[Exhaustive experiment](recall/complete.py) · [Per-seed counts and margins](results/complete.csv) · [Selected example](results/complete_witness.csv)

For a separate one-pass experiment use the same initial weights, catalogue and first epoch plan for each recall seed. Delete the smallest ID in the third-to-last batch. This uses only the observed sets. Train from zero optimizer state for 24 updates at constant rate 0.006 or 0.012, including the final update. The original accuracies are 25.94% and 28.63%. The model is weak. After deletion, use the actual last mean. Each of the last two batches can send one of eight identifiers to its predecessor. All 64 combinations give distinct replay sequences of sets. This enumerates the entire space in Lemma 1.

| At 0.006 | One strict sign at 0.012 | Both signs at 0.012 |
| --- | ---: | ---: |
| One strict sign | 861 | 203 |
| Both signs | 422 | 1,074 |

No endpoint tied zero in binary64. Each record is compared with its own original score. An entry counts probes matched by seed and test index. The matrix follows from the zero-margin rows of `complete.csv`. The column `fixed_to_both` counts fixed signs at the listed rate that become mixed at the other rate. At a positive margin we require every score on the fixed side and at least one score in each direction on the mixed side to reach that margin. Of 203 and 422 cases, 12 and 50 meet a 0.1-point margin. None meets a one-point margin. The CSV stores probabilities and margins as fractions.

Among the 203 we selected the largest common margin, at seed 22, index 102, deletion 41. The prefix is $(2,3,5,0)$ and the target is 2. We repeated all 64 choices as individual runs for this example at both rates, reversing the earlier groups and sorting the other IDs after the first in each of the last two groups. Predictions agreed within $10^{-14}$. This check concerns the specified software computation. It gives no interval bound on rounding errors. The full arrays in the scratch output store the two moving IDs for each replay alongside the original score and all 64 scores per probe.

## Models and training

We used explicit NumPy forward and backward passes on CPU with one BLAS thread. All models have learned positions, pre-normalized residual blocks and a final normalization. Layer normalization has no trainable affine parameters. AdamW uses bias correction, decay parameters 0.9 and 0.999, epsilon $10^{-8}$ outside the square root and decoupled weight decay 0.01 on every tensor. A cosine schedule spans its listed endpoints, including the first and last updates.

| Setting | Seeds | Train / test per seed | Parameters | Updates | Learning rate |
| --- | --- | ---: | ---: | ---: | --- |
| Digits | 5–24 | 1,536 / 261 | 3,018 | 1,536 | 0.003 to 0 |
| Recall | 6–25 | 192 / 128 | 1,344 | 192 | 0.012 to 0.0006 |
| Characters | 30–49 | 128 / 128 | 3,024 | 128 | 0.006 to 0.0003 |
| Fine-tuning | 50–69 | 256 / 128 | 3,024 | 32 | constant 0.001 |

**Digits.** [The vision model](vision/vit.py) reads four nonoverlapping 4 by 4 patches of each image from scikit-learn's bundled copy of the [UCI Optical Recognition of Handwritten Digits dataset](https://archive.ics.uci.edu/ml/datasets/Optical+Recognition+of+Handwritten+Digits). We divide pixel values by 16 and resplit the 1,797 images for each seed. The one-block model has width 16, two attention heads, a 32-unit SiLU feed-forward network and a linear classifier on all four flattened outputs.

**Recall.** The last of four symbols chooses which of the first two to copy. The one-block decoder has width 12, one causal head and a 24-unit tanh network. Its loss covers four next-token predictions per row, including the fifth symbol. [The methods note](recall/METHODS.md) gives the exact rule, sampling and initialization. An earlier six-seed pilot used seeds 0–5. We exclude those seeds from every reported result. The binary32 repeat casts the initial weights and uses binary32 tensor operations, gradients and optimizer state. Scalar schedule and bias-correction coefficients are computed in Python or NumPy double precision. Scores are converted to binary64 for computing contrasts.

**Characters.** The [two-block decoder](characters/characters.py) uses the same width, head count and feed-forward activation as recall. We take three files from [the base revision](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/6562e70cb35a038d0a7692d040db133fb84b21ba/learning-manufacture/sgd-order), namely README.md, deletion.md and resolution/README.md. The program checks file digests, cleans Markdown, lowercases, keeps ASCII letters and collapses other runs to a space. We split each document into disjoint seven-character windows. Excluding every repeated six-character context leaves 2,287 of 3,485 windows. Each row has six next-token targets. A test ID encodes the six-character context in base 27, with a through z numbered 0 through 25 and space numbered 26.

**Fine-tuning.** The first character model was weak. Its test negative log likelihood was 2.859 nats against 2.856 for a training unigram with add-one smoothing over all training target slots. In a separate [follow-up](characters/warm.py), we pretrained on 1,792 other windows for five epochs and 1,120 updates at a cosine rate from 0.006 to 0.0006. We reset AdamW state and applied the request only to the single subsequent fine-tuning epoch. The three sets of prefixes were disjoint within each seed. Mean accuracy rose from 28.44% before fine-tuning to 28.63% afterwards, compared with 15.35% for the unigram trained on both sets of training targets. Mean test negative log likelihood was 2.363 nats after fine-tuning, versus 2.861 for the unigram. The change in reversal rate cannot be attributed to pretraining alone. Sample size, schedule and number of visits also changed.

These are exploratory measurements. The Digits screen was specified locally before the full run. We added the character follow-up, single-boundary comparison and binary32 repeat after seeing earlier outcomes. No experiment was externally preregistered. The experiments concern observable signs for ordinary training examples. They do not measure the maximum number of jointly realizable decisions or establish the prevalence of this behavior in large models.

## Reproduction

Use a checkout containing this directory and the three source documents at the pinned revision with LF endings. The measured environment used CPython 3.12.16, NumPy 2.3.5, scikit-learn 1.8.0, SciPy 1.17.0 and OpenBLAS 0.3.30. The character and recall programs only need NumPy. The vision data ship with scikit-learn. Run the following from the directory containing this file, without Python optimization flags. The run writes to a fresh scratch directory so the reference tables stay unchanged.

```sh
work=$(mktemp -d)
python3 -B vision/run.py --out "$work/raw"
python3 -B recall/causal.py --out "$work/raw"
python3 -B recall/causal.py --single --out "$work/raw"
python3 -B characters/characters.py --root ../../.. --out "$work/raw"
python3 -B characters/warm.py --root ../../.. --out "$work/raw"
python3 -B recall/boundary.py --raw "$work/raw" --out "$work/results"
python3 -B recall/regimes.py --out "$work/rates" --tables "$work/results"
python3 -B recall/complete.py --out "$work/complete" --tables "$work/results"
python3 -B report.py --raw "$work/raw" --out "$work/results"
python3 -B recall/witness.py
diff -ru results "$work/results"
```

The last command checks exact CSV reproduction. Floating-point details can vary across hardware and libraries. The four main training programs accept a list of seed numbers with `--seeds`. The boundary and summary programs expect complete runs. Both rate comparisons train all 20 recall seeds separately. Running [the witness](recall/witness.py) alone needs no other outputs. The raw archives include all output distributions and the grouping plans. They are regenerated locally. The repository contains compact tables and selected individual replays.

### Numerical checks

We verified all sampled original batch sets and audited every gradient, weight and first and second moment at every step for the original stream versus one permuted stream, separately for A and M. The witness script additionally compares the two specific histories in the paper directly. Each run checks a negative control by reversing rows in earlier groups. If the fine-tuning deletion is in the first group, that group itself can be reversed safely. All canonical compacted inputs agree in these controls. The causal scripts also compare both replay traces for this control.

Masked-loss directional derivative checks in binary64 gave maximum absolute discrepancies below $5$ times $10^{-11}$ across the three architectures. We checked AdamW updates against a scalar recurrence, causal masking by changing later symbols and agreement of standalone and vectorized replay predictions. Digits checks the first C replay and the causal scripts check both C and D. The 20 binary64 recall seeds were independently rerun with the precision-selectable script and reproduced the original arrays exactly.

### Table guide

- [report.py](report.py) computes every random-history summary before CSV rounding. Each per-probe CSV linked above contains the original and masked probabilities and low/high tail counts. For example, `CA1_lo` counts scores with C−A at most −0.01. `C_second` is the frequency of the second most frequent winning class. `C_disagree_pairs` counts ordered pairs of different winners among the 4,032 distinct draw-index pairs.
- [seeds.csv](results/seeds.csv) identifies the removed record and aggregates the probe counts. In [summary.csv](results/summary.csv), counts are summed and accuracies, negative log likelihoods, absolute differences and pair frequencies are averaged across seeds. Probabilities are fractions. `also_CM1` and `also_DA1` count intersections with the C−A one-point event. `rate_minus_D` is the paired difference of C−A and D−A screen rates. Its bootstrap endpoints use the same resampled seeds for both policies.
- [examples.csv](results/examples.csv) includes all 64 draws for the first qualifying held-out index per passing seed. [boundary.csv](results/boundary.csv) and [boundary_examples.csv](results/boundary_examples.csv) use all eight choices in the separate single-boundary comparison.
