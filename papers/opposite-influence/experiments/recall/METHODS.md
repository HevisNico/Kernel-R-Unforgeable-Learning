# Causal Transformer on conditional symbol recall

Run from the directory containing [causal.py](causal.py) with Python and NumPy.

```sh
python3 -B causal.py --out raw
```

The reported run used Python 3.12.16 and NumPy 2.3.5 on CPU in binary64, with one BLAS thread. The default experiment uses 20 seeds, 6 through 25. An exploratory pilot used seeds 0 through 5. All pilot observations are excluded. Pass `--seeds 6` for one complete seed. Numeric differences across libraries and hardware are possible.

## Data and score

A prefix $(a,b,c,d)$ contains four symbols drawn from the alphabet $0,\ldots,5$. The fifth symbol is $a$ if $d<3$ and $b$ otherwise. For each seed sample 320 distinct prefixes uniformly without replacement from the 1,296 possible prefixes. Use the first 192 records for training and the remaining 128 for evaluation. Each record, including its answer, provides four next-token training targets. The score is the predicted probability of the correct **fifth** symbol given the four-symbol prefix. The corresponding top prediction is the class with highest probability at that position, with ties going to the smallest symbol. Uniform guessing has expected accuracy $1/6$.

## Model and optimizer

The decoder has 1,344 trainable parameters. Its learned token and position embeddings have width 12. One block uses single-head scaled dot-product attention with a causal mask, then a width-24 tanh feed-forward network. Both sublayers have pre-normalization and residual connections. A final normalization and an untied linear map give the logits. Normalization uses the per-token population variance plus $10^{-5}$ with no learned affine transformation. Each matrix with $r$ rows is initialized with independent mean-zero Gaussian entries of variance $1/r$. There are no biases, dropout, clipping or cross-record attention.

Training minimizes cross entropy over all four outputs. The optimizer is bias-corrected AdamW with $\beta_1=0.9$, $\beta_2=0.999$, $\epsilon=10^{-8}$ outside the square root and decoupled weight decay $0.01$ on every matrix. Each run starts from the same initialization within a seed, with zero moments. There are eight epochs of 24 updates at width eight, including each short batch. For update $t=1,\ldots,192$ the learning rate is

$$
\eta_t=0.012\left[0.05+0.95\frac{1+\cos(\pi(t-1)/191)}{2}\right].
$$

## Coupling and controls

For seed $s$, NumPy's default generator with seed $50100+s$ constructs the catalogue, eight independently shuffled epoch plans and the initial weights in that order. A separate generator with seed $71100+s$ selects one training row uniformly. The same row is removed at every epoch. A third generator with seed $81200+s$ independently permutes the members of each full batch for 64 completions. All policies use a common set of completions. Each batch is sorted by training row ID **after** it is formed, before any computation. This makes the reduction order an explicit function of membership.

| Output | How each batch is formed | Cross-entropy denominator |
| --- | --- | --- |
| A | Original plan | 32 |
| M | Original plan, deleted row's four losses weighted zero | 32 |
| C | Filter the row, concatenate survivors in order and cut fresh batches separately per epoch | 32, then 28 in the last batch |
| D | Same surviving batches as C | 32 throughout |

The divisor is applied before both optimizer moments. Only the last batch of each epoch is short after filtering. Its size is seven.

The script checks every sampled batch against its original membership. For A and M separately, it also compares the bytes of all gradients, weights and both moments at every update between the original plan and the first completion. A negative control reverses each batch strictly before the group containing the removal in each epoch of that completion. It checks equality of all canonical replay inputs and the same full traces under C and D. The first replay for each divisor is repeated as a standalone model and compared with vectorized predictions at absolute tolerance $10^{-10}$. Additional checks cover 28 directional derivatives of the masked loss, invariance of earlier predictions to changes in future symbols and five AdamW updates against a scalar recurrence.

## Output

Each `seq_<seed>.npz` contains the training and held-out sequences (`seq`), original epoch batches (`plan`), training index of the removed record (`gone`), sampled ordered streams (`orders`), seed, answer labels (`truth`) and held-out identifiers (`test_ids`). The identifier for prefix $(a,b,c,d)$ is $216a+36b+6c+d$. The arrays A and M have shape (128, 6). C and D have shape (64, 128, 6). The leading index of C and D is paired by ordered stream. Records from different seeds can share prefixes.

The task measures a learned algorithmic dependency over short synthetic sequences. It gives no estimate of the prevalence of these effects on natural-language corpora or in large models.
