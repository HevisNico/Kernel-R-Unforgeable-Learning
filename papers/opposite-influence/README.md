# When is data influence identifiable?

**Kernel R · 31 December 2026 · Research manuscript for independent review**

[Paper, 37 pages](paper.pdf) · [LaTeX](paper.tex) · [Proof and prior-work review](priority.md) · [Search notes](search-log.md) · [Transformer experiments](experiments/README.md)

Did one training example raise or lower the probability of a given answer? Suppose we know the data, the members of each minibatch, every update and every state of the optimizer. We remove that example, preserve the order of the survivors, close the gap and retrain from the same start.

**The missing order inside a batch can decide the sign.** In the construction below, the removed example has zero gradient at every parameter. Masking it with the original divisor leaves training unchanged. Deleting its position can change which examples arrive together.

## When is the sign fixed?

For one record, take the smallest and largest effects of removal over all compatible histories. If both endpoints have the same strict sign, the observer knows the direction even when the magnitude varies. If they straddle zero, both directions occur. A zero endpoint needs its own case.

- [Pages 4–7](paper.pdf#page=4) give exact endpoints for affine updates, a two-step regression problem with critical learning rates $1/3$ and $4/5$ under two last-batch conventions, and a finite partition theorem for piecewise analytic dependence on a single parameter.
- [Pages 14–21](paper.pdf#page=14) study a uniform shuffle. One can decide whether a record identifies all signs in linear time in a least-squares family. The test needs at most 16 settings per retained row.
- [Page 31](paper.pdf#page=31) varies the AdamW schedule on an eight-choice decoder example. At peak 0.006 all choices raise the correct probability. At 0.012 some raise and others lower it. The positive conclusion requires knowing the other boundary choices.
- [Page 34](paper.pdf#page=34) exhausts **every** replay in a separate one-pass experiment. When the constant AdamW rate doubles from 0.006 to 0.012, 203 of 2,560 matched probe–seed pairs lose sign identification and 422 gain it. With a 0.1-point margin the counts fall to 12 and 50. Neither direction survives a one-point requirement.

## Four rows, two answers

Use bias-free binary logistic regression. Absorb labels into the features. Let $e,f$ be orthogonal unit vectors. Start at zero and use mean SGD with step 4 and batches of two. Use divisor 2 even for the final singleton. Read the probability at $e$.

| Ordered stream | Batches after deleting zero | Original logit | Replay logit | Effect of removal |
| --- | --- | ---: | ---: | --- |
| $(0,f),(e,-e)$ | $(f,e),(-e)$ | $0$ | $-\tanh(1/2)$ | Lowers the probability |
| $(0,f),(-e,e)$ | $(f,-e),(e)$ | $0$ | $+\tanh(1/2)$ | Raises the probability |

The opposite pair originally cancels at zero. After compaction the first member sets the coordinate to its sign $s$. Its opposite now sees a negative margin. The coordinate finishes at $s(1-2\sigma(1))=-s\tanh(1/2)$. Using the actual singleton mean changes this to $s(1-4\sigma(1))$ and preserves the reversal. The table uses an original tie for clarity. Theorem 4 makes the original decision strict.

## Reproduce an AdamW example

In the [causal decoder example](paper.pdf#page=30), the original probability of the correct symbol is 63.2601%. Two histories agree on all 192 original updates. Removing the same record gives **64.8935%** or **60.3191%** depending on the first ID in a single batch. The top answer stays the same. To reproduce the two histories from this directory with Python and NumPy, run

```sh
python3 -B experiments/recall/witness.py
```

[The experiments](experiments/README.md) include all four settings, the divisors, the masking control and the binary32 recall repeat. We required at least seven of 64 replays on each side of the original probability by at least one percentage point. Of 2,560 held-out probe–seed pairs in each sequence task, 343 qualified on symbol recall, 26 on character prediction from scratch and zero on character fine-tuning. On Digits, 66 of 5,220 qualified. These fractions describe the specified small models and replay policy.

## How much information can be missing?

For $k+1$ full batches of width $B$, removing one identifier from the first leaves at most $B^k$ possible sequences of batch sets. Only the first identifier of each later group can move into the preceding group. This count is already in [Kernel R](../../learning-manufacture/sgd-order/deletion.md).

When $B=2^d$, the paper realizes the entire count as distinct vectors of $kd$ threshold decisions in dimension $kd+2$. Under independent uniform orders within the known groups, these decisions are independent fair bits even given the full optimizer trajectory. A reproducible loader seed or an ordered manifest can remove the ambiguity.

## Knowing the vector and guessing it

Use pairs, the actual last mean and the features $x_i=e_0+b e_i$ for nonzero rows. Delete the designated zero input. Let $c=b^2/2$. Theorem 7 distinguishes the chance that the observed record **determines** the entire vector from the best chance to **guess** the vector. The constants below have errors of order $1/n$. At class ties the same label wins for every row, and a zero change has sign zero.

| Target | Scale | Record determines the vector | Optimal exact guess |
| --- | --- | ---: | ---: |
| Signs | $0<c<1$ | $\Theta(1/n)$ | $1/4$ |
| Signs | $c\ge1$ | $\Theta(1/n)$ | $\Theta(1/n)$ |
| Classes | $0<c<1/2$ | $1/2$ | $3/4$ |
| Classes | $c=1/2$ | $1/4$ | $1/2$ |
| Classes | $c>1/2$ | $\Theta(1/n)$ | $\Theta(1/n)$ |

At $b=\sqrt3$, for a fixed position with $L$ complete pairs between the deletion pair and the last pair, an exponentially small fraction of records can escape the bound $2^{-L/64}$ for exact recovery as $L$ grows. The chance of making at most $L/256$ errors on the other records is at most $\exp(-L/512)$. Averaging over the deletion position also counts easy late deletions.

## Reading guide

| Pages | Result | Essential restriction |
| --- | --- | --- |
| 2–7 | Definitions, exact identification and parameter regimes | Fixed intervention and compatible orders. The nonlinear partition is structural. |
| 8–13 | Logistic SGD and AdamW attain the full binary decision count | SGD step $2B$ for the uniform margin. Exact arithmetic and a finite exceptional set for AdamW. |
| 14–21 | Identification, recovery and entropy under a uniform shuffle | Growing dimension, one pass, actual mean for the singleton |
| 22–25 | Smooth convex stability and first-variation tests | A derivative needs a remainder bound to certify finite changes. |
| 26–27 | Historical recovery, sampling and masking controls | Sampling the right law can disagree with the historical answer. |
| 28–34 | Four Transformer settings, a five-rate sweep and exhaustive one-pass replay | Exploratory, at most 3,024 parameters, 20 seeds per setting |
| 35–37 | Interpretation, antecedents and research roles | Independent review pending |

## Finite checks

Run `python3 -B shuffle_check.py` for the [integer checks](shuffle_check.py) and compare with [the recorded output](shuffle-checks.txt). These cover 571,720 label strings, 33,732 matching windows and conditional distributions for 250 small records. They exercise the table and local test, including overlapping windows with opposite types. The asymptotic statements rely on the proofs in the paper.

## Build

In this directory with pdfLaTeX and the packages in [layout.tex](layout.tex) installed, run

```sh
sh build.sh
```

The [build script](build.sh) runs pdfLaTeX twice with shell escape disabled and checks the log. The [reproduction guide](experiments/README.md#reproduction) covers training and rebuilding the result tables. No machine-checked proof or priority claim is made.
