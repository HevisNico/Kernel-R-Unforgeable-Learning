# How many bits of one prediction distinguish the orders?

[Proof](proof.md) · [Deletion and storage](../deletion.md) · [Exact neural results](../README.md)

Consider one pass of logistic regression, with one trainable scalar, hard labels, batches of two and a constant learning rate of 2. A public list of pairs leaves $n$ choices of order inside those pairs. All $2^n$ choices have the **same entire training trajectory** from any common start. Delete one specified row, close the gap and train again. How precisely must we read a single final probability to distinguish the choices?

## Proposed result

For every $n\ge4$ there is an explicit family with $k=\lceil\log_2(256n)\rceil$ and a selectable number $m$ of fixed final pairs, $0\le m\le k-2$. At the fixed test input 5, read $\lfloor 2^b\sigma(5w)\rfloor$. The minimum number of bits for perfect identification is

$$
\boxed{b_{\star}=n+k-m.}
$$

- **At the threshold**, one observation suffices for every starting weight in $[-1,1]$. Distinct words have score intervals more than one bin width apart, even across different starts.
- **One bit below**, each group of eight words with the same last $n-3$ choices contains two that always give the same bin. Even unlimited retraining with adaptively chosen starting weights cannot distinguish them. With a uniform word, success is at most $7/8$.
- Both statements survive arbitrary additive state errors of size at most $2^{-(n+k+10)}$ after every complete update in the compact replay. Exact arithmetic is included.

Each extra fixed pair in this family saves exactly one readout bit. With all $k-2$ pairs, $n+2$ bits suffice. On a uniform word the observation carries at least $\min(n,\max(0,b-2))$ bits of information at every depth $b$. With a custom fixed interval quantizer the exact threshold is $n$ bits, excluding the cost of specifying the thresholds.

The gain is optimal for **one read** among all fixed continuations of the same prefix with the Lipschitz bound in [Section 5](proof.md#5-what-can-another-suffix-or-quantizer-achieve). This comparison extends to adaptive restarts if the guarantee must tolerate the stated errors. The exact-arithmetic restart obstruction above is proved for the explicit family.

## Why the construction works

The deletion shifts the pair boundaries. The remaining member of one pair now trains with the first member of the next. In a small interval around zero the resulting logistic updates contract distances by slightly less than a factor of one half. Two orders that last differ at position $h$ separate just after that position and then share the rest of the updates. This gives a lower bound on even the closest scores.

The final pairs use opposing labels and inputs near $\sqrt6$. They expand distances by nearly a factor of two per step. The proof controls their accumulated distortion. The lower bound for repeated observations also needs an upper bound on the spacing within groups of eight. Counting possible bins for a single start alone would leave open whether changing the start helps.

For $n=20$ the difference is measurable in the [binary64 check](replay.txt) at start zero.

| Fixed final pairs | Minimum bits | Distinct bins one bit below | Distinct bins at the threshold |
|---:|---:|---:|---:|
| 0 | 33 | 652,546 | 1,048,576 |
| 11 | 22 | 629,824 | 1,048,576 |

**Internal precision still matters.** Rounding the state to nearest after each exact update requires at least $n+k$ fractional bits for one run and $n+k+9$ suffice, with adequate integer range. The same 20-choice example needs at least 33 fractional state bits in this model, even with 11 final pairs. A rounded score carries information only if training has preserved it.

## What changes for deletion?

For a fixed start and deterministic training, exactly $n$ extra order bits are needed to reproduce just this one compact replay answer at $b_{\star}$ bits, even given the full original trajectory and batch sets. Keeping survivors in their original batches makes that cost zero. The [data](fixture.py) have $2n+O(\log n)$ distinct positive inputs with $O(\log n)$ bits each. Every choice uses the same rows and labels. Thus the example approaches one bit per original batch as $n$ grows.

The starts are the only adjustable part of a restart. Moving the grid, varying the probe, observing intermediate weights or changing the suffix between runs changes the question. For example, with adjustable thresholds one can bisect the ordered, disjoint score intervals in $n$ one-bit comparisons.

This is an existence result for a designed scalar classifier. For the [hidden-layer theorem](../real-histories.md), even a single swap can remain invisible on any fixed finite grid with probability arbitrarily close to one over finitely many random starts. [Section 7](proof.md#7-why-the-exact-hidden-layer-result-gives-no-uniform-bit-budget) gives the quantifiers and a four-row example with two nearly coincident inputs. The [Digits measurements](../digits.md) remain empirical. This construction gives no typical-case prediction for deployed models, efficient decoding guarantee, attestation of an actual run or verification of physical deletion.

## Relation to earlier work

- [Jayraj, Sahoo and Mittal](https://arxiv.org/abs/2610.33426) give a related change in required information after a deletion for curated data, finite-precision features and exact rational ridge outputs. Here each surviving row is always used. The unknown is within-pair order, and the conclusion concerns a rounded logistic probability.
- [Cherapanamjeri et al.](https://arxiv.org/abs/2506.13048) prove space bounds for unlearning with a realizability-testing objective. Our order storage is conditional on public batch sets and concerns reproducing one particular replay.
- [Yu et al.](https://arxiv.org/abs/2510.16629) study path dependence for local unlearning in multi-stage training. Here we retrain from scratch and vary orders with identical original trajectories.
- [Abbe et al.](https://arxiv.org/abs/2108.04190) relate gradient precision to which learning algorithms SGD can simulate. Here the loss and learning rule are fixed and we separately count bits of the state and the final probability.

The proposed contribution is the matching resolution law and restart obstruction under these joint restrictions. The comparison is non-exhaustive. No priority claim is made.

## Reproduce

Run from this directory with assertions enabled. Tested with Python 3.12.16 and NumPy 2.3.5. Both checks are offline and forward-only.

~~~sh
python -B check_enclosures.py
python -B check_replay.py
~~~

[Integer enclosures](check_enclosures.py) cover all words, all starts, the full state error box and every permitted suffix length for $4\le n\le12$. The standard-library implementation rounds outward at scale $2^{128}$ and bounds each exponential with a degree-64 Taylor polynomial and a rigorous remainder. For each run, the [scaled gap](enclosures.txt) is the floor of $10^6\cdot 2^{b_{\star}-2}$ times the certified lower gap, with the multiplication done before flooring. The target is above 250,000. The script also checks the numerical slack in the proof inequalities using rational arithmetic. The minimum column ranges over all suffix lengths. The last three columns use $m=k-2$. The transcript bound counts distinct constant bins plus at most one distinguishable word per interval crossing a boundary, for any fixed deterministic response rule. Overestimation by interval arithmetic is safe.

[Direct replay](check_replay.py) compares original, pinned and compact runs on flat streams for 9,072 combinations of word, start and suffix length. A vectorized enumeration also checks every suffix length at selected sizes through $n=20$, with and without simulated fixed-point rounding. It checks for collisions when the state has one fractional bit less than the necessary minimum. The [recorded outputs](replay.txt) for the shortest and longest suffixes are numerical checks. Last digits and counts near boundaries can depend on the platform.

**Review status.** Informal proof with computational checks, pending independent review. There is no Lean formalization of this result. ChatGPT (OpenAI) developed the argument, code and text under Nicolas Breuillaud's direction. See the [project credits](../../../RESEARCH.md#credits).
