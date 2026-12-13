# Kernel R · What must a reader remember?

*Research note for review · 13 December 2026 · [PR #64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/64) at [4b02b0d](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b02b0d8fd4726c3e4caa852bf37b4c3f0e915ca/learning-manufacture/key-between-two-lessons/README.md)*

**The prepared receiver can stop updating its learned parameters.** Under the timing conditions of the four-cell model, freezing gains and recovery after preparation leaves the acquisition trajectory unchanged. Even an ordinary timing sampler can reproduce the private bit from the same labelled input. This limits what the current experiment can establish about learning.

**The larger memory cost comes later.** A reader with five links must retain enough information to answer a public choice made after acquisition. At 6,400 private bits per link, the five original fingerprints alone can require all 32,000 bits. A different linear check and a change in what the reader retains bring the largest stored state in the 608-byte experiment down to **20,096 bits**, at a cost in error detection outside the guaranteed radius.

**Can the probabilistic error check survive the memory reduction?** [An early check and a late extraction](early-choice.md) gets the original polynomial check from the same public trial budget by changing when its evaluation point becomes available. The retained sizes in the last column still apply. The previous accidental-acceptance bounds carry over for faults independent of the early choice under the stated conditioning. The follow-up also quantifies limited feedback and explains why unrestricted feedback falls outside the proof.

| Per-link input | Per-link output | Original five late fingerprints, exact worst case at reader 0 | Exact commands, minimum for the local fields in §4 | Compressed reader with correction, largest stored state in §5 |
|---:|---:|---:|---:|---:|
| 6,400 bits | 608 bytes | 32,000 | 16,256 | 20,096 |
| 6,400 bits | 432 bytes | 32,000 | 22,016 | 25,856 |
| 6,912 bits | 608 bytes | 34,560 | 18,816 | 22,656 |
| 6,912 bits | 432 bytes | 34,560 | 24,576 | 28,416 |

All three memory columns count **bits retained at the boundary between private input and public choice**. The first two give optima for different required outputs. The last is an achieved upper bound for a modified protocol. These are neither peak RAM measurements nor lower bounds for every way of producing a 256-bit result. The 432-byte layout projects a longer part of the input through a matrix chosen later. That is why its retained state can be larger.

## 1. Freeze the learned coordinates after preparation

Use the [native actuation equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), [prepared transmitters](../reservoir-pairs/README.md#2-four-cells-and-one-switch-schedule), [prepared receiver R and public gate G](../private-sum/README.md), and the [operating windows](../staggered-contact/README.md#3-a-timing-certificate-for-the-four-cell-model). Keep the power gate open as required there. Preserve the same input pulses, clocks, delays and initial conditions.

**Claim.** During the operating slots of this experiment all log-gains and recovery parameters are constant. The same solutions result if their update laws are replaced after preparation by zero derivatives.

**Proof.** Recovery is already at its cap on all four cells. A gain can increase only during the sensor's ERROR interval with the main unit READY and the gain below its cap. Measured from the port arrival, ERROR starts after $1.095$ and ends before $1.26$. A FIRE closes admission for more than $1.832$ time units.

| Active port | Time from this input to its protecting FIRE |
|---|---|
| Middle port of either transmitter | Between 0.451 and 0.452 |
| Either input to R | Between 0.042 and 1 |
| First middle reference at G | At least 0.2 and at most 0.452 |
| Second middle reference at G | At least 0.2 and at most 0.452 |
| Side ports of G | Both already at their gain caps |

For the first G reference, even the earliest side input arrives no earlier than $1.728+0.01$, after a reference no later than $1.441$. For the second, the residual charge estimate of the timing certificate rules out firing in its first 0.2 units. Side inputs can only advance an ordinary reference firing. Every uncapped active port is therefore protected for its entire ERROR interval. The operating slot returns the sensors and main modes to the prepared section before reuse. This proves the claim by induction.

In particular the actuation movements in the model's work equation were already zero. The frozen equations reproduce even the modeled work and reserve trajectories when started together. The identity concerns the same ideal equations. Fabricating a different circuit could change its loading and supply current.

**Preparation matters.** A nominal untrained transmitter with central gain 1.2 starting at rest has $1.2h(1)<0.9$ for the response $h$ in the timing certificate. Its single trigger cannot fire it. Freezing before preparation is a different experiment. The comparison gives the fixed receiver the same prepared parameters and does not price their acquisition.

## 2. A conventional reader with the same labelled input

The two commands in the first slot are $(a,1-b)$. A public sum of one tells both ends that $a=b$. Later slots repeat or complement the commands. Keeping the original local command already suffices when that memory is allowed. The [delayed-contact control](../delayed-contact/README.md#2-a-read-after-the-pulses) also explains why an observer with only the anonymous sum and no earlier state cannot identify a fair retained bit.

Here is a control that needs **no command log**. Give a circuit inside the same private boundary the canonical labelled pulse $p_F(t)=(\log 4)4^{-(t-F)}$ on $[F,F+1)$ and zero elsewhere. Early arrivals are in $[1.14,1.30]$, late ones in $[1.57,1.64]$. Delay that pulse by any $\delta\in[0.30,0.40]$ and read at the existing late aperture $t\in[2.75,2.80]$. The sampled input time lies in $[2.35,2.50]$.

- Every early pulse has ended by 2.30.
- Every late pulse is still present through 2.50 and supplies at least $(\log 4)/4$.
- The same threshold 0.115 tolerates additive error up to 0.110 in these model units.

Equivalently, a conventional latch can sample once in the earlier interval, hold one bit until the late read, then clear it. A delay line itself stores a waveform. Neither implementation lets a stateless observer infer an earlier input. The first endpoint reads its label and the second complements its label. Their sum before complementation also gives the decoded public symbol. Keep the existing public gate to compare full public waveforms. The sampler alone reproduces the decoded interface, without a claim about reproducing that analogue waveform.

**Observation comparison.** The [reader-meter proof](../reader-meters/README.md#1-what-a-meter-can-see) allows any function of a reader's five local words and ranks at fixed coarse information, with a bound on the number of records and restrictions on remote inputs. With the same restrictions, the ideal decoders above supply identical private words from identical commands. Every permitted record function of those data can be used in either abstract experiment. The theorem assigns no smaller worst-case leakage budget to learning. Whether two concrete implementations can meet the same restrictions is an independent physical question.

**Replay.** [readout.py](readout.py) recomputes the timing inequalities and compares both decisions and the decoded sum on 2,048 hybrid slot profiles. A separate calculation uses the [stored sensor crossings](../staggered-contact/paired-results.csv) and [exit observations](../staggered-contact/exit-results.csv) from 17 simulated transients. Those clocks have a different origin. Sample the recorded enable at $1.18\pm0.025$ after planned first onset, then hold through the exit read. The rule uses half the minimum nominal separation, 0.36, after a unit pulse. Both port decisions agree on all 392 trials, including repeated histories. Minimum clearance from a crossing is 0.154964611 time units. The 48 port records with a write-steering event still count as such. Matching their timing labels does not validate those runs. This is a replay of crossing times, without a transistor simulation of a new latch.

## 3. Five late questions can cost five entire words

### The memory model

Fix reader zero, the lower endpoint on all five of its links. It takes one pass over its private inputs. Count $\lceil\log_2 S\rceil$ bits if at most $S$ distinguishable states survive at the cut. Include any retained samples, controller state, replay buffer, source seed or external private information that can be read later. The same count applies to distinguishable analogue states. It says nothing about how many capacitors store them.

For the worst case, stop after the first $n$ blocks on each edge. Require exact answers on every admissible continuation passing all the screens of [the six-link selector](../reader-meters/README.md#2-getting-enough-public-choices-from-six-links). We use schedules on which every one of those first $n$ blocks matches. Fix common clocks for split waveforms, a constant meter and a noiseless reference read. The five input words have full support before the reference screens. No early helper, free public weight, later copy of a private input or feedback from another reader is available before the reader must send its five helpers. Public counters and fixed maps are free. If an implementation has already seen the future public choice, this lower bound need not apply.

### A common continuation for any aperiodic public choice

Simply assuming independently programmable seeds would ignore the overlaps of the fifteen pools. Instead construct a **single legal suffix** across the graph for each desired $k$-bit word $s$ with none of the excluded periods, where $k=n+143$.

1. For the first $n$ matches put the desired private sign on both endpoints of each edge. All sums in this prefix are one. Hold the nonincident words fixed. Each remaining block is a rejection. There are $3p+1$ remaining blocks on each edge, with $p=4693$ or $5205$.
2. In that run take all anchors to be zero. There are $p$ ordered pairs between consecutive anchors. Use multiplicities $(q+1,q,q,q)$ with $p=4q+1$ in the one nonempty group. Its radix is $T=p!/((q+1)!(q!)^3)$. This balanced type maximizes the multinomial coefficient by moving a count from a larger to a smaller bin whenever they differ by at least two. Hence $T\ge4^p/(p+1)^3>2^{k+1}$. Interchanging two equally frequent symbols pairs up distinct strings, so $T$ is even.
3. Put $A=1+T+\cdots+T^5$. Since $A$ is odd, $v=s A^{-1}\bmod 2^k$ exists. Give **every edge** the same valid rank $v$ within its type. Every six-edge pool then has combined rank $vA$ and size $T^6>2^{k+160}$, above the capacity cutoff. The inequality $(2^k-1)A<T^6-2^k$ puts every pool inside the complete intervals. Every target reads precisely $s$.

The rejection labels specify valid unequal commands independently of the earlier private signs. The construction works on the support of the asymmetric test law. It is an existence argument, with no claim that this schedule is typical.

### Exact lower bound for the original helper

The [original fingerprint](../rejected-trials/README.md#3-reconcile-before-extracting) views successive 144-bit chunks as coefficients over $\mathbb F_{2^{144}}$. The degree is at most 44 or 47. For $u=0,\ldots,\lceil n/144\rceil-1$ use $s=2^{k-1}+u$. The isolated top bit rules out every period up to 64. These are enough distinct challenges to separate any two words by the polynomial root bound. If two five-tuples differ, some common continuation separates their fingerprints on a differing edge. A single state could not give both answers.

Let $L$ be the number of words passing the weight and private period checks. For lower weight cutoff $w_0$,

$$
L\ge\sum_{w=w_0}^{n-w_0}\binom nw-2^{65},
\qquad L^5>2^{5n-1}.
$$

[memory.py](memory.py) checks this with integers. Storing all five words attains the ceiling $5n$. Even giving away all five central weights $n/2$ leaves exact ceilings of 31,967 and 34,527 bits, by counting the weight slices with and without the short-period exclusion. The upper bound on this fixed slice uses joint enumeration of the five words.

Even without the fingerprint, requesting every raw extracted byte after the seed arrives needs the same worst-case width. For $r=n-m\le m$, the systematic map is $F_d(x)=x_L+T_d x_H$ with $(T_d)_{ij}=d_{r-1+i-j}$. A zero seed returns $x_L$. Setting just seed bit $r-1$ adds the high word in the first $r$ positions. Both are legal with low challenge 1, which rules out all short periods. The pair of answers determines $x$.

### A distributional check for delayed delivery

The very unusual prefix above is unnecessary if the unobserved public ranks are delivered in a separate phase. Suppose all five inputs have been collected, the reader knows its own incident ranks and coarse data, and no information about the ten other ranks has arrived. Use the independent-link source assumptions and the bounds $(h,b)$ of [the exchange proof](../reader-meters/README.md#4-sufficient-source-conditions-and-correction). Use the same order of messages, so these five fingerprints are the reader's own first helper answers. Other information correlated with the missing ranks can invalidate this argument.

Let $X$ be the tuple of five words, $Z$ the retained state of at most $w$ bits, $R$ the hidden ranks and $G$ joint public success. At fixed coarse data and incident ranks, $X$ has collision probability at most $2^{-5h}$ and $R$ is independent of $(X,Z)$. Independent public coins can be fixed. For any distinct $x,x'$ choose one differing edge. Under uniform donor ranks a complete-interval fingerprint collision has probability at most $47/2^{144}$. Only six of the ten hidden ranks enter this challenge. The second-moment bound $2^b$ for those six ranks still holds after averaging over their unobserved private words by convexity. Dropping every other public check and applying Cauchy–Schwarz gives the following upper bound on collision **and** $G$ under the actual law,

$$
\beta=\sqrt{47\cdot 2^{b-144}}<2^{-63}.
$$

Draw two independent posterior tuples given $Z$. At fixed $Z,R$ the square of the best probability of answering the five fingerprints is at most the collision probability of the answers. Jensen's inequality, keeping the indicator of $G$, gives

$$
\Pr(\text{correct and }G)^2
 \le \mathbb E_Z\sum_x\Pr(X=x\mid Z)^2+\beta
 \le \sqrt{2^{w-5h}}+\beta .
$$

Indeed the expected posterior collision is at most $\sum_z\max_x\Pr(X=x,Z=z)$. Apply Cauchy–Schwarz over the states and sum the squares of the joint probabilities, bounded by $\sum_x\Pr(X=x)^2$. Average the first-moment success bound over incident ranks before using the public pass estimate. With $\Pr(G\mid C)>1-2^{-70}$, even 99% conditional success forces $w\ge5h$, namely **30,915 or 33,310 bits**. This concerns the helper answers with delayed information. It is not a bound on the final group key.

## 4. Retain the fields the reader actually uses

The preceding bound depends on which outputs are required. In the exact-command variant remove the correction helper as in the earlier control. Require the following local fields of the [six-reader computation](../reservoir-pairs/README.md#4-six-readers-using-only-pair-material), with no replay of the private word.

| Field at one reader | Bytes retained after projection |
|---|---:|
| XOR of its own five directional contributions | 32 |
| XOR of the five incident row masks | 160 |
| Five separate sets of authentication material | 720 |
| XOR of the five lab masks, when enabled | 160 or 0 |
| Total | 1,072 or 912 |

Let $P$ be the linear map from the five $m$-bit systematic outputs to these fields. Its binary rank $d$ is 8,576 or 7,296. Each moment projection is onto by its distinct Vandermonde columns over the byte field. The directional, row, authentication and optional lab blocks are disjoint. Each sum has at least one free full-rank term and the five authentication outputs stay separate.

**Construction.** Store the five high words $X_H$ of $r=n-m$ bits each and the single value $P(X_L)$ of the five low words. Low bytes can accumulate directly into their fields using public columns as they arrive. Once the public seeds arrive, add $P((T_{d_e}x_{e,H})_e)$ to the saved value. This takes $5r+d$ retained bits at the cut. In this formula $d_e$ denotes a seed, while $d$ is the rank of $P$.

**Optimality for these fields.** The zero seed separates any difference of the low projection. If the high words differ on an edge, varying the common Toeplitz seed sweeps the entire $m$-bit output space for that high difference. To see surjectivity take the first differing high index $j$. In each successive row the bit at $r-1+i-j$ is fresh and all other nonzero terms involve smaller seed indices. Every seed is possible with low challenge 1 by the common continuation construction. The authentication projection of the differing edge is nonzero and cannot cancel with another edge. Some continuation therefore distinguishes the two tuples.

The resulting equivalence classes on unrestricted inputs each have size $2^{5m-d}$. On the screened domain no class is larger. Dividing $L^5$ by that bound gives more than $2^{5r+d-1}$ classes. Thus $5r+d$ bits are necessary as well as sufficient. This counts the whole local interface in the table. Computing only the final 256-bit result or allowing a different interaction order is a separate problem.

## 5. Correction from a shorter retained state

The original late fingerprint prevents this compression even though its value is small. Here is an **alternative research protocol** for a bounded discrepancy model. It changes what is checked outside the guaranteed radius. The existing protocol and wire format are untouched.

### A fixed linear helper

For a binary reference polynomial $x$, take the same 208-bit residue modulo the [existing BCH generator](../rejected-trials/link.py), append $x(\alpha^j)$ for odd $j=33,35,\ldots,53$ in the existing 13-bit field, then append one parity bit. The point $\alpha$ has order 8,191. The result $H(x)$ has $208+11\cdot13+1=352$ bits. The public selector can remain unchanged, with the low 144 challenge bits unused. Keep the reference source screens before releasing the helper. In the conservative analysis the weight remains public coarse information. No receiver-side weight test on the reconstructed candidate is needed in this variant.

**Distance.** Words with equal helpers have a difference vanishing at powers 1 through 32 by the generator. The extra odd evaluations and squaring in characteristic two supply every exponent through 54. A nonzero difference on at most 54 positions would give a zero linear combination of distinct Vandermonde columns, using the first as many powers as positions. This is impossible since both lengths are below 8,191. Equal parity makes the distance at least **56**.

**Reconciliation.** Zero the flagged positions of the received word to get $y$. Retain $H(y)$ and the erasure positions. Compute $H(x)+H(y)=H(x+y)$. Apply the original residue decoder to a zero input with the same erasures and the difference residue. Require a discrepancy $\delta$ with at most $\lfloor(32-s)/2\rfloor$ ones outside the $s$ erasures. Check all 352 difference bits against $H(\delta)$, aborting on failure. By linearity, add the low projection of $\delta$ and XOR its high bits into the saved state. The original word never has to be read again.

Write $f$ for the number of unflagged flips and $c=s+2f$. The following holds for intact helpers and correct erasure locations.

| Cost | Result |
|---|---|
| $c\le32$ | The original residue decoder recovers the true discrepancy. |
| $33\le c\le79$ | Abort. A wrong candidate would differ from the reference in at most $f+s+\lfloor(32-s)/2\rfloor=\lfloor(c+32)/2\rfloor\le55$ positions, contradicting distance 56. The true word is outside the allowed radius. If $s>32$ abort immediately. |
| $c\ge80$ | No general claim. The former random fingerprint's separate accidental-acceptance estimate is lost. |

A fixed linear check is not message authentication. It has a nonzero kernel. The interval above is a sufficient guarantee, with no assertion that 79 is optimal.

### What changes in the privacy argument?

Within the guaranteed radius the local fields equal those of the full reference computation, for every input and seed. The new helper is a fixed function of the reference word with at most $2^{352}$ values. Hence the same partition and collision argument in [reader-meters §3](../reader-meters/README.md#3-privacy-with-overlapping-records) applies under its assumptions. The helper function uses no Toeplitz seed. No statistical independence of the noisy sample and its helper is asserted.

This transfers only the bounds already applicable to the **corrected** layouts. At 494 bits per reader the original count with 608 bytes and 6,400 private bits still has a vacuous bound. Use the 432-byte layout there, or the longer schedule with 608 bytes. The simulated named-byte view is a function of the conceptual full outputs. The reduced reader need not be able to answer arbitrary requests for raw output bytes. Exposure of its internal summary, source replay, new processing leakage, active changes, or selection on error-dependent aborts is outside this argument.

### Stored state and replay

In addition to the §4 state, retain five helpers until exchange. Reader $i$ (numbered 0 through 5) is the noisy endpoint on $i$ links. Allocate 32 positions of 13 bits each on those links, using 8,191 as padding. The serialized length at the cut is

$$
5(n-m)+d+5\cdot352+416i.
$$

This is an upper bound for the modified protocol, including the erasure lists. It excludes public routing, online screen work, temporary arithmetic and any earlier storage for acquisition. A real device must separately account for them and for all accessible records. The bound assumes words from the local source screens have passed before the cut and helper exchange follows it.

[stream.py](stream.py) serializes only these fields, discards the input-side reader objects, forms the public seeds, then restores all six readers. A separate harness keeps the private inputs solely to check the answers. It compares all four layouts and schedules against the original uncompressed local fields. All readers agree on each fixture. For the 6,400-bit, 608-byte case the largest packet is 2,512 bytes versus 4,000 bytes for the five raw inputs, a 37.2% reduction. The gain comes from linearity and changing the check. It applies to both the conventional and prepared receivers.

## 6. Reproduction and remaining question

Use a checkout containing this follow-up to PR #64 with Python 3.10 or later, standard library only. From this directory on Linux run

~~~sh
sh repeat.sh
~~~

The script verifies the local files, runs the checks and compares all seven outputs, including the [three early-choice checks](early-choice.md#6-reproduction-and-limits). [pinned.py](pinned.py) also verifies the upstream modules and data against their digests at commit `4b02b0d8fd4726c3e4caa852bf37b4c3f0e915ca`. Run the scripts individually with `python3 -B` on other systems, with assertions enabled.

| Script | Checks | Record |
|---|---|---|
| [readout.py](readout.py) | Timing inequalities, hybrid profiles and stored threshold crossings | [Readout](readout.txt) |
| [memory.py](memory.py) | Finite field, weights, 99 constructed continuations across both sizes and a two-link exhaustive example | [Memory](memory.txt) |
| [linear_check.py](linear_check.py) | Roots, direct evaluations, 98 corrections and 94 out-of-radius rejections across both lengths | [Correction](linear_check.txt) |
| [stream.py](stream.py) | Serialize, restore, correct and compare six readers on four deterministic fixtures | [Restoration](stream.txt) |

**What would distinguish the hardware?** Start with identical uncertainty about device parameters and give both receivers the same preparation time, input access and observation rules. Compare a learned receiver, a receiver frozen after the same preparation, and a conventional sampler calibrated from the same public pulses. Measure timing errors, working storage, energy and the complete accessible record on held-out devices. The present comparison rules out crediting online gain updates for the modeled effect. It leaves open whether acquiring the prepared parameters, or protecting the observation boundary, costs less with the physical learner.

**Transistor follow-up.** [Does learning buy a better two-port receiver?](../physical-control/README.md) compares the learner, a write path blocked from power-up, two conventional controls and a simplified feedback design. It measures the effect of preparation on firing, replays the outputs at common read times and accounts separately for receiver and supply energy in simulation.

**Background and status.** The memory argument uses the one-way state-counting method also used in [PR #66's replay note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f441834af871f4a8d814c0768dcbd50fabcadfd/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/blocked-pairs/memory.md). See also [Roughgarden on one-way communication](https://theory.stanford.edu/~tim/w15/l/l2.pdf), [the Dartmouth notes on polynomial fingerprints](https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf) and [the BCH bound](https://users.encs.concordia.ca/~msoleyma/ELEC6131/ELEC6131_2021/Lecture%20Notes/LECTURE%207.pdf). These are proposed arguments with finite checks, without independent review, Lean certification or a hardware security claim. Prepared with ChatGPT (OpenAI).
