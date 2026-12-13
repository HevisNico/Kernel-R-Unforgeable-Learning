# Kernel R · An early check and a late extraction

*Follow-up to [What must a reader remember?](README.md) and [One meter per reader](../reader-meters/README.md) · Research proposal for review · 13 December 2026*

**Can a reader keep the smaller state and still check accidental errors with the original polynomial fingerprint?** Yes, if it can learn the evaluation point before it finishes reading its private word. The extraction seed can still arrive after the observation window closes. The two choices can use the same public record without an extra random source or additional trial blocks.

The construction below makes **one public point shared across 15 links** from early rejected trials. Each link reserves exactly 144 bits of freedom in its own six donor records for that point. The remaining choices and later rejections supply its extraction seed. A reader's meter may see the early point. The effect of that point on subsequent faults needs a separate bound.

| Blocks per link | Point ready after block | Output per link | Five raw words | Largest retained state | Conditional distance with 494 meter bits per reader |
|---:|---:|---:|---:|---:|---|
| 20,480 | 3,584 | 608 bytes | 32,000 bits | 20,096 bits | Bound is vacuous |
| 20,480 | 3,584 | 432 bytes | 32,000 bits | 25,856 bits | Below $2^{-684}$ |
| 22,528 | 4,096 | 608 bytes | 34,560 bits | 22,656 bits | Below $2^{-219}$ |
| 22,528 | 4,096 | 432 bytes | 34,560 bits | 28,416 bits | At most the 608-byte bound |

The distance concerns a uniform 256-bit result with the actual allowed public view, under the source, locality and in-radius assumptions in §4. It does not measure error detection or computational work. The **37.2%** reduction in the first row compares retained state at the cut with five raw words. That row needs a smaller observation budget for this privacy proof, for example 330 bits per reader for distance below $2^{-144}$. The third row retains the separate lab check, fits the 494-bit observation model and saves **34.4%** of raw storage.

## 1. Why the order of information matters

In the [late-choice model](README.md#3-five-late-questions-can-cost-five-entire-words), even a 144-bit fingerprint can require remembering a whole word. Moving the evaluation point earlier changes that model. The late extraction still uses the [projected local fields](README.md#4-retain-the-fields-the-reader-actually-uses).

A related obstruction applies to **any deterministic summary made before all random choices** if the goal is to certify the actual discrepancy. Fix five central weights, no erasures, no other accessible copy of the reference and the same public continuation support for every input. Suppose the decoder must accept with discrepancy zero on identical data for every continuation. On unequal data it must have some positive chance of either rejecting or reporting a nonzero discrepancy. If reference tuples $x\ne x'$ have the same summary, present the other side with $x$ in both runs. The decoder sees the identical case for every continuation, including when the reference is $x'$. This contradicts the second requirement. The [central-weight count](memory.py) therefore still forces 31,967 or 34,527 bits. This observation requires the discrepancy test, and says nothing about protocols needing only the final shared value.

The present protocol assumes synchronized blocks and a public scheduler. It can buffer the first $W$ blocks' matched bits, then compute the check on that buffer and continue incrementally. The cut is after acquisition and reference screening, before helpers and the later extraction choices. The scheduler processes public sums only. The source must retain its stipulated law when the early point is announced. In particular a public feedback path into future command generation would need justification.

## 2. Split the ranks without reusing a random coordinate

Let $B$ be the number of blocks and $W$ the prefix length in the table. On each edge separately [encode](../reader-meters/README.md#2-getting-enough-public-choices-from-six-links) the first $W$ and remaining $B-W$ public sums. Restart the anchor rule at the boundary, even inside a rejection run. Keep both frames. Write $a_f,A_f$ for the prefix rank and radix, and $b_f,B_f$ for the suffix rank and radix, starting at rank zero. The first $n$ matches in the **whole** record supply the private signs. No match is discarded at the split.

For each target edge $e$ let $D_e$ be the six edges on the four other vertices. Put $k=n+143$. Require the following capacities on all targets, testing each as soon as the needed frames are available.

$$
\prod_{f\in D_e} A_f \ge 2^{376},
\qquad \prod_{f\in D_e} A_f B_f \ge 2^{k+160+198}.
$$

### From prefixes to a single public point

1. Write $[0,A_f)$ as consecutive intervals of decreasing power-of-two sizes given by the binary expansion of $A_f$. Retain the selected length exponent $L_f$ and the offset $z_f$ in that interval. Given the interval, a uniform rank has $L_f$ fair offset bits. This is the binary partition used in Elias's scheme.
2. On each donor pool require $\sum_f(\lfloor\log_2 A_f\rfloor-L_f)\le192$. The floor sum is at least $376-5$. Thus there are at least 179 offset bits. Even after leaving up to seven incomplete bits per edge, the pool contains at least 18 full bytes. Seventeen full bytes and six partial ones could hold at most 178 bits.
3. For each of the 15 edges use its low bytes first. If there are at least 18 bytes, its contribution is the first 18 bytes. Otherwise let $i=0,\ldots,14$ be the edge's lexicographic index. Multiply byte $j$ starting at zero by the column $(1,t,\ldots,t^{17})$ for byte field element $t=17i+j$, and sum the columns weighted by these bytes. An empty fragment contributes zero. There are at most $15\cdot17=255$ distinct short-fragment columns, in the [existing byte field](../reservoir-pairs/six.py).
4. XOR all 15 contributions. Interpret the 18 bytes in little-endian order as one point $u$ in the [existing 144-bit field](../rejected-trials/link.py). Only $u$ has to reach every reader now. The scheduler can withhold the remaining ranks from the reader logic.

### Which bits can still be used?

Fix one target, all non-donor ranks and all prefix intervals. If any donor has a full 18-byte contribution, select the identity block of the first such donor. Otherwise select the first 18 available donor bytes in edge order. Their distinct Vandermonde columns are invertible. Call the selected bytes the pivots.

Let $w_e$ concatenate all other donor offset bits, including tails of partial bytes, in edge order with the first bit least significant. Its width is $j_e=\sum_{f\in D_e} L_f-144$. The map

$$
(z_f)_{f\in D_e}\longleftrightarrow (u,w_e)
$$

is a bijection. Given $u,w_e$, subtract all known contributions and solve the invertible 18-column system for the missing bytes. Thus under uniform donor ranks $w_e$ is uniform even given the common $u$ and the intervals. This is a separate bijection for each target. There is no claim of independence among targets.

### At the end of acquisition

Combine the suffix ranks on $D_e$ in the usual mixed-radix order as $v_e$ of radix $T_e=\prod B_f$. Form

$$
R_e=v_e+T_e w_e,\qquad S_e=T_e 2^{j_e}.
$$

Rounding the six prefix logarithms down loses less than six bits. The interval screen loses at most 192 more. After reserving 144 bits, $S_e\ge2^{n-1+160}$. Abort on the incomplete last interval of size less than $2^{n-1}$. Otherwise take $d_e=R_e\bmod 2^{n-1}$. Check periods 1 through 64 on the concatenation $u+2^{144}d_e$, as before. On complete intervals the pair $(u,d_e)$ has equal multiplicity under the uniform donor law **before** the period and other targets' checks. This joint count is essential. Two uniform marginal choices could still be copies of one another.

## 3. Check what was corrected

Use the original 208-bit binary residue and 144-bit polynomial evaluation at $u$ as one linear map $H_u$. Each endpoint accumulates $H_u$ while reading, along with the high bits and the joint low projection of [the compressed reader](README.md#5-correction-from-a-shorter-retained-state). The reference uses the original weight and period screens. Public coarse weights remain charged as before.

Write $x$ for the reference and $y$ for the other word with erasures set to zero. Send $H_u(x)$. The receiver has $H_u(y)$ and the erasure positions. It decodes the residue of $x+y$ on a zero input with the same erasures, obtaining a proposed discrepancy $\delta$. Require the usual radius on $\delta$ and $H_u(\delta)=H_u(x)+H_u(y)$. On success apply the low projection of $\delta$ and XOR its high bits into the saved state. Use $d_e$ only for the final systematic map.

For $s$ erasures and $f$ unflagged flips with $s+2f\le32$, the residue decoder uniquely recovers $x+y$. This gives exactly the local fields obtained by applying the uncompressed computation to $x$ with the **new** seeds. The receiver does not repeat raw weight or period checks on a candidate it no longer holds. Beyond the radius this version uses the probabilistic comparison below. The deterministic rejection interval 33–79 belongs to the [separate fixed check](README.md#a-fixed-linear-helper).

The reader at vertex $i$ stores $5(n-m)+d+5\cdot352+416i$ bits at the cut, with $m$ the output bit length and $d=8576$ or $7296$ the rank of the local projection. The common point, tables and ranks are public. Before the point arrives at most $5W$ private matched bits need buffering, plus erasure records and screen state. None of these counts is a peak RAM, energy or latency measurement. The early synchronization cost could matter in hardware.

## 4. What the bounds require

### The source and observation boundary

Use the [reader-meter assumptions](../reader-meters/README.md#1-what-a-meter-can-see) with the two frames per edge. Fix coarse information $C$ including both frames, private screens, weights and the two capacity tests, **before** choosing the dyadic intervals. A rank $V_f$ now means the pair $(a_f,b_f)$. Write $N_e$ for all edges outside $D_e$. At fixed $A_e=(C,X_{-e},V_{N_e})$ require

- independence of $X_e$ and $V_{D_e}$, with collision probability of $X_e$ at most $2^{-h}$,
- for the donor distribution $P$ relative to the uniform product $U$, $\mathbb E_U[(P/U)^2]\le2^b$.

The [independent-edge sufficient conditions](../reader-meters/README.md#4-sufficient-source-conditions-and-correction) still work if they hold for the **split** groups. Private transpositions have ratio at most 1.30 and whole-symbol exchanges within one part and context have ratio at most 1.03, with the same full-support condition. The private weight slice is unchanged. For the six donors the exposure count for the two parts still sums to at most $6B/4$ by charging sites within each part. Hence $(h,b)$ remain $(6183,10)$ or $(6662,11)$. The rank law need not satisfy the likelihood bound separately in every dyadic interval.

Each meter can depend on the public point and interval lengths as well as coarse data, its five local words and its local ranks. The same alphabet bound must hold with those public arguments fixed. A meter that also sees the remote residual digits or later seeds while selecting its record is outside the proof. Public postprocessing of the finished records is allowed. All messages are intact and readers are honest.

### Public checks after fixing the frames

For a uniform rank of radix $A$, put $J=\lfloor\log_2 A\rfloor-L$. There is at most one interval for each exponent, so $\Pr(J=j)\le2^{-j}$. For six uniform donor ranks a union over loss vectors gives

$$
\Pr\left(\sum J_f\ge193\right)
\le\sum_{j\ge193}\binom{j+5}{5}2^{-j}<2^{-160}.
$$

Bound the series by its first term divided by one minus the largest successive ratio, $199/388$. The incomplete interval costs less than $2^{-160}$ and the excluded periods cost at most $2^{65-k}$. For $G$ the joint public success event, Cauchy–Schwarz and a union bound give

$$
\Pr(G\mid C)\ge p_* =
1-15\sqrt{2^b(2\cdot2^{-160}+2^{65-k})}>1-2^{-70}.
$$

All of these estimates count failure before conditioning on $G$. No target has to stay uniform after the other fourteen tests.

### Privacy inside the correction radius

For a fixed target, condition on $A_e$. Under the auxiliary uniform donor law, fix the interval labels and $u$ inside each passing pool. As the remaining donor digits vary, the two endpoint meters and $H_u(X_e)$ define a **fixed** partition of $X_e$ with at most $2^{\ell_i+\ell_j+352}$ labels. The other meters, helpers and outputs are computable from the fixed information and donor ranks. Section 2 gives the uniform seed count on complete intervals. The [systematic Toeplitz collision calculation](../reader-meters/README.md#3-privacy-with-overlapping-records) therefore applies to this partition.

In detail, if $\Delta_e$ denotes the variation distance of the one-output replacement at fixed ranks, then

$$
\mathbb E_U[\mathbf1_{\rm usable(e)}\Delta_e^2]
\le\tfrac14 2^{m+352+\ell_i+\ell_j-h}.
$$

Here usable means the loss test and a complete interval for this target. Average over $u$ and the intervals under $U$ **before** multiplying by $P/U$. Cauchy–Schwarz bounds the actual first moment with $\mathbf1_G$ by $\tfrac12 2^{(m+352+\ell_i+\ell_j+b-h)/2}$. Replacing the 15 outputs one at a time and using the same private spanning tree and named-byte exposure rule gives

$$
d_{\rm TV}((Q,V),U_{256}\otimes\operatorname{Law}(V))
\le p_*^{-1}\sum_{ij}2^{(m+352+\ell_i+\ell_j+b-h)/2}.
$$

$Q$ is the shared result and $V$ the allowed view, conditional on $C,G$. As in the original result, fully exposed output edges must leave a connected private graph. On each remaining output block at most 16 named bytes may be exposed adaptively. In the 432-byte layout there is no lab message. The proof assumes discrepancies **always** lie inside the correction radius. It gives no privacy conclusion for selecting sessions according to error-dependent outcomes.

### Accidental acceptance and feedback

This calculation concerns a different question outside the guaranteed radius. At fixed $A_e,X_e$ and independent noise coins, assume all possible wrong candidate words $y+\delta$ as donor ranks vary belong to a set of at most $M$ words selected independently of the donor ranks. The actual choice among them may depend on the point. For example, if the only influence of the donor ranks on the noisy data and erasure locations is a signal with at most $M$ values, the residue decoder gives such a list. A meter alphabet bound by itself says nothing about this feedback.

Each wrong candidate gives a nonzero difference polynomial of degree at most $D=\lfloor(n-1)/144\rfloor$ (44 or 47). Among uniform donor ranks on passing intervals at most $MD$ point values can admit a wrong candidate. Integrate over those intervals, drop the other checks and apply the likelihood bound as above. Conditional on $C,G$, the probability of **any** accidental acceptance on 15 links is bounded by

$$
\frac{15}{p_*}\sqrt{MD\,2^{b-144}}
\quad\text{or, for uniform donor ranks,}\quad
\frac{15MD}{p_*2^{144}}.
$$

| Maximum candidate count per edge | General bound below | Uniform ranks below |
|---:|---:|---:|
| 1 | $2^{-59}$ | $2^{-134}$ |
| 2 | $2^{-59}$ | $2^{-133}$ |
| 256 | $2^{-55}$ | $2^{-126}$ |
| 65,536 | $2^{-51}$ | $2^{-118}$ |

The first row recovers the [earlier numerical guarantee](../reader-meters/README.md#4-sufficient-source-conditions-and-correction). Its engineering assumption is more demanding here because the point arrives while acquisition continues. With unrestricted feedback a root count for a fixed polynomial is insufficient. Even over a byte field a list of $M$ linear polynomials $X+c$ with distinct constants has $M$ possible roots. The proof neither authenticates a message nor bounds faults designed after seeing the point.

## 5. Will the two pools fill on time?

This availability argument is specific to the [asymmetric test law](../reader-meters/README.md#5-does-the-six-link-pool-fill). On every edge the lower tape starts at mean $1/4$ and copies with probability $1/64$, otherwise refreshing at that mean. The upper tape is fresh at mean $3/4$. The tapes and edges are independent. Splitting a run fixes extra anchors. The first and last letters in each part are fixed when the private choices and frames are fixed, including the transition across the cut. Permuting same-context symbols within a part preserves the Markov path product. Ranks are therefore uniform on the product of both parts' type classes conditional on the private choices and frames.

We need two lower tails, for the prefix alone and for the product of prefix and suffix capacities. Treat $a=1$ or $2$ parts on six donors. Let $M$ in this section denote the number of movable **sites**, and $c$ the log-capacity threshold. We bound both the number of sites and the number of arrangements in one expectation.

### Count the histograms

Fix masks, anchors and all exterior letters before histograms. There are $24a$ singleton groups and $24a$ ordered-pair groups, including empty groups. A group with $s$ symbols has $s+1$ possible singleton histograms or $(s+1)(s+2)(s+3)/6$ possible pair histograms. If $S$ singleton positions and $P$ pairs are used then $S+2P=M$. The $96a$ numerator factors have sum $S+3P+168a\le 3M/2+168a$. By arithmetic–geometric mean the number of histogram vectors is at most

$$
H_a(M)=6^{-24a}\left(\frac{M+112a}{64a}\right)^{96a}.
$$

Each vector with insufficient capacity represents fewer than $2^c$ movable strings. As in the unsplit law, given all other letters, the probability of either possible rejection at a movable site is at least $q=12/125$. For a lower-tape neighbor pair $i,j$, the odds of label 2 against 0 are $f_{i1} f_{1j}/(9 f_{i0} f_{0j})$, with $f$ the transition factors in the earlier availability proof. Averaging gives the same bounds given any prefix of movable letters. For any positive integer $r$ put $z=q^{1+1/r}+(1-q)^{1+1/r}$. Successive conditioning gives $\sum_x\pi(x)^{1+1/r}\le z^M$ for the conditional movable-string law $\pi$. Hölder's inequality bounds the conditional shortage probability by

$$
\left(2^c H_a(M) z^{rM}\right)^{1/(r+1)}.
$$

### Integrate over the mask

Choose $0<t<1$ and bound $H_a(j)(z^r/t^{r+1})^j < 2^E$ for all counts $j$. Consecutive ratios decrease, so checking the peak suffices. The resulting unconditional bound is $2^{(c+E)/(r+1)}\mathbb E[t^M]$.

Every next rejection has probability at least $p=317/512$ given the history. Couple to an independent Bernoulli rejection submask. The run contribution $\max(0,\lfloor2(L-1)/3\rfloor)$ is nondecreasing and superadditive. Removing extra rejections and restarting the submask every 512 blocks can only decrease the site count. The split is a segment boundary in both schedules.

For one segment start with $(1,0,0,0)$ and apply

$$
(a_0,b_0,c_0,d_0)\longmapsto
((1-p)(a_0+b_0+c_0+d_0),\,p(a_0+td_0),\,pb_0,\,ptc_0)
$$

512 times. The four coordinates track an empty run and positive lengths congruent to 1, 2 and 0 modulo 3. If $F$ is the sum of the terminal coordinates and $L$ the tested length per donor, then $\mathbb E[t^M]\le F^{6L/512}$. [Integer checks](early_bounds.py) round roots, ratios and $F$ upwards.

| Length $L$ | Parts | $c$ | $r$ | $t$ | $E$ | Shortage below |
|---:|---:|---:|---:|---:|---:|---:|
| 3,584 | 1 | 376 | 2 | 0.9324 | 372 | $2^{-149}$ |
| 4,096 | 1 | 376 | 2 | 0.9315 | 389 | $2^{-206}$ |
| 20,480 | 2 | 6,901 | 6 | 0.9615 | 1,036 | $2^{-167}$ |
| 22,528 | 2 | 7,413 | 6 | 0.9614 | 1,061 | $2^{-224}$ |

Sum the appropriate two rows, dyadic loss, incomplete interval and period failure over all 15 targets. Add the previous match, private-weight and private-period bounds. For the long schedule the same binomial lower tail at 2,815 of 6,911 with probability $63/127$ gives a bound below $2^{-158}$ per weight tail by direct integer comparison. Total **source-only** abort probability stays below $2^{-141}$ on the short schedule and $2^{-152}$ on the long one. Hardware faults, communication failures and timings are outside this calculation.

## 6. Reproduction and limits

Run `sh repeat.sh` from this directory. The following three checks supplement the original four.

| Check | What it covers | Output |
|---|---|---|
| [early.py](early.py) | All ranks for sizes 1–256, 75 pivot layouts, residual bits, a toy joint distribution and rejection controls | [Selector](early.txt) |
| [early_bounds.py](early_bounds.py) | Integer probability comparisons, privacy and feedback budgets | [Bounds](early_bounds.txt) |
| [early_stream.py](early_stream.py) | Transition counts across the split, column checks, all 17 boundary shapes, out-of-radius controls and six restored readers in each of four fixtures | [Restoration](early_stream.txt) |

The deterministic harness supplies the same synthetic commands as the earlier comparison. Only the prefix records reach the point selector. It serializes the readers before computing any extraction seed, then compares restored local fields against a separate computation with full inputs. The 60 helper comparisons use the existing residue and polynomial routines. The fixtures test identities, not the numerical probabilities of rare events.

**The next physical test** is to repeat identical labelled input traces while varying the point delivered to the check logic. Compare raw samples, erasure flags and the complete accessible meter record in the learned, frozen and conventional readers, including the transition at block $W$. A reproducible change in the error pattern caused by the point, with other inputs and noise held fixed, would invalidate the simplest fixed-error justification. An absence of observed changes alone cannot prove isolation.

For background on binary partitions of finite-memory type classes see [Seroussi and Weinberger](https://arxiv.org/abs/1412.2192). The joint early/late construction and probability calculations here are proposed arguments, without independent review, Lean certification or a hardware security claim. Prepared with ChatGPT (OpenAI).
