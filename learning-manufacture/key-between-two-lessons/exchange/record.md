# Can the receiver retain memory throughout acquisition?

[Physical comparisons](README.md) · [Length calculations](budget.py) · [Small exact checks](posterior.py)

Yes, under a condition on the **complete external record**. A change to one arrival may affect every later measurement. Nothing requires the analogue state to reset between calls. This changes the hypothesis in [the earlier construction](../one-sample/visible.md#2-a-channel-that-may-depend-on-the-orientation) and requires an independent seed after acquisition.

The argument below gives a target for a physical experiment. The short deterministic traces in this directory do not establish it.

## 1. Protocol and observation model

Use two honest readers with independent tapes of $n$ independent binary draws, each with a constant unknown bias. All messages and split flags must be correct. The observer is passive and classical.

1. In its fixed weight class each reader partitions the ranks in decreasing powers of two as in [the public-count experiment](../one-sample/visible.md#3-variable-local-lengths-and-exact-availability). Each announces its block length in bits. Conditional on weights and lengths $a,b$, the two offsets are independent uniform strings.
2. Use $r=1024$, $m=256$ and a cap $c$. Schedule $k$ calls, where
   $$k=\max(0,\min(c,a,b,\lfloor(a+b-r+1)/2\rfloor)).$$
   Abort if $k<r$. Each side sends its first $k$ binary choices. A joint receiver announces whether the two times differ. Grant the observer even the exact arrival count at each time. Abort if fewer than $r$ positions split.
3. At the first $r$ splits, reader A takes its own bits and B complements its own. Write $X$ for their common string. Conditional on success, weights, lengths, all counts and even the unused orientations among the scheduled calls, $X$ is uniform. At a split the two assignments had equal probability. The reserve below uses disjoint positions.
4. Close the acquisition record. Only then release $r-1$ reserved bits as a public seed $D$. Take the first $\min(a-k,r-1)$ unused suffix bits from A and the balance from B. Each computes $K=[I_m\mid T_D]X$ using the [systematic Toeplitz map](../rejected-trials/link.py).

Let $Y$ include the initial public data and the entire additional record available before seed release. This may include a time series and persistent state. Require $D$ uniform and independent of $(X,Y)$ on success. This requires isolation of the reserve, including during preparation. The measurement procedure must not depend on these bits. After release allow up to six adaptive queries of individual coordinates of $X$ and ordinary public processing. The observer has no other access to private data or their computation.

All claims below condition on success. The distance compares $(K,V)$ with $(U_m,V)$ for an independent uniform word and the **actual** view $V$, including $Y,D$, the queries and answers. It averages over views. The source of secrecy is the private randomness and access boundary.

## 2. A condition on a single exchange over the whole run

Let $P_x$ denote the law of $Y$ at $X=x$, and let $x^{(i)}$ reverse coordinate $i$. Use densities $p_x$ against any common dominating measure. A finite sum of the laws suffices. Define

$$
\eta=\frac{1}{r2^r}\sum_{x,i}\int (p_x(y)-4p_{x^{(i)}}(y))_+\,dy.
$$

This averages **directed** comparisons, including both directions. The positive part is the excess probability beyond a factor of four. It uses the law of the whole record, including later effects, without conditioning on a hidden state at each tick. The expression is related to [approximate differential privacy](https://proceedings.mlr.press/v80/balle18a.html).

**Claim.** For $t$ distinct individual queries the distance is at most

$$
\frac{2r\eta}{5}+
\frac12\sqrt{2^{m+t}\binom rt (17/25)^r}.
$$

With $r=1024$, $m=256$, $t=6$ and $\eta\le2^{-140}$ this is below $2^{-129}$. It also covers fewer queries by padding. The first term is at most $2^{-129}/5$ and the second is below $3\cdot 2^{-129}/4$.

### Clip the conditional bit probabilities

At a fixed record $y$, write the posterior of $X$ as a binary probability tree. At every prefix replace the conditional probability of a one by its nearest value in $[1/5,4/5]$. Use $1/2$ at a prefix with no original mass. Call the changed law $Q$, retaining the original $Y$ marginal.

At a prefix with joint child densities $u,v$ for that record, the original prefix density times the change in conditional probability equals

$$
\frac{(u-4v)_+ + (v-4u)_+}{5}.
$$

Each child density sums $2^{-r}p_x(y)$ over suffixes. Pair the same suffix across the two children. Subadditivity of positive part bounds the displayed expression by the corresponding directed exchange terms divided by five. Replace levels from the last toward the first, so each prefix still has its original mass when priced. The remaining descendants form a common probability kernel for that replacement. Summing and integrating gives $\Delta(P_{X,Y},Q_{X,Y})\le r\eta/5$.

For $q_x=Q(X=x\mid Y=y)$, at each node the sum of squared child probabilities relative to the parent is at most $(4/5)^2+(1/5)^2=17/25$. Hence $\sum_x q_x^2\le(17/25)^r$ for each $y$. This is a calculation with a comparison distribution. The readers never see or compute this tree.

### Account for queries selected after seeing the seed

For distinct inputs the systematic maps $F_d$ have collision probability at most $2^{-m}$ over the independent seed. A difference only in the low part never collides. For a nonzero high part, each successive row of the Toeplitz product has a fresh diagonal bit at an extreme nonzero coordinate. See also the [hashing argument](../one-sample/errors.md#1-common-correction-and-extraction) and [generalized privacy amplification](https://crypto.ethz.ch/publications/files/BBCM95.pdf).

Fix $y$ and the observer's private coins. For any restriction $L$ fixing $t$ coordinates, let
$$
B_{L,d,z}=\sum_{x\in L}q_x(\mathbf1[F_d(x)=z]-2^{-m}).
$$
Expanding the square and using the collision inequality gives
$\mathbb E_d\sum_z B_{L,d,z}^2\le\sum_{x\in L}q_x^2$ for a fixed $L$.

The observer's tree for a given seed has at most $2^t$ leaves, each such a restriction. The leaves can depend on the seed. Apply Cauchy–Schwarz over leaves and keys, then average the square over seeds. **Before** using the fixed-restriction bound, enlarge the nonnegative sum of squares to all subsets of $t$ positions and all their assignments. Each $x$ belongs to exactly $\binom rt$ of these restrictions. This gives the square-root term above under $Q$. Returning to the original law costs at most $r\eta/5$ for the real experiment and the same for the ideal one with its view restored. This proves the claim.

**Why the seed timing matters.** If the seed is available during measurement, a hypothetical record could report the first output bit with probability $4/5$ and its complement otherwise. Every directed ratio is at most four, even including the seed in the record. Yet that bit with the record has distance $3/10$ from an independent fair bit. This example violates the independence required in step 4.

## 3. One sufficient Gaussian model

Fix the public context independent of $X$. Suppose the entire additional record equals a deterministic vector $f(x)$ plus independent centered Gaussian noise of common positive definite covariance $\Sigma$. Allow any internal memory in $f$. A sufficient condition at all contexts and exchanges is

$$
d=\|\Sigma^{-1/2}(f(x)-f(x^{(i)}))\|_2\le 0.1.
$$

Under the first law the log density ratio is Gaussian with mean $d^2/2$ and standard deviation $d$ by expanding the two squares, as in [Balle and Wang, Lemma 3](https://proceedings.mlr.press/v80/balle18a/balle18a.pdf). For $d=0$ the excess is zero. Otherwise the directed excess is at most the probability that this log ratio exceeds $\ln 4$. Its standardized threshold exceeds 13.75. Integrating the normal density with the extra factor $z/13.75$ above this point bounds the tail by
$\exp(-13.75^2/2)/(13.75\sqrt{2\pi})<2^{-140}$.
Averaging over context preserves the bound.

For independent equal-variance current samples this sufficient inequality asks for a per-sample standard deviation at least ten times the **Euclidean norm of the entire change vector**. Correlated observations require the full covariance. A single peak, a mean energy, a nominal instrument floor or the distance on one short trace cannot verify this hypothesis. The comparison is conditional on the specified output and noise model. No claim is made that a physical observer is restricted to that model.

## 4. Paying for the late seed

At either benchmark bias 1/4 or 3/4 the local length distribution is
$$
g_j=4^{-n}\sum_{w=0}^n 3^{n-w}2^j\mathbf1[\text{bit }j\text{ of }\binom nw\text{ is set}].
$$
Reversing the weight index covers bias 3/4. Let $C(a,b)$ be the call budget of step 2 without a cap. Exactly $k$ calls can be afforded whenever both lengths reach $k$ and their sum reaches $2k+r-1$. The position of the $r$th split gives

$$
\Pr(\text{success})=\sum_{k=r}^{c}2^{-k}\binom{k-1}{r-1}
\sum_{C(a,b)\ge k}g_a g_b .
$$

[budget.py](budget.py) rounds each nonnegative term of each length probability down to a multiple of $2^{-192}$. The resulting product distribution has missing mass $1-(\sum_j \widehat g_j)^2$. Count this mass once as all successes and once as all failures. The two abort bounds differ by less than $2^{-165}$ in the three checks below. Logs are for display only.

| Draws each | Call cap | Negative log base two of abort probability |
|---:|---:|---:|
| 4,142 | 4,142 | 127.965379 |
| 4,143 | 2,734 | 127.983018 |
| 4,143 | 2,735 | 128.021544 |

This proves the threshold for **separate local extraction of conditionally fair strings followed by this split and reserve rule**. In each weight class the number of ranks assigned to lengths at least $j$ must be a multiple of $2^j$. The descending blocks attain the largest such multiple at every $j$ simultaneously. This maximizes both independent length distributions in stochastic order, and capacity is monotone in both. Shorter tapes could ignore extra draws. With an independent external seed the [earlier 3,639-draw acquisition](../one-sample/visible.md) also works here using that seed in place of its original split-mask seed.

These are proposed proofs for review. The examples have no active security, authentication, error correction or physical entropy certification. The arguments have not been formalized in Lean.
