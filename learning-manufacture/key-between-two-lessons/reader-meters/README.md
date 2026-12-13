# Kernel R · One meter per reader

*13 December 2026 · Proposed information-theoretic argument and reproducible checks for review*

**Can one meter follow all five links at a reader?** Yes, under the locality and source conditions below. To extract on link AB, form its public seed from the six links among C, D, E and F. Neither meter that sees AB can adapt its observation to those six ranks. Each meter may combine its five local histories in arbitrary ways. We charge the full record of both meters.

This continues [PR #64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/64) at [889db1e](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/README.md). The [earlier proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/staggered-contact/README.md#5-a-meter-bound-that-uses-no-gaussian-noise) uses a separate observation per link and takes its seed from the other fourteen. Meter records here can overlap and remain statistically dependent even after fixing all ranks. The proof replaces one output at a time while temporarily revealing the other fourteen **input** words.

### Which configuration fits?

The output of each link supplies material for the same 256-bit result shared by six honest readers. The table bounds the total variation distance between that result with the allowed public view and an independent uniform 256-bit word with the **actual** view, conditional on the specified screens. The bit budget per reader bounds the log of the number of possible complete meter records.

| Scheduled blocks per link | Retained bits | Link output | Correction | Separate lab check | Bits per reader | Distance below |
|---:|---:|---:|---|---|---:|---:|
| 20,480 | 6,400 | 608 bytes | Yes | Yes | 330 | $2^{-144}$ |
| 20,480 | 6,400 | 608 bytes | Exact commands | Yes | 494 | $2^{-156}$ |
| 20,480 | 6,400 | 432 bytes | Yes | Omitted | 494 | $2^{-684}$ |
| 22,528 | 6,912 | 608 bytes | Yes | Yes | 494 | $2^{-219}$ |
| 22,528 | 6,912 | 608 bytes | Yes | Yes | 539 | $2^{-174}$ |

**Practical choice for a new simulation.** Use 432 bytes to keep the original schedule and noisy correction. Use the longer schedule if the separate masked comparison must remain. With 6,400 input bits, 608 output bytes, correction and two 494-bit meters, this proof gives a vacuous bound. That says nothing about necessity. A distance exponent measures statistical approximation. It does not increase the length of the shared result or describe computational security.

The [supply-port note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/supply-port/README.md#3-count-the-record-of-an-entire-session) gives a useful scale. A monotone code with at most 13 unit increases in $10^8$ ticks followed by 7 unit decreases in $2\cdot10^8$ ticks has at most

$$
\binom{10^8+13}{13}\binom{2\cdot10^8+7}{7}<2^{494}
$$

possible records, including the transition dates. With 8 and 5 changes the ceiling is 329 bits. Revealing individual flag identities in the 13 and 7 case costs at most 539 bits under the one-change rule. These are counts of digital records. They give no evidence that one physical supply can serve five links, that a longer run fits a given clock, or that a meter is the only observable.

## 1. What a meter can see

Each edge $e$ of the complete graph on six readers supplies a private $n$-bit word $X_e$ and a public rank $V_e$ in $[0,T_e)$. A block has two binary commands $a,b$. The public first sum is $1+a-b$. A match gives sum 1 and sign $a=b$. Use the first $n$ matches. The other sums, 0 and 2, are public rejections. Section 2 gives a reversible representation of the public record by a frame and a rank.

Fix the coarse information $C$ before public rank truncation. This includes all masks and frames, unused choices, private weights, the outcomes of the private screens, capacity checks and the public schedule. Include common environment variables and independent observation coins if needed. The assumptions below must hold after this conditioning. Keep all ranks visible to the outside observer.

- Each reader’s meter produces one record from $C$ and the raw words and ranks on **its five incident edges**. It may keep memory and combine simultaneous observations. At fixed $C$ and local ranks, its alphabet over all possible local words has size at most $2^{\ell_i}$ for reader $i$. Randomised channels are allowed by fixing their independent coins. Arbitrary public postprocessing of the resulting records is allowed.
- The recording rule cannot use remote ranks, remote private inputs, the later challenge or extraction outputs. A common supply reading all fifteen edges, selection of what to record after hearing the seeds, or an extra path through controller state needs a separate analysis. A bounded record by itself is insufficient. A channel that may output the first bit of the final result gives distance at least $1/2$.
- Public sums and acquisition messages arrive intact. Readers are honest. Either both retain the exact commands locally or all discrepancies are within the stated correction radius. These conditions must be guaranteed in the model. Conditioning afterwards on an arbitrary successful subset could bias both words and ranks.
- Use the [positional exposure rule](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md#4-six-readers-using-only-pair-material) after extraction. Fully disclosed **output** edges must leave the private graph connected. In each remaining output block at most 16 named byte positions may be exposed adaptively. No endpoint compromise, additional raw-word exposure, reuse or post-release leakage is covered.

For $e=ij$, let $D_e$ be the six edges with neither endpoint in $\{i,j\}$ and $N_e$ its nine-edge complement, including $e$. For the proof only, fix

$$
A_e=(C,X_{-e}, V_{N_e}).
$$

Here $X_{-e}$ means every input word except $X_e$. We need the following at each attainable $A_e$ before public screening.

1. $X_e$ and $V_{D_e}$ are independent conditional on $A_e$. The conditional collision probability of $X_e$ is at most $2^{-h}$.
2. Write $P$ for the conditional distribution of $V_{D_e}$ and $U$ for the uniform product on those six rank ranges. Require $\mathbb E_U[(P/U)^2]\le 2^b$.

Section 4 derives these hypotheses from independent links with exchange bounds. The abstract conditions show exactly where dependence matters. A marginal entropy estimate before disclosing the other input words is insufficient.

## 2. Getting enough public choices from six links

The [earlier selector](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejection-order/README.md#4-recovering-a-public-seed-with-one-step-of-memory) uses odd internal sites of triples of rejections. On the original deterministic asymmetric fixture, restricting that selector to six disjoint donors per target leaves 4 of 15 pools below the 6,703-bit threshold. The original fourteen-donor run uses different pools.

Use consecutive pairs as well as singletons. Work independently on each link.

1. In a maximal run of rejections of length $L$, fix the first label as an anchor. While at least three positions remain **after** it, take the next two labels as one ordered symbol and fix the following label as a new anchor. If two positions remain, take the next label alone and fix the last one. Any last unassigned position is also fixed. A run contributes $\lfloor 2(L-1)/3\rfloor$ movable sites.
2. Group symbols by width and the ordered labels of the left and right anchors. There are four singleton groups and four pair groups. The frame records the mask, all anchors and each group's symbol histogram. The mask alone determines the boundaries.
3. For each group rank its string lexicographically among permutations of the multiset. The radix is $s!/\prod_a s_a!$ for counts $s_a$ summing to $s$. In a pair the earlier label supplies the low bit, using $0\mapsto0,\ 2\mapsto1$. Combine group digits in ascending context order, first digit least significant, to obtain $V_e,T_e$. [pools.py](pools.py) implements both directions.
4. For target $e$ combine the six ranks in $D_e$ in lexicographic edge order by the same mixed-radix rule. Call the result $v$ and its range size $T$. Use $k=n+143$. Require $T\ge2^{k+160}$, discard the incomplete final interval by aborting if $v\ge 2^k\lfloor T/2^k\rfloor$, and set $s=v\bmod 2^k$. The low 144 bits give challenge $u$, the remaining $n-1$ bits give seed $d$. Reject periods 1 through 64 in the entire $k$-bit string. If any target fails, abort.

**Why permutation works.** In a homogeneous first-order Markov law on the four command pairs, a block between anchors $l,r$ contributes the product of path transitions from $l$ through its symbol to $r$. Consecutive pieces may share an anchor but never share a transition. Permuting ordered symbols within a group preserves this product over the group. It leaves every match, the first letter and all other factors unchanged. Conditional on the frame and **any fixed private signs** of positive mass, ranks are therefore uniform. No parameter of the chain enters the selector. Known nonuniformity can instead be charged as in Section 4.

## 3. Privacy with overlapping records

Let $G$ denote success of all complete-interval and public period checks, after capacity has been fixed. Under $U$ each target separately has failure probability at most $\delta=2^{-160}+2^{65-k}$. Each complete interval contains each seed exactly once, and fewer than $2^{65}$ words have any of the excluded periods. Cauchy–Schwarz against $P/U$ and a union bound give

$$
\Pr(G\mid C)\ge p_* = 1-15\sqrt{2^b\delta}>1-2^{-70}.
$$

The fifteen seeds can be dependent. The proof never requires a uniform seed conditional on the other fourteen seeds or on $G$.

### One replacement

Let $Y_e=F_d(X_e)$ have $m$ bits. Split $x$ into $m$ low bits and $n-m$ high bits and set $F_d(x)=x_{\rm low}+T_d x_{\rm high}$ over the binary field, with entry $(T_d)_{ij}=d_{n-m-1+i-j}$ using zero-based indices. For two inputs differing only in low bits a collision is impossible. Otherwise use the first differing high coordinate. In each successive row its seed bit is fresh, and all other differing indices use earlier bits. Thus for distinct inputs the uniform-seed collision probability is at most $2^{-m}$.

Fix $A_e$ and write $p_x$ for the remaining law of $X_e$. All meters except the two at $i,j$ are functions of this fixed information and $V_{D_e}$. The pair of relevant records is a function $L(x)$ that stays **the same function while those six ranks vary**. It has at most $2^{\ell_i+\ell_j}$ values. All other helpers and all other real outputs are computable given $A_e$ and the six ranks. The current helper $H_u(x)$ takes at most $2^a$ values for fixed $u$, with $a=352$ for correction and $a=0$ for exact commands. Its definition does not use $d$.

For a fixed challenge, partition $x$ by $z=(L(x),H_u(x))$. Write $w_{z,y}$ for the mass in cell $z$ with output $y$ and $w_z$ for the total mass in the cell. Expanding the square and using the collision inequality on distinct pairs gives

$$
\mathbb E_d\sum_{z,y}(w_{z,y}-2^{-m}w_z)^2\le\sum_x p_x^2.
$$

Let $\Delta_e$ be the total variation distance at those ranks for replacing this output by uniform while retaining the records and helper. Cauchy–Schwarz over at most $2^{m+a+\ell_i+\ell_j}$ entries, averaging over challenges and counting the complete intervals, gives

$$
\mathbb E_U[\mathbf1_{\rm complete(e)}\Delta_e^2]
\le \tfrac14\,2^{m+a+\ell_i+\ell_j-h}.
$$

Multiply by $P/U$ in the first moment and apply Cauchy–Schwarz again. Other public checks can only lower this nonnegative integral. The result at fixed $A_e$ is

$$
\mathbb E_P[\mathbf1_G\Delta_e]\le
\tfrac12\,2^{(m+a+\ell_i+\ell_j+b-h)/2}.
$$

### From the link words to the common result

Compare consecutive experiments that replace successive $Y_e$ by independent uniform words, keeping the real ranks, helpers and meters. Previously replaced outputs are independent auxiliaries. All remaining outputs other than $Y_e$ are fixed once $A_e$ and the donor ranks are given. Dropping the temporary disclosure $X_{-e}$ cannot increase distance. Sum the fifteen bounds and divide by $\Pr(G\mid C)$. This order of operations avoids multiplying marginal estimates for correlated meters.

In the uniform experiment use [PR #64's private spanning tree](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md#sharp-graph-boundary-in-the-ideal-model). The 608-byte layout has blocks of 176, 160, 176, 48 and 48 bytes for a row mask, authentication, a lab comparison and two directional contributions. The 432-byte variant **hashes directly to 3,456 bits** and uses blocks of 176, 160, 48 and 48 bytes. It omits the lab message entirely. Using a publicly known mask for a transmitted comparison would change the experiment.

For completeness, each block projects to its first $s-16$ field moments on $s$ distinct byte positions. Any $s-16$ columns are invertible, so the projected words stay uniform after the named disclosures. To shift the shared value by $\Delta$, shift reader zero's contribution by $3\Delta$ and the other five by $2\Delta$ in the byte field. The sum shifts by $\Delta$ and every aggregate row coordinate stays fixed. Use one private directional term at each reader. Cancel individual row changes from leaves to root on a private spanning tree using the row masks. If the diagnostic exists, its changes also sum to zero and its separate masks do the same job. All authentication inputs stay fixed. Lift changes through the unfrozen moment columns. This is a bijection preserving the entire view, including adaptive queries by fixing their coins and transcript.

Finally replacing the ideal view marginal by the actual view marginal costs at most the same distance once again. For the common word $Q$ and view $W$, throughout conditional on $C,G$,

$$
d_{\rm TV}((Q,W),U_{256}\otimes\operatorname{Law}(W))
\le \frac{1}{p_*}\sum_{ij}2^{(m+a+\ell_i+\ell_j+b-h)/2}.
$$

The same bound holds on averaging over the allowed coarse frames. The joint distance averages over observed transcripts. Particular transcripts may have higher conditional distance.

## 4. Sufficient source conditions and correction

A sufficient model has independent edge experiments after fixing the coarse data, allowing correlated words and ranks **on the same edge**. Fix all masks, frames, context counts, unused choices and weights before excluding private periods. Assume positive mass on the full product of the private weight slice and the public symbol arrangements on each link. Bound ratios of complete path probabilities, in both directions, with all other positions fixed.

| Exchange on one link | Maximum ratio |
|---|---:|
| A private 0 and a private 1 | 1.30 |
| Two whole symbols of the same width and anchor context | 1.03 |

The second assumption concerns **pairs as units** as well as singletons. A bound for moving one isolated site in the older selector does not establish it.

Use the [exchange argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejection-order/README.md#5-private-entropy-and-the-existing-extraction-proof) with $K(R)=(R+1)^2/(4R)$. Under the uniform law on arrangements, expose positions of each symbol except a most frequent one, in random order within each symbol. Two possible next positions have coupled completions given by a transposition, so the corresponding conditional mean likelihoods differ by at most $R$. For a positive variable $Z$ between $a$ and $Ra$, averaging $(Z-a)(Z-Ra)\le0$ and maximizing over the mean yields $\mathbb E Z^2\le K(R)(\mathbb E Z)^2$. Apply this to successive conditional means. After $j$ exposed positions the likelihood's second moment relative to the uniform law is at most $K(R)^j$.

For every fixed local rank the collision probability of the private word of weight $w$ is bounded before screening by

$$
K(1.30)^r/\binom nr,\qquad r=\min(w,n-w).
$$

The reciprocal is log-concave in $r$, so the minimum is at an endpoint. Removing the fewer than $2^{65}$ short-period words costs a factor under two in collision probability by Cauchy–Schwarz and renormalisation. This proves the values of $h$ below.

For the other six ranks **hold their private words fixed**, as required in $A_e$. Their private screens are then fixed too. At most half the singleton positions and three quarters of the pair positions need exposure. Charge each piece its left anchor, but not its right anchor. Singletons occupy two charged sites, pairs three. Hence the total number of exposures is at most $6B/4$ for $B$ blocks per link, with $K(1.03)^{6B/4}<2^b$. Unlike a bound on the marginal rank distribution alone, this calculation is still valid given the other private words.

| $B$ | $n$ | Allowed weight | $h$ | $b$ | Public capacity cutoff $k+160$ |
|---:|---:|---|---:|---:|---:|
| 20,480 | 6,400 | 2,638 to 3,762 | 6,183 | 10 | 6,703 |
| 22,528 | 6,912 | 2,816 to 4,096 | 6,662 | 11 | 7,215 |

**Correction and accidental error.** Use the [same degree-208 residue and 144-bit fingerprint](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejected-trials/README.md#3-reconcile-before-extracting). Both lengths are below 8,191, so the same 32 consecutive roots imply distance at least 33 by the Vandermonde argument. The guaranteed radius is $s+2f\le32$ for $s$ erasures and $f$ flips. The fingerprint degree becomes 47 for 6,912 bits and stays 44 for 6,400. For wrong candidates fixed independently of the donor ranks under the conditioning, outside that radius the separate accidental acceptance bound is at most

$$
15\sqrt{47\cdot 2^{b-144}}/p_* < 2^{-59}.
$$

With uniform donor ranks use $15\cdot47/(p_*2^{144})<2^{-134}$ directly. These bounds are separate from the key distance. They do not prove privacy after selective aborts. The exact-command row uses no correction helper.

## 5. Does the six-link pool fill?

This section concerns **only** the [asymmetric test law](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejection-order/README.md#6-availability-with-unequal-memories). Links and endpoint generators are independent. The lower tape starts at mean $1/4$, then copies its previous bit with probability $1/64$ and otherwise refreshes at mean $1/4$. The upper tape is fresh at mean $3/4$. The stationary lower transition factors relative to IID are

$$
f=\begin{pmatrix}193/192&63/64\\63/64&67/64\end{pmatrix}.
$$

A private transposition changes at most four factors, giving $(67/63)^4<1.30$. A whole-symbol exchange preserves path mass exactly by Section 2. Thus public ranks are uniform conditional on the frame and fixed private choices. The two exchange inequalities alone would give no availability guarantee.

### Enough movable sites

For any given target let $M$ count movable sites in its six donor records. Every next block is a rejection with conditional probability at least $317/512$. The mask therefore contains an IID rejection submask at that probability under a coupling using fresh uniform draws. The function $g(0)=0$, $g(L)=\lfloor 2(L-1)/3\rfloor$ for $L\ge1$ is nondecreasing and superadditive. Adding rejections and joining adjacent runs cannot reduce the count. Artificially restarting the run counter every 1,024 blocks gives another lower bound.

In one segment let $p=317/512$, $t=91/100$. Track weighted path masses with weight $t$ per movable site. The states are an empty run followed by positive lengths congruent to 1, 2 and 0 modulo 3. Start at $(1,0,0,0)$ and apply

$$
(a,b,c,d)\longmapsto
((1-p)(a+b+c+d),\ p(a+td),\ pb,\ ptc)
$$

1,024 times. The final sum $F$ is the generating function for one segment. Independence of the IID segments and Markov's inequality give

$$
\Pr(M<M_0)\le t^{-M_0} F^{6B/1024}.
$$

### Enough different arrangements

Fix masks, anchors and all exterior letters **before** disclosing symbol histograms. For either site of a piece, given all other letters with lower neighbours $i,j$, the conditional odds of label 2 against label 0 are

$$
\frac{f_{i1} f_{1j}}{9 f_{i0} f_{0j}}.
$$

All four cases give probabilities in $[q,1-q]$ for $q=12/125$. The same bounds hold given a prefix of the movable sites by averaging conditional probabilities. Independence of the two sites of a pair is unnecessary. For the conditional probability $\pi(x)$ of a movable string, recursively summing over the last binary choice yields

$$
\sum_x \pi(x)^{7/6}\le z^M,\qquad
z=q^{7/6}+(1-q)^{7/6}.
$$

There are at most 24 singleton groups and 24 pair groups. A group of size $s$ has at most $s+1$ possible singleton histograms or $(s+1)^3$ pair histograms. Apply AM–GM to 96 factors, padding missing groups with ones. With $S$ singleton positions and $P$ pairs, $S+3P\le 3M/2$. Thus the number of histogram vectors is at most $(1+M/64)^{96}$. Each vector with insufficient capacity represents fewer than $2^{k+160}$ strings.

Hölder's inequality with exponents $7$ and $7/6$ bounds the seventh power of the conditional shortage probability by

$$
2^{k+160}(1+M/64)^{96}z^{6M}.
$$

For $M\ge M_0$ it suffices to check $M_0$. The ratio of consecutive upper bounds is at most $((M_0+65)/(M_0+64))^{96}z^6<1$. [bounds.py](bounds.py) rounds each sixth root up on a binary grid and verifies both estimates by integer arithmetic.

| Blocks per link | $M_0$ | Too few sites | Shortage given sufficient sites and exterior | All source aborts, 15 links |
|---:|---:|---:|---:|---:|
| 20,480 | 21,100 | $<2^{-158}$ | $<2^{-158}$ | $<2^{-141}$ |
| 22,528 | 23,100 | $<2^{-180}$ | $<2^{-180}$ | $<2^{-152}$ |

### Remaining source checks

Each next block matches with conditional probability at least $191/512$. Extend each tape indefinitely when bounding private weights, then union with the event of missing the finite deadline. If $P$ is the lower transition matrix and $H=\operatorname{diag}(1/4,3/4)$, the accepted-sign transition solves $U=PH+P(I-H)U$. Its rows are $(64,63)/127$ and $(63,64)/127$. Hence the private period cost is at most $15\cdot2^{65}(64/127)^{n-1}$.

For the short schedule use the [two-state weight recurrence](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejection-order/README.md#6-availability-with-unequal-memories), rounding every addition up on a $2^{-224}$ grid. Complement symmetry gives the same two-sided failure for either starting sign. For the long schedule each next sign has conditional probability at least $63/127$ of either value. Ignore the first sign and bound each tail at 2,815 among 6,911 transitions. For any lower probability $p$ the calculation uses

$$
\Pr(S_N\le j)\le
(Np/j)^j\bigl(N(1-p)/(N-j)\bigr)^{N-j},\quad 0<j<Np.
$$

This follows by iterating the conditional bound on $\mathbb E[t^I]$ for $0<t<1$ and using $t=j(1-p)/(p(N-j))$. Sum the weight, period, match, capacity, incomplete-interval and public period bounds across 15 targets. No independence of different pools is required. The table excludes communication, meter and device faults.

## 6. Reproduction and limits

Run with Python 3.10 or later, standard library only, in this directory. On Linux, run `sh repeat.sh` to verify local digests and compare the two standalone outputs. To run the two checks individually, use the commands below.

~~~sh
python3 -B bounds.py
python3 -B checks.py
~~~

Compare [integer bounds](bounds.txt) and [standalone checks](checks.txt). The checks enumerate all 65,536 four-letter paths of length eight, verify all permutations of a four-pair example and test a smaller graph with overlapping observations. On four readers each edge has a uniform three-bit word. Its public two-bit rank selects a projection on the opposite edge. Each reader reports the XOR of projections on its three incident edges selected cyclically by the next incident rank. For fixed ranks the number of possible outputs given the meters is $2^r$ where $r$ is the rank gain from appending the output rows. Their conditional law is uniform on that affine subspace. Averaging $1-2^{r-6}$ over 4,096 rank vectors gives joint distance $487/8192$. This finite check illustrates dependence. It does not estimate the large experiment.

The deterministic command fixture uses the [same draw order](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/rejection-order/replay.py) and seed 12582026 as the earlier experiment. The comparison below changes the selector only. Both columns use the **same six donors** per target and the same input tapes.

| Blocks per edge | Floor of log₂ capacity, odd singletons | New range | Required |
|---:|---:|---:|---:|
| 20,480 | 6,628–7,093 | 10,576–11,078 | 6,703 |
| 22,528 | 7,464–7,759 | 12,119–12,365 | 7,215 |

For the optional integration run, point the script at the trusted [PR #64 source directory](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/889db1e3c55e30b607b91afa89b0b35f579535f3/learning-manufacture/key-between-two-lessons/README.md) at commit `889db1e3c55e30b607b91afa89b0b35f579535f3`. It checks the hashes of four Python sources. The command below assumes this directory sits alongside `rejected-trials`, `rejection-order` and `reservoir-pairs` in that checkout.

~~~sh
python3 -B checks.py --pr64 ..
~~~

On Linux, `sh repeat.sh ..` verifies the checksums and compares all three outputs in that layout. The [integration output](pr64.txt) covers 90 synthetic corrections at $s+2f=32$ and agreement by six readers for both layouts at both lengths. The long test changes the in-memory length, weight and word bounds of a fresh test module and supplies explicit dimensions to the projection. No upstream module is edited. These are digital checks. They use no observed secret, print no key, and do not simulate a shared physical meter.

**Next question.** Can a concrete reader keep its entire observable history inside the stated alphabet while processing five links, including clock edges, resets, power and later state? The theorem needs an observation model for that joint experiment. Extending it to a monitor that depends on both a target input and all six donor ranks would require a new restriction on that dependence.

**Context and credit.** This note uses the methods and tests of [PR #64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/64), including its accepted-sign recurrence and six-reader algebra. For background see Seroussi and Weinberger on [type classes for finite-memory sources](https://arxiv.org/abs/1412.2192) and Bennett, Brassard, Crépeau and Maurer on [privacy amplification by universal hashing](https://crypto.cs.mcgill.ca/~crepeau/PDF/ASPUBLISHED/BBCM95.pdf). The specific overlapping-meter argument, selector and bounds above are proposed for review. They have not been independently refereed or formalised in Lean. Prepared with ChatGPT (OpenAI).
