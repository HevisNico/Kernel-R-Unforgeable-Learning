# Kernel R · Using rejected trials for public randomness

**13 December 2026 · Conditional construction and reproducible experiments**

A mixed arrival supplies a private bit to two readers. The order of two unequal rejected arrivals can supply a **public** coin. This proposal uses both records from one fixed acquisition schedule. The public coins choose a correction check and a privacy-amplification map. They contribute no private entropy.

The [follow-up on rejection order](../rejection-order/README.md) asks what survives when the choices have memory. It gives a counterexample to independence beyond the IID model and a selector that uses the public neighbours of each chosen rejection. It keeps the acquisition, correction and six-reader protocol below.

All comparisons below refer to the [four-slot delayed-contact experiment in PR 64 at 48bfcb5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/delayed-contact/README.md). The target is a 256-bit result shared by six honest readers. The physical parameters are hypothetical. The code is a research fixture with variable execution time and no secure storage.

| Quantity | Earlier four-slot experiment | This experiment |
|---|---:|---:|
| Scheduled blocks per link | 81,920 | 20,480 |
| Slots across all 15 links | 4,915,200 | 1,228,800 |
| Private binary choices per endpoint per block | 2 | 1 |
| Accepted contacts consumed per link | 5,072 | 6,400 |
| Bytes sent to the existing five-block derivation per link | 608 | 608 |
| Correction for a second reader in this acquisition path | Exact agreement required | $s+2f\le32$ |
| Added public helper per link | None in this path | 365 bits |
| Public seed bits taken from rejected records per run | 0 | 6,543 total |
| Example upper limit on the acquisition coefficient $k_i$ at $\sigma=0.01$ | $4\cdot10^{-7}$ | $4\cdot10^{-4}$ |
| Upper bound on statistical distance under each model | $2^{-146}$ | $2^{-144}$ |

The new schedule uses one quarter as many blocks for the indicated input distribution. It needs a larger accepted sample and a stronger condition on the public order of rejections. The new coefficient is a **sufficient bound** under the specified slot profiles, measurement model and source assumptions. It says nothing about a measured change in hardware. The comparison combines a tighter analysis and a different protocol. It does not show that the previous protocol fails beyond its earlier sufficient bound.

## 1. One private choice, four slots

On each edge of the six-reader graph let the lower endpoint draw $a$ and the upper endpoint draw $b$. The upper endpoint complements its bit before the first slot. For a pair of port commands $X=(a,1-b)$, send

$$
X,\quad \bar X,\quad \bar X,\quad X .
$$

Here $\bar X$ flips both commands. The four slot starts, reference pulses, refill and public sum decoder follow the rounded schedule of PR 64. Use the same schedule on every rejection. The lower reader samples the labelled ERROR drain on its port after both input pulses have ended. The upper reader complements the reading of its own port. The corresponding ideal first readings are $a$ and $b$. The first sum is public and the next three sums are determined by it.

| Private choices $a,b$ | First commands | Public sums | Use |
|---|---|---|---|
| 0, 0 | 01 | 1, 1, 1, 1 | Retain 0 |
| 1, 1 | 10 | 1, 1, 1, 1 | Retain 1 |
| 0, 1 | 00 | 0, 2, 2, 0 | Reject, public symbol 0 |
| 1, 0 | 11 | 2, 0, 0, 2 | Reject, public symbol 2 |

The mixed histories are still $UVVU$ and $VUUV$ for $U=01,V=10$. Thus the delayed-contact timing proof and the supply analysis apply. The private word comes from the order of the first command pair and its complement. The two middle and final slots add no entropy.

**Why the yield changes.** In the reference fixture the choice probabilities for one are $1/4$ and $3/4$, independently. The older two-independent-slot acceptance event has probability $9/128$. In the new schedule $a=b$ has probability $3/8$, with equal conditional probability for the two values. Use the first 6,400 retained bits on each link. Abort if any link is short. Other input laws can give a different yield. An unbalanced source can fail the test below.

## 2. Public coins from rejections

Within each link, take rejected blocks in chronological order. Group them into disjoint consecutive pairs. A pair of first sums $(0,2)$ gives a zero, $(2,0)$ gives a one, and equal values give nothing. Drop the final odd symbol. Concatenate the resulting bits in lexicographic link order and take the first 6,543. Abort if short. Use the first 144 as a field element $u$, then 6,399 as a binary seed $D$. Bit zero is the first transmitted bit of each part. Every endpoint recomputes these values from the same public record.

**Seed lemma.** With independent, identically distributed blocks on each link and independent links, condition on the retained positions, the numbers of retained ones, the unordered pairs of rejected symbols and any unpaired rejections. The two orders of an unequal rejection pair have the same probability. Swaps in separate pairs commute and preserve the probability of the entire run. The resulting bits are jointly uniform, including when the count is conditioned to be sufficient. Independently, every arrangement of the first $n=6400$ retained bits at fixed weight $w$ has the same probability. Independence of the two private choices **within** a block is unnecessary for this lemma. The yield example does use it.

The observer receives the whole ordered rejection record. In the proof, first reveal the coarse information just described, unused order bits and unused private choices. Next average over the public seed **as part of the view**. An assertion of secrecy for every adversarially chosen seed would not follow. The proof allows aggregate measurements correlated with the seed through the recorded schedule only via the simulation in Section 5.

**Rejection checks.** Require $2638\le w\le3762$ on the lower reference word of every link. Reject a reference word or the 6,543 public bits if the whole string has a period of 1 through 64, including a partial final repetition. At most $\sum_{j=1}^{64}2^j<2^{65}$ strings of a given length are removed. Consequently each admitted weight still has at least $\binom{6400}{2638}-2^{65}>2^{6250}$ admissible arrangements. For a uniform public string the probability of surviving its screen is at least $p_*=1-2^{65-6543}$. These are simple failure controls. A deterministic public generator can pass them. Neither balance nor the absence of a short period certifies entropy.

For the illustrated IID law, the number of successes on one link is binomial with parameters $20480,3/8$. If every link also has at least 11,000 rejected blocks, there are at least 82,500 disjoint rejection pairs. The conditional probability of unequal symbols is $2(1/10)(9/10)=0.18$. The code uses all available pairs. This smaller number is only for bounding the lower tail. The union bound over short links, small rejection counts, public coin shortage, weight failure and the period screens gives a probability below $2^{-140}$ of aborting at these source checks under this particular distribution. This excludes acquisition faults and communication failures.

## 3. Reconcile before extracting

The lower contact is the reference $x$. Its sample distribution must satisfy the source assumptions. The other reader has a noisy copy with $s$ flagged erasures and $f$ wrong observed bits. Positions correspond to the same accepted blocks at both ends. The sum record is correct, with no insertions or deletions. The upper reading and the error pattern are fixed independently of the public challenge $u$. This requires protection against active changes during acquisition.

Represent $x$ by a binary polynomial of degree below 6,400. Use the degree-208 generator $g$ of the [earlier one-batch code](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/one-batch/README.md), extended here to 6,400 coordinates within the same 8,191-point field. It has roots $\alpha^1,\ldots,\alpha^{32}$ with $\alpha$ of order 8,191. Any two words with the same residue differ in at least 33 bits. For a smaller nonzero difference, evaluating on the first as many roots as its weight would give a vanishing sum of independent Vandermonde columns.

The public message consists of a 13-bit weight, a 208-bit residue $x\bmod g$ and a 144-bit fingerprint. The weight is already included in the conditioning. The other two fields cost 352 bits of entropy in the privacy proof. On 15 links this is 5,475 extra public bits before framing. No new seed transmission is required if all readers have the public sum records.

**Correction.** Replace erasures by zeros. Evaluating the residue difference at the 32 roots gives discrepancy syndromes $S_j=\sum_i e_i\alpha^{ij}$. For each erased position $i$, apply $S_j\leftarrow S_{j+1}+\alpha^i S_j$ and shorten the sequence by one. This cancels that location. Each remaining error has a nonzero amplitude at its own distinct point. At least $2f$ syndromes remain if $s+2f\le32$. The first $f$ by $f$ Hankel matrix factors as a Vandermonde matrix, an invertible diagonal matrix and the transpose. Its rank is $f$. Berlekamp–Massey recovers the locator recurrence from those samples. Find its roots at the inverse points, flip the corresponding positions and solve a Vandermonde system for the erased bits. Check the residue. Two admissible candidates would differ on at most $s+2f$ positions, so recovery is unique.

**Confirmation.** Partition the reference into 45 chunks of 144 bits with zero padding of the final high bits. Interpret them as the coefficients of a polynomial in $\mathbb F_{2^{144}}$ with modulus $t^{144}+t^7+t^4+t^2+1$. The upper reader verifies its value at $u$ after a correction computed without $u$. Two different fixed candidates agree on at most 44 challenges. For all 15 links the chance of any undetected wrong correction is at most $660/(p_*2^{144})<2^{-134}$ if the candidates are independent of the unscreened challenge under the coarse conditioning. An adversary who can adapt a reading to the public challenge or alter messages is outside this guarantee. The check is for accidental disagreement. Identity and message authentication during acquisition remain separate requirements.

## 4. Privacy amplification and the six readers

Write $m=4864$ and $x=(x_L,x_R)$ with $m$ low bits and 1,536 high bits. Use the systematic binary map

$$
Y=x_L+T_D x_R,\qquad (T_D)_{ij}=D_{1535+i-j}.
$$

It has full row rank for every seed. For a nonzero difference in $x_R$, let $j$ be the smallest differing index. In row $i$, bit $D_{1535+i-j}$ is fresh when seed bits are exposed in increasing order. Every other participating index is smaller. Hence the probability of any given difference in the Toeplitz term is $2^{-m}$. For differences confined to $x_L$, a collision is impossible. This is the two-universal property required below.

The 608 output bytes, packed little endian, feed the [existing five disjoint blocks](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md). The graph uses six honest readers, 15 links, the original public rows, two tag rounds and a separate masked equality diagnostic. Retain the same limit of 16 adaptively named byte positions per block on private links **after** the map. A fixed disclosure pattern must leave a connected private graph. No complete exposure of a participant is allowed.

Here is the quantitative statement. Use the independent private link laws after coarse conditioning, including all source checks on the private words. Require collision probability on each private link at most $2^{64-6250}$. This allows a factor $2^{64}$ relative to the conservative uniform class bound. The unscreened public coins must be jointly uniform and independent of those words conditional on the coarse information. IID blocks as in Section 2 suffice. The more general collision assumption by itself does not imply the seed condition.

Assume that the joint supply view can be simulated from independent scalar observations $S_i=L Z_i+\xi_i$ of retained signs $Z_i\in\{-1,1\}$ with independent Gaussian noise of variance $\sigma^2$, and the allowed public record. Independence here refers to the noise conditional on the signs. The signs inside a weight class can be dependent. Take $L/\sigma\le0.27$. Section 5 derives this sufficient condition for the proposed schedule.

For fixed raw $x$ let $f_x$ be its scalar observation density. Use the zero-mean noise density $q$ as a reference. Completing the square gives

$$
\int f_x(s)^2/q(s)\,ds=\exp(nL^2/\sigma^2)<2^{674}.
$$

Fix the public challenge before the public period screen. Let $H$ be the residue and fingerprint together. For each value $h$ set $a_x=p_x f_x(s)\mathbf1[H(x)=h]$. The collision property implies

$$
\mathbb E_D\sum_y\left(\sum_{x:Y_D(x)=y}a_x-2^{-m}\sum_x a_x\right)^2 \le \sum_x a_x^2 .
$$

Cauchy–Schwarz over outputs, helper values and observations with reference measure $q(s)\,ds$ bounds the joint total variation distance from an independent uniform output by

$$
\frac12\sqrt{2^{m+352}\sum_x p_x^2\int f_x(s)^2/q(s)\,ds}
\le \frac12\,2^{-148}.
$$

Use the common public seed on all links. Given the seed and coarse information the private link experiments are independent. Telescoping their product, then averaging over the shared seed, costs at most 15 times the one-link distance. Conditioning on the public period screen costs at most a factor $1/p_*$. The simulation of the actual meter and the protocol operations cannot increase distance.

For uniform independent link words, the [private spanning tree proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/without-issuer/README.md) applies. The two extra directional contributions on each private link are independent of the row and diagnostic masks after named-byte disclosures. To shift the shared key by a given word, shift one free directional contribution at each endpoint as in PR 64, then cancel row changes along a private spanning tree. The authentication inputs and the public view remain fixed. This proves uniformity in the ideal experiment. Replacing the ideal public-view marginal by the actual one costs at most the same distance again. For the common word $Q$ and the allowed view $V$,

$$
d_{\rm TV}\big((Q,V),U_{256}\otimes\operatorname{Law}(V)\big)
\le 15\cdot2^{-148}/p_* < 2^{-144}.
$$

This is conditional on successful source collection, correct acquisition of the public sums, honest operation and discrepancies within the correction budget. The separate wrong-correction estimate does not give secrecy after arbitrary selective failure. A helper chosen to reveal a bit of the final output after seeing $D$ violates the proof. The small exact test includes that control.

## 5. A tighter supply estimate without fine clock calibration

Use the [prepared hybrid cells and slot work bounds](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md) with the [rounded inspection schedule](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/48bfcb59af92b623fe3a99602c0408be9ab0afcd/learning-manufacture/key-between-two-lessons/delayed-contact/README.md). Work is nonnegative. Per-slot masses on A, B, R and G are bounded respectively by $b=(4.8,4.8,7,14)$ with $\|b\|_2<17.1$. The acquisition law for deficit $D=100-E$ is $D'=W-k_i D$. Four slots start at $0,12+\delta_1,24+\delta_2,36+\delta_3$ and end by time 48, with $|\delta_i|\le0.01$. The shifts move the whole slot including its references. The rates are fixed during acquisition and can differ between cells, with $0\le k_i\le K=4\cdot10^{-4}$. Idle refill then uses rate 10 for three units.

The work profile for a given input must repeat on the same cell. The two transmitter commands occur at 0.75 or 1.14 with fixed routes. References and device parameters are held fixed, independent of the private sign. The observer sees the public gate, public sums, allowed protocol messages and the specified joint noisy supply measurement. At release, round energy to the nearest multiple of $2^{-32}$ with 100 on the grid. A starting deficit at most one leaves the energy above 43 through all four slots. Every terminal deficit is below $57e^{-30}<2^{-33}$. Other modeled coordinates are back at the prepared state. Exact terminal reads are outside this model.

### Direct term

For one accepted block take the half-difference $f$ of the two work histories, with signs $+,-,-,+$ multiplying copies of $(W_U-W_V)/2$. Let $F(t)=\int_0^t f(s)\,ds$ and let $d$ be the resulting half-difference of deficit starting at zero. Then $F=d+k_i\int_0^t d$. Squaring and integrating gives

$$
\int F^2 = \int d^2 + k_i\left(\int d\right)^2
 + k_i^2\int_0^{48}\left(\int_0^t d(s)\,ds\right)^2dt .
$$

The direct supply coefficient therefore has norm at most $k_i\|F\|_2$. Bounding $\|F\|_2$ using the actual displacement of work is much sharper than charging the full slot's work through all 48 time units.

For a nonnegative profile of total mass at most $b$ translated by $h$, the difference of primitives is the convolution with a signed interval indicator of length $|h|$. The triangle inequality for translated indicators bounds its norm by $b\sqrt{|h|}$. In four nonoverlapping copies the factor $1/2$ in the half-difference cancels the factor $\sqrt4$. Each translated profile has equal mass under both choices and leaves zero primitive between slots.

- **Transmitters.** Each full work profile translates by 0.39. Each contributes at most $4.8\sqrt{0.39}$.
- **Public gate G.** The two mixed cases have the same main work and the same reference sensor work. The two side sensor cycles translate by the shift of the R firing time, at most $2.045-1.94=0.105$. The cap conditions exclude movement. The total bound for G is $2(1.961)\sqrt{0.105}$.
- **Receiver R.** Its two sensor cycles shift by 0.39. The protected main episode shifts by at most 0.105. These contribute at most $2(1.961)\sqrt{0.39}+1.668\sqrt{0.105}$.
- **Remaining READY work of R.** Its support lies in $[1.14,2.045]$. Its mass lies between 0.9 and $0.9+0.45(0.905)<1.308$. Within the support, the primitive of the four-slot difference is a signed half-prefix or half-suffix, bounded by $1.308/2$. Outside the supports it is at most $0.408/2$, using the difference of total masses. Thus this last component has squared norm at most $0.905(1.308)^2+12(0.408)^2$, a norm below 1.884.

Add the R contributions and combine the four cell bounds in Euclidean norm. The direct bound is $6.60 K$. All times, translations, caps and support bounds here refer to the operating profiles of the specified hybrid cells. Uncontrolled internal waveform drift could invalidate this estimate.

### Refill, inter-block memory and public measurements

At the end of one local slot, evaluate its weighted full difference with kernel $e^{-k_i(6.2-s)}$ on $0\le s\le6.2$. The unweighted difference vanishes on the transmitters and G. Its magnitude on R is at most 0.408. The change to the weighted difference on any cell is at most $6.2 K b_i$. Indeed, each of the two integrals loses between zero and that amount. The Euclidean norm of the four weighted differences is below

$$
0.408+6.2 K\cdot17.1 <0.451.
$$

From slot time 6.2 to release, apply the four signed exponential weights. With equal starts their sum is $e^{-k_i(12-6.2)}(1-e^{-12k_i})(1-e^{-24k_i})$. Its magnitude is at most $288K^2$. Shifting three starts adds at most $0.03 K$ by the derivative bound on each exponential. Thus the vector of half-differences at release has norm at most $0.451 C$, with $C=(288K^2+0.03K)/2$.

For a later pump rate $0\le r(t)\le10$ a unit initial discrepancy has supply response of squared norm at most $\int 10r(t)\exp(-2\int_0^t r(v)\,dv)\,dt\le5$. Split time into windows from the start of one refill to the next. Contributions at a fixed lag use disjoint windows for different blocks. Each completed refill multiplies the residual by at most $e^{-30}$. Add the norm bounds over lags. The map from the retained sign vector to all supply traces, allowing memory to propagate, has operator norm bounded by

$$
L\le6.60K+\frac{\sqrt5\,0.451 C}{1-e^{-30}}<0.00267 .
$$

This uses independent physical links without electrical cross-coupling. A fixed finite linear measurement of the joint trace with operator norm at most one cannot increase this bound. Assume independent additive Gaussian noise with $\sigma\ge0.01$ in these units. After a public offset is removed the observation is $HZ+\xi$ with $\|H\|\le L$. Independent scalar channels $S=LZ+\xi'$ can simulate it. Multiply by $H/L$ and add independent noise of covariance $\sigma^2(I-HH^\top/L^2)$, which is positive semidefinite. At zero norm there is no signal. This proves the sufficient observation condition of Section 4, including publicly known shifts and rejection records.

A perfect live supply observation can still separate the two orders. The earlier transmitter draws first. Even the exact terminal gap is generally nonzero without calibration. The sensitivity of the proof to the channel is essential. No amount of software testing establishes a noise floor, a source law or a leakage bound on silicon.

## 6. Checks and reproduction

Python 3.10 or later on Linux, standard library only. Run with assertions enabled. The recorded environment used Python 3.12.16. From this directory, run the four standalone checks with

~~~sh
sh repeat.sh
~~~

For all seven checks, pass the repository root. The reference scripts in this checkout match [PR 64 at 48bfcb5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/48bfcb59af92b623fe3a99602c0408be9ab0afcd). If those scripts have changed, replace `../../..` with a trusted checkout of that revision. The tests verify four SHA-256 digests before importing the reference programs.

~~~sh
sh repeat.sh ../../..
~~~

- **certificate.py** checks conservative rational bounds on the measurement, helper cost, distance, wrong correction and source failures.
- **check.py** enumerates 4,096 asymmetric six-block histories, verifies field and generator properties, and tests one placement for every one of the 289 permitted error and erasure count pairs. It includes a same-weight, same-residue wrong word and a publicly predictable source passing the period screens.
- **tiny.py** enumerates 70 constant-weight words, 256 noisy observations and 128 seeds. It compares a fixed helper with an inadmissible helper chosen from the final output.
- **trials.py** runs all 15 links in a public deterministic fixture. The observed accept counts ranged from 7,623 to 7,862 and 17,340 public coins were available. Every link was tested on the correction boundary. With the checkout supplied it checks the original contact profiles, Toeplitz convention, six recovered results, 60 tags and masked comparisons.
- **power.py** checks 2,048 terminal cases across 128 device settings and all 32 five-block sign assignments in a finite meter with four unequal rates. It tests the deterministic channel calculation. The Gaussian hypothesis is analytical.
- **processes.py** starts six reader processes and 15 link workers. The endpoints draw fresh private choices from the operating system. Each link worker uses cached model profiles and sees both input tapes. The coordinator relays public records, helpers, boards, tags and masked diagnostics. It gets neither a key nor a key digest. Test faults occur on the upper contact records after correct sum decoding. The code checks agreement and tag verification under honest execution. A privileged host can access the simulation.

The four-slot schedule uses 307,200 blocks across 15 links. This count includes rejected trials. It measures neither runtime nor energy. Three successive fresh runs were checked in development. No estimate of real key security is implied by those repetitions.

## 7. Physical validation still needed

The most consequential new assumption is the symmetry of rejected orders. Test whether the order of public rejections predicts the private accepted signs on devices and sessions excluded from calibration. Check starts, missing trials, error flags, thermal memory and drift. Monitor the joint record across all supplies and control paths. Audit the delivery of the public masks, syndrome and challenge before the later authenticated rounds. Preserve all failed trials for the evaluation. The conditional bounds do not authenticate physical membership, handle a malicious issuer of public messages, protect a compromised host or establish secure erasure.

Privacy amplification by public discussion is an established method. See [Bennett, Brassard, Crépeau and Maurer](https://crypto.cs.mcgill.ca/~crepeau/PDFx/ASPUBLISHED/BBCM94.pdf) for background. The claims offered here concern this acquisition schedule, the reuse of rejected orders, the stated leakage budget and the accompanying checks. There is no claim of priority or production readiness.
