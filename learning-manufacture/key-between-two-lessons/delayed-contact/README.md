# Kernel R · Reading an order after both inputs have ended

**13 December 2026 · A conditional proof, an obstruction and a replay of published simulations**

A receiver can still name the late port after both input currents are zero. A four-slot schedule can then make every modeled cell state agree at release, **even with a positive residual pump coefficient**. The first claim has a timing margin. The second requires an exact identity. Below, a separate result accommodates bounded timing errors, finite readout resolution and a specified noisy joint measurement.

The order bit is a property of the private past. The observer's access matters. An earlier recorder on the same contact can copy the bit. A perfect live record of the labelled pump currents defeats the positive-coupling construction. A one-bit latch can reproduce the memory function. These facts delimit the claim of an advantage over a stateless sum.

The [follow-up on rejected trials](../rejected-trials/README.md) keeps the four-slot timing and changes how the commands are chosen. It adds error correction, uses rejection orders for public randomness and gives a tighter bound for the noisy supply measurement in Section 5.

## 1. Which two histories are being compared?

Use the prepared A and B transmitters, receiver R and public gate G of [PR 64, Sections 1–3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/30ddd37b1bb5ff239881bc69f0e81bd9c4a963d5/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md). Their [slot guards](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/30ddd37b1bb5ff239881bc69f0e81bd9c4a963d5/learning-manufacture/key-between-two-lessons/private-sum/README.md) and [cell dynamics](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) specify a hybrid mathematical model. Work below uses native time and current units. The pump law during acquisition is the residual-coupling variant of PR 64. The unmodified pump coefficient is 10.

A slot carries a pair of early or late commands, with early encoded as zero. Let $U=(0,1)$ and $V=(1,0)$. Choose the first two slots exactly as in the paired experiment. Repeat their commands in reverse order, **also for rejected blocks**. Thus a pair $X,Y$ becomes $X,Y,Y,X$. Retain a bit just when the first two slots are opposite mixed pairs. Each participant can check this from two public sums of one and a change of its own sampled contact. No public controller has to test the private order. Acceptance and all slot dates must be independent of which retained order occurred.

| First two slots | Four slots | Public sums | Late port in first slot | Bit |
|---|---|---|---|---:|
| $U,V$ | $U,V,V,U$ | 1, 1, 1, 1 | B | 0 |
| $V,U$ | $V,U,U,V$ | 1, 1, 1, 1 | A | 1 |

If the first two slots are independent draws from the same joint law $\pi$, each accepted history has probability $\pi_U\pi_V$. The success probability is $2\pi_U\pi_V$ and the bit is fair given success whenever this is positive. For a full word require independence of the retained fair signs after conditioning on setup, selection, rejected and unused inputs and permitted source information. The last two slots are deterministic copies. They supply no new entropy.

Both comparisons fix the device, initial state and reference clocks. The observer sees the output of G, including the complete public waveform and the pass mask. The private region contains the labelled inputs, internal routes, local choices, replay controller, samples, computation and outputs intended for readers. A later inspection below covers the four modeled cell states, with the exact or rounded energy readout specified separately. Inspecting a stored bit, a replay buffer or a finished key would trivially change the result.

## 2. A read after the pulses

For every admitted device, either input pulse at R lasts one time unit. Early arrival is in $[1.14,1.30]$ and late arrival is in $[1.57,1.64]$. Both are over by 2.64.

The sensor's MARK begins between 0.019 and 0.021 after arrival. Nominal MARK, SILENT and ERROR durations are 0.02, 1.06 and 0.15. Each is divided by a rate multiplier between 0.997 and 1.003. This gives the following strict bounds.

| Event | Bound in the slot |
|---|---|
| Early sensor returns to READY | $<1.30+0.021+1.23/0.997<2.555$ |
| Late sensor enters ERROR | $<1.64+0.021+1.08/0.997<2.745$ |
| Late sensor leaves ERROR | $>1.57+0.019+1.23/1.003>2.815$ |

**Delayed-contact lemma.** At any $t\in[2.75,2.80]$, the early sensor is READY and the late sensor is in ERROR. Read the internal ERROR current on A **before** its multiplication by the write gate. On the first history it is zero. On the second it is at least

$$
0.025\cdot0.997\cdot\ln(4)/0.15>0.230 .
$$

Threshold 0.115 therefore returns the bit even with additive error of magnitude at most 0.110. A reader on B complements its threshold result. This uses a passive, nonloading contact. A physical implementation must establish that property and protect the contact. The two public output waveforms of G agree by the mixed-slot guards. The ERROR drain of the late sensor can be present while the main gate blocks the write.

**Tight comparison.** A reader arriving only now at a memoryless anonymous adder sees two zero input currents and the same public sum history. Its success probability is $1/2$ for a fair bit. The delayed contact succeeds with probability one in the model. An exact decoder facing the two otherwise identical views needs at least two distinguishable internal states at that time. A latch that stored whether A was late supplies precisely two. Consequently the experiment establishes an advantage over a stateless delayed reader. An advantage over a comparator with one private bit of memory would require a separate resource, physical or cost argument.

## 3. Exact equality at release with positive coupling

Let $Y_i=100-E_i$ with $Y_i'=W_i-kY_i$ during the 48-unit acquisition, with a known common $0<k\le10^{-3}$. The external pump current is $kY_i$. After acquisition restore the normal coefficient 10, with no work, for three units. The four work bounds per slot are $b=(4.8,4.8,7,14)$. Starting with deficits at most one, four slots give $E_i>99-4\cdot14=43>0$. This excludes a first closing of the energy gate. Each slot ends its work and returns its nonenergy coordinates to the prepared section by 6.2. The same input on the same cell must have the same work profile in all copies. The profiles may differ between cells and between orientations.

Use the fixed start dates

$$
0,\quad 12,\quad 24,\quad
\tau=\frac{\log(e^{12k}+e^{24k}-1)}{k}.
$$

Indeed $36-\tau=-\log(1-(1-e^{-12k})(1-e^{-24k}))/k$ lies between zero and $288k/(1-288k^2)<1$. All successive gaps exceed 11. At $k=0$ take $\tau=36$.

For cell $i$, define $J_i(k)=\int e^{ks}(W_{i,U}(s)-W_{i,V}(s))\,ds$ in local slot time. Integrating the linear reserve equation gives the following difference at release between the two histories.

$$
\Delta Y_i(48)=e^{-48k}J_i(k)
\left(1-e^{12k}-e^{24k}+e^{k\tau}\right)=0.
$$

This holds simultaneously for the four cells, independent of the four values of $J_i(k)$. No active pulse or route remains. The four modeled states agree exactly, as do the entire subsequent recharge and future behavior under common future inputs. The unweighted total work of each cell also agrees. A later adaptive examiner restricted to those states and future experiments therefore sees identical observations. Induction covers any set of accepted blocks whose orders are reversed.

**Exactly what is hidden.** Grant the entire G waveform, sums, public clocks, pass mask, all four end states and the full subsequent refill. With no live pump observation during acquisition, these observations have identical distributions for the two orders. Thus a fair accepted bit has posterior guess probability $1/2$, while the earlier contact recovers it with certainty. Section 5 treats noisy live observations. The identity alone does not hide live work.

**Failure controls.** For transmitter A the late work profile is a translation by 0.39, so $J_A(k)\ne0$ for every $k>0$. In the original two slots the factor is $1-e^{12k}$. With equally spaced four slots it becomes $(1-e^{12k})(1-e^{24k})$. Both are nonzero. Any nonzero error in the last date breaks the calibrated identity. Also, between the early and late commands A has started work in only one history. Its exact live pump record then separates the histories.

More generally, no fixed nonempty schedule of distinct translated copies with nonzero signed multiplicities can cancel terminal differences on an open interval of unknown positive coefficients for this transmitter. Otherwise $\sum_j c_j e^{kt_j}$ vanishes on an interval. Differentiating there through order $m-1$ for $m$ distinct dates gives a Vandermonde system on $c_j e^{kt_j}$ with only the zero solution.

For the first tested transmitter at $k=10^{-7}$, the old terminal gap was $2.17\cdot10^{-13}$. Equal four-slot spacing reduced it to $5.21\cdot10^{-19}$. The calibrated last slot starts about $2.88\cdot10^{-5}$ early. Perturbing its date by $10^{-6}$ restored a gap of $1.81\cdot10^{-20}$. The algebra proves exact cancellation. The 90-digit calculations check implementation of the algebra.

## 4. A tolerance result with a different inspection rule

Here the four acquisition rates $k_i$ may differ and lie in $[0,K]$ with $K=4\cdot10^{-7}$. They are fixed throughout acquisition. Start at time zero and then at 12, 24 and 36, with each of the last three starts shifted by at most $\eta=0.01$. The shifts move **whole slots**, including both reference clocks. They are fixed independently of the retained sign. Relative timing changes within a slot, load from the contact and changes to a work profile between copies are outside this bound.

After time 48 use three idle units at rate 10. Every deficit is then bounded by $57e^{-30}<2^{-33}$. A terminal observer who reads energy by rounding to the nearest multiple of $2^{-32}$ in native units, with 100 on the grid, always reads 100. All other modeled state coordinates agree exactly. More generally the whole possible range must lie in a single readout bin. The reset is incomplete in the physical state. The proof below includes propagation of its residue into later supply measurements. A subsequent arbitrary high-resolution experiment on the hidden residue is excluded in this version.

## 5. Noisy joint supply measurements

Assume a passive observer gets a fixed finite collection of linear measurements of the joint supply record $P$ of all cells and all blocks, including every refill. The observation is $AP+\xi$, with $A$ of operator norm at most one from joint time-and-cell $L^2$ to Euclidean space and independent Gaussian noise $\xi$ of covariance $\sigma^2 I$. Other observations must be the invariant ones already specified. In Section 3, allow the exact state and the exact invariant refill in addition to this noisy live view. In Section 4 the supply is observed only through the specified channel, with terminal energy rounded as above.

**Direct response.** Write $f_i$ for the half-difference of the two complete four-slot work inputs. The signs in order are $+,-,-,+$ multiplying copies of $(W_{i,U}-W_{i,V})/2$. Let $F_i(t)=\int_0^t f_i(s)\,ds$. In a slot this primitive is a signed prefix or suffix integral of a single copy. Between slots it is zero or a signed complete integral. Nonnegative work bounded by $b_i$ per slot gives $|F_i|\le b_i/2$. With zero initial difference the half-difference of reserves is

$$
D_i(t)=F_i(t)-k_i\int_0^t e^{-k_i(t-s)}F_i(s)\,ds .
$$

In particular $|D_i(t)|\le (1+48K)b_i/2$ during acquisition. With $B=\|b\|_2<17.1$, the norm of the direct pump coefficient is at most $BK\sqrt{48}(1+48K)/2$.

**Refill and memory.** For the rounded schedule, the absolute terminal coefficient is bounded by

$$
|D_i(48)|\le b_i C,\qquad
C=\frac{288 K^2+3K\eta}{2}.
$$

With no date shifts the kernel inside the half-difference integral factors as $e^{-k_i(12-s)}(1-e^{-12k_i})(1-e^{-24k_i})$. Its magnitude is at most $288K^2$. Shifting three starts changes the kernel by at most $3K\eta$, by the derivative bound on each exponential. Each of the two nonnegative slot works integrates to at most $b_i$. To use the factor $1/2$, the kernel must have one sign throughout the slot. Indeed it is $e^{k_i s}$ times a constant fixed by the four dates, even with those shifts. In the exact schedule with matched rates take $C=0$.

For any later pump schedule $0\le r(t)\le 10$, a unit initial difference produces a response with squared norm at most $\int 10r(t)\exp(-2\int_0^t r(v)\,dv)\,dt\le5$. Divide the output into successive windows starting at each refill and ending just before the next refill. For each fixed lag, contributions from distinct blocks occupy disjoint windows. Each intervening refill reduces memory by at least the factor $e^{-30}$. The triangle inequality over lags gives the following bound on the operator from retained signs to the joint record across independent links without electrical cross-coupling.

$$
L\le B\left(\frac{K\sqrt{48}(1+48K)}2+\frac{\sqrt5\,C}{1-e^{-30}}\right)
<2.4\cdot10^{-5}.
$$

The direct term also acts on disjoint acquisition intervals. The bound applies to either schedule for $k_i\le K$. For larger common rates Section 3 still gives the stated endpoint identity, without this numerical noise conclusion.

### From measurements to a key bound

Condition on setup and all allowed sign-independent records. Linearity gives a record $HZ+\xi$ plus a known offset, with $\|H\|\le L$. Independent scalar channels $S_j=LZ_j+\xi'_j$ with independent noise of the same variance can simulate it. Multiply by $H/L$ and add independent noise with covariance $\sigma^2(I-HH^\top/L^2)$. This is positive semidefinite. At zero norm there is no signal. For independent fair signs the expected absolute posterior bias in one such channel equals the total variation distance of the two scalar normal laws, $\rho=\operatorname{erf}(L/(\sqrt2\sigma))\le L/\sigma$. Thus $\sigma\ge0.01$ suffices for $\rho\le1/400$ under these normalized assumptions. Neither this noise floor nor the rate bound is a measurement of a device.

The [one-batch map](../one-batch/README.md) shared by both experiments has 4,864 rows, the consecutive shifts of a degree-208 binary BCH generator with roots $\alpha^1,\ldots,\alpha^{32}$ of order-8191 field generator $\alpha$. The 5,072 columns consume the first 5,072 retained bits per link. The rows have different leading degrees. A nonzero row combination of weight $w\le32$ would give a vanishing sum of $w$ distinct columns of the Vandermonde system at the first $w$ roots, impossible. Hence distinct codewords differ in at least 33 positions.

For a nonzero character of the 4,864 output bits its parity acts on a nonzero codeword support $A$ of input positions. The independent scalar channels give expected absolute posterior parity bias at most $\rho^{|A|}$. Fourier inversion and the triangle inequality bound the link's joint distance from a uniform word independent of the scalar observations by half the sum of these biases. Delete 16 positions from each support in all possible ways. Different supports cannot give a common remainder, since they would then differ in at most 32 places. Summing the weights of all possible remainders gives

$$
\binom{33}{16}\sum_{A\ne\emptyset}\rho^{|A|}
\le\rho^{16}(1+\rho)^{5072}.
$$

Use the [connected private graph and five-block conditions of PR 64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/30ddd37b1bb5ff239881bc69f0e81bd9c4a963d5/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md). Replace at most 15 private link words by independent uniform words in the scalar experiment. The product structure gives a sum of the link distances. Simulating the joint observations and applying the protocol cannot increase this distance. In the ideal experiment the common word is uniform conditional on the permitted view, since the private edges connect all six readers. Replacing the ideal view marginal by the actual marginal costs at most the same distance once more. This gives, for the key $Q$ and view $V$,

$$
d_{\rm TV}((Q,V),U_{256}\otimes\operatorname{Law}(V))
\le 15\,\rho^{16}(1+\rho)^{5072}/\binom{33}{16}
<2^{-146}.
$$

This statement assumes a fixed disclosure pattern, honest operation and successful collection. The 16 named byte disclosures per block are allowed on each private link only **after** the binary map. Raw sensor histories are excluded. The protocol is a conditional agreement experiment. The exponent is a statistical distance bound under these hypotheses. Physical security remains unmeasured.

## 6. What the published SKY130 records actually support

The [SKY130 design](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/DESIGN.md) uses a separate window comparator, external timing signals and an ideal supply. Its phase dates differ from those of the hybrid model. The [simulation driver](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/run.py) records first rising crossings at the two comparator latches. This section tests whether those **recorded intervals**, translated in time, admit a delayed read. There are no paired, staggered four-cell supply measurements in these data. First crossing times alone cannot exclude extra transitions. These tests are exploratory.

Set time zero at a reference early arrival on a given port. Use the same single-port interval $(a,b)$ in two hypothetical schedules, one unshifted and one shifted by a gap $d\in[0.37,0.41]$. Allow a read time $s$ with error at most 0.025. A sufficient condition for the early interval to be over, for both raw pulses to have ended, and for the late interval to contain the sample is

$$
m=\min(s-1.41,\ s-b,\ s-0.41-a,\ b+0.37-s)-0.025>0.
$$

This assumes that shifting the input shifts the interval without deformation. Physical paired operation could violate it. There are no hidden labels in the published files. The counts measure interval coverage. A physical exchange still needs to be tested.

**First rule.** Use $s=2.29$ as the fixed comparator, or $s=a_0+0.51$ with $a_0$ the first entry on that port. The offset is a nominal gap of 0.39 plus 0.12 into the late window. On 127 simulation files from the original circuit campaign, use 254 first rows for calibration, omit 127 simultaneous rows and test all remaining single-port intervals. The calibrated rule covers 2,286 of 2,286, versus 1,054 for the fixed comparator. Only one fixed time was tried as a baseline.

**Transfer and failure.** For 100 other seeds, calibrate each of 200 ports from the first quiet interval in the gain run. Evaluate all 2,000 single-port rows of the corresponding noisy test runs. The fixed comparator covers 492. The entry-based rule covers 1,999. For seed 6083, port 1, pulse index 3, the quiet entry is 1.48267 and the noisy exit is 1.64764. The worst-case sample at 2.01767 misses the earliest possible shifted exit at 2.01764 by 0.00003. This is a failure of the stated margin test. It is not a recorded hardware error.

**Revised rule.** After finding that failure, use both quiet endpoints. The choice

$$
s=\frac{\max(1.41,b_0,0.41+a_0)+0.37+b_0}{2}
$$

maximizes the symmetric timing margin in that calibration interval. This is the midpoint between its lower and upper constraints. It is a post hoc change on the first noisy test group. The same rule and the same quiet settings were then used on repetitions 01, 10 and 19 of the [separate repetition series](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/repetition/REPORT.md), including every active single-port row. These runs reuse a subset of device seeds. They supply additional simulated noise histories on previously selected seeds.

| Group | Evaluated intervals | Entry rule passes | Midpoint passes | Smallest midpoint margin |
|---|---:|---:|---:|---:|
| Noisy test, used for revision | 2,000 | 1,999 | 2,000 | 0.023950 |
| Repetition 01 | 539 | 539 | 539 | 0.035115 |
| Repetition 10 | 539 | 539 | 539 | 0.036155 |
| Repetition 19 | 539 | 539 | 539 | 0.038135 |

Both calibrated rules cover all 1,617 additional intervals. They do not demonstrate that the revised rule improves the generalization rate. Replay cannot establish actual paired timings, the entropy of private choices, the observation law, or erasure of the bit on a chip.

## 7. Reproduction

The scripts contain research fixtures and checks. They do not generate production keys. The recorded environment was Linux, Python 3.12.16 and mpmath 1.3.0. Use Python assertions. From this directory the standalone checks are

~~~sh
python3 -B certificate.py
python3 -B ../one-batch/one_batch.py
sha256sum --check SHA256SUMS.txt
~~~

For the integration tests, set `UL` to the root of this checkout. The reference programs are pinned to [Kernel-R-Unforgeable-Learning, PR 64 at 30ddd37](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/30ddd37b1bb5ff239881bc69f0e81bd9c4a963d5). Set `KR` to the root of a trusted checkout of [kernel-R at 0872fde](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929). The files are checked against pinned digests. The included manifests cover 483 CSV files. The checkouts are not modified.

~~~sh
D="$UL/learning-manufacture/key-between-two-lessons"
python3 -B native_check.py "$D/private-sum"
python3 -B traces.py "$D/reservoir-pairs"
python3 -B readers.py "$D/reservoir-pairs"
python3 -B replay.py "$KR/research/circuit/results"
python3 -B transfer.py "$KR/research/circuit"
python3 -B midpoint.py "$KR/research/circuit"
~~~

From this directory, `sh repeat.sh ../../.. "$KR"` runs all eight scripts and compares the transcripts. If the reference files have changed, replace `../../..` with a trusted checkout of the pinned PR revision. The 90-digit test checks 128 device configurations, two slot orientations, four rates and four reserve coordinates. The trace check propagates all 32 five-block sign assignments at four unequal rates, including later recharges. These finite checks supplement the continuum arguments.

The six-reader test uses a public deterministic fixture and two separate calls of the decoder, one per contact record. It uses cached responses for each of the four possible input pairs. Replay of the last two slots is implicit in this decoder. The energy calculation is checked separately. For 15 links and 81,920 blocks per link, the protocol schedules 1,228,800 four-slot blocks or 4,915,200 slots. It requires twice as many slots as the previous two-slot, one-batch proposal. All links supply at least 5,072 bits in the fixture. The six computed words agree. The check computes 60 tags and the six masked comparison rows. This run neither simulates active participants nor samples a physical noise process.

## 8. The next physical comparison

Build one link first. Freeze the calibration rule, access boundary and observation paths before the paired tests. Compare the prepared receiver, a stateless sum, and a sum with a private one-bit latch. Use the same input timings and grant equal probe access. Include the energy and reset cost of any latch, buffers, replay clocks and measurement circuitry. Record paired, staggered inputs on each device. Sample the internal drain only after both source pulses have ended. Keep the true labels solely for evaluation. Count failed or interrupted trials too.

Use separate devices and sessions for validation. Check whether a probe changes the work profile or leaves a record, whether each repeated slot has the same response, whether final readout bins overlap a decision threshold and whether the complete joint record meets the assumed leakage model. Include a deliberately unbalanced control. A single reproducible distinction on a claimed invariant trace refutes exact invariance for that implementation. A finite set of null tests cannot validate an exponentially small distance by itself.

Fresh private source behavior requires independent evidence. [NIST SP 800-90B](https://csrc.nist.gov/pubs/sp/800/90/b/final) describes source evaluation and health testing. The existing [T4 records](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS_T4.md) already give a reason to check temporal dependence. The private source, acquisition integrity, physical membership, complete implementation leakage and erasure of digital copies are still open. No priority claim or production security claim follows from this report.
