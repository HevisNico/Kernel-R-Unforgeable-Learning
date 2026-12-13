# Kernel R · Agreement from the order of two trials

**13 December 2026 · Research proposal, proofs within explicit models and reproducible software**

The previous [two-cell construction](../private-sum/README.md) hides which participant sent the early pulse on the public output. The receiver's first work jump can still identify that participant. Here the observer also gets the four **external supply traces**, including the entire recharge.

The main construction makes two changes. It keeps two consecutive trials only when their mixed orientations are opposite. It disconnects the four pumps for a fixed interval containing both trials. The four local reserves pay for the work. When the pumps reconnect, the external observer sees the same four energy debts in either order. The participants know which orientation occurred first.

This is a conditional, finite-time result. **The switch is a new assumption.** The unmodified, directly observable pump in the [original model](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) still leaks. Section 5 gives an alternative that leaves the original equations intact inside each cell and adds an isolated feeder. Section 6 covers one explicit finite-noise observation model. None of the three results establishes the electrical isolation or noise level of a fabricated device.

| Record available to a passive observer | What is established |
|---|---|
| Full public pulse waveforms | Identical on the two accepted orders under the fixed reference schedule |
| Four external pump records during acquisition and recharge | Identical with ideal disconnection and repeatable slot profiles |
| Complete final states of the four cells | Identical at the end of the pair under the same conditions |
| Exact live internal work, internal reserve levels, labelled inputs or a copy of the output | Outside the guarantee. The first work jump can suffice to identify the bit |
| Exact traces with any positive direct coupling in the stated residual model | The transmitter alone gives a distinguishing observation |
| Noisy linear records of that coupling | A quantitative bound under the measurement assumptions in Section 6 |

The [six-reader protocol](../without-issuer/README.md) now gets all its private words from the pair experiments. Each participant contributes to the result without drawing a separate 32-byte word. Private random choices are still required at the input.

**Two follow-up experiments.** [One batch for six readers](../one-batch/README.md) replaces the 17-fold parity of Section 6 with a fixed binary map. [A delayed contact](../delayed-contact/README.md) reads the order after both inputs end and extends the two-slot control of Section 3 to four slots. It separates exact state equality at release from the assumptions needed for noisy live observations.

## 1. The accepted event

Alice and Bob each make one binary choice per slot. Zero schedules an early pulse and one a late pulse. The joint readout publishes the sum $x+y$. Fix two consecutive slots **before** observing them. Write $U=(0,1)$ and $V=(1,0)$. Retain precisely the following cases.

| First slot | Second slot | Public sums | Alice keeps | Bob keeps |
|---|---|---|---:|---:|
| $U$ | $V$ | 1, 1 | 0 | 0 |
| $V$ | $U$ | 1, 1 | 1 | 1 |

If both sums equal one, either participant can check whether their own choices differ. The pass flag may be public. Alice uses her first choice. Bob complements his first choice. All other blocks are discarded. Recharge every block on the same schedule, including failures.

**Source lemma.** Conditional on a fixed public setup, let both slots independently follow the same joint distribution $\pi$ on the four input pairs. Alice and Bob may be biased differently or correlated within a slot. The two retained cases have probabilities $\pi_U\pi_V$ and $\pi_V\pi_U$. The acceptance probability is $2\pi_U\pi_V$. Whenever positive, the retained bit is fair. This argument also applies if the two slots are exchangeable. No guaranteed positive yield follows from exchangeability alone.

For a whole word require the joint law to be invariant under independent reversals of every accepted block, including all additional observations being granted. Independent blocks with the preceding property suffice. Their laws may differ across blocks. For any fixed public selection mask with $s$ retained blocks, these swaps act transitively on the $2^s$ retained words. Once the physical record is shown invariant, each word therefore has conditional probability $2^{-s}$. A fixed batch and selection of the first required successes preserve this conclusion. A pass flag and both public sums may be recorded. An additional record that labels the private first orientation invalidates the symmetry.

A test distribution with probabilities $(6,5,2,3)/16$ for $(00,01,10,11)$ gives each retained orientation mass $10/256$. Reversing odds of $9:1$ between the two slots instead gives weights $81:1$. Repeating a single fair accepted bit eight times gives only two words. These controls separate order symmetry, marginal balance and joint uniformity.

## 2. Four cells and one switch schedule

Use the prepared states and nominal thresholds of [PR 64 at 3edf6fd](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3edf6fdc2d81fab401760b01920c778495c320e5/learning-manufacture/key-between-two-lessons/private-sum/README.md). Fabrication parameters are fixed independently in the relative 0.3% box. A and B are transmitter cells, R receives their outputs on its two outside ports, and G emits the public sum. The private boundary includes the two source commands, local choices, internal currents, routing and computation. The receiver only sees canonical pulses. The four public power interfaces can be monitored separately.

Each prepared transmitter uses its trained middle port, with gain $1.2e^{0.6+\epsilon}$ for $-10^{-5}\le\epsilon\le9\cdot10^{-5}$, recovery 1.1 and resting charges. Its FIRE latency lies in $(0.451,0.452)$. Its sensor MARK ends before FIRE and ERROR is protected. A 12-unit slot has the following absolute dates relative to its start.

| Operation | Time or rule |
|---|---|
| Private trigger of each transmitter | 0.75 for zero or 1.14 for one |
| Transmitter to R delay | Between 0.01 and 0.03 per route |
| Actual early and late arrivals | Inside $[1.14,1.30]$ and $[1.57,1.64]$ respectively |
| R fires at $F$ | Its output reaches G twice, at $F+d_1$ and $F+d_2$ |
| Fixed delay ranges | $d_1\in[0.005,0.015]$, $d_2\in[0.666,0.672]$ |
| G middle reference pulses | One in $[1.445,1.455]$, one in $[3.895,3.905]$ |
| Public decoder | Zero if G's first FIRE precedes 1.88, otherwise two if its second precedes 4.343, otherwise one |

These are the two-cell dates shifted by one unit. Both reference pulses and link parameters are held fixed across the comparisons. In a split, both R copies fall entirely under G's protection. G's two side gains and recovery are capped. Its output pulses occur at the two reference dates plus its own fixed middle latency. The public waveforms agree at every instant. All four cells return to their prepared modes, charges, gains and recovery by time 6.2. The queues and active currents are empty. Only energy can differ. The prior proof of these guard conditions requires power gates to stay open, which we check below for the modified law.

### Energy budget

Use $Y=100-E$. Let $W(t)$ be the nonnegative [work in the native field](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/proof/lean/KernelR/Hybrid.lean). Replace **only the energy field during operation** by

$$
Y'=W-k(t)Y,\qquad P_{\rm external}=k(t)Y.
$$

The native coefficient is 10. Our main schedule has $k=0$ on $[0,24)$ and $k=10$ on $[24,25)$. Repeat this fixed schedule. The first block starts after at least one unit of idle recharge with $E\ge99$. The switch and its clock are ideal in this model. The exposed records include all recharge transients.

The following bounds hold from the prepared states until a hypothetical first power failure.

- For one sensor, the admitted raw work until MARK is $0.975+\tfrac12\int(m-0.025)\,dt$, at most $0.975(1+0.021/2)$. The protected drain is 0.975. There is no actuation movement. The total is below 1.961.
- For a main READY passage starting at rest, admitted work through FIRE is $0.9+\tfrac12\int(q-0.1)\,dt\le0.9+0.45\Delta t$. Idle time at exact rest may be skipped. FAST and SLOW together cost $0.75+1.1\ln(2.5)/1.1<1.668$.
- Each transmitter has one sensor and one READY interval of length below 0.452. R has two sensors and a driven interval below 0.905. G has four sensor cycles and two firings. Its first driven interval is below 0.452. For the second it is enough to count 0.629, from the earliest normal reopening to the latest second FIRE. In the early-rejection case both copies expired before reopening, so the second interval starts at the second reference.

The per-slot bounds in order A, B, R, G are $b=(4.8,4.8,7,14)$. Thus even two consecutive worst-case gate slots leave $E>99-28=71$. This excludes a first power failure. After one idle recharge unit the deficit is below $29e^{-10}<1$. This proves indefinite reuse in the stated model, including rejected trials.

### Exact public record

Fix a physical device and repeat the same slot schedules for each given input pair. For cell $i$ let $w_i(U),w_i(V)$ be the integrated work of those slots. The work profiles are independent of incoming reserves because the power gates stay open. During acquisition each public pump draws zero. At the end of acquisition

$$
Y_i(24)=Y_i(0)+w_i(U)+w_i(V)
       =Y_i(0)+w_i(V)+w_i(U).
$$

For $0\le s<1$, the complete recharge profile is $10Y_i(24)e^{-10s}$. Each individual pump therefore agrees over the entire block. The equality includes the turn-on value and the common turn-off date. All other state coordinates have already returned to their prepared sections. The two histories have identical full cell states at release, even when the four devices are mismatched. By induction later slots cannot reveal the swap. One can give the observer the complete work totals per cell and the unordered pair of inputs for every block.

The equalities are pointwise for repeatable profiles. A distributional version allows private jitter if the **complete slot records**, including the timing variables needed to compute work, can be exchanged without changing the prior probability or the public records. The timing windows alone ensure correct public decoding. They do not imply this additional symmetry.

## 3. What fails when the boundary changes

The test device in `check.py` has two distinct internal FIRE dates, 2.005301607761 and 1.995239613978. Both yield public dates 1.901454922683 and 4.351454922683. A canonical pulse has a fixed shape and support, so these dates specify the full public current.

| Test | Result in native units |
|---|---:|
| Receiver work in the two mixed slots | 6.651729705552 and 6.645681740607 |
| Gap in initial refill rate if recharged after one slot | 0.060479649451 |
| Two-slot receiver work in either accepted order | 13.297411446159 |
| Receiver debt gap with a 0.003 delay on Alice's second trigger only | 0.000903695916 |
| First local receiver work jump on the two ports | 50.909396860 and 51.207600820 |

A live internal work trace still reveals the early port on this fixture. The ideal switch moves the electrical observation boundary. Control power, radiation, ground coupling, stored logs and access to a participant are outside the equations.

**Strict counterexample for finite isolation.** Suppose during acquisition the pump retains coefficient $k=10\lambda>0$. Consider transmitter A alone. Its work profile for a late command is a translation by $d=0.39$ of its early profile. Set $L=12$ and $J=\int_0^L e^{-k(L-t)}W_{\rm early}(t)\,dt>0$. Exchanging the early and late slots changes the terminal deficit in absolute value by

$$
(1-e^{-kL})(e^{kd}-1)J>0 .
$$

Even a single exact refill reading can then distinguish the two orders. The example at $\lambda=10^{-8}$ gives a gap of about $2.17\cdot10^{-13}$ in the transmitter deficit. A detector with unbounded precision cannot be dismissed because this is small. Section 6 specifies what changes under a bounded measurement model.

## 4. Six readers using only pair material

Each of the 15 links between six readers collects 4,864 accepted first-orientation bits, most significant bit first, for 608 bytes. The two participants compute these bits independently from their own first choices and the two public sums. A specified batch that yields too few successes aborts. Each trial is used once.

The original six-reader experiment had 512 bytes per link and a separate 32-byte contribution drawn by every participant. The extra 96 bytes here supply two **distinct** directional contributions. They are necessary for the independence argument of this construction. No optimality claim is made.

| Raw bytes on each edge | Projected bytes | Use |
|---:|---:|---|
| 176 | 160 | Public row mask |
| 160 | 144 | Four independent authentication pairs |
| 176 | 160 | Separate laboratory agreement check |
| 48 | 32 | Contribution assigned to the lower endpoint |
| 48 | 32 | Contribution assigned to the upper endpoint |

Use the same field as [the reference arithmetic](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3edf6fdc2d81fab401760b01920c778495c320e5/learning-manufacture/key-between-two-lessons/moments.py), with polynomial $x^8+x^4+x^3+x+1$. For each block of $n$ bytes $v$ release internally the first $n-16$ moments $\sum_{j=1}^n j^r v_j$, $0\le r<n-16$, using byte representations for field elements. Any $n-16$ columns form an invertible Vandermonde matrix. Consequently each projected word stays uniform conditional on at most 16 exposed byte positions of its own block, for initially uniform raw bytes. This includes adaptive named positions, by fixing a feasible query transcript. General linear leakage is a different observation model.

Let $Q_i$ be the XOR of the five directional words assigned to participant $i$, and $K=\sum_i Q_i$. If every node has a private incident edge, each $Q_i$ has at least one free uniform summand. Different readers use disjoint directional words even on a shared edge. The $Q_i$ are then jointly independent and uniform conditional on the specified disclosures. They are independent of all row, authentication and diagnostic masks. Every endpoint still knows the complete material of its own links. The security claim concerns an outside observer with honest participants.

The rest of the [reference agreement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3edf6fdc2d81fab401760b01920c778495c320e5/learning-manufacture/key-between-two-lessons/without-issuer/README.md) applies unchanged. With $P_e$ the 160-byte masks, publish six rows

$$
Y_i=L_i(Q_i)+\sum_{e\ni i}P_e,\qquad
[L_i(q)]_j=(2+\mathbf1_{i=j})q,\quad j=1,\ldots,5 .
$$

Their sum has words $M_j=Q_j+2K$. Reader $j>0$ computes $(M_j+Q_j)/2$. Reader zero computes $(Q_0+\sum_{j=1}^5M_j)/3$. Operations are bytewise in the field.

### Sharp graph boundary in the ideal model

For connected private edges, choose any desired key shift $\Delta$. Change $Q_0$ by $3\Delta$ and each other $Q_i$ by $2\Delta$. Each change can be applied on one private directional word of its endpoint. The sum of the six induced row changes is zero. On a private spanning tree, cancel a leaf's row change with its incident mask and pass the discrepancy to the parent. At the root it vanishes. The laboratory comparisons have zero total change as well, so apply the same procedure with the separate masks. All authentication words, public messages and tags can remain fixed. Invert the free moment columns to realize these changes in actual raw bytes with exposed positions frozen. Reverse the corresponding whole pairs of slots. These operations are bijections on equiprobable inputs, preserving the public pulses, four external supplies and every terminal block state. Thus each possible key has conditional probability $2^{-256}$ in this ideal model.

For disconnected private edges choose a nonempty component $S$ excluding node zero. Sum its public rows, removing the known crossing masks. For a coordinate $j\in S$, substitute $Q_i=M_i+2K$ for $i\in S$. The remaining coefficient on $K$ is $2+4(|S|\bmod2)$ in the byte field, either 2 or 6. It is invertible, so the view determines the result. A single physical failure that exposes a cut can invalidate the whole construction.

The deterministic test leaves ten links fully exposed and uses the five private edges of a star centred on participant 1. It realizes all 256 single-bit changes of the result by reversing actual accepted blocks on that star. Between 6,978 and 7,358 accepted blocks change in the different alternatives. All 16 initially frozen bytes of every block on each changed link stay fixed. The test compares complete time-indexed pulse and recharge records, keep masks, rows, authentication inputs, diagnostic rows and six recoveries. It recomputes all 60 tags for the baseline and three alternatives. The theorem covers arbitrary key changes by linearity and the source symmetry.

## 5. An alternative that retains the original cell equations

This separate construction preserves $E'=10(100-E)-W$ inside each cell. It requires an **additional isolated energy store per cell**, the exact calibration of PR 64 and extra transmitter firings. It is considerably more timing-sensitive than the pump pause.

Let $Y=100-E$ and let $Z$ be the deficit of a local feeder, also of capacity 100 in model units. Its only load is the unchanged inner pump. During a pair,

$$
Y'=W-10Y,\qquad Z'=10Y,\qquad (Y+Z)'=W.
$$

The public feeder input is disconnected. At the prescribed refill time, use $Z'=10Y-10Z$ while $W=0$. The observer sees the feeder input $10Z$, including the entire transient. There is no direct view of the inner pump, the feeder voltage during acquisition or either private transmitter route.

Use the two public calibration trials of [PR 64, Section 4](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3edf6fdc2d81fab401760b01920c778495c320e5/learning-manufacture/key-between-two-lessons/private-sum/README.md#4-exact-calibration-including-the-reserve). Each transmitter is assigned two possible dates of arrival at R. On a split, R always fires at the same instant, and its own terminal deficit is exactly the same for either orientation. G follows the same entire trajectory for fixed references.

A transmitter needs its own energy correction. Let its early command time be $t$, its late command time $t+d$ with $0<d\le0.5$. Subtract the known firing latency and link delay from the requested arrival dates to get the command times. Give the transmitter a second, local-only command.

| Bit | First command | Second command |
|---|---:|---:|
| 0 | $t$ | $t+3+\eta$ |
| 1 | $t+d$ | $t+3$ |

Set $\eta=\ln(1+(e^{10d}-1)e^{-30})/10$. The minimum gap exceeds 2.29, so both episodes have the same work profile. A fixed route forwards only firings before slot time 2. Both first firings qualify. Both later firings remain private. Any physical record of the second command must be included in the private boundary.

The integrating factor for the unchanged reserve weights each episode by the exponential of ten times its start date. The exact identity

$$
1+e^{30}e^{10\eta}=e^{10d}+e^{30}
$$

equates the final transmitter deficits. In the numerical examples $\eta$ lies between approximately $3.78\cdot10^{-13}$ and $5.72\cdot10^{-13}$ native units. This represents a serious hardware obstacle.

Over the two slots, each cell's unweighted total work also agrees because each orientation occurs once. Equality of $Y$ at release plus equality of $Y+Z$ gives equality of $Z$. With initial deficits at most one each, the total never exceeds 30. A transmitter with two episodes uses under 9.6 per slot and the other bounds are unchanged. During the idle refill at elapsed time $s$,

$$
Y(s)=Y(0)e^{-10s},\qquad Z(s)=e^{-10s}\big(Z(0)+10sY(0)\big).
$$

Both deficits are below one after one unit. The external supply record is identical for accepted reversals. This comparison separates the original cell law from the additional assumption that the feeder is isolated during private work. Direct observation of its internal load recovers the earlier counterexample.

## 6. A conditional bound for nonzero coupling

This section concerns the pump-pause design with a constant residual coefficient $k=10\lambda$ during the 24-unit acquisition, $0<\lambda\le1$, and the ordinary coefficient 10 during the one-unit refill. It allows carry-over of the reserve into future blocks. The observer **does not** receive exact reserve readings in this section.

### Measurement assumptions

Condition on the setup, public references, public selection record and all unused or rejected choices. For the private links, assume independently fair selected orientations under this conditioning. Use fixed, repeatable profiles for each input pair. One may grant any other side record that preserves those hypotheses before the following measurements.

Let $P$ denote the vector of external pump traces over the full fixed campaign, including every recharge. The observer can choose a fixed finite set of linear measurements represented by $A$, from the joint time-and-cell $L^2$ space into Euclidean space, with operator norm at most one. For example these could be integrals against orthonormal measurement functions. The record is

$$
AP+\xi,\qquad \xi\sim \mathcal N(0,\sigma^2 I)
$$

with independent noise, also independent of the source. The observer also sees the public protocol. An unlimited number of repeated measurements with independent noise on the same direction, arbitrary noiseless point readings, correlated electronics noise or terminal readout require a different bound. The assumed norm and noise scale must be justified jointly for the actual observation apparatus.

### A bound that accounts for memory

For a single accepted block use a sign $z=+1$ for $UV$ and $-1$ for $VU$. Subtract the average of the two work functions. In cell $i$ the coefficient of $z$ is $g_i=(W_U-W_V)/2$ on the first slot and its negative translated by 12 on the second. Its integral is zero. Its positive and negative masses over the pair are at most $b_i$ each. The corresponding change of deficit is the convolution with the decay kernel. Its absolute value is at most $b_i$ throughout the block. At the end of the pair it is at most $c b_i$, where

$$
c=(1-e^{-12k})/2.
$$

Indeed the two copies contribute the factor $1-e^{-12k}$ times a weighted integral of $g_i$ on one slot. Both positive and negative parts on that slot have mass at most $b_i/2$.

Let $B=\lVert b\rVert_2$. The acquisition part of the pump coefficient has squared norm at most $24k^2B^2$. The first refill adds at most $5c^2B^2$ because $\int_0^1 100e^{-20s}ds<5$. The remaining deficit is at most $cBe^{-10}$ in norm. After each subsequent block the inherited coefficient has norm at most $e^{-10}$ times the previous norm. For a time-dependent decay $0\le r(t)\le10$ the squared norm of the pump response to a unit initial deficit is bounded by

$$
\int r(t)^2 e^{-2\int_0^t r(v)dv}\,dt \ \le\ 5 .
$$

This follows by replacing $r^2$ by $10r$ and integrating the derivative of the exponential. For each fixed lag the different input blocks have disjoint output blocks. The triangle inequality over lags bounds the operator norm of the full map from orientation signs to the measured signal by

$$
L=B\left(\sqrt{24k^2+5c^2}+\frac{\sqrt5\,c}{e^{10}-1}\right)<2500\lambda .
$$

The same bound works for a direct sum of disjoint link histories. The measurement operator is applied to the entire array. A common electrical interaction that changes the work profiles is outside the direct-sum hypothesis.

### From analog records to an agreement bound

After deducting the known conditional offset, write the record as $Hz+\xi$ with $\lVert H\rVert\le L$. An observer of independent scalar channels $Lz_j+\xi_j'$ with the same noise variance can simulate it. Multiply by $H/L$ and add independent Gaussian noise with covariance $\sigma^2(I-HH^\top/L^2)$. This matrix is positive semidefinite. Thus the scalar observations are at least as informative, despite the original inter-block memory.

For one fair sign the expected absolute posterior mean in the scalar channel is the total variation distance of the two Gaussian laws,

$$
\rho=\operatorname{erf}\big(L/(\sqrt2\sigma)\big)\le L/\sigma.
$$

The two densities cross at zero, which gives the formula by integration. For a product of $m$ signs from disjoint trials, the conditional means multiply, so their expected absolute value is $\rho^m$. Use these products, equivalently XORs of $m$ bits, before the field projection. Each resulting bit is within $\rho^m/2$ in joint total variation of uniform independent of the observation. The disjoint groups give distance at most $N\rho^m/2$ for all $N=15\cdot4864=72{,}960$ bits by a product telescoping bound.

Now apply the same protocol and permitted disclosures to these words and to the ideal independent words. The ideal connected-graph result applies to the latter. Total variation cannot increase under the common computation. Replacing the ideal public-view marginal by the actual one costs at most the same distance. For a fixed connected disclosure pattern and the stated success conditioning this gives

$$
d_{\rm TV}\big((K,V),\ \mathcal U_{256}\otimes\operatorname{Law}(V)\big)\le N\rho^m .
$$

Here $V$ includes the permitted named byte disclosures **after** the XOR stage. No additional unmodelled leakage from the computations or underlying private raw flags is included. This bounds statistical distance under the measurement model. The physical security level remains unknown.

### Hypothetical example

If $\lambda\le10^{-8}$ and $\sigma\ge0.01$ in these normalized units, $\rho\le1/400$. For $m=17$ the rational bound gives $72{,}960/400^{17}<2^{-128}$. Neither parameter has been measured on a chip. The following sensitivity calculation uses the tighter expression for $L$.

| Assumed coupling | Assumed noise scale | Upper bound on $\rho$ | Sufficient parity length from the tighter expression |
|---:|---:|---:|---:|
| $10^{-8}$ | 0.01 | 0.001945 | 17 |
| $10^{-6}$ | 0.01 | 0.192520 | 61 |
| $10^{-5}$ | 0.01 | 0.985134 | 6,672 |

The calculation is intentionally sensitive to the observation assumptions. If the record gives the parity itself, all individual bits can still look fair while the retained result is completely known. No claim follows from individual-bit prediction tests alone.

## 7. Reproduction

The core tests use Python 3.10 or later and the standard library. The recorded runs used Python 3.12. Run in this directory.

```sh
python3 -B check.py
python3 -B six.py
python3 -B bounded.py
python3 -B channel.py
python3 -B live.py
python3 -B live.py --amplified
```

- `cells.py` computes actual trigger and FIRE dates and analytic work segments for prepared cells. `check.py` exercises 8,192 parameter and timing fixtures, all four ordered inputs per fixture, plus negative controls. The inequalities in Section 2 use the guard bounds proved in the linked PR. Finite tests alone would not prove the continuum statement.
- `six.py` uses a deterministic biased fixture, with probabilities 1/4 at the lower endpoint and 3/4 at the upper one. A block passes with probability 9/128. In the recorded fixture the links yielded 5,672 to 5,889 passes each, above the 4,864 needed. The 256 alternative results are generated centrally for comparison. An optional `--fresh` run uses fresh operating-system draws and omits the alternative-history test.
- `live.py` starts six readers and fifteen pair workers. Each reader makes its own operating-system calls. Each pair worker sees the two private input streams of one link. The public coordinator receives waveform and refill records, keep masks, public rows, directed tags and masked comparisons. It receives no result or digest. The recipients verify all 60 directed tags. The test uses an honest coordinator and one shared operating system. Privileged access to the host can expose the whole experiment. This code has no secure storage, secure erasure or side-channel hardening.
- The base live run uses 1,228,800 two-slot blocks. The amplified run uses 20,889,600 blocks for 17 disjoint batches and combines the raw words by XOR. Both modes cache the four analytically solved slot profiles of each fixed device. Public records use bitsets of time indices for each pair of output waveforms and energy totals. Together with the initial deficit and the fixed pump schedule these determine the entire ideal external record. This is a simulation, with no electronic acquisition hardware.
- `bounded.py` checks the rational bound and runs a separate deterministic parity experiment. `channel.py` tests the linear memory decomposition over 32 five-block sign vectors at four couplings with disjoint normalized time-bin measurements. The live test exercises the agreement computation. It does not sample a physical observation channel or validate the noise hypotheses.
- `reference.py` optionally checks seven files against [commit 3edf6fd](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/3edf6fdc2d81fab401760b01920c778495c320e5). It compares 512 four-cell profiles against 90-digit calculations, checks the isolated feeder design on 64 devices, and compares all original masks, rows, tags, diagnostic messages and recoveries with PR 64. On the public T4 fixture, 67 groups of four fifth-pulse flags give three passes and two unused flags. The recordings have zero private entropy for anyone who has the file. They cannot supply a secret.

To reproduce all seven transcripts, run the following commands from this directory with Python assertions enabled. The last comparison uses mpmath 1.3.0 and verifies the seven reference files in this checkout before importing them. If those files have changed, replace `../../..` with the path to a trusted checkout of the pinned revision.

```sh
python3 -m pip install mpmath==1.3.0
sh repeat.sh ../../..
sha256sum --check SHA256SUMS.txt
```

With no argument, `sh repeat.sh` runs the six standalone comparisons. The supplied logs contain counts and controls only.

## 8. What would falsify the physical claim?

A first device test should hold the public references fixed, randomize the order of the two mixed slots, and compare the entire four-feed record including turn-on, steady recharge and switch transitions. Include ground and control power and check the deliberately unbalanced single-slot control. Test drift and coupling across repeated sessions and devices. Keep the true orientations only in sacrificial evaluation runs. A reliable distinction on a permitted measurement falsifies exact invariance for that implementation.

The [existing circuit description](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/DESIGN.md) specifies different dynamics and an ideal supply. It provides no measured isolation or noise floor for this proposal. A practical claim requires a validated source law, an electrical implementation of buffering, a quantified joint observation channel and a separate assessment of the digital processing. No key from these experiments should be used to protect data.
