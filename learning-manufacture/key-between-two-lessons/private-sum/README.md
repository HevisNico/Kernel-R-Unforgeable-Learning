# Kernel R · A public sum from two private arrivals

**13 December 2026 · Research note, proposed proofs and reproducible tests**

Each participant sends one canonical pulse to a separate input of the same Kernel R cell. An early pulse represents zero and a late pulse represents one. A second cell emits two public pulses. Their dates reveal the arithmetic sum. On a fixed output cell with the same reference pulses, **01 and 10 give identical public current at every instant**. This holds across the allowed arrival windows and independent receiver tolerances.

This construction replaces the ideal joint count used by [the six-reader experiment](../without-issuer/README.md) with two hybrid cells and two fixed routes. It still needs a private region. The first cell's instantaneous work can identify the sender even if the observer never sees the two individual inputs. Section 5 gives an explicit example.

| Property | Time windows | Exact calibration |
|---|---|---|
| Input dates | May vary independently inside windows | Four device-specific dates, two per participant |
| Public current of the second cell | Same for 01 and 10 | Same for 01 and 10 |
| First cell's emitted current | May distinguish orientations | Same for 01 and 10 |
| Whole trajectory of the second cell, given the same initial state and routes | May distinguish orientations | Same for 01 and 10 |
| Final snapshot of both cells | Same except possibly the two reserves | Same, including both reserves |
| Live work of the first cell | Can distinguish | Can distinguish |

In the calibrated version the first cell alone is sufficient if a single exactly timed output is acceptable. The second cell makes public readout robust to errors in the input dates. Both versions use one pair of cells repeatedly without resetting their learned gains.

These are results for the [hybrid cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) and [work and snapshot definitions](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/proof/lean/KernelR/Hybrid.lean). The finite inequalities have rational certificates. The trajectory arguments below are written proofs. There is no new Lean theorem, transistor-level validation or silicon measurement.

## 1. Observation model and wiring

Call the private receiving cell $R$ and the output cell $G$. Both have outer ports A and B and a middle port C. All dates use the model's time unit. One operating slot lasts 12 units.

| Path | Arrival date in the slot |
|---|---|
| Alice to R.A, Bob to R.B | Each chooses $[0.14,0.30]$ for 0 or $[0.57,0.64]$ for 1 |
| First copy of R's firing at $F$ to G.A | $F+d_1$, with $d_1\in[0.005,0.015]$ |
| Second copy of that same firing to G.B | $F+d_2$, with $d_2\in[0.666,0.672]$ |
| First reference pulse to G.C | $p\in[0.445,0.455]$ |
| Second reference pulse to G.C | $s\in[2.895,2.905]$ |
| G to the public wire | Both native output pulses, without filtering |

The two routes always deliver, with no test of identity, value or order. The references run on a public schedule. No program examines $F$ to decide what to send. The external decoder sees the two G firing dates $P_1,P_2$ and uses the following rule.

| Condition in priority order | Public value |
|---|---:|
| $P_1<0.88$ | 0 |
| Otherwise, $P_2<3.343$ | 2 |
| Otherwise | 1 |

A public observer may have unbounded resolution on this wire, see the reference schedule and know the device parameters. It can retain the waveform forever. For the window theorem the observer has no probe on R, the internal routes, the two incoming wires, the controller memories or either live supply. Under exact calibration the observer can additionally inspect the internal routed pulses, all of G at every instant and the final state of R. The incoming wires and R's live state and supply are still private.

The comparison keeps the physical devices and public references fixed between the two histories. To interpret it probabilistically, any extra public record and reference choices must preserve the symmetry of the two assignments. In particular a clock that encodes a private bit invalidates that model. There is no active probe or feedback from the public output into the private region.

## 2. Preparing both cells

Use nominal thresholds and canonical pulses, with fixed independent fabrication parameters in the relative ±0.3% box. All initial states allowed by `BirthState` are included. The two cells can differ. The input gain $M_i$ of a sensor and the learned gain $g_i$ of the main unit are different quantities.

Write $a=\ln4$ and $p_0(t)=a e^{-at}$ on $[0,1)$, zero elsewhere. A READY charge responds by

$$
h(t)=\frac{a}{a-1/2}\left(e^{-t/2}-e^{-at}\right), \quad 0\le t\le1 .
$$

Afterward its excess is $h(1)e^{-(t-1)/2}$. The response increases on $[0,1]$ since $a e^{-a}>\tfrac12e^{-1/2}$ and the derivative terms have decreasing ratio. In particular $h(1)<0.558$.

### Guards

A sensor starting READY at $0.025+\delta$, $|\delta|\le10^{-5}$, has charge $0.025+\delta e^{-t/2}+M_i h(t)$ until MARK. Bounding $M_i$ at the two fabrication endpoints brackets MARK in $(0.019,0.021)$. The derivative at threshold is positive. MARK, SILENT and ERROR then last

$$
\frac{\ln(5/4)}{L_{m,i}},\qquad \frac{\ln8}{L_{s,i}},\qquad \frac{\ln4}{L_{e,i}} .
$$

MARK finishes before 0.042. ERROR starts after 1.095. The sensor is READY again at exactly 0.025 before 1.26. The original raw current has expired. If completely exposed, ERROR adds 0.6 to log-gain. A full MARK under main protection adds 0.1 to recovery. Both changes project onto their respective caps.

The maximum work per sensor, including movements, is bounded by the maximum of $M_i a,1.5L_{m,i},0.8L_{s,i},0.9L_{e,i}$, below 52. With three sensors and the largest main contribution, total work is below 174. The field $E'=10(100-E)-W$ points inward at 50 and is nonpositive at 100. Thus the power gate stays open, including during preparation. This is a local bound consistent with [HybridWork.lean](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/proof/lean/KernelR/HybridWork.lean).

### Public schedule

Keep inter-cell forwarding inactive during preparation. Enable the two causal routes for operational slots only. This time-dependent wiring is specified in advance.

1. Wait until absolute time 2. Any permitted initial ERROR has finished before 0.001 and added at most $8\cdot10^{-5}$ to the corresponding log-gain. Thus the initial log offset carried into training is in $[-10^{-5},9\cdot10^{-5}]$.
2. On each cell send one pulse to A, B, A, B, C at times 2, 26, 50, 74, 98 respectively. Each pulse is silent. The largest initial gain at an arrival is at most $1.2e^{9\cdot10^{-5}}$. The excess main charge left from an earlier pulse is below $10^{-5}$ at the next arrival, by 23 units of free decay. The peak bound is below 1. All five doses are complete.
3. At $122+24j$, $j=0,\ldots,10$, send a C pulse to each cell and an A pulse 0.65 later. The trained central gain is $G_C=1.2e^{0.6+\epsilon}$ with the offset range above. Its latency $f_C$ lies in $(0.451,0.452)$ even with the first small charge offset. The C MARK has finished by FIRE. C's ERROR is protected. A's MARK lies inside FAST and its ERROR ends before 1.91. Even the earliest possible reopening is later than 2.28. Each pair adds 0.1 to recovery until the eleventh pair reaches the cap of 1.1. The slowest recovery takes less than 13 units from the input.
4. Only on G, send three more C pulses at 386, 410 and 434. After each one, send a pulse to each of A and B at offset 1.24. At recovery cap, reopening is at $f_C+1+\ln(2.5)/1.1$, strictly between 2.283 and 2.286. The two raw pulses have ended by 2.24, and neither ERROR starts until after 2.335. Hence the side inputs add no main drive and each receives a complete dose up to its cap. Five outer doses in total would give at least $0.3e^{3-10^{-5}}>4.012$, so G's two outer gains are now at their own caps.
5. The first operational or calibration slot may start at absolute time 458. Both cells are at main charge 0.1, all sensors are READY at 0.025, and there is no active current. Both recoveries equal 1.1. The receiver gains are $g_A,g_B=0.3e^{1.2+\epsilon_i}\in(0.995,0.997)$. Both middle ports have their own trained $G_C$. The reserves may differ.

From now on a FIRE at $t$ closes admission until $t+1+D$, where $D=\ln(2.5)/1.1\in(0.832,0.834)$. The main charge returns to 0.1 exactly.

## 3. Window theorem

**Claim.** Every allowed operating slot decodes to the sum of the two input bits. For a fixed output cell and fixed references, all mixed inputs produce precisely the same analog output waveform, independently of their exact arrival dates, the receiver parameters and both internal delays.

### Receiver

Before either raw pulse expires, the excess main charge is the sum of $g_i h(t-t_i)$ over arrived inputs. The following intervals follow by evaluating the positive, increasing responses at the boundary dates.

| Inputs | R firing interval | Bracketing ages at the two tests |
|---|---|---|
| 00 | $(0.67,0.84)$ | At most 0.53 each, then at least 0.54 each |
| 01 or 10 | $(0.94,1.045)$ | At most 0.800 and 0.370, then at least 0.745 and 0.405 |
| 11 | $(1.10,1.18)$ | At most 0.53 each, then at least 0.54 each |

In each row, at the lower time the upper bound on the excess is below 0.9. At the upper time the lower bound is above 0.9. All ages at crossing are between 0.042 and 1. Each MARK has ended and neither ERROR has started. Both ERROR sections occur under protection. The raw currents expire before reopening. There is exactly one FIRE, with no learned change.

### Output cell

In the absence of an advance, the first public date is $P_1=p+f_C\in(0.896,0.907)$. The corresponding reopening $r=P_1+1+D$ lies in $(2.728,2.741)$. The second reference alone yields $P_2=s+f_C\in(3.346,3.357)$.

**00.** The first copy arrives by 0.855, while the central pilot is still driving. If no FIRE had occurred by 0.88, the excess there would be at least

$$
G_{C,\min}h(0.425)+3.988h(0.025)>0.9 .
$$

Consequently $P_1<0.88$. Also $P_1>F+d_1$, since the reference alone cannot fire that early. The delayed copy expires at or before $F+1.672$, before even this advanced reopening. The second reference is unaffected.

**01 or 10.** Both copies arrive after the ordinary first public FIRE. The later one expires by $1.045+1.672=2.717$, strictly before the earliest reopening 2.728. Both are entirely rejected by the main admission gate. The sensors can still drain, but both side gains and recovery are capped. The power gate stays open. Thus the complete public current is exactly

$$
I_{01}(t)=I_{10}(t)=p_0(t-p-f_C)+p_0(t-s-f_C)
$$

for every real $t$. Equality includes both arrival jumps and both cutoffs. The result uses the native output pulse law, which assigns the same waveform to each firing.

**11.** The first FIRE is ordinary. The first copy expires before reopening. The second copy remains active for a duration $\delta=F+d_2+1-r\in(0.025,0.124)$ after reopening. Its remaining raw charge, even ignoring leak, contributes at most $4.012(4^{0.124}-1)/4<0.19$. It cannot trigger a separate FIRE. It ends by 2.852, before the second reference. Its residual and the reference together stay below threshold through the first 0.2 units of that reference. If still READY at $s+0.435$, the excess there would be at least

$$
G_{C,\min} h(0.435) + 3.988(a/4)\,0.025\,e^{-(3.34-2.728)/2} > 0.9 .
$$

This uses the original age of the remaining pulse after reopening. It proves $P_2<3.34$. The second public cutoff is strictly separated from both ordinary cases.

**Reuse.** Each reference MARK ends before its corresponding FIRE. The middle ERRORs are protected, even with either advance. Any earlier side MARK or ERROR can only act against already saturated parameters. The main and sensor gates therefore return to their prepared conditions. There are no overlapping arrivals on a single port. Concurrent side events leave all physical coordinates continuous and cannot change learned settings. Threshold ties on different sensors do not require a sorting convention. All work, outgoing currents and pending routes have ended by 5.2.

Only the reserves can still differ. The next slot works identically on every incoming reserve in $[50,100]$. Induction therefore gives the same public waveforms under any collection of mixed-input swaps, provided common references and unchanged trials keep the same external schedules. At the 12-unit slot boundary each deficit $100-E$ is at most $50e^{-68}<2^{-92}$. Any readout with one bin covering that entire interval at the upper end also agrees. An exact observer can still distinguish nonzero reserve gaps. The next section removes those gaps in the ideal calibrated case.

## 4. Exact calibration, including the reserve

**Claim.** For every prepared receiver in the stated fabrication box there exist two fixed arrival dates for each participant, one per bit. Each participant needs only its own choice. For 01 and 10 the receiver fires at exactly $F=1$ and has identical complete state after reopening. Its entire emitted current therefore agrees. With the same internal delays and public clock, G has the same complete trajectory in the two histories. These claims require exact settings.

### What the sensor contributes

Let $U_i$ be the exponentially weighted sensor work of one protected cycle on receiver port $i$, relative to the raw arrival. There is no actuation movement. With $\tau_i$ the MARK onset and $t_i(m)$ the descending time at charge $m$,

$$
U_i=\int_0^{\tau_i}e^{10u}M_i a e^{-au}\,du
    +\int_{0.025}^{1}e^{10t_i(m)}\,dm .
$$

The second integral parameterizes drain by lost charge across all three protected sensor phases. The ERROR drain alone gives $U_i>e^{10.95}(0.05+0.025 e^{0.74})>5800$, because reaching 0.05 from 0.1 takes at least $0.075/1.003>0.074$. For any two ports the descent times at equal charge differ by at most

$$
0.002+1.23(1/0.997-1/1.003)<0.0094 .
$$

This bounds the ratio of the two drain integrals by the exponential of ten times that difference. The first integral is below 1.4. Consequently the larger of the two $U_i$ divided by the smaller is below 1.10. This comparison allows independently chosen rates.

For age $x$ at FIRE, raw arrival at $F-x$, define

$$
D(g,x)=\frac{ga}{10-a}(e^{-ax}-e^{-10x}),\qquad
B_i(x)=e^{-10x}U_i+D(g_i,x).
$$

The term $D$ integrates the main READY drive up to FIRE, with weight $e^{10(t-F)}$. It is between zero and 0.17. The remaining main work from FAST and SLOW is fixed relative to FIRE. Solving the reserve equation gives

$$
100-E(T)=e^{-10T}\left(100-E(0)+\int_0^T e^{10t} W(t)\,dt\right).
$$

Thus with the same FIRE date and common initial state, equality of the two sums of $B_i$ is sufficient for equality of the final reserves.

### Four arrival dates

Work with ages at the target FIRE date 1. Fix $\alpha=0.78$. Choose $\beta$ and a function $\gamma(u)$ by

$$
g_A h(\alpha)+g_B h(\beta)=0.9,\qquad
g_B h(u)+g_A h(\gamma(u))=0.9.
$$

These equations are strictly increasing in the unknown response arguments. Bracketing the gains at both endpoints yields

| Quantity | Open interval |
|---|---|
| $\beta$ | $(0.387,0.390)$ |
| $\gamma(0.70)$ | $(0.418,0.422)$ |
| $\gamma(0.86)$ | $(0.365,0.368)$ |

The function $\gamma$ is continuous and decreasing. The following table specifies the complete local schedules once a single number $u$ has been found.

| Sender | Bit zero | Bit one |
|---|---:|---:|
| A | $1-\alpha$ | $1-\gamma(u)$ |
| B | $1-u$ | $1-\beta$ |

Every displayed date belongs to its allowed window for $0.70\le u\le0.86$. For a mixed pair the main charge reaches threshold at 1. All contributing responses are still strictly increasing there, so it is the first crossing.

The reserve discrepancy with the common main protection removed is

$$
\Phi(u)=B_A(\alpha)+B_B(\beta)-B_A(\gamma(u))-B_B(u).
$$

Put $U_*=\min(U_A,U_B)$. The preceding bounds give

$$
\begin{aligned}
\Phi(0.70)/U_* &> e^{-3.90}-1.10(e^{-4.18}+e^{-7})-0.34/5800 >0.002,\\
\Phi(0.86)/U_* &< 1.10(e^{-7.8}+e^{-3.87})+0.34/5800-e^{-3.68} <-0.001.
\end{aligned}
$$

Continuity gives a root in the interior. Bisection can retain opposite endpoint signs without requiring uniqueness. At a root both histories have identical $q$ from FIRE onward, the same reserve after all work ends, the same unaltered gains and recovery, and every sensor at rest. The outgoing current has expired and the scheduled deliveries are complete. All components of the receiver snapshot agree at release. The gate receives exactly the same pulses and therefore follows the same history. Induction applies to any finite sequence of independent swaps of mixed slots, with all other scheduling choices fixed.

### Recovering the settings with two public probes

The controller need not know the individual fabrication rates. Before any private trial, run the prepared receiver twice with arrival pairs $(0.22,0.61)$ and $(0.61,0.22)$. In each slot record $F$, the deficit $Y_0=100-E(0)$ and $Y_1=100-E(F+1)$. Both sensors finish before the latter reading, because the latest sensor completes by 1.87 while $F+1>1.94$. The dates in this paragraph use a fresh local origin for each slot.

In each row put $x=F-t_A$, $y=F-t_B$. The two equations $g_A h(x)+g_B h(y)=0.9$ recover the gains. The first coefficient is larger than the second in one row and smaller in the other, making the positive two-by-two matrix invertible. Now solve the two equations

$$
e^{-10x}U_A+e^{-10y}U_B
=e^{10}Y_1-e^{-10F}Y_0
-\frac{a}{10-a}(e^{10-a}-1)-D(g_A,x)-D(g_B,y).
$$

The subtracted common term is the weighted FAST work. The exponential coefficients again have strictly reversed order. The solution determines the four parameters used in the calibration proof. The two test trials leave the learned settings unchanged. Reserve sampling is a separate measurement assumption confined to public setup. No such sample is required for the window theorem.

Firing dates alone cannot replace both reserve samples by this method. Varying just an ERROR rate preserves all the receiver crossing dates in these trials while changing $U_i$. For a fixed ERROR start the time of descent to every interior ERROR level strictly decreases with that rate.

## 5. The precise limit of the observer claim

An observer of the public output gets a genuine invariant in the model. An observer of **one additional scalar time trace** can break it.

Before the first reference pulse at 0.445, the gate is idle. In a split the receiver's first arrival occurs by 0.30 on one port only. Both sensor and main admission are open. At that instant the jump of the total work of both cells is

$$
\Delta W_{\mathrm{total}}=a(M_i+g_i).
$$

Prior reserve levels cannot change the jump. If the two values are different and known, the first jump identifies the early port. Even the ideal summed pump signal $10(200-E_R-E_G)$ has a derivative jump of $10\Delta W_{\mathrm{total}}$, by the same reserve equations. This is a counterexample for an expanded ideal observer with access to that trace. The hybrid work variable has no assigned conversion into measured amperes.

In the asymmetric example of `verify.py`, the two jumps are approximately 50.909397 and 51.207601. With identical nominal early and late dates on both ports, the uncalibrated internal FIRE dates differ by approximately $1.8472\cdot10^{-5}$. Both histories still emit the identical public pulses at 0.901524088565 and 3.351524088565. At time 3 their exact receiver reserves differ by about $3.74494\cdot10^{-6}$. Calibration removes the latter difference and equalizes the internal FIRE date. It leaves the live work witness intact.

No deterministic processing solely downstream can erase a copy of that earlier observation. A physical implementation must specify which traces can be measured. Separate input lines, controller logs, internal supply current and coupling into reference timing each deserve a separate test. For instance, shifting a reference by 0.001 according to the private orientation shifts the corresponding public firing by 0.001 while preserving the decoded sum.

### What can safely be revealed in the model?

- In window mode the public waveform plus the complete reference schedule is allowed. If both endpoints use exactly the same two input dates, the sum of their ideal canonical input currents is also a function of the bit sum. Device-specific arrival dates generally lose this additional property.
- In exact mode even the receiver's emitted pulse, the gate's live state and both complete terminal states can be revealed, provided the internal routes and references are fixed independently of the orientation. The calibrated incoming dates themselves can carry a label.
- In either mode, a private event recorder or a retained copy of the key lies outside the proved state. The preparation and calibration records can be public because all their inputs are fixed before the private choices.

The transistor [test vehicle](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/DESIGN.md) uses a different recovery law and omits MARK. The result cannot be transferred to it by identifying the two outputs by name. Kernel R's [noise experiments](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS.md) and [order rehearsal](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-campaign/dev_tests/10_r_only_analysis/README.md) examined other protocols. They are reasons to include timing and retained records in validation.

## 6. Consequence for agreement

Let Alice's bit $x$ and Bob's bit $y$ be independent and fair, conditional on the public setup. Keep a slot only when the public value is one. Alice knows $x$, Bob knows $1-y$, and the two values agree. The two retained orientations have equal probability. For independent choices over trials, fix a public record with $s$ retained slots. Each of the $2^s$ orientations has the same probability and the same public waveform record. This holds pointwise if the references are fixed, timing rules for other slots do not encode previous orientations, and the disclosed view is limited as in Section 1. More generally the joint law of any additional observations must be invariant under all of these swaps.

The circuit consumes private randomness. It supplies a joint observation, and makes no claim to create entropy. Selection, logging and the protection of the two input generators remain separate questions.

The [six-reader implementation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1375cd77d5203c9165a099c358c756b5a2c0118f/learning-manufacture/key-between-two-lessons/without-issuer) uses 4,096 retained positions per link to make masks, authentication material and a diagnostic. Replace only the formation of the public pair sum. An endpoint can use its existing local choice as its own bit. Every sum agrees with the previous interface. The full public waveform is invariant under every split reversal used in the original mask proof. Thus this wider view preserves that argument under its other assumptions, including independent local contributions, private links forming a connected graph and the specified disclosure budgets.

If every link leaks its first work jump in the manner of Section 5, the observer learns every retained orientation and hence the link masks. The graph assumption then fails. A shared physical supply can create a common failure affecting several nominally separate links.

### What the checks establish

| Check | Result |
|---|---:|
| Pilot schedule over triples of sensor corners and six birth fixtures | 24,576 preparations |
| Joint arrival, reference, delay, cap, gain and input endpoint cases | 8,192 correct decodes |
| Ordered receiver parameter corners for the exact equations | 1,024 |
| Ordered receiver corners refitted from two public probes | 1,024 |
| Seven-slot input pairs in each mode | 16,384 |
| Distinct seven-slot public waveform records in each mode | 2,187 |
| Sequential replay on 15 reusable two-cell links in each mode | 144,000 slots |
| Split positions reversed together in that replay | 71,882 |
| Alternative results in the full six-reader test | 256 of 256 one-bit changes |

The full test takes the deterministic PR 64 fixture. It solves the constrained moment systems and lifts each one-bit change of the final result to actual changes of the participants' private choices and contributions. Each alternative changes 6,262 to 6,544 split orientations and preserves every one of the 144,000 recorded output waveforms, all six public rows, all 60 directed tags, all six diagnostic rows and the frozen disclosures. All six readers recover the requested alternative. This test checks a family of compatible histories. The probability claim comes from the source assumptions and the swap proof.

The tests represent a complete public waveform by its two real-valued firing dates. In this model both pulse shapes and cutoffs are fixed once those dates are given. The replay caches the four solved profiles for a fixed pair of cells and fixed schedules. It then propagates affine reserve maps and compares waveform records by their actual date pairs. It does not numerically integrate a transistor circuit for each trial.

## 7. A first physical test

The primary comparison is between 01 and 10 on the **same pair of devices**. Use known sacrificial choices during testing. The following test concerns a future implementation of this wiring.

1. Freeze the outer observation boundary, clocks, output decoder and electrical probes before collecting held-out runs. Include both public references. Record errors on 00 and 11 separately from disclosure on accepted slots.
2. First use common input dates 0.22 and 0.61. This removes a trivial label from the timing of the earlier arrival. Compare the public pulse pairs, the first internal FIRE and the supply transient around the first input. Capture the sum of both supply traces as well as each one separately.
3. On training runs learn the association between the two possible first transients and the input port. Freeze the decision rule. Repeat on mixed inputs with randomized orientation, holding the public count at one. Use separate sessions, repeated preparation and different devices. A reproducible distinction on a trace available to the observer falsifies that trace's proposed invariance.
4. Repeat with the two-probe settings, reference jitter, temperature changes and a faithful readout of retained state. Check whether the calibrated receiver timing survives and whether the reference clocks depend on the input. Verify the device's actual charging and drain laws first. The ideal work jump gives a mechanism to test, with no numerical prediction in amperes.

Failure to distinguish in a finite test gives no general proof against other observers. A production claim would additionally need a private randomness model, a fidelity argument for the circuit, and bounds on exposed electrical traces and control data.

## 8. Reproduce

Open [replay.html](replay.html) locally for a self-contained demonstration. The four sliders move the private arrivals. The table shows both internal and public dates. The calibrated preset uses the example device in `verify.py`. The display rounds the times. The exact proof is independent of the display.

The Python tests were run on Python 3.12 with mpmath 1.3.0. The first two need only the standard library. Run from this directory with assertions enabled. The page check uses Node.js.

```sh
python3 guards.py
python3 prepare.py
python3 -m pip install -r requirements.txt
python3 verify.py
python3 calibrate.py
python3 bridge.py
node check_page.js
```

To reproduce the last part of `bridge.txt`, pass the repository root as the argument. The four reference files are checked against [commit 1375cd7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1375cd77d5203c9165a099c358c756b5a2c0118f) before import. If those files have since changed, pass the path to a trusted checkout of that revision.

```sh
python3 bridge.py ../../..
sha256sum --check SHA256SUMS.txt
```

- `guards.py` bounds exponentials by positive Taylor terms through degree 120 and an explicit geometric tail, with reciprocals for negative arguments. Logarithms are bracketed by rational exponential comparisons. The inequalities certify constants across the continuous box.
- `prepare.py` independently brackets preparation events using double precision. `native.py` evaluates operating slots at 90 decimal digits and integrates reserve deficits across work segment boundaries. `verify.py` checks the gate, exact schedules and separating controls.
- `calibrate.py` fits four effective parameters from synthetic probe data using only the recorded measurements. It runs the fitted dates through the original receiver equations. Differences below $10^{-72}$ are numerical checks. The exact equalities follow from the identities and crossing bounds.
- `bridge.py` enumerates seven-slot records, tests repeated use and optionally replays the full six-reader alternatives. `check_page.js` tests the inline script, controls and plotted coordinates with a simulated DOM and canvas. It does not check browser layout.

All experiment inputs are deterministic fixtures. No production key or private measurements are included.
