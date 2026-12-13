# Kernel R · What can the supply port reveal?

**13 December 2026 · A coupled receiver, a counterexample and a finite observation bound**

## Result

Two different questions lead to two different tests.

- **Can the external analogue current be treated as identical?** No for the circuit below. On 24 pairs of reversed inputs, the largest difference of 0.4 µs averages was 20.946 µA inside the model and 2.811 nA at the external feed. These are maxima over the same bin set, a ratio of about 7,450. Both the original integrator and a second solver configuration found residual differences. The circuit still passed the read, FIRE and write-control checks in all 136 test periods.
- **Can a specified public instrument disclose a bounded amount about the order?** Yes. A scheduled two-range meter has a complete record with fewer than $2^{494}$ possibilities in an explicit circuit model, even counting the times of its transitions. A one-way digital release rule enforces the same bound for any analogue input. That rule needs an exclusive, trusted readout boundary. A separate raw tap invalidates the argument.

The proof concerns **one link** over 40 seconds of operation and 80 seconds of recharge, sampled 2.5 million times per second. It fits the 640-bit observation allowance in [PR 64 at e1d3831](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/e1d3831492ae68bdda986d2bf158376a5015a25f/learning-manufacture/key-between-two-lessons/staggered-contact). The 1 F store in the proof is a proposed board component. The transistor experiment uses 10 µF locally. The two were studied separately. No chip or complete physical link was measured.

## 1. Put the receiver and its regulator in the same transient

The starting point is the [buffered exit read](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e1d3831492ae68bdda986d2bf158376a5015a25f/learning-manufacture/key-between-two-lessons/staggered-contact/buffered.py) with the [Kernel R transistor deck](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/cell.spice). The new calculation replaces the direct VDD source. The local voltage affects the receiver while it runs, and the receiver load affects the regulator.

| Element | Implementation in the transient |
|---|---|
| Input and return | Fixed 3.3 V source, 3 kΩ series ballast and a zero-volt return ammeter. One low-voltage run uses 3.1745 V. |
| Storage | 10 µF with 20 mΩ series resistance at the local rail. No parasitic inductance. |
| Error amplifier | The two-stage [Kernel R op-amp](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/blocks.spice) senses a 140 kΩ and 40 kΩ divider. The amplifier draws power from the local rail. Its bias is 10 µA. |
| Shunt | A SKY130 NMOS with width 40 µm and length 0.5 µm draws the excess from the local supply. |
| Receiver | Two ports, one exit inverter per port and a 10 fF load on each inverter output. |
| Other demand | 50 µA constant allowance plus a current model for reference and stimulus drivers. |

The reference voltages and pulse generators remain ideal **local** sources. For the eight fixed reference outputs, the main reference driver and seven drives on each port, every positive output current is charged one for one to VDD. Sinking current earns no credit. This is a linear-driver current allowance. It omits a transistor implementation of those sources, clock synthesis, driver losses beyond the model, physical sensors and control logic. They must be local and accounted for in a real implementation. An omitted supply pin or a second external return would change the experiment. The two terminal currents agree in magnitude to numerical precision as required by the chosen circuit topology.

### Calibration and controls

The devices use the [pinned SKY130 models](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105) with the same three transistor families as the earlier experiment. The run used libngspice 44.2 at 27 °C. With an initial 0.4 V trim, average the local voltage from 210 to 250 µs in the idle period. Add $(1.8-\bar V)/4.5$ to the trim and round to 10 µV. The quiet calibration gave 0.39976 V for seed 2002 and 0.39402 V for 2003. The low-input test retains the 2002 trim. This calibration assumes local access before private stimuli. The source of a stable trim needs hardware validation.

Each complete run has 22 preparation periods, including a simultaneous reference. Then come 24 split arrivals at gaps of 7.2, 8.0 and 8.8 µs. A reverse run exchanges the late port. Finally both runs receive the same eight stimuli, with the two pulses together either early or 8 µs later. This exercises the two rejected patterns and tests for a residual effect of previous inputs. No public sum gate is simulated here. All post-training periods last 440 µs.

On each port, sample its inverted exit at the last single-port training exit plus 0.18 units, rounded to the nearest 0.02 unit. One unit is 20 µs. The full 1 µs aperture must follow both enables and give the expected high level for a late input and low level for an early input at 0.9 V. Use all saved points and interpolate at aperture edges. Require one main FIRE and no rising write-steering edge throughout the period. A valid stimulus on each port is part of the test.

| Run | Split | Equal arrivals | External current range over all post-training bins |
|---|---:|---:|---:|
| 2002, forward | 24/24 | 8/8 | 499.97986–500.04159 µA |
| 2002, reverse | 24/24 | 8/8 | 499.98033–500.04147 µA |
| 2003, forward, injected noise | 24/24 | 8/8 | 499.94102–500.00778 µA |
| 2002, forward, 3.1745 V input | 24/24 | 8/8 | 458.13827–458.21908 µA |
| 2002, first four, Gear, both schedules | 8/8 | No tail | 499.98065–500.03938 µA |

The smallest timing margin was 2.935 µs. The earliest aperture started 5.499 µs after both input enables had fallen. The results are repeated tests of a few models. The noisy run uses the repository's [noise parameters](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/noise.json) and a different mismatch seed. It cannot isolate the effect of noise alone. The regulator and meter have no calibrated noise model.

## 2. A shunt attenuates the order signal

Integrate the piecewise-linear current over **all 1,100 bins per period**, including reset. Compare corresponding bins from the two quiet runs. The saved preparations agree exactly before the first split. Later differences can include previous history. The largest absolute bin difference on that first split alone is 20.478 µA at the receiver and 2.123 nA outside.

![Paired current differences on the load and the feed](currents.png)

| Nearest-code step, fixed zero origin | Different codes over 24 × 1,100 split bins |
|---|---:|
| 0.5 µA | 0 |
| 0.1 µA | 0 |
| 0.01 µA | 868 |
| 0.001 µA | 9,106 |

These are code comparisons on two simulated histories. They do not measure a bit recovery probability. Even the eight equal-input periods after the reversed sequences have 70 different codes among 8,800 bins at 0.01 µA. The small tail differences could include solver effects. The internal FIRE shifts by up to 52.72 ns on split trials, so it remains a private internal signal.

At 0.1 µA resolution the noisy run has 2,015 bins at code 4,999 and 33,185 at code 5,000. At 0.5 µA each complete run has a single code, 1,000 or 916 depending on the input voltage. Neither the placement of these thresholds nor the analogue offsets are universal. In the first quiet run the 3.3 V source supplies about 726 nJ per period. The source energy is about 3.81 times that delivered to the metered local load branch. This cost describes the chosen circuit. The efficiency of a complete key device remains unknown.

**Numerical check.** The 200 ns maximum-step runs use the default trapezoidal integration. The second comparison repeats the preparation and first four split trials, with Gear of order at most two and a 100 ns maximum step. Over the same four trials the two reversal peaks are 2.662 and 2.279 nA. Changing solver settings at a fixed schedule moves the external bins by up to 0.609 and 0.737 nA respectively. The two reversal contrasts differ by up to 0.505 nA. Even the Gear pair has 110 differing codes among 4,400 at 0.01 µA. The rectified model of the auxiliary drivers is sensitive to numerical settings. These controls supply no certified numerical error bound.

The library reported a missing initialization file. The two nominal-voltage matched pairs with 2002 trim also reported that dynamic gmin stepping failed at initialization. A short repeat and the Gear logs record successful fallback to true gmin stepping. Every saved trace reached its requested final time. The [solver logs](solver.txt) include that control.

**Why exact equality does not follow.** With the same bus $S$ and ballast $R_b$, an exact current $I$ determines the internal rail $W=S-R_bI$. Given identical initial regulator states and deterministic regulator dynamics, identical $W$ fixes the tank, divider, amplifier and shunt currents. Kirchhoff's current law then fixes the total remaining load current. Thus two genuinely different load trajectories cannot give identical full feed currents in this topology under those hypotheses. The test motivates a different, explicit boundary for the public observation.

## 3. Count the record of an entire session

### One observation boundary per link

Place the four local feeds, controller, spill paths, references, charge switch and energy store on the private side. The only added record released for one link is a sequence of **digital** current codes at fixed public dates. The public sees all these codes, even the times at which they change. It does not get the raw wire, intermediate thresholds, asynchronous edges, timestamps of its own choice, controller memory, an extra return, RF or thermal traces. Any such access needs a separate bound. This boundary cannot be obtained by putting an ordinary display next to a publicly accessible wire.

The proposed board has two fixed phases. The range changes at the same time on every run. No status-dependent waits or extra samples are permitted in this model.

| Parameter | Acquisition | Recharge |
|---|---:|---:|
| Duration | 40 s | 80 s |
| Feed resistance $R$ | 9,900–10,100 Ω | 9.9–10.1 Ω |
| Net local demand $L$, including auxiliary loads and leakage | 1.5–3 mA | 0–50 µA |
| Measurement error bound | 0.05 µA | 0.1 mA |
| Unit of code $q$ | 1 µA | 2 mA |
| Code values | 0 to 13 | 0 to 7 |
| Initial code | 0 | 7 |
| Readings at 2.5 MHz | 100,000,000 | 200,000,000 |

Use a storage capacitor $C\in[1,1.2]$ F with series resistance $r\in[0,0.1]$ Ω. It is an external board-scale component on the private side. The source $S(t)$ can vary between 3.299 and 3.301 V. The equations permit small reverse currents. A supply that blocks reverse current needs its own model. Resistances and capacitance are fixed within a phase. The acquired load can be arbitrary inside its envelope. Include every disturbance in the stated bounds, including any switching disturbance at sampled times. This model omits inductance, distributed capacitor dynamics and unaccounted transients. The stated component ranges are design assumptions.

For four 3 kΩ feeds with 1% resistance tolerance and local rails kept in $[1.75,1.85]$ V, the active envelope permits an additional 0 to 0.9 mA of board demand. The 81,920 slots occupy 36.0448 s. The rest of the 40 s must cover preparation and other powered work. The capacitor needs an independent initial charge before the first session. A fixed power-down and handover into the recharge phase are required. No assumption is made here that a volatile learned state survives power-down.

### Bounds for a nonideal store

Let $U$ be the ideal capacitor voltage, $W$ the board voltage at its terminals and $I$ the external feed current, positive into the board.

$$
I=\frac{S-U+rL}{R+r},\qquad C\dot U=I-L,\qquad W=U+r(I-L).
$$

Start with $3.295\le U\le3.305$ V. Until a hypothetical first exit from $[3.1749,3.305]$ in acquisition, the physical current lies between $-0.607$ and $12.768$ µA. This is less than the minimum demand, so $U$ decreases. Its maximum loss in 40 seconds is at most $40(0.003+0.000000607)$ V for $C\ge1$ F. Hence no first exit exists, and $W>3.1745$ V. The asserted four-feed envelope is self-consistent **if the local rails remain in range**. The low-input transient in Section 1 checks one such point on one receiver.

Write $Y$ for the measured current including error. For any $t\ge s$ in acquisition,

$$
Y(s)-Y(t)\le
\frac{0.002+0.1(0.003-0.0015)}{9900}
+2(0.05\,\mu\mathrm A)<0.318\,\mu\mathrm A.
$$

Numerical fractions in these current bounds use volts and ohms. The voltage of the capacitor moves in the favourable direction. No derivative bound on the load is needed.

At recharge the target of the stable first-order equation for $U$ lies between $a=3.299-10.1(50\,\mu\mathrm A)=3.298495$ V and $b=3.301$ V. Even the smallest active drain for 40 seconds brings $U$ below $a$. Hence $U(t)\le b$ throughout charging and $U(t)\ge\min(U(s),a)$ for $t\ge s$. This allows the following upper bound on a later rise in measured current.

$$
Y(t)-Y(s)\le
\frac{0.002+(b-a)+0.1(0.00005)}{9.9}
+2(0.1\,\mathrm{mA})<0.656\,\mathrm{mA}.
$$

The slowest time constant is $12.24$ seconds. The terminal voltage after 80 seconds is bounded below by $a-(a-3.1749)\exp(-80/12.24)>3.29831$ V and above by $b$. This restores the starting **interval**. It does not equalize the exact stored charge. A later inspection or another session can carry information about this session. Such a view must be covered separately. In particular this recharge argument does not prove erasure.

### Two thresholds and the count

At code $k$, increase the code while $Y/q\ge k+0.75$ and decrease it while $Y/q\le k-0.75$, clipping to the range. On crossing from $k$ to $k+1$, a return needs a drop of at least $0.5q$. The reverse implication holds in the other direction. The acquisition bound is below 0.5 µA and the recharge bound is below 1 mA. Starting from the prescribed endpoints, the codes are therefore nondecreasing during acquisition and nonincreasing during recharge. An average over each of a sequence of disjoint ordered intervals also obeys the corresponding pairwise bound.

A monotone word of length $N$ over $K+1$ ordered codes is determined by the number of occurrences of each code. There are exactly $\binom{N+K}{K}$ such words, including jumps over levels. Thus the number of complete records in this model is at most

$$
\binom{100000000+13}{13}
\binom{200000000+7}{7}
< 2^{494}.
$$

This calculation charges the change dates, including every individual sample of the recharge history. There is no assumption of independent meter noise. The number 494 bounds the logarithm of the support. It is neither the number of physically stored bits nor a measurement of mutual information.

| Fixed sampling rate in both phases | Ceiling of log₂ count | Budget of 640 bits |
|---|---:|---|
| 2.5 MHz | 494 | Fits |
| 20 MHz | 554 | Fits |
| 100 MHz | 601 | Fits |
| 200 MHz | 621 | Fits |
| 400 MHz | 641 | This bound is insufficient |

These are arithmetic extrapolations for the same interface. No analogue bandwidth or high-speed circuit is certified by this table.

### Eliminate the need for well-behaved analogue measurements at the public output

There is a simpler way to enforce the count. During acquisition expose only the running maximum of a clipped code. During charging expose only its running minimum. Reset the two directions on the fixed public calendar. This leaves the previous meter unchanged whenever it obeys the inequalities. Even with arbitrary internal observations, this trusted release state machine still emits a word in the same family. The tradeoff is that it hides reversals from the instrument user. A high-resolution diagnostic monitor must remain local, and any alarms or additional releases must be charged separately.

Another implementation reserves 13 set-only flags for operation and seven clear-only flags for recharge. Report only the count, or its predetermined complement, at the same clock ticks. If the **identities** of all flags are visible instead, each flag can change on one of $N$ ticks or never. Even allowing any permutation, the number of possible complete records then satisfies

$$
\#\mathcal V\le(100000000+1)^{13}(200000000+1)^7 < 2^{539}.
$$

An observed asynchronous transition time with arbitrary precision has no such finite bound. Glitches, unsolicited resets, read errors after this guard, meter power and clock leakage are outside the one-change premise.

The program uses the [active-low SR latch](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/blocks.spice) already present in Kernel R. In a separate short transistor test it powers twenty latches at 1.8 V with a 10 fF output load on each. One input of each latch is inhibited after initialization. The other receives repeated assertions and withdrawals at 400 ns intervals. Over 36 steps, the nominal deck and mismatch seeds 2002 and 2003 each gave 720 correct 100 ns output apertures and 20 transitions. The 2,160 tested apertures validate that stimulus only. The thresholds, sample register, reset sequencer, analogue interface and public interconnect are absent from this test. The logic test separately checks 59,049 short threshold sequences.

### A control that rules out relying on resolution alone

Use a memoryless nearest-code meter with 1 µA steps. Set $S=3.3$ V, $R=10,000$ Ω, $r=0.1$ Ω, $C=1$ F and $U_0=3.29524995$ V. Let the load be either 2.2 or 2.8 mA. Initially the two currents straddle 0.5 µA by almost 3 nA on each side. In 6,400 samples the capacitor can drop by at most 7.168 µV. That changes $I$ by less than 0.717 nA. Hence each sample can independently take either adjacent code for every past sequence. The allowed load class contains at least $2^{6400}$ memoryless code histories with one public starting state. The proposed hysteretic monitor stays at zero throughout that same prefix.

This is a counterexample for the allowed **load class**. It does not assert that the specific receiver produces all those histories. The counterexample isolates the importance of series resistance and threshold placement.

### Two full synthetic calendars

A separate calculation runs the exact first-order solution segment by segment with constant source, fixed phase resistances of 10 kΩ and 10 Ω, $C=1$ F and $r=0.1$ Ω. Each input has 22 public periods, 20,480 four-slot blocks at 2.2 and 2.8 mA in opposite orders, then a common 2.5 mA remainder and a 50 µA charging load. The calculation locates transition samples by binary search on each monotone segment at 2.5 MHz. It does not integrate 120 seconds of transistor activity.

Each run crossed ten acquisition thresholds and seven recharge thresholds. The acquisition words differ at 9,979 of 100 million clock ticks. The two examples ended near 3.299462 V. The proof allows differing records and terminal charges.

## 4. Consequences for the key

Use the [exchange-ratio result in Section 5 of the previous note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e1d3831492ae68bdda986d2bf158376a5015a25f/learning-manufacture/key-between-two-lessons/staggered-contact/README.md#allow-dependence-between-a-links-own-rank-and-private-word). Each link selects its public seed from the ranks of the other fourteen links. The physical meter may depend on the entire local order and private word. It may have memory. Its experiment must still factor by link under the conditioning in that theorem. The following requirements are substantial.

- Bound the complete conditional path probability ratios by 1.30 for a private swap and 1.03 for a public centre swap. Ensure the required positive support, capacity, weights and private checks.
- Use only local measurements. A shared board supply coupled to several links, or a sensor programmed after observing the other ranks, can fall outside this proof. No source or locality assumption follows from the circuit simulations.
- Keep the assumed honest acquisition, public sums, connected private graph, named-byte limits, protected endpoints and correction radius. Charge the whole observation over the stated lifetime. A reset or retry that releases another trajectory changes the count.

Under these conditions let $\ell$ be a bit bound on the **complete extra record per link**. The previously proved comparison with a uniform 256-bit result independent of the allowed view is

$$
d_{\mathrm{TV}}\le\frac{15}{p_*}
\sqrt{2^{4864+352+\ell+23-6183}},
\qquad p_*>1-2^{-64}.
$$

With only the count record, $\ell=494$ gives a conditional bound below $2^{-221}$. Alternatively the remaining 146 bits within $\ell=640$ can cover a second finite local output. The corresponding bound is then below $2^{-148}$. With the individual flags visible, 539 bits leave 101 bits within 640. These are sufficient cardinality bounds, and the extra space covers no continuous probe. The separate wrong-candidate bound outside deterministic correction remains the weaker $2^{-53}$ under its own independence condition. These numbers do not estimate the security of an uncharacterized device.

**What would falsify the proposed boundary?** Give the receiving party an ordinary power lead to the private board, an observable shunt current, a free-running edge timestamp, an extra return or an unaccounted diagnostic stream. Any one requires a new argument. In particular the coupled transient already shows why the ordinary lead deserves separate treatment. The next board test should compare the external current at the connector and the published code on the same acquisition and recharge, including resets, missed inputs, temperature drift, off-state current, charge switching and the state left for the next session. First test one complete four-cell link. Then check interactions between links.

## 5. Reproduction

This directory contains the [per-period results](periods.csv), [paired comparisons](matched.csv), [first-period bins](first.csv), [threshold events](events.csv), [transient analysis](observe.txt), [solver logs](solver.txt) and [latch tests](flags.txt). The six raw waveforms are stored separately. Their [SHA-256 digests](waves.sha256) identify the exact inputs for the optional replay. Use a trusted checkout on Linux with Python assertions enabled. The recorded environment used Python 3.12.16 and NumPy 2.3.5. Matplotlib is needed only for the figure.

Run the arithmetic, synthetic calendars and CSV cross-checks from the directory containing this note. They use only the standard library.

```sh
sh repeat.sh
```

Set `BASE` to [the pinned staggered-contact directory](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/e1d3831492ae68bdda986d2bf158376a5015a25f/learning-manufacture/key-between-two-lessons/staggered-contact). In this checkout use `BASE=../staggered-contact`. If you have the original six NPZ files, set `RAW` to their directory. This replay checks all six NPZ hashes and compares both regenerated trial tables against the included copies.

```sh
sh repeat.sh "$BASE" "$RAW"
python3 -B picture.py "$RAW" new-first.csv new-currents.png
cmp first.csv new-first.csv
```

To generate a new set of waveforms without the original archives, set `CIRCUIT` to [research/circuit](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit) in Kernel R and `PDK` to the root of [the pinned device model repository](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105). Use the ngspice shared library. Model decks and third-party code remain in their own repositories.

```sh
sh simulate.sh "$BASE" "$CIRCUIT" "$PDK" new-runs
```

Each transient runs in its own interpreter. The script prints two idle calibration proposals, then uses the fixed documented values so that a different environment cannot silently change the trial design. The simulations can take several minutes each. Compare the resulting metrics, including failures and initialization warnings. Fresh solver, mismatch and noise histories can differ from the supplied data. Read the new tables in `new-runs` and use `python3 -B picture.py new-runs new-first.csv new-currents.png` to plot them. No live key material is required.
