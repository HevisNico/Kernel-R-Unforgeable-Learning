# Kernel R · Testing a late contact under staggered arrivals

**13 December 2026 · A two-port transistor experiment and a conditional bound for the six readers**

## Result

With 10 fF on each of the two latch outputs per port, all 48 trials of one simulated receiver produced a spurious write-steering pulse. **The proposed readout uses only the exit latch.** With either a direct load or a transistor inverter driving the load, all 192 follow-up trials met the read, firing and steering checks. The worst timing margin was 2.94 µs. Reversing the inputs still changed the current drawn from VDD. These short simulations cover a two-port receiver design with repeated device histories. The read rule was developed after observing failures.

On the protocol side, choosing the public seed of each link from the other fourteen removes the need for exact independence of that link's private word and its own rejection rank, subject to quantitative source bounds. A 640-bit local observation budget and the exchange bounds in Section 5 give a conditional distance below $2^{-148}$ for the 256-bit result. No such bound has been measured on the electrical interface. No claim is made for fabricated hardware.

## What the repository can settle

The distinction that matters for this key is between the **private contact** and the **public electrical record**. A receiver can preserve a late bit and still reveal its order on a supply rail. A successful read or a successful six-reader run tests correctness. Neither by itself bounds that second channel.

This report uses [Kernel R at 0872fded](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929) and [PR 64 at 6a0a163b](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons). There are three separate experiments.

1. Revisit the final simultaneous pulses omitted from the earlier time-translation check. Then actually move the two inputs in a transistor simulator and read internal node voltages. These are **two-port receiver** simulations.
2. Prove a timing interval and an energy budget in the **four-cell hybrid equations**. The supply interface below is a proposed addition. The hybrid model and the transistor deck implement different cells.
3. Change the **public choice of seeds**. Each link uses the other fourteen links. The bounded-ratio variant permits dependence between a link’s own rejection rank and its private word. The proof permits a finite electrical record even if it is deterministic, biased and dependent on the local rejection order. A physical implementation must justify the size and locality of that record.

| Question | Existing evidence | Scope |
|---|---|---|
| Can a port remember a late arrival after its drive ends? | [Sensor design](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/DESIGN.md) and [latch wiring](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/cell.spice) | The two comparator latches precede the protection gate. Probing a voltage in a simulator adds no physical loading. |
| Is the read clock realizable in a discrete schedule? | [Layered-network router](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/layered-networks/README.md) | The router uses a 0.02-unit launch grid. The hybrid calculation here allows a full extra tick. |
| Is the old Gaussian meter premise established? | [Noise validation](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/network-noise-study/README.md) | V3, V4, V6, V7 and V8 failed. Comparator noise and aggregate electrical observation noise are different random quantities. |
| Does the repository supply the command law? | [CELL.md](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), [T4](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS_T4.md), [learned re-keying](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/learned-rekeying/REPORT.md) | The protocol supplies the choice tapes. Landing times, fabrication offsets and a repeated trained value do not establish fresh joint entropy. |
| Does a physical four-cell key already exist? | [Layout report](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/sky130-layout/CONCLUSION.md), [supervisor signals](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/sky130-supervisor-closure/sim.py) | The layout evidence is simulation. The saved dose current is an internal quantity. It does not specify the complete externally accessible current. |

## 1. The archived simultaneous rows

The [earlier replay](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/delayed-contact/README.md) analysed translations of single-port intervals. Here we separately reserve the last simultaneous row in each original file and each noisy test file. The 100 quiet runs serve only to calibrate their paired noisy runs. The 127 original runs use the first single-port row of each port. The simultaneous-row check uses 327 pinned CSV files. The extra 156 repetition files enter the single-port check in Section 2.

For quiet entry and exit times $a_0,b_0$ of a port choose the grid time

$$
g=0.02\,\operatorname{round}\!\left(\frac{(a_0+b_0)/2+0.40}{0.02}\right).
$$

For the simultaneous row at that port, write $a,b$ for its first entry and exit. The margin tested is

$$
m=\min(g-0.44-a,\ b+0.36-g,\ g-b,\ g-1.44)-0.025.
$$

This checks a range of dates inside the recorded interval and a later date after its exit. It predicts success for a shift in $[0.36,0.44]$ if both endpoints translate. The archived rows themselves have zero skew. Window endpoints are first crossings. They do not prove continuous latch states. Calibration uses the stored decimal values.

| Held-out simultaneous rows | Files | Individual ports passing | Minimum $m$ | Two intervals with positive overlap |
|---|---:|---:|---:|---:|
| Original | 127 | 254/254 | 0.00350 | 82/127 |
| Quiet calibration to noisy test | 100 | 200/200 | 0.00516 | 60/100 |

All 227 rows have a firing, no recorded second rise and neither write steering flag. **85 of the 227 pairs have no common open interval**. A common time that requires simultaneous membership of both windows is therefore impossible on those rows. This says nothing against a common decoder that uses a different statistic. Retain the per-port clocks. The grid and gap study is exploratory and uses the same published families as the earlier work.

## 2. New staggered transistor runs

### Experimental setup

The [original deck](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/cell.spice) trains one port at a time, then gives a simultaneous pulse. I kept the transistor core of the two ports, its 20 µs time unit, its 440 µs period and its first 22 periods. There is one idle period, ten single-port inputs on port 1, ten on port 2 and a simultaneous reference. Then the extension drives **both** ports on each trial. The late pulse, its admission clock, reset release and precharge release all move together. The discharge current and the transistor network continue evolving. No saved interval is time-shifted to generate these results.

The gaps are 0.36, 0.40 and 0.44 units, or 7.2, 8.0 and 8.8 µs. At each gap the late-port sequence is $1,2,2,1$ then $2,1,1,2$. A reverse run exchanges the two labels from the first extended trial. All 24 trials in a full run share device history. They are not independent device samples.

The simulator was the ngspice 44.2 shared library at 27 °C, with the three used SKY130 transistor families from [the revision fixed by Kernel R](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105). The driver includes those device sections, mismatch parameters, layout-dependent parameters and common numeric settings. It omits unrelated device families, special cells and the unused passive models. The local library reported no spinit file. The reference campaign used ngspice 42. Only the nominal run has mismatch disabled. Numerical labels 2001, 6083 and 2002 are mismatch seeds in the current setup, **not identities of archived devices**.

The difference matters. For example, the first port-1 entry for 6083 here was 1.79656 versus 1.48267 in the archived quiet calibration. A short control with the same seed set either before loading the deck or after loading followed by reset yielded the same local 1.79656. This does not isolate a cause for the difference between environments. By contrast, the two orderings within each matched local comparison had identical saved samples before the extension. The nominal simultaneous FIRE occurred at 0.267601 versus 0.26750 in the archived nominal row.

![Time windows and read apertures on a nominal pair](paired.png)

### What counts as a successful read?

The active window is the entry latch high and the exit latch low at threshold 0.9 V. The two sampled nodes are upstream of the protection gate on the steering switch. The early port must have both latches high and the late port only the entry latch high throughout $[g-0.025,g+0.025]$. The aperture spans 1 µs. The test checks every saved time point in it and linearly interpolates at its endpoints. Both input enables must have fallen, the main unit must fire once, and neither steering signal may rise during the trial. This is a sampled transient test, not a continuous-time enclosure between numerical points.

The first version uses the first single-port calibration of Section 1. Its centre alone was correct on all of the first 128 trials, but **12 of those trials failed the full aperture**. In the 2001 run, the port-1 entry stayed near 1.72692 while the exit moved from 2.10118 to 1.98144 over training. For a late port 1 at gap 0.36, exit occurred near 2.34144. The initial setting was 2.32, so the aperture ended at 2.345, about 0.00356 units too late. The failure recurred at the finer solver step.

**Revision.** Use the last single-port pulse on each port, at periods 10 and 20, as the calibration. Keep the same midpoint formula, gap, grid and aperture. This moved the 2001 clocks from $(2.32,1.84)$ to $(2.26,1.82)$. The change was made after seeing the problem in the reversed 2001 run. It is a development result. The subsequent 2002 series tests this choice with a new seed. Applying this revised grid back to the archived simultaneous rows gave minimum margins of 0.03100 and 0.02344 respectively.

The default maximum time step was 200 ns. The 100 ns comparison repeats the preparation and the first eight trials at gap 0.36. The extra load consists of a 10 fF capacitor to ground on **each** of the two measured latch outputs of each port. That is an illustrative probe load. It does not model a complete sense amplifier. The noisy member of this initial pair also applies the [repository's injected noise parameters](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/noise.json). The mismatch seed does not promise a repeat of that noise realization.

![The earlier clock permits a read beyond the latch crossing](timing.png)

### Why a correct read can still fail

The first nine transients contain the following 200 trials. The two middle columns count **only** the voltage test across both ports. The final column adds one FIRE, the post-pulse condition and no rising edge of SI (the write-steering control) anywhere in the period, including reset, using the trained clock.

| Series | Trials | Full aperture, first clock | Full aperture, trained clock | All conditions, trained clock |
|---|---:|---:|---:|---:|
| Nominal | 24 | 24 | 24 | 24 |
| 2001, both orders | 48 | 40 | 48 | 48 |
| 6083, both orders | 48 | 48 | 48 | 48 |
| 2001, finer step | 8 | 4 | 8 | 8 |
| 2002, no added load | 24 | 24 | 24 | 24 |
| 2002, both outputs loaded | 24 | 24 | 24 | 0 |
| 2002, both outputs loaded and noise injected | 24 | 24 | 24 | 0 |
| **Total** | **200** | **188** | **200** | **152** |

For the first 152 unloaded trials the minimum timing slack with the revised clock was 0.030773 units, or about 0.615 µs. Every one of the 200 trials had exactly one FIRE. The two loaded runs both produced a steering pulse on port 2 in **every trial**, about 99.94 ns before period end. The saved SI signal reached about 1.526 V. It remained above 0.9 V for roughly 65 ps. At reset, the input to the steering NAND is the entry latch $a$, the complement of the exit latch $b$, and the complement of protection. The reset transitions can overlap when $a$ is loaded. These traces are consistent with that explanation. The width is an interpolated simulator result. It has no claimed picosecond accuracy on hardware.

With no noise injection, the stored voltage on port 2 changed by 388.37 µV over 24 trials with both latches loaded, compared with 5.42 µV without the loads. Sampling 2 µs after the start of each period, before either input, also gave a difference from the first to the last trial of 372.21 µV versus 5.20 µV. This comparison avoids attributing the entire effect to a sample at the reset edge. A threshold crossing alone does not measure a dose or establish causality.

There is an independent way to choose the sampling window. [Kernel R's circuit protocol](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/run.py) averages the stored voltage over the last 40 µs of each period. Comparing that average for the simultaneous reference with the final staggered trial gives 16.1824 µV per slot on the loaded second port versus 0.2260 µV unloaded. The latter is close to the roughly 0.22 µV per firing pulse reported in [the integrator control](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/COMPLEMENT.md). The signs above refer to increasing voltage, which corresponds to decreasing gain. The extra shift in 24 periods is about 0.28 of the reference 1,346.5 µV dose magnitude. That conversion describes a voltage scale. The simulation did not insert the repository's ammeter.

### One output per port is enough to read a split

The public sum must identify a valid split, and exactly one pulse must reach each port. In that case the reader only needs to know **whether the exit has already happened**. The rising edge of $b$ occurs early on the early port. On the late port it has yet to occur. A low $b$ alone cannot distinguish a missing pulse from a late one. The valid-input premise matters.

Let $B_i$ be the exit time at the last single-port training pulse, measured relative to that pulse. Use a clock relative to the planned first onset,

$$
g_i=0.02\,\operatorname{round}\!\left(\frac{B_i+0.18}{0.02}\right).
$$

The 0.18 is half the minimum split. Suppose the actual transition date is $B_i+d_i+e_i$ with $d_i=0$ on the early port and $d_i\in[0.36,0.44]$ on the late port. Include calibration drift, variation of the onset relative to the common clock and threshold timing in $e_i$. Assume one transition followed by a stable latch through the read. Rounding costs at most 0.01 and the half aperture costs 0.025. On both ports, slack is at least

$$
0.18-0.01-0.025-|e_i|=0.145-|e_i|.
$$

Consequently $|e_i|<0.145$ suffices for correct timing. Also require that both actual inputs have ended by the start of either aperture. For ideal one-unit pulses with the first at time zero this follows from $B_i>1.295$. If the pulse ends move too, check them separately. The simulation does this from the observed enable signals. On the bench this requires a common time reference. Triggering an exposed clock from the identity of the early port could reveal the answer.

A fixed reference is possible **if** the receiver's exit law holds for the arrivals of Section 3 on the same time scale. Choose the grid point 1.22 in every slot. Relative to that point the early arrival is in $[-0.025,0.010]$ and the late arrival in $[0.375,0.410]$. The early and late slacks, before additional exit drift, are at least $0.145-0.010=0.135$ and $0.375-0.215=0.160$. If $B_i\ge1.50$, the earliest read is at 2.865, after the last possible input end at 2.630. This arithmetic needs no signal identifying the early port. Transferring this clock to a common implementation remains conditional because the transistor and hybrid models differ.

For the 254 archived original ports the minimum slack under translation is 0.14150. For the 200 ports calibrated quietly and tested with noise it is 0.14376. Their respective largest absolute exit deviations at zero skew are 0.00650 and 0.00384. These are compatibility checks. Only the new transients exercise nonzero skew.

The [three extra repetition panels](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/delayed-contact/repeat.sha256) contain only single-port stimuli. Freeze the clock from the last single-port pulse in the corresponding separate quiet run. All 539 exit dates per panel pass the translation inequality, including dates during training when writing can be intentional. The minimum slacks are 0.03996, 0.04298 and 0.03952 units for repetitions 1, 10 and 19. The limiting port is port 2 of 6042 in all three panels. This repeated identity is another reason to avoid treating the 1,617 dates as independent devices.

**Two connections.** The first places a single 10 fF load directly on each $b$ node. The second connects each $b$ to a [Kernel R CMOS inverter](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/blocks.spice) powered from the same VDD, with 10 fF on its output. For the inverter, calibrate on the falling edge of its own output. A high voltage there now denotes the late port. Neither the calibration nor the decision uses $a$. The extra internal traces are diagnostic. There is still no physical sampling register, local controller or interconnect model.

These choices were made after observing the two-load failure. They are tested on new transients. Only numerical label 2003 is new to this last set of tests. Even when a seed repeats, adding active devices can change how a simulator assigns mismatch.

### Repeating the test with the new connections

The table uses the exit clock only. The pass count requires both readings to be correct for the full aperture, the input enables to have fallen, exactly one FIRE and no SI rise during the entire period. The last column is the peak SI voltage over both ports. A room of 0.15 units corresponds to 3 µs.

| Connection and mismatch seed | Timed reads passing all checks | Minimum timing slack (units) | Peak SI (V) |
|---|---:|---:|---:|
| Direct, 2001, both orders | 48/48 | 0.150781 | 0.00804 |
| Direct, 2002 | 24/24 | 0.151863 | 0.00648 |
| Direct, 2002, noise | 24/24 | 0.149867 | 0.00645 |
| Direct, 6083, reverse, noise | 24/24 | 0.148794 | 0.01223 |
| Inverter, 2002 | 24/24 | 0.151860 | 0.00649 |
| Inverter, 2002, reverse | 24/24 | 0.151859 | 0.00649 |
| Inverter, 2003, noise | 24/24 | 0.146796 | 0.01772 |
| **Both new connections** | **192/192** | **0.146796** | **0.01772** |

The 120 direct and 72 buffered trials include 72 trials with injected noise. The smallest measured timing slack was about 2.94 µs. The earliest aperture started at least 4.69 µs after both enables had fallen. The minimum voltage margin over the sampled apertures was 0.89818 V. These margins describe the selected traces. They are separate from the sufficient condition above.

On the quiet 2002 series, the second port's change in mean voltage was 0.2260 µV per slot both with a direct exit load and behind the inverter. That matches the unloaded value to the displayed precision. With the injected noise on 2002, the corresponding value fell from 17.2437 to 1.2909 µV per slot when moving the direct loads to $b$ alone. Noisy samples fluctuate, and the runs do not establish matched physical noise or a long-term drift law. The [archived refresh study](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/README.md) is a reason to test for later changes in firing and retraining.

This is a receiver comparison on short sequences of valid splits. A missing partner could impersonate a late port. If both pulses were present and the exit timing assumptions continued to hold, two early inputs or two late inputs would give equal bits. The transistor experiment did not test these rejected patterns in the extended schedule. All 81,920 slots of an actual link, including rejections, still need validation. The separate hybrid calculation below handles the three input sums in its own equations.

![Write steering and stored voltage for three readout loads](reset.png)

### The supply and the firing time

The new driver records the current of VDD, VPRE and VR0 in addition to the latch voltages. These are selected ideal-source currents, not the energy of the external stimulus generator and clock tree. Over the first six units of each trial, average VDD current in 300 bins of width 0.02 unit (0.4 µs). For each of four quiet matched comparisons, compare the two opposite schedules at each trial index. The minimum and maximum of the largest absolute bin difference per trial appear below. Energy uses trapezoidal integration over each entire 440 µs period with exact boundary interpolation on the saved samples.

| Comparison | Peak bin differences across matched trials | Maximum FIRE shift (model units) | Maximum difference in total VDD energy for four periods |
|---|---:|---:|---:|
| 2001, reverse the schedule | 19.98–22.23 µA | 0.006223 | 0.2180 pJ |
| 6083, reverse the schedule | 18.79–21.67 µA | 0.004716 | 0.0894 pJ |
| 2001, direct exit load, reverse the schedule | 19.82–21.88 µA | 0.006222 | 0.2026 pJ |
| 2002, inverter, reverse the schedule | 19.93–21.99 µA | 0.002636 | 0.2420 pJ |
| 2001, halve the maximum step, same order, first eight trials | 0.48–3.93 µA | 0.0000031 | 0.7183 pJ |

The raw current profiles and receiver firing dates change under reversal. The **first** staggered trial has identical saved preparation on the two runs of each comparison. In the inverter case that first reversal gives a largest bin difference of 20.186 µA and a FIRE shift of 42.21 ns. Later trials can include the effects of earlier order changes. The receiver's FIRE date must stay internal to the sum gate. The four-period energy shifts are smaller than the largest change seen in the limited step-size control. Treat those tiny residuals as unresolved. A comparison of numerical step sizes is not an error enclosure.

An exploratory 16-bit code for four-period VDD energy, nearest bin at 1/64 nJ per code, gave the same result under all 24 matched reversals of four-period groups. This observation does not establish a uniform physical bound, nor does it involve a measurement of the other supplies together. As a separate warning, in the four runs with noise injection only 3 of 12 adjacent pairs of opposite-order blocks within the same run gave equal codes. The inverter run with noise gave 0 of 3. Those pairs also differ in time, noise and device history. They cannot isolate the effect of order. The period totals here come from one SPICE receiver. They are different from the low-rate meter in Section 5.

## 3. A timing certificate for the four-cell model

This is a variant of the [two-cell window proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/private-sum/README.md) with the two prepared transmitters from [reservoir pairs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md). Keep their nominal thresholds, gain bounds, caps, preparation and canonical output pulses. Times here are in model units from each slot start.

| Quantity | Allowed values |
|---|---|
| Transmitter triggers | $0.740\pm0.005$ or $1.140\pm0.005$ |
| Transmitter to R | $0.01$ plus a launch delay in $[0,0.02]$ |
| Two routes from R to G | $0.01$ and $0.66$, each plus a delay in $[0,0.02]$ |
| Public references | $1.440\pm0.001$ and $3.900\pm0.001$ |
| Private sample on each port | $2.78\pm0.02$ |
| Public timestamp error, including any launch rounding | $[-0.004,0.024]$ |

The extra delay may be different on each route and on each trial. The actual references and the response of the public output must be common to the compared private orders, or their residual information must enter the observation budget. The tabulated ranges alone certify decoding.

For $\alpha=\log 4$, the response to an input of unit gain before expiry is

$$
h(t)=\frac{\alpha}{\alpha-1/2}\left(e^{-t/2}-e^{-\alpha t}\right).
$$

It increases through $t=1$. The trained transmitter latency lies between 0.451 and 0.452, so arrivals at R are within $[1.195,1.230]$ or $[1.595,1.630]$. Bound each gain by 0.995 and 0.997. Applying the upper response at the earliest arrivals and the lower response at the latest arrivals brackets the first crossing of 0.9 as follows.

| Input type | R firing | Public response |
|---|---|---|
| Both early | $(1.728,1.766)$ | First FIRE before 1.820 |
| Split | $(1.978,2.018)$ | Both reference dates unchanged |
| Both late | $(2.128,2.166)$ | Second FIRE before 4.305 |

All input ages at firing lie between 0.042 and 1. Thus the original MARK and ERROR guards apply. At G the ordinary first FIRE lies in $(1.890,1.893)$ and the opening after it in $(3.722,3.727)$. Both split copies fall in protection because the first reaches G after 1.988 and the last expires by 3.698. The resulting ideal output pulses are independent of their order.

For two early arrivals, at 1.820 the lower response is at least $G_{\min}h(0.379)+3.988h(0.024)>0.9$, with $G_{\min}=1.2e^{0.59999}$. The second copy expires before reopening. For two late arrivals the last copy remains active for between 0.061 and 0.124 after reopening. Its total residual contribution is below 0.19. It cannot itself trigger a FIRE and the second reference cannot fire in its first 0.2 units. By 4.305 the lower response reaches at least

$$
G_{\min}h(0.404)+3.988(\alpha/4)\,0.061\,e^{-0.583/2}>0.9 .
$$

The ordinary second FIRE lies in $(4.350,4.353)$. The previous decoder at 1.88 and 4.343 therefore still works with the stated timestamp error. All active work finishes by 6.2. The protected main and sensor work bounds of the earlier proof hold with at most 0.631 for G's second possible drive. This gives per-slot work bounds $(4.8,4.8,7,14)$ on the four cells.

At the private contact the early sensor has completed its cycle, while the late sensor is in ERROR throughout $[2.76,2.80]$. The current in the latter case exceeds $0.025(0.997)\log(4)/0.15>0.230$. Threshold 0.115 tolerates additive error of magnitude 0.110. This remains a nonloading probe assumption for that model. The latched voltage test in Section 2 is a separate proposed implementation.

The [rational checks](bounds.py) use a positive Taylor sum for $e^x$ and a geometric upper bound on the remaining terms. They enclose $\log 4$ by $[1.38629436,1.38629437]$. The inequalities cover continuous parameter ranges. The finite corner runs exercise the code.

## 4. Can the native pump stay on?

### A regulated feeder with a private spill path

Yes in a specified electrical model. A native cell has deficit $Y=100-E$ and pump draw $P=kY$. The native rate is 10. Let $9\le k(t)\le11$ and $\dot Y=W-P$ throughout, a wider range for this calculation. No change of the active cell field is needed at $k=10$. The inner pump may distinguish two orders at a live probe. Place it behind a finite local feeder. This adds hardware.

Each feeder has capacity 16 and deficit $Z$. At the start of a slot $Z=0$ and $0\le Y\le0.01$. The internal load on it is $P+A$ where $A\ge0$ includes any ancillary work assigned to the rail. All $W,A$ cease by 6.2. Allow per-slot ancillary energy $(0.2,0.2,0.5,1)$. Choose the four public plateau rates $c=(1,1,1.5,3)$. Supply $u=c$ from 6.8 to 11.96 on each slot and $u=0.01c$ at all other times. Earlier slot starts and the 51-unit block calendar are unchanged. The minimum separation is 11.98. Each feeder absorbs excess input by a private shunt when full,

$$
\dot Z=P+A-u+S,\qquad
S=\begin{cases}
0& Z>0,\\
\max(0,u-P-A)& Z=0.
\end{cases}
$$

The observer in this model sees the scheduled inputs. The local pump, buffer state, spill, heat, return paths and control loads must either stay private or be counted in Section 5. The proof checks feasibility of the power schedule. Actual regulation independent of load is a separate implementation requirement.

**Bound on both stores.** $Y+Z$ can increase at rate at most $W+A$. Thus $Y+Z\le B_i=(5.01,5.01,7.51,15.01)_i$ and $E>84$. No feeder reaches its empty boundary. This also excludes a first power failure under the assumed work and delivery bounds. At time 6.8,

$$
Y\le15.01e^{-9(0.6)}<0.068,\qquad 11Y+0.1<1.
$$

While $Z>0$ the plateau makes $Y+Z$ decrease at rate $c_i$. Each $B_i<5.16c_i$, so $Z$ reaches zero by the end of the plateau. It stays there because $P<c_i$ during the plateau and $P<0.01$ after 11.96. At 11.98 the inner deficit is bounded by

$$
15.01 e^{-9(11.98-6.2)}<2^{-71}.
$$

With 100 on the readout grid this suffices for agreement at up to 70 fractional bits, including PR 64's 32 bits. These inequalities renew the initial conditions for every slot. The result tolerates profile changes and ordering-dependent work under the budgets. It does not need equality of repeated analogue profiles. A real buffer must also meet peak currents and voltage compliance. An integral budget alone cannot guarantee either.

**Optional exact reset.** Add a local top-up of rate 0.1 from 6.8 until $Y=0$, then stop it at the cap. This replaces $P$ by $P+0.1$ in the two balance equations during the top-up. It preserves their sum and the feeder inequality above, and reaches $Y=0$ by 7.48. This branch changes the idle law and assumes an actual clamp. Without it the exact inner reserve can retain a small difference.

The prescribed total external input is $6.5[4(5.16)+0.01(51-4(5.16))]=136.1334$ model energy units per link per block. It is not a measured cost in joules. A 4.5-unit plateau can leave debt under a concentrated late workload. In one hybrid fixture the order reversal changes the receiver's work in the second slot by about 0.009228 and the four-slot sum by about $5.37\cdot10^{-8}$. Measuring the shunt itself would defeat the exact exterior statement.

**Finite regulation example.** Suppose a meter sees the public target plus a residual bounded by $166\cdot10^{-5}+0.0005$. This could represent a normalized coupling of $10^{-5}$ to a pump and top-up signal bounded by 166, plus a bounded offset. With nearest rounding to a step of 0.005 and targets on the grid, this stays inside half a bin. Sample edges must obey the same bound. These illustrative constants have not been measured. A continuous analogue tap would invalidate this quantization argument.

## 5. A meter bound that uses no Gaussian noise

### Choose the public seed of a link from the other links

This alternative retains the six readers, all 15 links, 20,480 four-slot blocks per link and the 6,400 private bits per link. The lower choice is $a$, the upper choice $b$, and the first commands are $(a,1-b)$. A sum of one selects $a=b$. In a split the two complementary orders produce the same public sum pattern. For a rejection the sums reveal its label. Each link now computes a **different** public string.

Use the [guarded ranking rule](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md). Select odd internal rejection times flanked by two further rejections. Group by the ordered neighbour labels and rank the placements of label 2 at fixed counts. Given the public frame, which records all other public data and those counts, the rank $V_e$ on link $e$ is uniform on $[0,T_e)$ and independent of its private word $X_e$ for a homogeneous first-order four-letter Markov source. This follows by permuting centres with identical neighbours. Every affected pair of transition factors is preserved in product.

For link $e$ combine the ranks of the **fourteen other links** in lexicographic mixed radix. Require $T_{-e}=\prod_{j\ne e}T_j\ge2^{6703}$. Discard the incomplete final interval of length below $2^{6543}$, take the low 6,543 bits of the resulting rank, split into the 144-bit challenge and the 6,399-bit Toeplitz seed, and run the existing public period check. Failure on any link aborts. No new random draw or seed transmission is needed.

### Precisely what the measurement may do

Fix the public setup and the original coarse information $C$ for every link, including the frame, unused choices, private weights and private checks. Include common environmental variables if the following conditions hold after revealing them.

- The link experiments factor across links conditional on $C$. Each rank is uniform independent of its own private word, and each required private law has collision probability at most $2^{-6186}$.
- The complete additional record $L_e$ for a link may depend arbitrarily on its own word and its **entire** local rejection order. At each fixed $C,V_e$ it takes at most $2^\ell$ possible values, counting the union over all possible private words. The conditional joint law of the local records and words still factors by link. Public postprocessing of the resulting records is allowed.
- Measurements and read errors may have local memory. They cannot use other links' unrevealed ranks to choose what to record. Shared disturbances, coupling, controller power, diagnostic flags, timestamps and any later leakage need explicit coverage. Timing alone does not establish the conditional factorization. The original intact acquisition, finite correction budget and honest-reader conditions apply.

Thus a meter may be deterministic, nonlinear, biased, history-dependent or noiseless. It can even depend on precisely the rejection orientations that would have selected a local seed. A meter that can instead choose a single bit after seeing the extraction map could emit the first extracted bit. The bound below does not allow such a channel.

### Proof including all public ranks

Fix $C,V_e$ and write $p_x=\Pr(X_e=x\mid C,V_e)$. For each local record $l$ and helper $h$, set $a_x=p_x\Pr(L_e=l\mid x,C,V_e)\mathbf 1[H_u(x)=h]$. The helper contains the 208-bit residue and the 144-bit fingerprint, with the weight already disclosed. For each fixed challenge $u$, the [systematic Toeplitz collision inequality](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejected-trials/README.md) bounds the expected squared output deviations summed over output values by $\sum_x a_x^2$. Summing over $l,h$ gives at most $\sum_x p_x^2$, since the sum of squares of the probabilities of meter values is at most one. Cauchy–Schwarz over the $2^{4864}$ output values, the helpers and the local records gives the uniform-seed mean distance

$$
\bar d_e\le\frac12\sqrt{2^{4864+352+\ell-6186}}.
$$

The local probability law does not depend on $V_{-e}$. At a fixed vector of **all** public ranks the seeds are fixed. The link experiments still factor, so the distance to the product with uniform link words is at most the sum of the link distances $d_e(S_e,V_e)$. These distances need not be small at each seed separately.

Let $G$ denote success of all complete-interval and public period checks, after capacity is fixed in $C$. For each link separately,

$$
\mathbb E[\mathbf 1_G d_e(S_e,V_e)\mid C,V_e]
 \le \mathbb E[\mathbf 1_{\mathrm{complete}(e)}d_e(S_e,V_e)\mid C,V_e]
 \le\bar d_e .
$$

Indeed every complete interval gives each seed once, independently of $V_e$. The ranks themselves remain in the view. No assertion of mutual independence of the fifteen derived seeds is needed. A union bound gives $p_*=\Pr(G\mid C)\ge1-15(2^{-160}+2^{-6478})$. Applying the existing connected-private-graph argument and replacing the ideal public marginal by the actual one costs a factor of two. For the common word $Q$ and the allowed view $V$,

$$
d_{\rm TV}((Q,V),U_{256}\otimes\operatorname{Law}(V))
 \le\frac{15}{p_*}\sqrt{2^{4864+352+\ell-6186}}.
$$

The same conditioning separately bounds accidental acceptance of a wrong correction by $660/(p_*2^{144})<2^{-134}$ when the wrong candidates are fixed independently of the other links' ranks. As in PR 64 there is no secrecy claim after arbitrary selective failure. The permitted named-byte exposures after extraction, connected private graph and absence of endpoint compromise are unchanged.

| Additional local record | Helper charge | Conditional distance |
|---|---:|---:|
| Up to 674 bits per link | 352 | $<2^{-144}$ |
| Four 16-bit charge totals every 2,048 blocks, 640 bits per link | 352 | $<2^{-161}$ |
| Up to 960 bits with exact local choices | 0 | $<2^{-177}$ |
| Up to 1,026 bits with exact local choices | 0 | $<2^{-144}$ |

**Two acquisition choices.** The main test uses the delayed contact, adds boundary error patterns and reconciles. In a separate control both endpoints keep their original commands until the correct public sum is known. Because a retained position has $a=b$, each endpoint then already knows its private bit. This removes the analogue read and correction assumptions at the cost of trusted local memory. It does not demonstrate a unique benefit from delayed physical learning. Both choices still require private inputs and intact public sums.

**What 674 bits means.** It is a bound on the number of possible complete transcripts per link at fixed public data. It is not a sample rate or a variance estimate. For $N$ readings with a predictable reference record and at most $r$ unknown one-code up or down deviations, the count is at most $\sum_{j=0}^r\binom Nj2^j$. The 674-bit bound allows $r=51$ out of 81,920 readings, or $r=26$ out of 208,896,000 readings, counting the unknown positions. The next integer in each case fails this counting bound. Arbitrary digitized waveforms or unrestricted live probes are not covered by the low-rate meter example.

**Small exact control.** Take three independent uniform seven-bit words. Local public ranks $v_i$ are independent uniform six-bit words. Use the one-bit linear form $f_v(x)=x_0\oplus\langle v,x_{1:6}\rangle$ as the meter on each link. If each link uses its own $v_i$ for extraction the joint distance is $7/8$. Using the XOR of the other two ranks as its seed instead gives $7/512$. The three seeds XOR to zero. Conditional on the ranks, the meter and output forms are independent unless the ranks XOR to zero, which happens with probability $1/64$. The [finite control](small.py) enumerates every case. This example tests why the placement of the choice matters. It is not an estimate for the actual key.

### Allow dependence between a link's own rank and private word

The uniform-rank case above is sufficient. There is a second, more tolerant result. **Neither uniform ranks nor independence of $X_e$ and $V_e$ on the same link is necessary.** Cross-link factorization conditional on the fixed setup and frames remains essential to this argument. Keep the 640-bit local record example, all the other access and error restrictions, and enough public capacity. Replace the exact source assumptions with the following two bounds.

For each link, fix its mask, unused symbols, private weight in $[2638,3762]$, the exterior of the centres and the counts in each group. Before removing private short periods, assume strictly positive mass on this whole product of private arrangements and public placements. Require the following ratios of **joint path probabilities**, in both directions, for every such frame.

| Operation with all other positions fixed | Maximum ratio |
|---|---:|
| Exchange one private 0 and one private 1 | 1.30 |
| Exchange a 0 and a 2 among centres in one group | 1.03 |

These concern complete conditional paths. A 3% bound on a measured mean, or on exactly one transition factor, would not establish the second row.

Write $K(R)=(R+1)^2/(4R)$. The [fixed-weight second moment argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md#5-private-entropy-and-the-existing-extraction-proof) applies to both rows. Under the uniform law expose the positions of the minority label in random order. For two possible next choices, exchanging them pairs the remaining completions and changes each full likelihood by at most $R$. The conditional means thus lie in an interval $[a,Ra]$. For any variable $Z$ in that interval, averaging $(Z-a)(Z-Ra)\le0$ and maximizing over the mean gives $\mathbb E Z^2\le K(R)(\mathbb E Z)^2$. Iterate over all exposed positions and then over groups.

1. For **each fixed local rank**, writing $r=\min(w,6400-w)$, the private collision probability before the period test is at most $K(1.30)^r/\binom{6400}r<2^{-6184}$. It suffices to check the endpoints of the range by log concavity of the reciprocal. Removing fewer than $2^{65}$ short-period words costs a factor below two by Cauchy–Schwarz. This leaves a bound of $2^{-6183}$ at every rank.
2. Summing the joint probabilities over the same surviving private arrangements at two neighbouring ranks preserves the second ratio. There are at most 10,239 odd internal centres per link, hence at most $14\lfloor10239/2\rfloor=71666$ minority placements across the other fourteen links. For their actual rank law $P$ and the uniform product reference $U$ on those placements, $\mathbb E_U[(P/U)^2]\le K(1.03)^{71666}<2^{23}$. This calculation concerns the distribution of other ranks after the private screen, before public truncation.
3. For each link, under $U$, incomplete intervals or short public periods cost at most $\delta=2^{-160}+2^{-6478}$. Under $P$ the cost is at most $\sqrt{2^{23}\delta}$. Thus $p_*=\Pr(G\mid C)>1-2^{-64}$ once capacities and private checks have passed. This gives no lower bound on the chance of reaching that stage under arbitrary source laws.
4. Redo the fixed-rank Cauchy–Schwarz step for the **mean square** of the distance and keep its square until after averaging over uniform seeds. For each $V_e$ this gives

$$
\mathbb E_U[\mathbf 1_{\mathrm{complete}(e)}d_e^2]
 \le \tfrac14\,2^{4864+352+640-6183}.
$$

Multiply by $P/U$ in the expectation of the distance and apply Cauchy–Schwarz once more. Dropping the other success indicators is an upper bound because distances are nonnegative. The other ranks are independent of this link's local experiment given the frame. Average over its actual local rank, use the product comparison and replace the public marginal as before. The final bound is

$$
\frac{15}{p_*}\sqrt{2^{4864+352+640+23-6183}}<2^{-148}.
$$

There is a price for using just these ratios. A separate estimate for accidental acceptance of a wrong candidate fixed independently of the other ranks becomes $15\sqrt{44\cdot2^{23-144}}/p_*<2^{-53}$. This is a conservative upper bound outside the guaranteed error radius. It does **not** give the stronger confirmation estimate of the uniform case. Within the guaranteed correction radius the deterministic decoding result still applies.

The [exchange checks](swaps.py) use two size-two subsets $x,v$ of five positions with joint mass proportional to $(51/50)^{|x\cap v|}(201/200)^{\mathbf 1[0\in v]}$. The rank is biased and the cross-product ratio is nontrivial. All 100 states can be checked directly. The example verifies that the two permitted departures from the exact law can occur together. The swap inequalities for a physical source remain an experimental and modelling obligation.

### Availability in a specified source model

Use the asymmetric test law of [the rejection-order note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md). Both choices start at stationarity. The lower tape copies its previous bit with probability $1/64$, otherwise refreshing at mean $1/4$. The upper tape is fresh at mean $3/4$. Use independent draws and links. The original per-link private collision bound continues to apply because the same local frames and private checks are used.

Each fourteen-link subset has at least 71,666 disjoint triple windows in each of two residue classes. The conditional probability of three rejections is at least $((63/64)(5/8))^3$. The earlier exponential moment argument bounds the chance of fewer than 28,000 centres by $2\cdot2^{-424}$. Conditional on the exterior, the centre probabilities of label 2 are in $[3/32,1/8]$. The chance of fewer than 1,800 such labels is below $2^{-229}$. For the other strings the remaining capacity-failure probability is at most

$$
2^{6703+56\cdot14}(29/32)^{28000}7^{-1800}<2^{-200}.
$$

Union over all fifteen subsets and include the previous private checks, incomplete intervals and period screens. The source abort bound remains below $2^{-141}$. Neither this source law nor these probabilities are measured properties of the SKY130 deck.

### Integration

In a deterministic experiment the fourteen-link capacities ranged from 15,851 to 16,028 whole bits, above 6,703. The code counts forty 16-bit local charges per link using simulated work as a numerical proxy for native pump charge. Charge conservation gives a difference of two endpoint deficits, negligible in the model. The proof only needs the alphabet bound, even if a bin changes. In a separate fresh process run, 15 workers handled 307,200 four-slot blocks, the 15 links corrected successfully, and six readers agreed and verified all 60 directed tags. The relay received neither the key nor a key digest. These are digital simulations of the hybrid protocol.

## 6. What remains to be demonstrated

The evidence supports reading a late port in short runs of the simulated receiver. It also shows why the internal rail and receiver FIRE cannot simply be declared public. The mathematical protocol can dispense with a Gaussian floor under either an adequate physical interface or a justified transcript budget. The main remaining experimental object is a **complete link with its actual observation boundary**.

| Required evidence | What to record next | Failure criterion |
|---|---|---|
| Physical source | Both choice tapes in a separate validation fixture, starts, retries, temperature, common clocks and coupling, including held-out runs | A shared state or feedback that invalidates the factorization, exchange bounds or private collision estimate |
| Paired contact and public sum | A, B, R and G together, clock loads, the register after the inverter, both orders, all rejections and the skew extremes over 81,920 slots per link | A wrong public sum, a missing slot, an order-specific public time or an exceeded correction budget |
| Electrical boundary | Joint current and voltage on every accessible supply, reference, return, clock and controller path, plus the feeder and its spill if observable | An extra unaccounted path, dependence across links outside the model, or a family of conditional records too large for the proved budget |
| Release and operation | Exact access or stated readout grid, later probes, memory, restart paths and adversarially selected failures | A readable private choice, retained controller copy, unmodelled abort channel or failure to restore the initial conditions |

Choose the setup before collecting the final evidence. Log the failures as well as successful runs, without retaining live secret keys. Physical source validation is a separate task. See [NIST SP 800-90B](https://csrc.nist.gov/pubs/sp/800/90/b/final) for background on source validation and health testing. The analysis above makes no certification, priority, production-readiness or silicon claim.

## 7. Reproduction

This directory includes the [trial results](paired-results.csv), [exit and reset measurements](exit-results.csv), [VDD bin means](vdd-bins.csv) and [summary](tables.txt). The [measurement log](exit.txt) gives the memory shifts for all 17 transients. The [matched comparisons](paired.txt) include the power and timing controls. See also the [archive replay](windows.txt), [feeder](feeder.txt), [seed checks](swaps.txt), [six-reader replay](bridge.txt) and [fresh process run](fresh.txt).

The original circuit decks and PDK files remain in their pinned repositories. Run only on trusted checkouts. Use Linux with Python assertions enabled. The runs used Python 3.12.16. The hybrid arithmetic, archived checks, CSV summaries and six-reader replay use the standard library. The transistor analysis used NumPy 2.3.5. Running new transients also requires the ngspice shared library. Matplotlib is optional for the plots.

Run from this directory. The first optional argument is the root of this repository, with the original protocol files from [the reference revision](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/6a0a163b681a5408eef762fc8a65aabc79c7552e). The second is the root `KR` of [Kernel R](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929).

```sh
sh repeat.sh
sh repeat.sh ../../..
sh repeat.sh ../../.. "$KR"
```

The first command checks the rational certificates, the swap bounds, two finite controls and the tables from the committed CSV files. The second adds the four-cell model and both six-reader runs. The third also verifies the 483 archived CSV files against their pinned digests.

### Waveforms and fresh simulations

The repository includes [hashes of the original 17 NPZ waveforms](trace-inputs.sha256). The waveforms are kept separately because of their size. If they are available, set `RAW` to the directory containing all 17 files. This command verifies their hashes, regenerates the measurements and compares all three CSV files byte for byte.

```sh
sh repeat.sh ../../.. "$KR" "$RAW"
```

Set `PDK` to the root of [the pinned primitive models](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105). For a new simulation run, use a fresh output directory and keep it separate from the archived data.

```sh
sh simulate.sh "$KR/research/circuit" "$PDK" new-simulations
python3 -B tables.py new-simulations
```

The simulation can take considerable time. The program checks the file digests, builds each circuit in memory and requests one foreground transient per process. The saved NPZ arrays contain time, the main FIRE latch, both ports' entry, exit, steering and enable voltages, stored voltages, three branch currents, any extra inverter outputs and run metadata. A fresh simulation may differ due to library version, device mismatch handling, noise and numerical settings. Compare the measured outcomes across fresh runs. The scripts compare exact text only when replaying the provided inputs in the reference environment.

To analyse a set of waveforms separately, set `RAW` to its directory. The scripts below also work with the fresh output of [simulate.sh](simulate.sh). The plot scripts use the reference case names.

```sh
python3 -B read_traces.py "$RAW" new-analysis
python3 -B exit_probe.py "$RAW" new-analysis
python3 -B figure.py "$RAW" new-analysis/paired.png
python3 -B timing_figure.py "$RAW" new-analysis/timing.png
python3 -B reset_figure.py "$RAW" new-analysis/reset.png
```
