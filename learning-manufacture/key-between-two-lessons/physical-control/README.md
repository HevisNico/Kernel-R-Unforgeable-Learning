# Kernel R · Does learning buy a better two-port receiver?

*13 December 2026 · SKY130 transistor simulations · [Reader model](../reader-memory/README.md) · [Results](results.txt)*

**The gain adapts. The paired read works without that adaptation.** Starting from the same preset, blocking writes from power-up removes every single-port firing in the main comparison. Yet both versions still recover both arrival labels on all 32 paired tests. A conventional latch and a passive delay with CMOS buffers also recover the labels while retaining the main firing circuit.

**The clearest cost is local.** A fixed-gain latch uses about one eighth of the receiver energy. The 3.3 V supply still delivers about 726 nJ per period because the shunt draws the difference. A simpler feedback circuit keeps automatic gain adjustment in these tests and cuts receiver energy by 39% at the cost of a shared sampling pulse.

This is a test of one receiver with labelled timing signals. It does not establish a hardware advantage for key agreement, measure entropy or simulate a complete link.

![The learned biases step down four times before each port fires. Similar bus energy hides a large change in receiver demand.](comparison.svg)

## 1. Same task, different ways to hold a bit

The [reference circuit](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit/DESIGN.md) receives a current pulse **and** synchronized enable, reset and precharge signals per port. These signals already carry arrival time. Each design keeps the two gain mirrors, admission switches, main capacitor, FIRE comparator, protection latch and two output inverters with 10 fF each. The private read must happen after both pulses have ended. FIRE must occur once while both are present and clear before the next period.

| Receiver | How it stores a label | Extra capture clock | Receiver MOSFETs | Correct pairs | Receiver nJ | Shunt nJ | Bus nJ |
|---|---|---|---:|---:|---:|---:|---:|
| Kernel R | Timed exit of the discharge sensor | No | 236 | 64/64 | 190.69 | 110.52 | 726.01 |
| Fixed, clocked | Sample enable into an SR latch | Yes | 90 | 64/64 | 23.12 | 278.55 | 726.04 |
| Fixed, RC | Delay the precharge edge | No | 72 | 64/64 | 24.38 | 278.23 | 726.05 |
| Stepped feedback | Sample enable and adjust gain on a miss | Yes | 124 | 64/64 | 116.65 | 185.33 | 726.01 |

Means cover both schedules with mismatch seed 2002. Each test period lasts 440 µs including reset. The 22 preparation periods per run are separate. The [counts](devices.csv) include both ports and the shared main circuit. The shunt circuit adds nine MOSFETs to each design. Ideal sources, bias generation and clock synthesis have no transistor implementation here. Resistors, capacitors and routing also cost area. These counts cannot predict die area.

### Conventional controls

- **Fixed gain.** Tie both mirror biases to 384.1 mV, using the existing ideal preset source. This is 0.4 V minus half the nominal 31.8 mV per unit of log-gain. Remove the per-port learning and window circuits. Keep the same driver current accounting for the remaining sources.
- **Clocked read.** An early 20 µs enable ends at 20 µs. A late one ends no earlier than 27.2 µs. A common strobe from 23.1 to 24.1 µs therefore has about 3.1 µs of clearance on either side. Gate it with enable using a NAND and store the result in a resettable cross-coupled latch. Charge the strobe driver to the local supply. The two outputs can be read at 40 µs. All times here start at the planned early onset, even when both inputs are late.
- **RC read.** Feed the existing PREB rising edge through 5 MΩ into 12 pF, clear it with an NMOS on reset and restore the level with two inverters before the original exit buffer. The resulting falling edge of the buffered output tracks the arrival. This uses no additional capture strobe. The resistor and capacitor are ideal and have no modeled process variation.

The controls use the same timing information available to Kernel R. A receiver required to discover the onset from an unlabelled current alone would face a different problem.

## 2. Intervene on the write path

In [bench.py](bench.py), the blocked circuit ties the gate of the integrator steering switch to ground and the bypass gate to VDD on both ports. It still computes the write request SI. The intervention preserves transistor instance order, changes gate loading and leaves the stored voltage free to drift. Idle biases agree within 1 µV. The comparison uses the same regulator trim, seed 2002 and forward schedule.

| Observation | Kernel R | Writes blocked from power-up |
|---|---:|---:|
| First single-port FIRE, counting from 1 on each port | 5th / 5th | None / none |
| Single-port firings in 20 attempts | 12 | 0 |
| SI requests on each port during its ten attempts | 4 / 4 | 10 / 10 |
| Bias at first test, mV | 382.882 / 383.699 | 388.282 / 389.083 |
| Read centers, µs | 34.8 / 38.4 | 34.8 / 38.4 |
| Successful paired tests | 32/32 | 32/32 |
| Bias drift over those tests, µV | +7.233 / +7.228 | +4.705 / +4.707 |

Enabling writes advances the paired FIRE by **1.311 to 1.351 µs**, mean 1.336 µs. The first four split trials give almost identical sensitivity to reversing the inputs, 42.189 ns with writes and 42.180 ns without. The gain adjustment changes when the main circuit fires. The labelled timing path still works when the main circuit needs both inputs to fire.

The [frozen-parameter argument](../reader-memory/README.md#1-freeze-the-learned-coordinates-after-preparation) starts **after** preparation in the ideal four-cell equations. Here the intervention starts **before** preparation. The transistor traces also show why a low SI signal does not imply an exactly constant analogue voltage.

### Can a smaller circuit adapt too?

With the default fixed bias, both conventional controls miss all ten isolated pulses on port 1 for seed 2002. Both ports fire with mismatch disabled. A follow-up clocked control at 380 mV restores both single-port responses for seed 2002 and passes four split tests. This stronger bias was selected after seeing the misses. The experiment has no weak-input rejection requirement that might penalize excessive gain.

The **stepped** alternative keeps the Kernel R op-amp and 30 pF feedback capacitor. It replaces the discharge sensor and window comparator with a decision at the shared strobe. With reset released and protection still inactive, a switch admits about 40 nA through 35 MΩ for about 1 µs. The approximate voltage step is $I\,\Delta t/C = 1.33$ mV. A successful FIRE inhibits the next step on that pulse.

| Mismatch seed | Initial misses before sustained single-port firing, Kernel R | Initial misses, stepped | Paired tests, stepped |
|---|---:|---:|---:|
| 2002 | 4 / 4 | 5 / 4 | 64/64 |
| 6901 | 3 / 4 | 3 / 5 | 4/4 |

This hybrid retains the analogue gain memory. It trades a local timing circuit for a shared strobe and has only been tested on this schedule. In particular every isolated training pulse starts at the planned early time. A late isolated pulse could still be active at the decision time.

## 3. What if the read clock is fixed?

A narrow timing window could make a nominally cheaper receiver expensive to calibrate. To separate capture from readout, keep every simulated voltage and load fixed and move only the observation window on the recorded output. For each trial, split the trace at every 0.9 V crossing between the last enable falling edge and reset. Keep intervals with the required level and remove 0.5 µs at both ends. [measure.py](measure.py) checks that each port has one such open interval and checks it against a separate grid calculation. [windows.csv](windows.csv) records the endpoints.

The first replay uses 44.4 µs on both ports, the Kernel R calibration with mismatch disabled. The second uses Kernel R's own 34.8 and 38.4 µs at seed 2002. The circuits have already captured the pulses. Neither replay moves a strobe or adds a physical probe.

| Two schedules at seed 2002 | Own read centers, µs | Own centers | Nominal Kernel R centers | Recalibrated Kernel R centers |
|---|---:|---:|---:|---:|
| Kernel R | 34.8 / 38.4 | 64/64 | 8/64 | 64/64 |
| Clocked | 40 / 40 | 64/64 | 64/64 | 64/64 |
| RC | 44.8 / 44.0 | 64/64 | 64/64 | 8/64 |
| Stepped | 40 / 40 | 64/64 | 64/64 | 64/64 |

The eight surviving Kernel R pairs are all **both early**. The eight surviving RC pairs are all **both late**. Neither of those two failing settings decodes a single split pair. A comparison at just one clock would hide this reversal.

There is a stronger limitation on fixed timing. Intersect the permitted read centers over the forward trials in each run, separately for each port. Values below are open intervals in µs, rounded to three decimals.

| Receiver | Seed | Trials | Port 1 | Port 2 |
|---|---:|---:|---:|---:|
| Kernel R | 2002 | 32 | (31.763, 37.963) | (35.269, 41.469) |
| Kernel R | 6901 | 4 | (55.050, 61.250) | (39.906, 46.106) |
| RC | 2002 | 32 | (41.724, 47.924) | (40.803, 47.003) |
| RC | 6901 | 4 | (41.388, 47.588) | (43.246, 49.446) |
| Clocked and stepped | 2002 | 32 each | (29.301, 435.299) | (29.301, 435.299) |
| Clocked and stepped | 6901 | 4 each | (27.701, 435.299) | (27.701, 435.299) |

**No fixed center for Kernel R port 1 works on both samples.** Its latest permissible center on the first sample falls over 17 µs before the earliest on the second. Even on the second sample alone, no single center works for both ports. Per-port calibration gives 58.0 and 43.2 µs and restores all four reads. These are consequences of the saved, linearly interpolated traces and the one-microsecond read rule. They say nothing about the frequency of such cases in production.

## 4. Energy, firing time and supply coupling

The [power circuit](../supply-port/README.md) uses 3.3 V through 3 kΩ, a local 1.8 V shunt regulator, 10 µF with 20 mΩ series resistance and a 50 µA auxiliary load. Receiver energy integrates the local voltage times the signed current entering the receiver, including the reference and driver allowances. Bus energy integrates $-3.3\,I_{\mathrm{VBUS}}$. Positive driver output currents are charged to the local rail with no credit for sinking. The ideal signal generators, real sensor costs and generation of clock phases remain outside the transistor count and energy model.

At 1.8 V the ballast draws about 0.5 mA from the bus, or $3.3 \times 0.5 \times 440 = 726$ nJ per cycle with mA and µs. The clocked receiver saves about 168 nJ locally and the shunt dissipates about 168 nJ more. The grey part of the figure includes ballast loss, regulator overhead, auxiliary demand and net storage change. During the 22 preparation periods the forward runs draw about 15.97 µJ each at the bus. Their receiver energies are 3.91 µJ for Kernel R, 0.55 µJ clocked, 0.56 µJ RC and 2.60 µJ stepped. A different power supply could change the system comparison.

### Reverse the two labelled inputs

For each topology the two runs share identical saved time and signal samples throughout preparation, checked by SHA-256. Swap which input arrives late on 24 split trials. Compare FIRE times and the 1,100 external current averages in 400 ns bins per period. The final eight equal-input tests keep the same stimuli in both runs and are excluded from these maxima.

| Design | Largest absolute FIRE shift, ns | Largest absolute bus current change, nA |
|---|---:|---:|
| Kernel R | 52.72 | 2.811 |
| Clocked | 223.81 | 0.377 |
| RC | 29.79 | 0.841 |
| Stepped | 37.70 | 0.305 |

Kernel R has a smaller FIRE shift than the clocked control in this comparison. The RC and stepped circuits have smaller shifts still. Using the same integer mismatch seed across **different** netlists does not ensure the same random draw on each transistor. The write intervention in §2 gives better evidence about the effect of learning than these cross-circuit differences. The current differences give no security ranking.

### Add activity during acquisition

The [early-choice experiment](../reader-memory/early-choice.md) raises a question about feedback from computation into the receiver. At seed 6901, repeat the first four split trials with an added current load beginning at the planned first test onset. Draw 129.6 µA for 19 ns with two 1 ns ramps every 400 ns. Each pulse takes 2.592 pC, equivalent to charging 144 loads of 10 fF through 1.8 V. Preparations match sample for sample.

All twelve loaded trials still pass. Maximum FIRE shifts for Kernel R, clocked and RC are 0.084, 0.072 and 0.073 ns. Maximum external bin changes are 4.37, 2.88 and 3.10 nA. Changing solver settings on the first four seed 2002 trials shifts FIRE by up to 0.068, 0.088 and 0.079 ns respectively, using the [archived Gear run](../supply-port/periods.csv) for Kernel R. This is a scale comparison, without a numerical error bound. The tiny shifts cannot be reliably attributed to a physical effect here. A periodic current source exercises one supply path. It implements no arithmetic and cannot establish independence of later errors from a public choice.

## 5. Protocol and limits

[The plan](cases.py) specifies 22 transients and 340 post-preparation periods, including repeats. These are deterministic synthetic cases. The primary schedules use seed 2002. A second mismatch seed, 6901, and a mismatch-free model, seed 0, have shorter checks. The three SKY130 device families use the typical corner at 27 °C, with process variation and injected transient noise disabled. There is no layout extraction or silicon measurement.

1. For the regulator, start with 0.4 V trim, average the idle local voltage over 210–250 µs, add $(1.8-\bar V)/4.5$ to the trim and round to 10 µV. Freeze the resulting settings in [cases.py](cases.py). Share them across the matching reversals, load changes and solver checks. The blocked and stronger-bias controls reuse their respective baseline trims. This calibration is separate from selecting a mirror bias.
2. Run an idle period, ten isolated pulses at port 1, ten at port 2 and a simultaneous early reference. For Kernel R, blocked and RC, use the buffered falling edge of the final isolated pulse on each port plus 3.6 µs, rounded to the nearest 0.4 µs. Clocked and stepped use 40 µs. Keep these centers throughout testing.
3. Start the early pulse 4.1 µs into a period. For each gap of 7.2, 8.0 and 8.8 µs, use late ports 1, 2, 2, 1, 2, 1, 1, 2. Reverse their roles on the second run. The first four form the ABBA contrast in [results.txt](results.txt), the absolute difference of mean FIRE times for the two orders. Finish with both early or both 8 µs late in the same pattern on both runs. Four-period checks use only the first four split trials.
4. Verify the input edges and that both buffered outputs give the correct level relative to 0.9 V across the entire 1 µs read aperture after both enables end. Check capture clearance where applicable, one FIRE followed by release, and SI below 0.9 V where present. All 340 periods pass at their own read centers. The additional FIRE check places each rising edge after both starts and before either end.
5. As a retrospective timing check, subtract the preparation reference FIRE time from each test FIRE time. Count the boundaries at 2 and 6 µs crossed by this difference. The count equals the number of late inputs in 340/340 periods, at least 0.515 µs from a boundary. This checks a decoded symbol only. The public gate and its complete analogue waveform are outside the experiment.

**Most useful next test.** Can the self-timed learner meet both a minimum response to intended isolated pulses and a maximum response to weaker pulses with less calibration hardware than the alternatives? Fix those limits before testing. Vary pulse strength, width and onset, then use previously unseen mismatch, temperature and passive-component samples. Charge each design for generating its timing signals and storing trim. Test the same output interface under a supply that can actually reduce its input current. The present trials leave this question open.

## 6. Reproduction

From this directory on Linux with Python 3.10 or later, assertions enabled and GNU coreutils, run

~~~sh
sh repeat.sh
~~~

This verifies [digests](SHA256SUMS.txt), checks the archived reductions with [check.py](check.py), compares the report and regenerates the figure in memory. It checks 64 reference trials and 32 supply contrasts against the earlier [supply experiment](../supply-port/README.md). It does not rerun SPICE.

| File | Contents |
|---|---|
| [runs.csv](runs.csv) | Rail range, preparation energy and digest, common read centers on the 0.4–100 µs grid, initial and final biases |
| [training.csv](training.csv) | Per-period FIRE count, end-of-period bias averaged over 40 µs and SI requests, including disconnected requests |
| [trials.csv](trials.csv) | Stimulus, FIRE, buffered output margins, clearance and energy per period |
| [windows.csv](windows.csv) | Open read-center intervals for independent timing replay |
| [pairs.csv](pairs.csv) | Within-topology FIRE differences and reductions of current-bin differences |
| [devices.csv](devices.csv) | Hierarchical count from [inventory.py](inventory.py) |

In the stimulus column, 0 means both early, 1 or 2 names the late port, and 3 means both late. A value of −1 denotes a missing event or inapplicable measurement in the timing, steering and guard fields.

For a fresh simulation, supply the [original circuit directory](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit) and [SKY130 device library](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105). The deck builder checks the [pinned inputs](../staggered-contact/spice-inputs.sha256). The run here used Python 3.12.16, NumPy 2.3.5 and the [ngspice 44](https://ngspice.sourceforge.io/docs/ngspice-44-manual.pdf) shared library, version 44.2, with a new process per deck.

~~~sh
sh simulate.sh /path/to/kernel-R/research/circuit /path/to/sky130_fd_pr new-output
~~~

[simulate.sh](simulate.sh) creates a new directory and uses the recorded trims. To inspect a quiet calibration separately, run `python3 -B bench.py /path/to/kernel-R/research/circuit /path/to/sky130_fd_pr learned --seed 2002 --cal`. The default maximum timestep is 200 ns with trapezoidal integration. The alternate settings use 100 ns and Gear of order at most two. The library warned about a missing initialization file and on some runs about failed dynamic gmin stepping during initialization. All included runs reached their requested final time with finite samples. Solver versions and settings can affect the numerical results.

The full run writes compressed traces and logs locally and recomputes the tables and figure. Only the reductions are committed. To reprocess existing traces, run `python3 -B measure.py new-output new-output` followed by `python3 -B check.py new-output`. The offline checks cannot independently reconstruct waveforms from summaries.

Prepared with ChatGPT (OpenAI). Experimental results for review.
