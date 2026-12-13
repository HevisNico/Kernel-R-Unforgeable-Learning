# Kernel R · Does learning hide which input arrived first?

*13 December 2026 · SKY130 simulation and proposed proofs for review · [Results](results.txt)*

**The tests show a calibration benefit. They establish no privacy advantage from learning.** In the same receiver, disabling the writes from power-up moves the firing time enough to miss four of 34 decisions. Changing a single initial bias recovers all 34 with writes still disabled. The shift caused by exchanging the two input times is almost unchanged when writes are blocked.

For the agreement task there is a simpler place to look. Connect the two private inputs to a common node **before** the active receiver. Under a specified overlap condition the downstream electronics can retain memory, even if the whole common waveform is public. This needs a private region around the drivers and their individual paths. None of the simulations checks the physical security of that boundary.

| Where to start | Question |
|---|---|
| [Common input](common.md) | How can 800 split events supply 256 bits even if additional orientations become public? |
| [Complete record](record.md) | What condition would suffice if one input can affect every later measurement? |
| [Earlier experiment](../one-sample/README.md) | What can a detector infer from one shared firing? |

## 1. Change one command pair and keep its neighbours

The previous reversal changed the entire stimulus. Here the [schedule](design.py) fixes the same 22 preparation periods and 17 test periods as the [single-sample circuit](../one-sample/README.md#2-a-separate-transistor-implementation). Trial numbers below start at zero. Exchange the two ports only at trial 2, the first split, with a 7.2 µs gap. All later pulses stay fixed. For every comparison [reduce.py](reduce.py) checks that the solver times and all saved signals are identical before the changed period.

The first three rows use the same device order and the same mismatch seed 2002. The two blocked cases disconnect the write path as in [the intervention](../physical-control/README.md#2-intervene-on-the-write-path). The preset case changes the initial reference from 389.5 to 384.1 mV, using the existing conventional target. The last two controls use different netlists. Equal seeds on different netlists need not assign the same mismatch to corresponding devices.

| Receiver | Isolated firings during preparation | Correct public bits on the two schedules | Absolute FIRE shift at trial 2 | Mean receiver energy per test period on the original schedule |
|---|---:|---:|---:|---:|
| Kernel R | 12/20 | 34/34 | 42.196 ns | 191.08 nJ |
| Writes blocked | 0/20 | 30/34 | 42.192 ns | 191.05 nJ |
| Writes blocked, adjusted preset | 20/20 | 34/34 | 43.977 ns | 191.17 nJ |
| Fixed gain, clocked read | 10/20 | 34/34 | 186.951 ns | 23.42 nJ |
| Fixed gain, RC read | 10/20 | 34/34 | 21.143 ns | 24.52 nJ |

The blocked receiver misses the two split trials with an 8.8 µs gap on both schedules. Its reference FIRE moves from 5.306 to 6.617 µs after the early onset. A retrospective software decoder that measures time relative to that reference still recovers all arrival counts using the earlier boundaries at 2 and 6 µs. It does not repair the fixed hardware strobe. The energy comparison includes the private read circuits and excludes the shunt. The shunt keeps total bus energy near 726 nJ.

**Changing the device sample changes the ranking.** At seed 6901 the learner shifts by 106.019 ns and the fixed clocked circuit by 103.179 ns. At seed 2002 a smaller shift was available with the RC control. With mismatch switched off the respective shifts are 0.0871 and 0.0001 ns. A smaller time shift alone gives no privacy ordering.

## 2. A numerical control for the current measurement

Measure the supply through the same 3.3 V feed as the earlier circuit. Integrate the simulated current in 400 ns bins, 1,100 per test period. For each single exchange, take the Euclidean norm of the vector of bin differences from the changed period through the last test. Also run a control with precisely the same drive functions. Split one flat segment of a delay source into two at 10.5612345 ms. This adds a solver breakpoint without changing the piecewise-linear function.

| Model at seed 2002 | FIRE shift on exchange | Whole bus difference on exchange | Whole bus difference with unchanged drives |
|---|---:|---:|---:|
| Kernel R, default | 42.196 ns | 31.216 nA | 17.132 nA |
| Fixed clocked, default | 186.951 ns | 8.431 nA | 7.644 nA |
| Kernel R, Gear | 42.198 ns | 13.499 nA | Not run |
| Fixed clocked, Gear | 186.956 ns | 1.797 nA | 0.00077 nA |

The default solver uses a 200 ns maximum step. Here Gear uses order at most two and a 100 ns maximum step. Both integration settings and step limits change. Timing contrasts reproduce closely. A substantial current difference can appear even for identical inputs. The control is not an error bound and cannot be subtracted as a noise estimate. These data cannot certify a privacy parameter or an analogue memory effect.

**Three consecutive exchanges.** For the learner and the clocked control, independently choose whether to exchange trials 7, 8 and 9. This gives eight schedules per circuit and twelve pairs differing at one position. Write $v_m$ for the complete current vector at setting $m$. Compute its seven nonconstant Walsh coefficients $w_h=\sum_m(-1)^{h\cdot m}v_m/8$. The fraction of their squared norms on terms involving more than one choice is 27.6% and 24.0% respectively. The [checks](check.py) compare the energy of the terms containing each variable with the corresponding four edge distances. The numerical control above also limits interpretation of these interaction terms.

## 3. Put the summing node first

![Matched input branches, the voltage window and the ambiguous amplitude pairs.](common.svg)

[The 40-transistor control](common.md) uses two resistors and a window detector. Both senders retain their commands. They need no labelled outputs from the receiver. For one discrete amplitude model the same ordered pair can occur with either sender first in 16 of 25 cases. The overlap calculation gives a conditional distance below $2^{-130}$ for 256 bits, including up to nine adaptive individual readings. The benchmark requires 800 splits in at most 2,209 calls. Supplying the random levels from the biased tapes has a cost of its own.

In one continuous 110.45 ms transistor simulation the shared node produced **2,209 correct flags out of 2,209**. There were 1,142 splits. Two software endpoints recovered the same 256-bit result using the first 800 splits. The [finite check](common.md#a-check-on-this-particular-public-pattern) also verifies the rank condition for this particular pattern. This simulation used the conventional receiver and synthetic inputs. It cannot certify physical overlap or source entropy.

The [separate bound on an entire record](record.md) treats a receiver with arbitrary memory under a quantitative condition on the complete record law. It requires a seed independent of the record. It does not follow from the common-node experiment.

**Decisive next experiment.** Compare the effective pulses at the summing node under matched prior histories, including all edge shapes, timing and permitted return paths. Establish a lower bound on overlap for the full input laws or identify an enforceable physical observation boundary. A finite set of correct flags cannot settle this. The work here makes no deployment or novelty claim.

## 4. Reproduction

On Linux with Python 3.10 or later, assertions enabled and GNU coreutils, from this directory run

~~~sh
sh repeat.sh
~~~

This checks the [manifest](SHA256SUMS.txt), [configuration and preparation summaries](cases.csv), [individual periods](periods.csv), [paired measurements](swaps.csv), [interactions](effects.csv), [window detector](shared.csv) and [public decisions](flags.txt). The offline tests include the endpoint calculations, probability bounds and a rank certificate. They cannot reconstruct a waveform from extrema. The reference checks use the neighbouring directories in this branch.

For full regeneration supply the [reference circuit](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit), [device library](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105) and the [pinned environment](../physical-control/README.md#6-reproduction).

~~~sh
JOBS=4 sh simulate.sh /path/to/kernel-R/research/circuit /path/to/sky130_fd_pr new-output
~~~

The script regenerates 39 two-port and five common-input transients. The [report](results.txt) averages the energy over all schedules of each configuration. The first table above shows just the original schedule. For this report five unmodified reference archives were reused. The other two-port runs change only the quantities specified by [experiment.py](experiment.py). The shared-node inputs are defined in [inputs.py](inputs.py). The simulations used libngspice 44.2, Python 3.12.16 and NumPy 2.3.5 at the typical SKY130 corner and 27 °C. Device mismatch is enabled except at seed zero. Injected transient noise and process variation are off. The simulator reported a missing initialization file and on the nominal learner a dynamic gmin stepping warning during initialization. Included transients reached the end with finite signals. Raw simulator archives and third-party device models are excluded.

Prepared with ChatGPT (OpenAI). The calculations and experiments have no independent review or Lean certification.
