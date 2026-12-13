# Kernel R · A 256-bit agreement from one public bit per firing

*13 December 2026 · Research proposal for review · [Counting proofs](counts.md) · [Errors and extra observations](errors.md) · [Test report](results.txt)*

Two readers each choose a private bit, early or late. A circuit samples a single pulse from their shared receiver. It publishes **one** if they chose different times and **zero** if they agreed. Each reader can now compute the other bit. The outside observer still has two possibilities.

This changes the public interface of [the earlier experiment](../rejected-trials/README.md). There, a public arithmetic sum identifies the inputs on rejected trials. Here the two equal cases have the same public bit. Both cases can carry private randomness. Only the binary decision is public. Releasing the old sum alongside it defeats the change.

**The useful resource is a private joint measurement.** The readers start with separate randomness and no shared key. Ordinary public discussion alone cannot give this effect. A conventional circuit that provides the same private inputs and public XOR works too. The new SKY130 simulations find no advantage for learning on this task.

## What the numbers mean

First use an ideal gate and no other observation of the private region. Require agreement and exact uniformity of a 256-bit word given every successful public transcript, for every set of unknown independent Bernoulli biases. For availability, use the repository's example biases 1/4 and 3/4 and require probability of abort below $2^{-128}$. The distinction matters. An extremely biased source can force frequent aborts.

| Protocol | Readers | Private draws per reader | Joint measurements per successful run |
|---|---:|---:|---:|
| Send raw bits, publish $1+A-B$, rank the remaining choices | 2 | 1,302 | 1,302 |
| Send raw bits, publish only $A\oplus B$, rank the remaining choices | 2 | 925 | 925 |
| Extract locally first, then compare | 2 | **739** | **256** |
| Extract locally first, then compare on a star | 6 | 745 | **1,280** |
| Allow one reader to join using its last, uneven block of ranks | 6 | **741** | 1,280 or 1,281 |

The [finite counting proof](counts.md) gives matching lower bounds for the 739 and 741 draw budgets in the stated class. The first two thresholds apply when sending raw draws directly. The third row attains both the minimum draw budget and the minimum number of binary gate calls. For six readers we attain the minimum draw budget with at most one call above the general gate lower bound. Counts exclude ordinary public messages. The first row is a new two-reader calculation on the earlier interface, without the other functions of the earlier protocol.

For a concrete example, suppose each reader already has 256 independent fair bits. Publish their bitwise XOR. Given any public word, each first word has exactly one possible partner and all $2^{256}$ pairs have the same probability. The first word can be the shared key. The 739-draw protocol obtains those fair words locally without knowing the biases. No extra random seed is needed in these exact versions.

**If the observer sees all arrival counts**, [a different two-reader protocol](visible.md) keeps only split positions. Exactly 266 independent fair orientations suffice to protect 256 bits against any three individual readings. Four specific readings reveal one output bit. A longer variant uses the public split flags themselves as the seed under a conditional bound on the observation channel. Neither physical assumption follows from correct digital decisions.

**If measurements are imperfect**, [two other protocols](errors.md) trade exact privacy for a statistical bound. Both require a fresh independent public seed after observation ends. One covers two sources with memory. The other supports six readers, a joint record of up to 2,964 bits and 16 erroneous gate replies across all five links. The latter gives distance below $2^{-170}$ under its assumptions. The record limit is a hypothesis about the whole apparatus.

## 1. One sample of the canonical pulse

Use the prepared transmitters and receiver R with the [existing timing certificate](../staggered-contact/README.md#3-a-timing-certificate-for-the-four-cell-model). Remove the two forwarded routes to the public sum cell. Measure R's canonical output privately with a nonloading comparator. Both senders use their actual input bits, with no complement on the second port. Neither needs a late private sensor if it retains its own command.

Let $F$ be the receiver firing date and $a=\ln 4$. Its [output current](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) is $a\,4^{F-t}$ for $F\le t<F+1$ and zero otherwise. Take **one** sample at any $t\in[2.05,2.09]$ in model units. Release the bit at a fixed public time.

| Commands | Certified $F$ | Current in the aperture | Decision at threshold 1.06 |
|---|---:|---:|---:|
| 00 | (1.728, 1.766) | Below 0.936 | 0 |
| 01 or 10 | (1.978, 2.018) | Above 1.186 | 1 |
| 11 | (2.128, 2.166) | Zero | 0 |

An early pulse is at least 0.284 units old, a split pulse at most 0.112 units old, and a late pulse has yet to start. Thus an additive error of magnitude at most **0.12** is allowed. [test_keys.py](test_keys.py) checks strict inequalities using rational exponential bounds and tests 8,192 combinations of device, stimulus, clock endpoint and error sign. The guarantee depends on the earlier gain and timing assumptions, an open power gate and the specified canonical waveform.

![Model current threshold and the separate transistor experiment with a clocked detector.](gate.svg)

## 2. A separate transistor implementation

The SKY130 receiver exposes a long protection level P. It does not emit the canonical exponential current on that node. [circuit.py](circuit.py) uses a different way to recognize a firing of intermediate age. It attaches **only to P**, in addition to the local supply and two fixed clock inputs. The detector never sees the two labelled timing lines.

1. Buffer P with two inverters. Feed a copy through 5.6 MΩ and 1 pF into an inverter. The buffered signal and the inverted delayed copy are high together briefly after a FIRE.
2. Use a three-input NAND to sample this overlap with a fixed strobe from 11.7 to 11.9 µs after the planned early onset. Store the decision in an SR latch. Reset it on the fixed period clock.
3. Drive a 10 fF load through an inverter. Check the bit throughout 39.5–40.5 µs at a threshold of 0.9 V. The ideal public interface exports just this bit, never the voltage, switching time or input clocks.

The addition is 22 explicit MOSFETs, including the output inverter. Clock sources are ideal with their positive output currents charged to VDD. Passive components have ideal values. The [previous learner and fixed control](../physical-control/README.md) keep their two private readouts, original regulator trims and output loads so their existing checks can run again. These measurements include those extra private readouts.

| Matched seed 2002, both schedules | Correct flags | Smallest strobe clearance | Mean receiver energy | Mean bus energy |
|---|---:|---:|---:|---:|
| Kernel R | 34/34 | 0.605 µs | 191.03 nJ | 726.01 nJ |
| Fixed gain with clocked private read | 34/34 | 0.743 µs | 23.40 nJ | 726.04 nJ |

The [schedule](plan.py) runs 22 preparation periods, then 17 test periods covering all 16 ordered transitions between the four commands. Both ports use early or late pulses with scheduled gaps of 7.2, 8.0 and 8.8 µs. A paired run complements both commands at each position. The paired preparations agree sample for sample. The three other runs use the nominal learner, learner seed 6901 and an alternate solver for the fixed control. All seven runs pass **119/119** decisions, including the original private-read checks. These are repeated synthetic cases on a few models.

**The physical privacy question remains open.** In the paired learner runs, the largest difference between 400 ns averages of the external current was 9.27 nA on equal commands and 2.68 nA on split commands. These numerical differences can include past inputs and solver effects. The binary outputs coincide under complementation. The waveforms are outside the exact secrecy argument. A real device must implement a restricted output boundary and justify its observation budget over an entire run.

Even an ordinary clocked circuit inside that boundary could sample both labelled enables after the early pulse ends and before the late pulse ends, then compute XOR. The receiver experiment establishes a narrower result. The detector can make this decision using only a shared firing signal.

## 3. What to test next

Run the complete 256-call schedule with the secret inputs independently generated at two separate endpoints. Exercise equal and split inputs, oscillator drift, process and passive-component variation, reset and public release. Record failures and aborts separately. Compare against a direct two-input XOR inside the same boundary, including the cost of the clocks, the randomness source and isolating the output. A credible demonstration also needs an independent physical argument for what can leave that boundary during acquisition and subsequent computation.

## 4. Reproduction

From this directory on Linux, use Python 3.10 or later with assertions enabled and GNU coreutils.

~~~sh
sh repeat.sh
~~~

This verifies [digests](SHA256SUMS.txt), checks the [119 archived rows](readings.csv) and [paired contrasts](contrasts.csv), compares the [report](results.txt), regenerates the figure in memory and runs the integer and agreement checks. [replay.py](replay.py) uses each 16-transition binary table in a full-length digital replay. This lookup omits longer analogue history. No end-to-end transistor run of 256 or more calls is claimed.

For fresh transients use the [pinned cell](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929/research/circuit), [SKY130 models](https://github.com/efabless/skywater-pdk-libs-sky130_fd_pr/tree/1232782c1b9fab3aacda74d67ce7c92bf7da8105) and the [reference environment](../physical-control/README.md#6-reproduction).

~~~sh
sh simulate.sh /path/to/kernel-R/research/circuit /path/to/sky130_fd_pr new-output
~~~

The seven runs used libngspice 44.2, NumPy 2.3.5, Python 3.12.16 and the typical model at 27 °C, with no added transient noise. The maximum step was 200 ns with default integration, or 100 ns with second-order Gear for the alternate run. The library warned about a missing initialization file and failed dynamic gmin stepping on the nominal learner during initialization. All seven runs reached the requested end with finite signals. [trace.py](trace.py) reduces the local archives. Those archives and external models are excluded from the commit.

The test harness uses public synthetic inputs, variable-time arithmetic and centralized verification. It writes no key. There is no physical entropy measurement, active security, endpoint authentication, secure erasure or implementation suitable for deployment.

## Background and status

Secure computation of a modulo sum has a substantial history in [bidirectional relaying](https://arxiv.org/abs/1206.3392). Here we assume private access to a trusted joint measurement. [Seroussi and Weinberger](https://arxiv.org/abs/1412.2192) study universal generation via type classes. [Csiszár and Narayan](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%202004.pdf) give background on multiterminal secret keys. [Secure sketches and extraction](https://www.cs.bu.edu/~reyzin/papers/fuzzysurvey.pdf) underlie the correction variant.

The contribution proposed for review is the receiver timing test, the finite thresholds and the treatment of the uneven final block for this interface. The arguments have no independent review or Lean certification. No claim of priority or new hardness assumption is made. Prepared with ChatGPT (OpenAI).
