# Kernel R · A first difference learned from the pulse stream

Development note. Discrete cap-one model, replay of existing simulated traces and a conditional symmetry result. All fixtures and outputs here are reproducible test vectors. They contain zero secret bits for someone with the fixtures and code.

## 1. The event

Take two [T4 histories](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS_T4.md), S1 runs 001 and 002. They both start with four silent pulses. On pulses five and six their responses are Fs and sF. Both then fire eighteen times. Both wrote five times and end firing. Even the count of fires per pulse, 0 four times, then 1 twice, then 2 eighteen times, is unchanged by swapping the two runs. Their named histories distinguish them immediately.

The [ring experiment, §5](../README.md#5-where-the-entropy-enters) assumes a common source of private order bits. Here two lines carry raw firing flags. An internal latch takes the side that fires at the first difference. No sorting, private input permutation, fresh software randomness, or externally supplied winner is needed by the direct network. The formal source of randomness would still have to be private physical variability. These are paired replays of separate one-cell simulations with injected, seeded noise. No paired silicon, reset, controller, buffered trace or joint analog simulation was tested.

## 2. A latch that ignores any number of equal pulses

Use the repository's [step](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/closure.py) with cap one. Cells use old port gains. Only silence can write active ports. A latch has six cells. Each threshold is one except where indicated.

- D has ports a,b,U,V and threshold two.
- E has ports a,b,C.
- The two data relays have ports (a,R) and (b,R).
- Each memory has ports D,E and its own data relay.

From all zeros present every input including U,V,C,R, then U,V alone. All four front cells are trained. Both memories have gains (1,0,0). During acquisition only a,b are used. Here F means an active line and s an inactive line.

| Input | Effect before first difference | Effect after first difference |
|---|---|---|
| ss | Neither memory receives anything | Same |
| FF | D fires, both memories fire and cannot write | Same |
| Fs or sF | Both memories stay silent and learn E. Only the active side learns its data port | E fires through both learned ports, blocking any further write |

This proves by induction that an arbitrarily late first difference is kept even after a reversal. Every acquisition pulse emits either both memory lines or neither. An R alone activates only the two data relays. A fresh difference emits one line, and a tie emits none. In both cases the missing data gains fill during this read. The new latch uses a four-input threshold gate, allowed by the discrete step. No claim is made about a mapping to the physical two-port cell.

## 3. Combining three results

The direct network uses three latches. Build one threshold-three conjunction per choice of three rails. Group the eight conjunctions by parity and first coordinate. Merge each parity's two groups and add a final relay per parity. After acquisition present all data inputs together four times without controls. This fills the downstream layers in order, preserving the latches. The network has 34 cells and 89 gains.

The crossed network uses three pairs of latches. For each pair, feed the parity stage with two threshold-two cells testing the two opposite combinations, 01 and 10. Run the first three latches, then the second three. Use five final all-data pulses. This network has 58 cells and 152 gains. It accepts exactly when each pair has two differences pointing opposite ways. It returns the parity of the first directions.

In either network the first R yields (1,0) for zero, (0,1) for one or (0,0) for rejection. The second R always yields (1,1). On acceptance every gain is already one after the first R. Even on rejection a fixed C pulse after reading fills any untrained E ports. This statement concerns the gains in the model. It says nothing about host memory, the source cells or an observer who saw the release. Controls are trusted and follow the specified schedule.

### 3.1. Feeding the ring

Treat the private first read as an input to [ordered](../interval.py). A zero schedules the odd L first, a one the even L first. A rejection supplies no block. The test sends one common sequence to both readers, checks their midpoint answers and compares the reference states, write flags and non-midpoint reader states against the sequence with every order reversed. It does this separately for the 19 direct and two crossed outputs. For the crossed case it also compares the decision on split pairs with [select_pairs](../interval.py) followed by parity when all three pairs pass.

This composition requires a trusted scheduler. The pulse circuit retains its orientation up to R. The subsequent M2 reader state merges after the second L. The two events occur at different times in different models. The source circuit, scheduling logic and any retained copies are outside the six-port bound in the ring experiment. The replay does not run either full-size key derivation on these short words.

## 4. What makes a bit fair

Let V include calibration, scheduling, acceptance, per-pair numbers of active inputs at every pulse, aggregate network fires and writes, training outputs and any admitted side information. Keep the clean release private. During acquisition the two memory outputs agree. The two data relays contribute the same total whichever side fires. Thus the stated digital totals are invariant under reversing sides. During a crossed read the counts can also reveal how many pairs passed. We allow all pass flags to be public.

**Direct case.** Suppose the conditional law of the two complete histories in one undisclosed bank is invariant under exchanging its lanes given V and the other banks. Acceptance excludes fixed points. Exchanging lanes leaves the view unchanged and flips the parity. Pairing every accepted history with its equally likely image proves a fair bit. This needs no constant hazard or pulse independence. The assumption concerns the entire histories including correlations and any side information. Two devices with different fixed offsets may violate it.

**Crossed case.** Instead require that the two rounds of the undisclosed bank can be exchanged conditional on the public view and the other banks. Match identical per-pulse count vectors so that this exchange preserves even their ordered counts. The opposite-direction check excludes fixed points. Swapping the rounds flips exactly one contribution to parity, preserves acceptance and proves the same result. Identically distributed independent repeats of a fixed joint lane law within a public class suffice. The two lanes can have different biases and be correlated. If the probability of left given a split and the class is p, the two accepted orders each have probability p(1-p). At p equal to zero or one the scheme never accepts. Zero yield is possible.

Matching is a public selection operation in this replay. The crossed circuit checks opposition, not equality of public traces. An implementation needs matching or a fixed public class and rejection of other classes, together with a way to retain the first record. Using each record once and pairing in arrival order avoids selecting the direction. The test data do not establish that the same joint physical lane law repeats.

For a word of accepted bits, the one-bit proof would have to hold under independent swaps in every retained block conditional on the complete public selection record. Separate fair marginals would still allow all the bits to agree.

**Failure test.** With odds 9 to 1 in both rounds the accepted weights are 9 and 9. Reverse the odds in the second round and the weights become 81 and 1, with identical per-pulse counts. Observing two other banks then permits guessing parity with probability 81/82. A balanced count of recorded zeros and ones cannot verify conditional secrecy. If the public view includes every named pulse, the output is a deterministic function of that view and is known exactly.

## 5. Replay and negative controls

Pair consecutive run numbers separately within S1 and S3. Keep the first two runs together, then the next two, and so forth. These are retrospective choices. The two experiments below reuse the same data. The numbers are functional tests only.

| Arm | Runs | Pairs | Different | Different, five writes each, final F each | Fixed groups of three | Accepted | Zeros / ones |
|---|---:|---:|---:|---:|---:|---:|---:|
| S1 | 180 | 90 | 64 | 45 | 30 | 13 | 9 / 4 |
| S3 | 90 | 45 | 32 | 23 | 15 | 6 | 2 / 4 |
| Total | 270 | 135 | 96 | 68 | 45 | 19 | 11 / 8 |

Eight of the 19 accepted blocks meet the five-write and final-F condition in all three pairs. This only equalizes the digital summary. In all 45 fixed blocks, reversing one bank preserved the checked public view and flipped every accepted bit. Filtering first changes the result. For instance, grouping only different S1 pairs gives 18 zeros and 3 ones, with one pair left. No entropy estimate is justified.

For the crossed experiment match consecutive split pairs within each exact count vector and period. Of 30 matched repeats, 18 point opposite ways. Grouping the matches in completion order by threes within each arm gives 10 blocks, 8 rejections and 2 zeros. Grouping only after inspecting which repeats passed would give five complete blocks. The latter is a separate post-selection diagnostic.

Two checks make the observation boundary concrete.

- In the [earlier order test](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/order/RESULTS_ORDER.md), the two R level-two firing flags alone identify all 38 target histories, including all 21 winners. Two incomplete runs are excluded. Publishing equivalent named flags would expose the underlying direction.
- The first 100 S1 runs include analog data. Following the [previous-read analysis](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS.md), predict the F side at the first split by the smaller vq_min on zero-based pulse 3. This succeeds on 22 of 33 split pairs. Restricting to five writes and final F on both sides gives 11 of 22. Small retrospective counts cannot establish a leakage bound. See results.txt for two additional analog comparisons.

The next test requires two actual lanes with fixed mismatch, repeated resets and a defined observation interface. Record ordered analog predictors before the decision, compare accepted 01 and 10 on held-out repeats under the same public conditions and report failures, drift and yield. The replay establishes neither physical unpredictability nor independence between output bits. There is no complexity separation here.

## 6. Reproduction

Use Python 3.10 or later with assertions enabled. Run from this directory. The standard library and the parent directory’s interval.py suffice.

    python3 -B check.py

For the optional source comparison set KR to a local checkout of HevisNico/kernel-R at 0872fded225d4495560c4e847ccb59c2fa7e1929.

    python3 -B rebuild.py "$KR"
    python3 -B check.py "$KR/research/order-necessity/closure.py"

The compact fixtures come from research/noise-decided-key. The first 100 S1 words use runs/t4s1_r001.csv through r100.csv. The other 170 use t4_words_workers.txt. The race control joins order/results/VERIFY_ALL.txt and TRUTH_STORY_ALL.txt by run identifier. Missing analog fields are marked with a dash. The [recorded results](results.txt) use the reference step on every transition including repetitions. The local run without that argument differs only in the final comparison flag. The optional comparison checks the SHA-256 digest before loading the reference. The finite sweep covers all 12 local transitions and one representative per vector of tie, left or right outcomes for both networks. The induction above covers arbitrary pulse lengths.
