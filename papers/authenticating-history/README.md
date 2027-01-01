# Authenticating a history while hiding its key

**Nicolas Breuillaud** · Research note for review · Revised 1 January 2027

[Manuscript](main.pdf) · [Which past?](past.tex) · [Last observation](merge_time.py) · [History counts](which_past.py) · [Results](past-results.txt) · [Late reference](reference.tex) · [Timed readout](echo.py) · [Reference results](reference-results.txt) · [Native cell proofs](native.tex) · [One object](native.py) · [Cell results](native-results.txt) · [First contact](first.tex) · [Sensor model](angles.py) · [Possession check](witness.py) · [First-contact results](first-results.txt) · [LaTeX source](main.tex)

This standalone note studies an extension of the [Sealed Lived Key](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean-bridges/the_key.md) in Kernel R. It builds on the slot structure of [PR 83](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/83) and the first-occurrence semantics of [OrderGoldreich.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean/OrderGoldreich.lean). The Lean links in the original manuscript refer to commit 79c17ec087c76d2252d75abd2ff01b0e6fa1d27f.

## Can the object drive the first motion?

[Construction and proof](first-motion.md) · [Timing and motion diagram](first-motion.svg) · [Verification script](first_motion.py) · [Expected output](first-motion-results.txt)

An R firing and its delayed copy act in opposite directions. Three such contributions drive one rigid face. Measuring its four velocities gives eight distinct sign words on a uniform disk. With the drive held fixed, changing the inertia changes two of the eight words. The proof bounds how much the witness can move without changing any sign. A single scheduled launch and a mechanical impulse budget also close the later withdrawal interval in this model. The propagation law and force interface require physical validation. This result leaves the decision to participate and the identity of the human giving an order unresolved.

~~~sh
python3 -I -B first_motion.py --cell > actual-first-motion.txt
diff -u first-motion-results.txt actual-first-motion.txt
~~~

## Can a later order still choose the action?

[Physical construction](fixed-action.md) · [Control and recovery bounds](choice-bounds.md) · [Timing diagram](fixed-action.svg) · [Cell checks](fixed_action.py) · [Choice checks](choice_bounds.py) · [Expected output](fixed-action-results.txt)

The original face qualifies before the fluctuation. Two pairs of R cells per view share the same long arrivals in opposite orders. Exactly one of the four output currents is live during the fixed read. Under the physical conditions in the note, later cooperation cannot change the selected action or cancel its local delivery after qualification. A prior instruction can still choose an available first motion. Holding the arrival fixed as in [PR 177](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/177) shows why this matters. Nine first motions give identical distributions of relative labels, yet any two yield different labels on every shared realization. The companion note gives sharp bounds allowing refusals. Neither result identifies the human who decided to act.

~~~sh
python3 -I -B fixed_action.py --cell > actual-fixed-action.txt
python3 -I -B choice_bounds.py --lp >> actual-fixed-action.txt
diff -u fixed-action-results.txt actual-fixed-action.txt
~~~

## Can four final firing times certify the original physical recipient?

[Construction and proof](contact-continuity.md) · [Coverage diagram](contact-continuity.svg) · [Rational bounds and simulations](contact_continuity.py) · [Expected output](contact-continuity-results.txt)

The four angles launch interleaved trains. A single physical opening modulates the inputs, and a delay on one train cannot be recovered on later cycles. At a terminal tolerance of 0.004 per train, any accepted run excludes a complete interruption longer than 0.002175750 model time units, independently of the cycle count. Three trains of the same period leave a gap longer than 0.2056. If a body change needs more than the permitted interruption, the opening can deliver a local effect exclusively to the original face. This requires an added physical transducer and protected local delivery. It leaves the human giving the order undetermined. A separate calculation shows when the random gain write survives arbitrary subsequent port inputs.

~~~sh
python3 -I -B contact_continuity.py --cell > actual-continuity.txt
diff -u contact-continuity-results.txt actual-continuity.txt
~~~

## Can a first contact retain a continuous random event?

[Construction and proof](random-contact.md) · [Two histories](random-contact.svg) · [Interval checks and simulations](random_contact.py) · [Expected output](random-contact-results.txt)

For each of the four views, a single source firing sends two pairs of pulses. The first sign fixes the order of the first pair. Fluctuations on the long paths determine the second order. One common probe after rest recovers the continuous delay difference relative to the first sign. The labelled order of the responses also recovers the sign itself except at one tie. With the stated interchange symmetry, the full anonymous acquisition times still leave four fair orientation bits. A separate criterion covers biased links in [PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/175). The randomness requires a propagation law. Independent runs almost surely give different ideal readings under a continuous delay law, while handing over the original cells preserves their reading.

~~~sh
python3 -I -B random_contact.py --cell > actual-random-contact.txt
diff -u random-contact-results.txt actual-random-contact.txt
~~~

## Can a first contact finish writing after the two faces separate?

[Construction and proof](silent-contact.md) · [Timing diagram](silent-contact.svg) · [Interval checks and simulation](silent_contact.py) · [Expected output](silent-contact-results.txt)

An adaptation of the [restart experiment in PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8d96a152a247e79c0c844a27db6eecbfa3d57d89/papers/recursive-timing/pause.pdf#page=3) uses two ordinary R cells per first-contact sign. At model time 13.50 all acquisition echoes in the pair have expired and both central gains still agree. One gain then changes without a new input. A common restart recovers the sign after arbitrary rest. A second probe detects either missing echo in the controlled omission experiment. A separate timing option fixes the later test date at the trigger but requires protected pulses in transit. Neither option identifies the human controlling the devices.

~~~sh
python3 -I -B silent_contact.py --cell > actual-silent-contact.txt
diff -u silent-contact-results.txt actual-silent-contact.txt
~~~

The full run uses NumPy and SciPy. Omit `--cell` for standard-library interval checks only.

## Can the witness hand over all the original rings?

[Construction and proof](whole-handoff.md) · [Exchange diagram](whole-handoff.svg) · [Exact checks](whole_handoff.py) · [Expected output](whole-handoff-results.txt)

In a closed population of 64-socket frames, every original ring can leave and every original socket can end up on a different frame. Under an explicit mechanical energy bound, a majority of at least 58 sockets preserves the four first-contact signs. The proof permits exact copies of the patterns. It requires additional material and delivery assumptions. A separate result shows how a prior instruction can determine the time of the physical R response when a cooperating witness may select the start date. The result identifies a continuing frame and leaves the human operator undetermined.

~~~sh
python3 -I -B whole_handoff.py > actual-whole-handoff.txt
diff -u whole-handoff-results.txt actual-whole-handoff.txt
~~~

## Can the four signs leave by different routes?

[Proof of material continuity](material-continuity.md) · [Exchange diagram](material-continuity.svg) · [Exact checks](material_continuity.py) · [Expected output](material-continuity-results.txt)

In a proposed model, 128-site rings can exchange pieces without a table identifying their successors. With at most ten cuts per ring and the stated restrictions on reconnection and total energy, all four signs must follow the same strict majority of at least 65 sites. For two cuts per ring the sharp bound for the energy class is 82. Another example exchanges every original site at 128 distinct times. The result requires a shared mechanical budget across carriers of each field and moves the fields together at each site. A person can still hand over the entire continuing ring.

~~~sh
python3 -I -B material_continuity.py > actual-material-continuity.txt
diff -u material-continuity-results.txt actual-material-continuity.txt
~~~

## How much of the first contact has to survive a replacement?

[Proof and sampling theorem](turn-memory.md) · [Replacement diagram](turn-memory.svg) · [Decoder and checks](turn_memory.py) · [Expected output](turn-memory-results.txt)

In the 128-site material model, four evenly spaced sites suffice to retain the turn while 124 sites change. A second replacement can leave no original storage site. The note gives the exact sampling condition under the energy bound and a decoder for up to 16 arbitrary errors with 128 readings. An alternative write uses the public rank computed by R during acquisition. Four fields can retain both the rank and the four signs for up to eight simultaneous encounters with the rigid square sensor, without a tracer bath. This requires an oriented path during acquisition, continuity of the cyclic structure and independent physical readout. Who directs the witness remains undetermined.

~~~sh
python3 -I -B turn_memory.py > actual-turn-memory.txt
diff -u turn-memory-results.txt actual-turn-memory.txt
~~~

## Can the first contact leave a relation that survives a handoff?

[Construction and proof](shared-trace.md) · [Four arcs](shared-trace.svg) · [Checks](shared_trace.py) · [Expected output](shared-trace-results.txt)

The same four R gain changes write opposite turns on two material faces. A quantitative energy estimate preserves them even through successive local replacement of all 128 sites per field. For encounters with identical signs, a closed trace in an ideal planar medium distinguishes the actual partners after they exchange places out of sight. Neither individual winding around a body reveals the pairing. The result requires additional physical laws and independent local readout. Who gives an order can still change while every physical observation stays the same.

~~~sh
python3 -I -B shared_trace.py > actual-shared-trace.txt
diff -u shared-trace-results.txt actual-shared-trace.txt
~~~

## Can the witness hand over every device and still be the only physical recipient?

[Proof and sampling bound](witness-path.md) · [Exchange diagram](witness-path.svg) · [Decoder and checks](witness_path.py) · [Expected output](witness-path-results.txt)

The four first-contact velocities come from one face. A verifier with independent, anonymous position measurements can follow that face after both devices change hands. The note derives a sharp sampling bound with measurement error and proves that minimum squared distance assignment works throughout the guaranteed range. Opposite rotations give identical reports at equality. A local effect can reach only the tracked face under the stated conditions. This evidence leaves the person giving the order undetermined, and a classical result remains shareable.

~~~sh
python3 -I -B witness_path.py > actual-witness-path.txt
diff -u witness-path-results.txt actual-witness-path.txt
~~~

## Did the same object supply all four views?

[Proof and two physical arrangements](first-origin.md) · [Checks](first_origin.py) · [Expected output](first-origin-results.txt)

Two readers can keep different four-bit words even when neither received all four views from one object. If partners can vary by view, a fixed message must distinguish all $n$ origins on each view in the worst case. An open path of R cells computes the rank during the first episode. A calibrated angular selector can place it in the initial sensor directions. Under the stated physical conditions, the later reciprocal test identifies the original pair in that batch. The same equipment can still be handed to another operator.

~~~sh
python3 -I -B first_origin.py > actual-first-origin.txt
diff -u first-origin-results.txt actual-first-origin.txt
~~~

## Can the object recognize its first four relations on return?

[Proof and 35-cell proposal](frame-prism.md) · [Diagram](frame-prism.svg) · [Lean source](../../learning-manufacture/lean/FramePrism.lean) · [Checks](frame_prism.py) · [Expected output](frame-prism-results.txt)

An object can compare four relative signs after measuring the change of frame at each vertex. Three relative bits of frame information suffice. Fitting the frame change to the signs would leave only a parity test. The note derives when a consistent return identifies one actual encounter and shows what remains ambiguous when two encounters have the same normalized signs.

~~~sh
python3 -I -B frame_prism.py > actual-frame-prism.txt
diff -u frame-prism-results.txt actual-frame-prism.txt
~~~

## Can only the first witness receive the result?

[Proof and scope](receipt.md) · [Lean source](../../learning-manufacture/lean/Beneficiary.lean) · [Finite checks](receipt.py) · [Expected output](receipt-results.txt)

For a freely shareable classical result, even a perfectly recognized witness can remain the sole operator and share the benefit. The proof separates authorization from actual receipt. With several final actions, a single action must satisfy both obligations for every history compatible with the observed record. The original two cells still have the local guarantee below.

~~~sh
python3 -I -B receipt.py > actual-receipt.txt
diff -u receipt-results.txt actual-receipt.txt
~~~

## Can both original cells be required to change at the same time?

[Paired reading experiment](paired-read.md) · [Rational bounds and controls](paired_read.py) · [Expected output](paired-read-results.txt)

An object sends four signals to a reader and receives a return. A later test sends each cell's emission to the other with a fixed delay. Under the stated coupling and timing assumptions, success forces all six sensors into MARK together for at least 0.009 model time units. Each recovery rate increases by more than 0.120 during that common interval.

A matched replay can leave the object's entire preparation unchanged while bypassing the reader. Giving both devices to another person preserves the verdict. The experiment identifies a joint physical change and cannot identify the operator.

~~~sh
python3 -I -B paired_read.py > actual-paired-read.txt
diff -u paired-read-results.txt actual-paired-read.txt
~~~

## Can a learned order select the receiver that changes?

[Composition with PR 167](order-gate.md) · [Timing and wiring checks](order_gate.py) · [Expected output](order-gate-results.txt)

Each incident sign selects a training order. A later public word selects one command per view. A single receiver per bank uses the resulting pulse dates to compare all views, including the output of the final training lesson. The experiment requires one uninterrupted choice and preparation. A mismatch spends the opportunity. The total is $8m+1$ cells per bank for $m$ views. Control of the selected receiver can still pass to another person.

~~~sh
python3 -I -B order_gate.py > actual-order-gate.txt
diff -u order-gate-results.txt actual-order-gate.txt
~~~

## Can one emission and a silence identify the original receiver?

[Construction and proof](recovery.md) · [Rational bounds and routing checks](recovery.py) · [Expected output](recovery-results.txt)

In a closed array, four simultaneous first-contact signals drive a network with eight sources and sixteen receiver cells per bank. A common pulse schedule brings every receiver except the one matching all four signals to the maximum recovery rate. Missing views or views split across banks leave no eligible receiver.

One live emission followed by silence during a compulsory stimulus certifies a rise of at least 0.30 in the same cell's recovery rate. No other emission can pass, even with arbitrary later pulses. This requires actual stimulus delivery and continuous observation of the original physical output. The word can be public and the operator can change. The test cannot distinguish people who operate the same row under identical conditions.

~~~sh
python3 -I -B recovery.py > actual-recovery.txt
diff -u recovery-results.txt actual-recovery.txt
~~~

## Who receives the first use?

[Attribution theorem](beneficiary.md) · [Lean module](../../learning-manufacture/lean/Beneficiary.lean) · [Finite checks](beneficiary.py) · [Results](beneficiary-results.txt)

The station can require the original disk, all four signs and an unused vote. The new note proves exactly when adaptive observations can settle a delivery decision. If the witness and another beneficiary can produce the same physical responses under cooperation, no number of such tests certifies the person. Under an identical response law their first-use acceptance probabilities agree.

For the disk, the midpoint cutoff of 341/768 tolerates up to 8641/96000 in extra scalar error under the stated open bounds. The earlier cutoff of 0.5 remains valid for the original experiment. The Lean module proves the decision results and the interval bound from explicit premises. The physical estimates remain analytic.

~~~sh
python3 -I -B beneficiary.py > actual-beneficiary.txt
diff -u beneficiary-results.txt actual-beneficiary.txt
~~~

## Can the first disk be identified after the disks trade places?

[Proof and assumptions](circulation.md) · [Exchange diagram](circulation.svg) · [Checks](circulation.py) · [Results](circulation-results.txt)

Two disks start with zero circulation around their boundaries. Four views of the first motion drive four cells. A transducer uses their gain changes to apply a force within three disk radii of the station. The disks can then exchange places without observation and share every record.

For a correct word the signed estimate from eight fluid probes exceeds 0.534 for the original disk and stays below 0.354 for the other. The cutoff is 0.5. The proof bounds the effect of vorticity left by the local force. A separate three-dimensional construction uses surface measurements and a bound on deformation.

The result assumes an ideal fluid, intact couplings and an action local to the measured body. The four cell votes check the full word and can succeed together only once. The word can be public and control of the body can change hands.

~~~sh
python3 -I -B circulation.py > actual-circulation.txt
diff -u circulation-results.txt actual-circulation.txt
~~~

## Can the same disk return after an unobserved interval?

[Construction and proof](same-disk.md) · [Channel diagram](same-disk.svg) · [Checks](same_disk.py) · [Results](same-disk-results.txt)

Two hard disks can each visit the same station. They cannot pass each other in the closed channel, so their left-to-right order persists even when nobody watches. Eight beam pairs read that order. Each direction uses two cells per bit to store the first contact and its actual outer port.

On a clean first test a reliable pair fires before 0.46 for the other disk, between 0.70 and 0.85 for the original disk with a wrong bit, and between 1.32 and 1.35 for a match. Six votes per bit are required. The proof allows one faulty direction at enrolment and one at each test. A central gain increase prevents a second effective action. Extra admissible pulses can cause refusal.

The guarantee depends on confinement, faithful sensors and an action local to the point of contact. The word may be public. The result identifies the returning disk and leaves the identity of its operator open.

~~~sh
python3 -I -B same_disk.py > actual-same-disk.txt
diff -u same-disk-results.txt actual-same-disk.txt
~~~

## What survives a joint reading of two first contacts?

[Seven-page note](read-once.pdf) · [Proof source](read-once.tex) · [Linked cells](pair_link.py) · [Rational bounds](read_bounds.py) · [Work integration](read_once.py) · [Results](read-once-results.txt)

**Did the first pulses hit the same outer port on the two cells?** Each cell starts at known rest. After the first pulse both cells receive the same training schedule. The [cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) store the first direction as a gain difference. Either cell alone is compatible with either answer. The first two FIRE dates together determine the answer for all four histories. No private upstream reader or distribution on the inputs is needed for correctness. This experiment concerns one relation between two events. It does not derive 256 bits.

| Test | What triggers the change? | How to detect a repeat | What remains after first use? |
| --- | --- | --- | --- |
| Linked, pages 2–3 | Each first FIRE sends a delayed pulse to both outer ports of its partner. | Two FIREs per cell on repeat, one on first use. | Future FIREs under common inputs agree. Precise energy readings can still differ. The stated fixed fabrication offsets of up to ±0.3% are allowed. |
| Balanced, pages 4–5 | Fixed delays on matched nominal cells place two further pulses during recovery. | The central check fires earlier on repeat. | Full states, work totals and pump totals agree exactly across histories. Exact analytic delays are required. |

**What can a referee check?** With the balanced test, a reader present during the measurement can keep the answer. A later referee given the same unauthenticated report in each case has exactly the same probability of accepting it in all four histories, even with access to every final cell coordinate. Pages 6–7 explain why this leaves the reader free to transmit the result. Two separately prepared cells can also agree. Matching ports cannot certify a common cause or identify the original witness.

**Control for interrupted reads.** With direct access to isolated cells, the first pulse alone reveals the two dates while preserving the gains. Enforcing a complete test requires the specified wiring and access restrictions. These are mathematical constructions with executable checks. No hardware experiment or Lean proof is claimed.

From this directory, use Python 3.10+ and the standard library. The rational checks use [guard_bounds.py](guard_bounds.py). The numerical controls use [first_cell.py](first_cell.py). The example with common starting deficit 0.05 illustrates the pump integral. The proof covers any common admissible deficit.

~~~sh
(python3 -I -B pair_link.py && python3 -I -B read_bounds.py && python3 -I -B read_once.py) > actual-read-once.txt
diff -u read-once-results.txt actual-read-once.txt
~~~

## Can the new key stay secret if both previous recordings are copied?

[New capture and proof](arrival-key.md) · [Key module](contact_key.py) · [Independent checks](check_arrival_key.py) · [Results](arrival-key-results.txt)

**Yes, under a new first-contact assumption.** The observer can know both original recordings and the earlier key. A private reader additionally records which labelled input arrived at which time before the cell receives a pulse on a fixed schedule. This is a new, unverified input stage. The earlier recordings cannot supply the private assignment retroactively.

Split 400 inputs into 50 groups of eight. Give the observer every group's sorted times. Assume the assignments remain independent uniform permutations conditional on all public data and acceptance. The observer may also choose up to 13 complete groups to inspect, even adaptively. The new key remains exactly uniform on 256 bits for every permitted transcript before use. The [counting proof](arrival-key.md#proof-of-perfect-secrecy) gives the precise limit of this guarantee.

Call `derive_with_arrivals(charges, onsets, arrival_ticks)` only with a fresh private mapping of labels to ticks. A tie within a group or a refusal of either original reading aborts the episode. A full copy of all three inputs reproduces the key. This is a conditional secrecy theorem and research implementation. There is no physical validation or protection against copying the final key.

~~~sh
python3 -I -B check_arrival_key.py > actual-arrival-key.txt
diff -u arrival-key-results.txt actual-arrival-key.txt
~~~

## Derive 32 bytes from two actual recordings

[Key module](contact_key.py) · [Capture, proof and limits](contact-key.md) · [Test program](check_contact_key.py) · [Results](contact-key-results.txt)

The first reader takes 401 pairs of charge measurements at the first contact of an array. A second reader records 401 later cycles on one predesignated cell from that array. The implementation turns each ordering into a 32-byte share or refuses it. The key is their bitwise XOR. No key is chosen before the measurements.

**One entire recording may be public.** Given that recording and the permitted object record, the protected word must still be uniform among histories with its starting bit and directed pair counts. Conditional on acceptance every 256-bit output then has probability exactly $2^{-256}$. Independent homogeneous Markov sources with unknown transitions suffice under the specified physical observation model. For fair independent bits, the two-record refusal probability is below $2^{-128}$ when the readings are valid.

**This is research code.** Exact secrecy of the first recording relies on the real-valued echo in [Proposition 2](memory.pdf#page=4). The later recording relies on repeatable cycles and the absence of an ordered log. Identical inputs cancel and a copy of both recordings reproduces the key. Physical entropy, capture integrity, side channels and secure storage are unverified. No live key or device data is included.

~~~sh
python3 -I -B check_contact_key.py > actual-contact-key.txt
diff -u contact-key-results.txt actual-contact-key.txt
~~~

## How much of a past survives without a clock?

[Eight-page companion](memory.pdf) · [Proof source](memory.tex) · [Cell calculations](memory.py) · [Exact enumeration](windows.py) · [Work readings](four_windows.py) · [Last intervention](last_probe.py) · [Results](memory-results.txt)

Give an observer every clip of length $w$ from the life of a trained cell, with its exact internal timing, inputs, state, outputs and frequency. Remove each clip's absolute starting date. Include elapsed time and the full final state. A short cycle sees A before B. A long cycle sees B before A. Both end in precisely the same state.

**For example, 0010 and 0100 give identical observations for every width up to the shorter cycle duration.** The two words contain the same single cycles and the same adjacent pairs. An early observer can distinguish the runs at the second encounter.

| What can the observer infer? | Result for independent fair choices |
| --- | --- |
| The whole sequence from short clips | For 256 choices there are at most 65,282 records. The average optimal probability of identifying the whole sequence in one guess is below $2^{-240}$. Individual records can be unique. |
| How much order is still missing at longer durations? | Let $L=\log_2 N$. At $w=\mu L+s\sigma\sqrt L$ the typical log base two of the number of compatible words, divided by $N$, tends to $\Phi(-s)$. Here $\mu,\sigma$ are the mean and standard deviation of a cycle's duration. At the centre the limiting fraction is one half. |
| What if a separate recorder integrates the emitted current with exponential decay? | One exact terminal reading with decay rate 6 determines the word under fixed, known settings. The tolerable absolute error shrinks exponentially with word length. |

**The first contact is a separate experiment.** On [page 4](memory.pdf#page=4), opposite first contacts start from the same known initial state. A second pair in reverse order cancels the exact reserve difference for every fixed cell in the fabrication box. Main charge trajectories, total work, integrated pump delivery and the complete final state agree. The simultaneous A+B test changes from silent to firing. The very small echo gap must be exact for the identity. An earlier recording of the port order would survive elsewhere.

**Scope.** The repeated cycles on [page 5](memory.pdf#page=5) run after learning. An external controller waits for a fixed energy threshold. Each type must generate a repeatable path with no cycle-specific drift or clock. The Gaussian limit on [pages 2–3](memory.pdf#page=2) is asymptotic. The nominal duration spread is small, so the limit need not be numerically accurate at feasible sizes. The results describe ambiguity relative to a record. They do not establish priority, identity of a witness, or security of a cryptographic protocol.

Run in this directory with Python 3.10+ and assertions on. The four scripts use only the standard library. The LaTeX companion builds independently with two passes of `pdflatex memory.tex`.

~~~sh
(python3 -I -B memory.py && python3 -I -B windows.py && python3 -I -B four_windows.py && python3 -I -B last_probe.py) > actual-memory.txt
diff -u memory-results.txt actual-memory.txt
~~~

## Does the genuine opening identify the history that actually happened?

**Even with the genuine opening and three of four signs in every square, there are exactly $2^{132}-21$ equally likely first-direction words.** This is a count for the successful experiment of [Theorem 26](main.pdf#page=35). The word records the first directions in the 2,560 selected cells. It leaves out the rest of the physical trajectory.

The [new argument on pages 36–39](main.pdf#page=36) separates four questions.

| Question | Result under the model |
| --- | --- |
| What did the public record preserve? | Before additional sign disclosures, about 252 bits about the relative sign word and zero bits about the 256-bit key. |
| When do two different first directions cease to be distinguishable in a selected cell? | At the first gap plus the longer of the two sensor-cycle durations. In the nominal example the mode at time 1.250005 distinguishes the histories. At 1.250010 the complete physical states have merged. |
| Can a later observer tell a genuine word from an independent draw with the same conditional law? | Seeing the view and one nominated word gives no distinguishing advantage. A separately retained earlier trace changes the experiment. |
| How small a separate trace can select the actual word? | With the genuine opening and three disclosed signs per square, 132 first-direction parities suffice and fewer bits cannot suffice. With no signs disclosed and the same opening, the minimum is 2,052 bits. |

**Where the count comes from.** The opening contains the residue of a 384-bit accepted rank. It omits its quotient, which has exactly $2^{132}-21$ possible values. The size of this ambiguity comes from the chosen encoding. The physical merger is a separate consequence of the cell dynamics. A previous observer can preserve a trace or copy it. Nothing here proves that a particular person was present, and a disclosed sign is known.

**How to check the claim.** Run the following in this directory with Python 3.10+ and assertions enabled. Both scripts use only the standard library. The [time check](merge_time.py) samples 512 combinations of extreme parameters and gaps. The [enumeration](which_past.py) checks 1,048,576 words in a small model and uses exact integer arithmetic for the large counts. There is no new data-retention step in the original protocol.

~~~sh
(python3 -I -B merge_time.py && python3 -I -B which_past.py) > actual-past.txt
diff -u past-results.txt actual-past.txt
~~~

## Can a verifier choose the second angle after seeing the object?

**Yes, under the assumptions on [pages 32–35](main.pdf#page=32).** One port moves first. The witness reads its name. Both ports then learn and the low-gain response disappears. A verifier may inspect the entire late cell, including the exact energy reserve, before choosing which port to stimulate first in a second experiment.

The two orders give one relative sign. In the first encounter both outer gains start at 0.3. When the verifier supplies the reference they have risen to 0.5466. Both experiments use the same physical sensors. Subtracting the late energy readings cancels the large common costs. A fixed interval test selects cells for which **both possible first directions have equal conditional weight**. The selector needs no individual sensor coefficients.

The controller combines four signs per loop, takes 256 loop bits as the key and another 384 as a rank for the opening. It writes the resulting public point into the first 256 cells of the same array. The verifier sends two probes in opposite orders and reads just the response times. Each probe fires before either gain can change. Classification tolerates a timestamp error of 0.02 in model time units.

| Stored state | A-first response at nominal spacing | B-first response | Decision |
| --- | ---: | ---: | --- |
| Neither port high | 0.786228 | 0.786228 | Reject |
| A high | 0.491515 | 0.603283 | Zero |
| B high | 0.603283 | 0.491515 | One |
| Both high | 0.460673 | 0.460673 | Reject |

**What the proof assumes.** The first direction is fair and private. The independent initial reserve is uniform on [50,100] and hidden. Cells are independent conditional on setup. The first direction, early waveforms and private recording remain protected. Only the released state and independent coins can guide the reference and selection. The initial writer is honest and uninterrupted, the same object is identified independently, and at most three original signs per loop are disclosed. A copy of the opening can act as the witness. A public or discretised initial reserve can expose the order. [Appendix T](main.pdf#page=33) quantifies an alternative for smooth, unequal densities at higher cell cost.

**What was checked.** The reproducible [simulation](reference.py) keeps 4,092 of 5,120 cells. It needs 2,560 and uses 640 loops. All 256 public bits are recovered through the timing interface, with 32 repeated readings and fresh proof sessions. Both blank and invalidated pairs are rejected. The [rational calculations](guard_bounds.py) bound the errors, the [probe checks](echo.py) cover both timing extremes, and the [results](reference-results.txt) include an integer-reserve counterexample. Theorem 26 bounds the chance of failing to enrol under the exact model by $2^{-130}$. This is a yield result. No physical device or source has been validated.

### Reproduce the complete episode

Run from this directory with Python 3.10+ and assertions enabled. Only the last script needs system libsodium with Ristretto255 support. The fixture has a public seed and contains no usable secret.

~~~sh
(python3 -I -B guard_bounds.py && python3 -I -B echo.py && python3 -I -B reference.py) > actual-reference.txt
diff -u reference-results.txt actual-reference.txt
~~~

The following sections describe separate experiments with other sources and readout assumptions.

## What can the object learn and still forget?

Start with [pages 25–26](main.pdf#page=25) and [the numerical example](birth.py). Give the late observer the entire object, its exact remaining energy, the calibration and even the full input schedule. In this experiment a witness of the initial motion can still hold one fair bit per cell. The two early readings leave only one weighted sum in the cell. The witness knows where the actual pair falls among the possibilities with that same sum.

| First port and gap | A at age 0.01 | B at age 0.01 | Conditional rank | Private sign | Late charge | Late reserve deficit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A, 0.05 | 0.515635432 | 0.025001870 | 0.650000 | 0 | 0.305513792 | 0.000441295 |
| A, 0.05 | 0.515641402 | 0.024998130 | 0.350000 | 1 | 0.305513792 | 0.000441295 |

The rows use the same sum by construction. The table shows rounded measurements. Each outer gain rises from 0.3 to about 0.5466. At rest an A+C probe now fires, whereas the same probe on a virgin control stays silent. The low-gain first response cannot recur on the same cell under the [native laws](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md). The first direction by itself can recur.

**From angles to a public test.** In [Appendices Q–R](main.pdf#page=30), four relative signs close one loop. 576 such loops supply the private opening, including its mask. An honest controller writes the public Ristretto255 point into pairs of outer gains in 256 of the 2,304 cells that took the readings. Once written, raising another gain can invalidate the record. It cannot change it into a different readable point. The [end-to-end check](native.py) uses no software registration flag.

**Scope.** Theorem 23 assumes exact completed capture and at most three disclosed signs per loop. It assumes an honest initial write, continuity of the same object and no surviving private traces. A blank or interrupted write, selective measurement failures, a copied opening or a substituted device require separate treatment. The proof of possession cannot identify a human observer. This is a mathematical model with numerical controls. No device has been tested.

### Where does the private information come from?

| Experiment | Private input | What to check |
| --- | --- | --- |
| [Birth fluctuations](birth.py), pp. 25–26 | Independent continuous offsets in the allowed READY band | The conditional rank is uniform given the entire late state, even with unmatched ports. A 16-level control gives 120 distinct numerical sums on matched ports and 240 on unequal ports for 240 ordered pairs. |
| [Calibrated arrival](balance.py), p. 27 | A fair first direction and private routing, with public initial state | Three pulses equalise charge and energy across the fabrication box in the real-valued model. Six-decimal timing breaks the example. |
| [Relation in one cell](first_cell.py), p. 28 | Two angles on matched outer ports | Complementing both preserves every scalar work term. The response retains their XOR. |
| [Private gap](gap.py), p. 29 | A fair first direction and an independent uniform continuous gap | A fixed gap can leave an energy difference of order 10⁻⁶⁹. The statistical bound integrates over the gap, keeping exact energy in the observer's view. |

The first two rows are separate ways to enrol. The last two isolate properties of a single cell. In the first row the initial fluctuations must remain private from birth. The equations do not generate entropy from a known deterministic state.

### Reproduce the native cell checks

Run in this directory with Python 3.10+ and assertions enabled. Only the last script requires system libsodium with Ristretto255 support. The fixture with public timing uses reproducible samples. The second fixture draws fresh directions and proof randomness. Neither prints a secret.

~~~sh
(python3 -I -B birth.py && python3 -I -B balance.py && python3 -I -B first_cell.py && python3 -I -B gap.py && python3 -I -B native.py) > actual-native.txt
diff -u native-results.txt actual-native.txt
~~~

## What did the first witness see?

Start with [pages 22–24](main.pdf#page=22) for the first-contact experiment. It is separate from the renewable approval tree.

Imagine a prepared object with two named ports per receiver. At the first arrival both charges are still at rest, yet one has already started to rise. Call the entry frame O. Take three views A, B and C of this same episode. The four measured signs belong to OA, AB, BC and CO. Reversing the convention at any one frame reverses two signs. Their parity is unchanged.

**The first experience leaves two different traces.** The object retains a permanent response and a commitment. The witness reads the complete linked acquisition and keeps a private opening. A later verifier obtains the object's original record independently and asks for a fresh proof. No private signing seed is issued later. Repeating the experiment cannot replace the original record under the single-use registration rule.

| Change to the experiment | Consequence |
| --- | --- |
| Flip one edge in the first anchor square and hold every other sign fixed | One key bit and ten permanent response bits change in the test host. |
| Withhold at least one sign **in every square**, even after disclosing the public record | Every 256-bit key has equal conditional weight under the stated independent source law. |
| Keep three original edge words and supply independent noise for the fourth | The probability of reproducing the original key is $2^{-256}$ per fresh attempt. |
| Form all signs solely from static vertex labels | All loop parities vanish. No entropy survives. |
| Keep an aligned copy of the complete acquisition | The copy can reproduce the witness. Human presence alone cannot be certified. |

**Physical boundary.** The $0^+$ direction is a right derivative in the [cell model](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md). The [information available at every positive delay](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/papers/one-frame-sampling/history.tex#L515-L557) depends on the reader. Our finite check uses the [prepared receiver](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/learning-manufacture/key-between-two-lessons/private-sum/README.md) at age 0.01. An observer admitted before the protected interval ends might still read the race. See the [delayed-contact example](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/learning-manufacture/key-between-two-lessons/delayed-contact/README.md). Access control, wiring, source entropy, single use and closure of every residual channel are unverified assumptions. The angles denote local frames with two possible port conventions. No optical sensor is assumed.

### Run the first-contact experiment

Use Python 3.10+ and assertions. The [finite sensor checks](angles.py) use the standard library. The [interactive demonstration](witness.py) additionally loads [libsodium 1.0.18 or later](https://doc.libsodium.org/advanced/point-arithmetic/ristretto) through the system library loader. Run from this directory.

~~~sh
(python3 -I -B angles.py && python3 -I -B witness.py) > actual-first.txt
diff -u first-results.txt actual-first.txt
~~~

The small model exhausts 1,048,576 frames before rejecting unused ranks. The larger demonstration simulates 11,520 port races in a single frame, evaluates the grouped learner, and checks 32 interactive sessions with Ristretto255. It also checks failed acquisition, repeated enrolment, an altered opening and invalid responses. No private witness is printed. The group arithmetic is real. The simulated private measurements, Python latch and memory management offer no hardware security or production assurance.

## What survives repeated approvals?

Take 48 private bytes from the first lessons of 384 pairs. Let an observer choose 16 of those bytes to read, learn three literal comparisons between blocks and see every public approval. **Does a long sequence of approvals make the same key easier to identify?**

Under the model of Theorem 14, the answer is no for every finite transcript. Fix the normalised data, the comparisons and all public observations. Once the root has answered and 16 bytes have been disclosed, **each of the $2^{256}$ keys is compatible with exactly one initial history**. The compatible histories have equal weight. The holder keeps the actual history or its equivalent witness. Knowing a key value alone is insufficient.

The count relies on independent private sampling. An observer who reads a seventeenth source byte has only 248 bits of key uncertainty left. The bound concerns named bytes across the entire event. It gives no protection against arbitrary side channels or access to the private rank.

| Enrolment | Moving blocks for a 257-bit prime order | What the holder can do |
| --- | ---: | --- |
| [Comparison schedule](main.pdf#page=16), Appendix C | 58 | Prove which block came first in each of three disjoint pairs, with one independent mask |
| [Fixed polynomial](main.pdf#page=17), Appendices D–E | 1,022 | Approve up to 16 distinct 256-bit words with all private approval material sampled at capture |
| [Tree](main.pdf#page=19), Appendices F–H | 239 | Approve one word per node, using fresh private coins and a single evolving state |

The last two rows each use a host with 1,920 blocks. Choose one mode at registration. In tree mode each decision authenticates two child column pairs. The constant term is the same at every node. The two higher coefficients and their masks are fresh per child. A verifier follows the public path from the registered root. Ancestor words are public. The traversal in Appendix H uses logarithmic path length and a logarithmic stack of pending openings beyond the original witness, with public storage separate.

**What needs independent review.** Start with the [joint count](main.pdf#page=18), the [tree proof](main.pdf#page=20) and the [storage bound](main.pdf#page=21). Verify the common constant is counted once, the two ranges for the evaluation points are disjoint and the first changed payload has authentic columns. Check the strict assumptions on atomic use, retries, copies and restarts. A failure to keep this state can invalidate the theorem.

**Where the ideas came from.** This uses the [byte moments](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/learning-manufacture/key-between-two-lessons/README.md) without a public helper, the [affine projection argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/papers/trace-complexity/disclosures.tex), [Pedersen verifiable sharing](https://www.cs.cornell.edu/courses/cs754/2001fa/129.PDF) and [one-time certification trees](https://www.cs.princeton.edu/courses/archive/fall05/cos433/lec16.pdf). The joint result is proposed for review. No priority claim is made.

## Reading guide

All records require a private recorder that measures the accepted sequence and fixes exactly one record for an independently identified event. They hide the designated key perfectly under the specified sampling and disclosure rules. The holder keeps correlated private information beyond the key.

| Part | What it establishes | What it assumes |
| --- | --- | --- |
| Sections 2–8 | Binding, interactive verification of facts and resistance to later impersonation | Honest setup and classical discrete logarithm hardness |
| Sections 9–13 | Binary openings, live audits and bounded public approvals | Fresh graph and polynomial-size parity circuits of fixed **total** depth for the adversarial computation |
| Appendices A–B | Conditional extension with one-time certificates | Any-preimage hardness of an auxiliary function and an issuer protecting every undisclosed seed |
| Appendices C–H | Literal order audits, an exact joint count and renewable public approvals under the same key | Honest capture and setup, global disclosure limits, fresh tree randomness and rollback protection. Binding and outsider resistance use classical discrete logarithm hardness |
| Appendices I–K | First contact, lasting influence and live proof of a private opening | Matched port readings, protected acquisition, independent signs, irreversible registration and classical discrete logarithm hardness for outsider resistance |
| Appendices L–R | Non-return of the initial low-gain response, a private sign conditional on the late state and a persistent point | Independent private inputs under one of two source laws, exact completed acquisition, direct readout and continuity of the same object |
| Appendices S–V | Selection using a public reference and repeated verification from FIRE ages | Independent private first directions and reserves, finite measurement tolerances, uninterrupted writer and the same authentic object |
| Appendices W–Z | Exact historical counts, merger time and minimum separate record for comparison | Successful Appendix V experiment, specified disclosures and a separate earlier recorder only in the comparison experiment |

The private schedule in the group construction can encode a 257-bit prime-order mask by permuting 58 existing blocks. The binary construction has a separate schedule. At scale $s$ it uses $500s^2$ lesson pairs, $2s$ key bits and $s$ slots. These counts give no numerical security recommendation.

## What the binary result says

Right multiplication reduces parity of paths on any ordered directed acyclic graph to a uniform graph. Theorem 9 bounds **joint recovery of all coordinates** by low-degree polynomials. Theorem 10 uses the resulting circuit bound to analyse a different opening by the actual holder and a fresh approval by an outsider. Section 13 also treats interactive audits.

The depth budget includes preprocessing after observing the event and the composition of earlier interactions. Advice is independent of the fresh instance. A sequential machine can solve the binary equations in polynomial time. Proposition 11 explains why a public filter on the original two candidates cannot fix this limitation.

Appendix A uses an additional table of preimage receipts in the spirit of Lamport signatures. One slot authorises at most one distinct word. Reusing it for two words leaks key coordinates. The proposed local function has no proven general one-wayness here. Section B.2 asks how to obtain equal output laws from two representations while keeping witness conversion hard.

None of these results authenticates the physical capture path. The note excludes live relays, exposure of private order, secret-dependent side information and record substitution. These manuscript results remain outside the separate Lean proof of the delivery criterion.

## Switching the pin

Two [research notes and their checks](switching/README.md) examine the question in Appendix B.2 for local binary maps. Appendix E gives a conditional answer in the group model. The two settings have different assumptions. The [first note](switching/quadratic-switch.md) relates switching on square hosts to inverting arbitrary binary quadratic permutations. The [second](switching/cycle-inversion.md) gives a polynomial-time inverse when the quadratic part is a full cycle in some input and output bases. The general inversion problem remains open.

## Reproduce the group, binary and renewal checks

Use Python 3.10 or later with the standard library and assertions enabled. Run from `papers/authenticating-history/`.

~~~sh
python3 -I -B finite.py > actual-group.txt
diff -u results.txt actual-group.txt
python3 -I -B binary.py > actual-binary.txt
diff -u binary-results.txt actual-binary.txt
(python3 -I -B anchors.py && python3 -I -B schedule.py && python3 -I -B renewal.py) > actual-renewal.txt
diff -u renewal-results.txt actual-renewal.txt
~~~

- [finite.py](finite.py) reproduces [results.txt](results.txt). It checks 208,640 fixed-schedule records, 560 private-schedule records and 3,125 challenge rules. A negative control detects the bias from reducing three uniform bits modulo five.
- [binary.py](binary.py) reproduces [binary-results.txt](binary-results.txt). It exhausts the 4,096 pairs of four-vertex matrices, checks all 1,024 ordered graphs on five vertices and computes a finite dimension bound by counting subsets. Three synthetic sequences exercise the actual block encoding. The appendix checks include 131,072 projected histories, a reuse control and an exact distribution test with a many-to-one map.
- [anchors.py](anchors.py) checks the byte moments and all 61,741 feasible reply classes of a small affine model. [schedule.py](schedule.py) exhausts permutations through seven blocks, checks the large rank bounds and rejects malformed or unused inputs.
- [renewal.py](renewal.py) exhausts 250,000 small histories with an adaptive reading between approvals. Each of the 62,500 final views has one history per key. A separate two-node enumeration checks 625 views with a shared constant. Two 1,920-block fixtures exercise the encodings and 1,024 addressed proofs test the traversal, including four negative controls per path. The expected outputs are in [renewal-results.txt](renewal-results.txt).

The group, binary and renewal checks above use public fixtures and toy arithmetic. The first-contact check has its own instructions above. They check algebra and counts. They provide no implementation security, physical guarantee or Lean certificate for the new arguments. [main.tex](main.tex) includes [binary.tex](binary.tex) for Sections 9–13 and Appendices A–B, [order.tex](order.tex) for Appendices C–H, [first.tex](first.tex) for Appendices I–K, [native.tex](native.tex) for Appendices L–R, [reference.tex](reference.tex) for Appendices S–V and [past.tex](past.tex) for Appendices W–Z. The editable source for [flow.pdf](flow.pdf) is [flow.py](flow.py).

## Typesetting

Keep `binary.tex`, `order.tex`, `first.tex`, `native.tex`, `reference.tex` and `past.tex` beside `main.tex` and use pdfLaTeX with the packages listed in `main.tex`. The included diagram is ready to use. To redraw it first, run `python3 flow.py` with ReportLab installed. Both passes below are needed for internal links.

~~~sh
export SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

The five-slot example adapts [the PR 83 manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/da1851e85214354e7c8f21ecc4e1fa5a7e0be351/papers/local-generators-growing-degree/main.pdf) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The note groups the linear slot classes and adds two explicit order encodings, a commitment and a selective verification protocol. The new path argument uses five-coordinate permutations and a separate random graph.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
