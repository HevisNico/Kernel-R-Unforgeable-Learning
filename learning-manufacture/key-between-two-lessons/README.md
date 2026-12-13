# Kernel R · A key between two lessons

*Proposed construction and proofs for review · 13 December 2026*

Two readers watch a private sequence of events. Each skips the very first lesson and samples a single designated contact after the first member of each pair. A reference learner takes every lesson. The reference observer can retain every occupancy state. The two readers' learning ports can also be inspected after every completed pair. All those states are independent of the order bits.

A single snapshot at the right moment does contain information. The construction below confines the effect of each bit to six ports during one slot, then makes the two possible states agree at all ports. It also bounds the value of a probe left on one port throughout the run.

**What is proposed.** A degree-two ring realizes this behaviour with one initial omission and the minimum number of ports and lessons in the specified triple model. Two key derivation experiments turn a bound on these observations into a quantitative privacy statement. The coding and extraction ingredients are established techniques. The ring and its observation accounting are the parts offered for review. No claim of priority, physical security or computational hardness is made.

**Source assumption.** There is private common randomness in the relative order of events. No algorithm here creates secrecy from fully public inputs. Someone who can log that order, or attach a third unrestricted reader to the same stream, can reproduce the key. A gate that skips a publicly specified lesson is not a credential. The experiment is a way to acquire shared randomness inside a trusted boundary.

[Open the four-bit replay](replay.html) locally to compare two histories. Choose the bit to reverse, inspect its contact at the midpoint and advance one slot. Section 8 gives the commands for the full-size checks.

| Experiment | Private input | Additional observation beyond the public helper | Result under the stated assumptions |
|---|---|---|---|
| A · §3 | 64 independent uniform bytes | Up to 16 adaptively chosen source bytes | Exactly uniform 256-bit key conditional on each attainable view |
| B · §4 | 96 independent uniform bytes in this example | Up to 128 bits of classical leakage before a fresh public seed | Joint distance at most $2^{-129}$ from a uniform independent 256-bit key |

Both experiments assume the public messages arrive unchanged. They cover passive observation. The simulations use random inputs, with no claim about the entropy of physical devices. No new Lean certification or deployment guarantee is included.

## 1. The physical question as a discrete model

A learning port is initially empty. A lesson consists of three distinct ports. It fills all three if all are empty and makes no change otherwise. The write flag is one on successful writes. In the threshold-one convention the FIRE flag is its complement on an attempted lesson. A passive observation does not change any port.

This uses [the M2 rule](../lean/Plurality.lean). Two experiments in [PR 63](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/63) suggest the design. [One omission](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bd6a4edd98e1c378d77a7221a212c1f23425ed66/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/blocked-pairs/README.md) can make a blocked order visible. [An intermediate contact](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bd6a4edd98e1c378d77a7221a212c1f23425ed66/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/adjacent-exchange/README.md) can settle a question before histories merge. At incidence two, disjoint attempts commute at the end of a pair. This endpoint property is useful when the goal is to leave no order information in the learning state.

### 1.1. A ring of triples

Use $b\ge2$ orientation bits, set $m=2b$, and take indices modulo $m$. Port $3j+d$ is shared by $R_j$ and $L_{j+d-1}$, for $0\le d\le2$. Thus

$$
R_j=\{3j,3j+1,3j+2\},\qquad
L_i=\{3((i+1-d)\bmod m)+d:0\le d\le2\}.
$$

Each side partitions all $6b$ ports. Each port belongs to exactly two lessons and two distinct lessons meet at most once. The incidence graph is connected since $R_j$ meets $L_j$ and $L_{j+1}$.

Block $i$ consists of four slots. Present $R_{2i}$, then the two lessons $L_{2i}$ and $L_{2i+1}$ in private order, then $R_{2i+1}$. A one means the even $L$ goes first. A zero means the odd $L$ goes first. Every reader skips only $R_0$, preserving its time slot, while the reference keeps it. All receive the same subsequent stream.

### 1.2. Exact behaviour

**Reference.** Each even $R$ fills its three ports. It intersects both $L$ lessons in the following pair, so they both fail. Each odd $R$ then succeeds. Induct on the blocks using disjointness of the $R$ lessons. Even the complete state after each slot is independent of every orientation.

**Reader.** Skipping $R_0$ lets both first $L$ lessons write. For $i>0$, $R_{2i}$ is blocked by the earlier $L_{2i-1}$. Both current $L$ lessons write, since all $L$ lessons are mutually disjoint. The odd $R$ is blocked by a current $L$. This proves the pattern by induction. All readers and the reference finish completely full. Their slot-by-slot write flags, conditional on their role, are fixed.

**Midpoint.** Read port $6i+1$ just after the first $L$ of block $i$. It belongs to $L_{2i}$ and $R_{2i}$. The latter was omitted or blocked. Its value is precisely the order bit. Changing that bit changes exactly six learning ports in the reader at this one instant. Immediately after the next lesson both triples are full in either order. There is no reset. All subsequent occupancy states agree when the remaining stream is the same.

Having the same state also makes the results of later state-only experiments identical, by coupling any randomness and inducting on the successive queries. The statement says nothing about a saved intermediate reading, the source, the computation of the key, or a physical residue absent from M2.

### 1.3. Observation budget

Give the observer the complete reference trajectory, both roles' write flags, the reader state at every time except the designated midpoints, all terminal occupations, the wiring and the schedule with the private pair orders removed. Call these data $V$. They are constant across all $2^b$ orientations.

- A complete reader snapshot at one time adds at most one bit. Only a midpoint can vary, and only its current orientation matters.
- The full trajectory of one reader port also adds at most one bit. Its only change is the write of its unique $L$ lesson, in one of two adjacent slots.
- With $p$ such port histories and $q$ snapshots the view can be simulated by at most $p+q$ binary answers. Positions and times may be chosen adaptively from previous permitted answers and public information. Fix the observer's private coins to see this as a binary decision tree. A continuously observed port and a later snapshot that reveal the same bit need only one answer.

The count excludes the identities of the attempted lessons, timing within slots, intermediate currents, storage used by either reader, and any sensor access that can modify the run. Choosing when to sample by watching an extra physical signal requires accounting for that signal too.

### 1.4. A resource bound with explicit assumptions

Consider the class of monotone all-or-nothing three-port learners with $b$ private adjacent pairs. Require both attempts in each pair to fail in the reference. Require a common entering reader state for both alternatives, a distinguishable midpoint, order-independent write flags and immediate merger after each pair. Require the reference to finish full.

The first flag is identical in either order. It must indicate a write, since two failures would give identical midpoints. Both triples are therefore eligible on entry. If they intersect, the second fails and the first leaves two different states, contrary to merger. Identical triples could not distinguish the midpoint. Hence both triples write and are disjoint. Each pair permanently fills six new reader ports. At least $6b$ ports are necessary. The reference needs at least $2b$ other writes to fill them, in addition to the $2b$ blocked attempts. The ring attains both bounds, $6b$ ports and $4b$ scheduled lessons, and every port has incidence two. This bound does not cover other physical devices or other encodings of the events.

## 2. Two readers, a noisy measurement and a public helper

Let the first reader obtain a reference word $X$ of $N$ bytes from consecutive groups of eight midpoint readings, most significant bit first. The second obtains $Y$ with known missing bytes and unknown incorrect bytes. These are errors in the recorded answers. Missing or extra lessons in the physical sequence are a different fault model. The first reader's measured word defines the source, even if its own measurements are imperfect.

Use the byte field $\mathbb F_{256}$ with reduction polynomial $z^8+z^4+z^3+z+1$ and distinct nonzero evaluation points $a_i=i+1$ in the polynomial basis, numbering bytes from zero. For $j\ge0$ write

$$
M_j(X)=\sum_{i=0}^{N-1}a_i^jX_i.
$$

The first reader sends the 16 helper bytes $H=(M_0,\ldots,M_{15})$. The channel must deliver the exact public message. The observer sees it. The program supplies no authentication protocol. Both variants require independent fresh runs.

**Agreement.** If the second reader has $e$ known missing bytes and at most $f$ other wrong bytes, $e+2f\le16$ suffices for exact recovery. Two possible words with the same helper differ in at most $e+2f$ positions if they fit the same observation. Any at most 16 columns of the helper matrix are independent by the Vandermonde determinant on the first corresponding rows. Thus the two words coincide.

**Algorithm.** Replace erasures by zeros. Subtract the moments of this tentative word from the helper. The resulting sequence $B_j$ is a sum of exponentials $d_i a_i^j$ over the discrepant positions. For the known erasure set $E$, form $F(z)=\prod_{i\in E}(z-a_i)$. Using the coefficients $F_t$, take $C_j=\sum_t F_t B_{j+t}$ for $0\le j<16-e$. The known locations vanish. Each unknown error retains a nonzero amplitude $d_iF(a_i)$.

Try a monic polynomial of degree $u$ from zero through $\lfloor(16-e)/2\rfloor$ that annihilates this sequence. At the true number of unknown errors, the $u$ by $u$ matrix with entries $C_{i+j}$ factors as a square Vandermonde matrix times a nonsingular diagonal matrix times its transpose. Thus solving the first $u$ recurrence equations gives the unique monic polynomial with precisely the error points as roots. Check the recurrence and the roots, solve for the discrepancies on all known and newly located positions, and check all 16 moments. In this field subtraction equals addition. The bound gives uniqueness even if an earlier trial succeeds. Beyond the bound a decoder can silently return the wrong word. A modified helper can do the same, as the negative control shows.

## 3. Variant A · Perfect privacy for a specified number of exposed bytes

Take $N=64$, with 64 independent uniform bytes conditional on any pre-existing observer information. Output $K=(M_{16},\ldots,M_{47})$, a string of 32 bytes. Allow the observer to read any 16 source bytes, adaptively, after seeing $H$. This covers any collection of midpoint or single-port observations confined to 16 byte groups.

**Exact claim.** Conditional on every attainable such view, the key is uniform on all $2^{256}$ possibilities. Fix any exposed set of $t\le16$ positions and values. At least 48 columns remain in the first 48 moment rows. Every 48 of them form an invertible Vandermonde matrix. For every fixed helper and proposed key there are precisely $256^{64-t-48}$ completions. For adaptively chosen positions, condition on the observer's coins and a terminal transcript. Every completion agreeing on that helper and those exposed values causes exactly the same choices. The count is unchanged.

At 17 fully exposed positions, the remaining 47 columns still have rank 47 and the helper has rank 16 on them. Exactly $256^{31}$ possible keys remain for each feasible view. Perfect privacy of 32 bytes has ended.

**Why the length is optimal here.** More generally let $r=e+2f$. Require exact decoding for every such pattern, with a public message and no private input at the second reader other than the noisy source. For each fixed message, any $N-r$ coordinates determine the key. If two admissible words agreeing there had different keys, one could erase up to $e$ of the differing positions and split the at most $2f$ remaining differences between the two words. One observation would then be within budget of both. If $t$ of the $N-r$ coordinates can be exposed, at most $N-r-t$ unknown bytes remain to determine the key. A perfectly uniform key independent of the view therefore has at most $8(N-r-t)$ bits. The parameters $64,16,16$ attain 256 bits. This is a counting bound in this source and observation model.

**Restriction.** Sixteen exposed bytes are different from 128 arbitrary bits of leakage. A single unrestricted bit about the source could be the first bit of the publicly specified key function itself. Use a distinct run of Variant B for the latter model.

## 4. Variant B · A fresh public choice after observation ends

Use $N=96$ bytes, or 768 orientation bits. Let $E$ be classical side information, including any public selection mask. Suppose the observer's average optimal probability of guessing the complete source from $E$ is at most $2^{-h}$. With a uniform independent source, $h=768$.

Allow the observer the 16-byte helper and a further transcript with at most $2^\lambda$ possible values for each fixed $E,H$. This may be any function of the run and may be collected adaptively. In the ideal port model, $p$ single-port histories and $q$ complete snapshots suffice for $\lambda=p+q$ by §1.3. Each observation needs at most one binary answer once the previous observations and the observer’s coins are fixed. The observer never receives the order stream itself.

Close this observation window. Only now sample a fresh, independent, uniformly random public 1,023-bit seed $D$. It must reach both readers unchanged. Return $K=T_D X$ over the binary field, using a 256 by 768 Toeplitz matrix whose entry in row $i$, column $j$ is seed bit $767+i-j$. The integer encoding in `delayed.py` treats byte zero as the lowest byte and bit zero of that byte as the lowest coordinate. This merely permutes the input bits. Both readers use the same convention after correction.

**Claim.** With $W$ denoting the full allowed classical view before the seed, the total variation distance between $(W,D,K)$ and $(W,D,U_{256})$ with independent uniform $U_{256}$ is at most

$$
\frac12\sqrt{2^{256+128+\lambda-h}}.
$$

At $h=768$ and $\lambda=128$ this is $2^{-129}$. At $h=640$ with the same leakage it is $2^{-65}$. These are bounds from the assumptions. The simulation provides no estimate of the entropy of an actual physical source.

**Proof.** Each new message of at most $2^s$ possible values multiplies the average guessing probability by at most $2^s$. For each old view, the largest joint probability of an input and a particular message is at most the largest old input probability. Sum over messages and views. The conditional guessing probability averaged over $W$ is therefore at most $2^{128+\lambda-h}$.

For any nonzero difference vector, take its least nonzero coordinate $j_0$. In output row $i$, seed bit $767+i-j_0$ occurs with coefficient one. Every other seed index in that row is smaller. Reveal the seed in increasing order. The 256 distinguished bits give 256 fair outputs, so the probability of a collision on distinct inputs is $2^{-256}$.

For a fixed view write $p_x$ for the source probabilities and $q_d$ for the output law with seed $d$. Expanding collision probability yields

$$
\mathbb E_D\sum_k (q_D(k)-2^{-256})^2
=(1-2^{-256})\sum_x p_x^2\le\max_x p_x .
$$

Cauchy–Schwarz bounds the sum of absolute differences by $2^{128}$ times the Euclidean norm. Average over views and seeds using concavity of the square root and divide by two. This proves the claim.

The observation cutoff matters. Once the public seed is known, unrestricted access to even one subsequently chosen function of the raw source could disclose a key bit. The model excludes such access, and excludes access to either reader's saved samples or output. A seed revealed in advance would invalidate this proof for general leakage.

## 5. Where the entropy enters

The demo uses independent random bytes to simulate relative orders. Its purpose is to test acquisition and agreement. It cannot certify entropy production, entropy retention, or privacy in hardware.

An optional method for biased events is included in `interval.select_pairs`. Group raw order bits into pairs, publicly mark the unequal pairs and retain only their first bits, in order. Conditional on the observer's prior information, suppose the raw law is invariant under any independent selection of within-pair swaps. Given the public mask, swapping any subset of the unequal pairs bijects the possible retained strings while preserving their probabilities. Every retained string is equally likely. Use the first required number of successes or abort if too few. This preprocessing requires more physical events. The port counts of §1 refer to the number of raw orientations actually measured. A selected sample incurs this overhead too.

Equal one-bit marginals alone are insufficient. If all unequal pairs are copies of one fair orientation, six retained bits have only two possible values. The checks include both a correlated swap-invariant law and this counterexample. An implementation must justify its source assumption against the observer information it actually exposes.

**Where could one order bit come from?** [A first difference learned from the pulse stream](first-difference/README.md) tests a candidate source in the companion repository's guarded threshold model. On 270 published single-cell simulations, 19 of 45 fixed blocks supply an order bit and 26 reject. The [replay](first-difference/check.py) passes those 19 bits through this ring and checks both readers. The recorded inputs are public. This tests the interface and leaves the entropy assumptions of §§3–4 open.

**Six participants without a key issuer.** [The assembled experiment](without-issuer/README.md) connects the existing first-difference circuit, midpoint reader and moment code. Participants now choose local orders and reveal pairwise sums of contacts. In the discrete model the key remains uniform exactly while the private links connect the six participants. The 270 public T4 histories are a rejection control. The full runs use synthetic inputs on Linux and assume that individual writes stay private.

**A public sum from two private arrivals.** [The two-cell experiment](private-sum/README.md) implements the joint count in the hybrid Kernel R model. The two ways of making one give the same entire output current for fixed reference pulses. Two public calibration trials also suffice to equalize the final states under exact timing. The first cell's live work can still identify the early sender. [Offline replay](private-sum/replay.html).

**What does recharge reveal?** [Agreement from the order of two trials](reservoir-pairs/README.md) keeps a bit when two mixed trials have opposite orientations. With the four pumps disconnected during both trials and repeatable work profiles, each cell owes the same energy in either order. The entire external recharge record then agrees. A residual connection can reveal the order in the exact measurement model.

**After both input currents have ended.** [The delayed contact](delayed-contact/README.md) still gives the late port during a short interval. Repeating the first two slots in reverse order at calibrated dates makes the four modeled cell states coincide at release, even with a common positive residual pump coefficient. A live pump trace can still distinguish the histories. [One batch for six readers](one-batch/README.md) uses a fixed binary map on 5,072 retained bits per link under an explicit noise model.

**What can the rejected trials supply?** [The complementary four-slot experiment](rejected-trials/README.md) uses the order of unequal rejected sums to choose a public check and a privacy-amplification map. The two readers can reconcile a link with up to 16 wrong bits or 32 known erasures. The proof requires the order of those rejections to be independent of the private word under the stated conditioning.

**What if the choices have memory?** [Rejection order and private bits](rejection-order/README.md) gives an exact independence criterion and an example where two individually fair bits predict one another. A second way to read the same public record gives a uniform public seed for homogeneous first-order Markov sources under the stated conditioning. The private entropy bound is separate.

**Does reading the port change it?** [Staggered arrivals](staggered-contact/README.md) tests the two-port SKY130 receiver with delayed inputs. Loading both latch outputs changed the write control at reset even when the sampled bit was correct. Reading only the exit latch passed all 192 follow-up trials, including 72 with an inverter. The supply current still changed with the order. The same note uses the other fourteen links to choose each public seed and gives a conditional bound for a finite local observation record.

**What can the supply port reveal?** [A receiver with a local shunt](supply-port/README.md) passed 136 simulated periods, including rejected inputs. Reversing the inputs still changed the external current. A separate proposal limits the public meter to a monotone code in each of two phases. All 300 million readings together then have fewer than $2^{494}$ possible records per link. This count requires a trusted output boundary. It does not cover a probe on the power lead.

**Can one meter follow five links?** [One meter per reader](reader-meters/README.md) chooses the public seed for each link from the six links that touch neither endpoint. A meter may combine the five local histories at its reader. With a 494-bit record limit per reader and the stated source assumptions, noisy correction fits the original block count if the separate lab comparison is omitted. Keeping that comparison fits a schedule with 10% more blocks. This is a conditional calculation with digital checks.

**Does acquisition still require learning?** [What must a reader remember?](reader-memory/README.md) shows that the four prepared cells can keep their learned parameters fixed throughout the specified operating windows. A conventional timing sampler reproduces the decoded interface. For a reader awaiting five public challenges the original fingerprints can require 32,000 retained bits. A different linear check reduces the largest retained state to 20,096 bits in the short 608-byte experiment, with a different error guarantee. [An early check and a late extraction](reader-memory/early-choice.md) retains the same smaller state with the original polynomial fingerprint if the evaluation point arrives during acquisition. This requires a bound on how the early point can influence subsequent errors. The comparison leaves real hardware costs open.

**Does the learner have a physical advantage?** [A transistor comparison](physical-control/README.md) separates adaptation from reading the two arrival times. Blocking writes from power-up reduces single-port firings from 12 to 0 in 20 attempts in one SKY130 simulation, yet preserves 32/32 paired reads. Two conventional controls also pass 64/64 paired tests each. The clocked latch uses about one eighth of the modeled receiver energy. The shunt keeps total bus energy nearly unchanged. A simpler feedback circuit retains automatic gain adjustment on the tested schedules.

**What if the only public answer is one bit?** [A single sample of the shared firing](one-sample/README.md) distinguishes split arrivals from both equal cases in the hybrid model. A separate transistor detector and a fixed-gain control both reproduce the bit. Under an ideal private-input XOR interface, unknown independent Bernoulli biases and the stated availability benchmark, the proposed counting proof gives exact minimum draw budgets of 739 per reader for two readers and 741 for six. The [error model](one-sample/errors.md) separately covers wrong replies and bounded records with a fresh public seed.

**Does learning hide which reader went first?** [Exchanging a single split](exchange/README.md) shows a calibration benefit. A fixed preset restores the missed decisions when writes are blocked. [A common input](exchange/common.md) combines both signals before the active devices, with a conditional proof for overlapping amplitudes. [The complete-record bound](exchange/record.md) gives a separate way to account for memory and a late public seed.

## 6. What to test before treating this as a device

1. **Run a two-pair board first.** It has twelve ports and eight scheduled lessons. Exercise all four orientations. Compare the full reference trajectory and both write-flag sequences. A different reference state or a different flag at the same slot falsifies the ideal model.
2. **Measure the contact.** Sample $6i+1$ before, between and after the two attempts. Find the window in which it follows the actual order. Confirm that an attached probe leaves the next state unchanged. Record lost windows, disagreements and dropped events separately.
3. **Check for residue.** Compare both order classes at fixed times after the pair, including timing, current and any retained analogue state. Inspect the event source and the observer's storage independently. Equal binary occupation alone proves no statement about those quantities.
4. **Account for entropy.** Specify the source of the races, the prior observations and the permitted additional observations. Establish a defensible lower bound for conditional entropy independently of the extractor. A balanced count, attractive histogram or successful agreement provides no such bound by itself.
5. **Account for active interference.** The helper and public seed require integrity. The reference code deliberately tests a wrong helper with 16 missing symbols and exhibits an incorrect accepted word. The protocol does not authenticate a peer. It also gives no proof of physical attendance, unclonability, deletion of a saved copy or secure memory erasure.

## 7. Relationship to established methods

The acquisition question is about a particular M2 schedule and which histories its observations can distinguish. The coding argument belongs to the family of erasure and partial-observation methods exemplified by [El Rouayheb and Soljanin, On Wiretap Networks II](https://arxiv.org/abs/0807.0821). The second extractor uses universal hashing and the leftover hash argument, for which [this background treatment, §2](https://www.wisdom.weizmann.ac.il/~/oded/PSX/tiny.pdf#page=4) gives context. The proofs above specify the exact version used here. The finite checks do not replace them.

The repository's [GoldKey](../lean/GoldKey.lean) asks for a compatible history of a published state. This experiment asks what two present readers can share when the reference observation is constant. The security statements use a restricted observer and a private common source. They imply no new hardness assumption, public-key encryption scheme or answer to P versus NP.

## 8. Reproducibility

The main exercise is fully local. From this directory use Python 3.10 or later with assertions enabled. Both programs use the standard library.

```sh
python3 -B demo.py
python3 -B check.py
```

[The demonstration](demo.py) simulates two readers of one private stream per experiment. It prints no key and writes no key to disk. Python does not guarantee erasure of temporary values. [The test suite](check.py) uses reproducible samples and includes negative controls. See [the demo output](demo-output.txt) and [the test transcript](checks.txt).

- [interval.py](interval.py) implements the reference run, omitted lesson and midpoint reads.
- [moments.py](moments.py) implements both helpers, correction and the first key derivation.
- [delayed.py](delayed.py) implements the second key derivation with a fresh seed.

The optional [page test](check_page.py) also uses Node.js. The optional [M2 comparison](compare_m2.py) takes a trusted local copy of [the pinned PR 63 set learner](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bd6a4edd98e1c378d77a7221a212c1f23425ed66/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/blocked-pairs/replay.py) and checks its SHA-256 digest before import. See [the page test](page-check.txt) and [the M2 comparison](reference-check.txt) for recorded results.

```sh
python3 -B check_page.py
python3 -B compare_m2.py /path/to/blocked-pairs/replay.py
```

**Coverage.** The ring test enumerates every private word for each size from two to ten. It compares all reference states, both sets of write flags, every non-midpoint reader state, and the recovered bits. A separate test at eight pairs enumerates the possible values of every single-port trajectory and every instantaneous snapshot. The optional upstream comparison replays both schedules on the pinned PR 63 Python rule. It checks all write flags and the prescribed state observations.

For each of 64 and 96 bytes, the deterministic suite checks one generated instance at every one of the 81 allowed pairs of erasure and error counts. It does not enumerate every placement or value at those lengths. Over four field elements it enumerates all 256 words of length four and counts key completions after observation. It also checks all seeds and nonzero differences in three small Toeplitz dimensions. At full size four independently computed matrix products agree with the implementation. The HTML controller was exercised with a simulated DOM, with all 544 state snapshots compared against Python. No browser layout or hardware validation is implied.
