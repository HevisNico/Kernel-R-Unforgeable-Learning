# Kernel-R-Unforgeable-Learning: detailed overview

The [README](../README.md) introduces the questions. This page separates the [learning results](#what-is-proved-what-is-checked-what-is-not-done) and [circuit results](#circuits-and-group-products) by proof status. See the [experiment log](RESULTS.md) for protocols and data, and the [learning systems manuscript](../archive/PAPER-learning-systems.md) for the full argument about history recovery.

### What is proved, what is checked, what is not done

A compatible history reproduces the final state. The state alone may leave the actual order undetermined.

| Claim | Proved in Lean | Checked | Not done |
|---|---|---|---|
| If every admissible order has the same final state, the published order supplies a history. Commutation on reachable states suffices. | [General](lean/General.lean) for deterministic systems, including the guarded network case | | |
| One guarded cell with threshold and cap one has a single final state exactly when each covered port’s clique meets every maximal packing | [StrongClique](lean/StrongClique.lean) for nonempty lessons | brute force | coNP-hardness of recognising a single final state with at most three ports per lesson |
| Composites of a system embed every circuit exactly iff a lesson moves a reachable state | every deterministic system (`owfComplete_iff_moves`, on `CircuitComplete`, alias `OWFComplete`); explicit maps of linear size (`compiler_size`) | | polynomial running time of the maps as a theorem (argued on paper) |
| The dichotomy holds verbatim for oracle-augmented systems (combinatorial; no consequence for separating complexity classes) | every oracle (`dichotomy_relativizes`) | | |
| Deciding whether a state has an admissible history is NP-complete | the reduction: one guarded cell (`oneCell_lived_iff_exactCover`); native networks through the gadget | | NP membership and running time in Lean (standard, on paper) |
| Existence of hard average-case families of history recovery is equivalent to the existence of one-way functions | both directions as counting inequalities, explicit maps (`GoldKey.lean`, `Universal.lean`) | | running time of the maps in Lean (on paper); the existence of one-way functions |
| A lived order is a degeneracy order; with 2-port lessons the order alone is Hamiltonian path | `lived_iff`, `twoPort_lived_iff_hamPath` | brute force (`check_*.py`) | |
| Recovering the past of a guarded law on one cell is in P or NP-complete, cell by cell; 2-port lessons are NP-complete for every 2 ≤ t ≤ C | parameter reductions and order-free cells (`LawReduce.lean`); k = 2, 3 ≤ t ≤ C (`bipartite_lived_iff_hamPath`); k ≥ 3, C ≥ 2, every t ≤ kC − 1 (`band_lived_iff`, `band_cover`); cap 1, k ≥ t + 2 (`hub_lived_iff_exactCover`) | brute force (`dichotomy/learning-laws/`) | SAT encodings of bands 1 and 2 (on paper); cells C = 1, k = t + 1 and k = 2, C < t < 2C (open) |
| Deniability is NP-complete, even given an honest history | `deniable_witness_iff_exactCover` | brute force | |
| Perceptron and hinge SGD are guarded learners; exact feasibility without an example is NP-complete | batch size 1, minibatches, bias, Pegasos (`HingeSGD.lean`, `MinibatchSGD.lean`, `BiasSGD.lean`, `Pegasos.lean`) | brute force | smooth losses, deep networks, Adam |
| A forgery gives a short nonzero vector of the update lattice (SIS) | any ring, fixed point included (`forgery_gives_short_kernel_vector`) | real update lattices are far from uniform (kill test fired) | a hardness guarantee for real training |
| Exact audits after training on real data have three regimes, with the edge near one feature per update | | three text datasets, three seeds; first-moment prediction | proofs for the undecided band; an integer-system recheck of the any-sequence "undeniable" verdicts |
| Against a forger who plans the run, a free or trainer-committed order does not protect; one public random order drawn after the data are committed, with a relation test, cut the measured forgeries to 2 in 10⁸ draws | single epoch: a forgery is a 0/1 subset relation (`committed_forgery_subset`) | synthetic data, n ≤ 1,200 | real data; an adaptive forger against the relation test |
| A zero port proves a lesson was never written, and is the only proof from those reads | every threshold, with direct upward writes; complete for the position that reads only the ports; signed SGD and perceptron on split counters (`OwnerCheck.lean`, `ZeroPort.lean`) | 20,000 random lives | weights w = P − N, where the test is unsound |
| The native cell realises the discrete system (bridges M1–M5) | ±0.3 % box; M5 for lives of the honest shape, timing certificate proved for the race, `U'`, `U` and detector cells (`netCertB_of_upper`) | bridges hold to ±7.76 % in simulation; the rest of the certificate passes on 352 lives | tree nodes and readouts in Lean; wide boxes in Lean |
| An interface admits only honest-shape histories | discrete model, atomic cells (`iface_post_or_fail`, `iface_keys_iff_preimage`) | [clocked core](dichotomy/native-robustness/framed-interface/README.md) and [input-triggered versions](dichotomy/native-robustness/framed-interface/BURSTS.md) through the driver outputs, rational timing checks and simulations | native proof in Lean, receiver timing and unrestricted arrival schedules |
| Certificates of non-forgeability are large | resolution exp(Ω(n)); tree-like Res(⊕) 2^Ω(n); polynomial calculus degree Ω(n); DAG-like Res(⊕) exp(Ω(n)) on bounded-degree expanders (by Braun's criterion, and again by Pang's relation) and on uniform random wirings (by our PC-degree bound and Pang's relation, machine-checked by Attia Ahmed) | parity-aware solvers exponential on MAJ5∘XOR₃ | Res(⊕) exp(Ω(n)) on uniform random wirings without Pang's relation |

Lean proves the combinatorial content: the correctness of each reduction (`oneCell_lived_iff_exactCover`, `twoPort_lived_iff_hamPath`, `deniable_witness_iff_exactCover`, the SGD `*_iff_exactCover` theorems) and an exact embedding of every circuit with explicit maps of linear size (`compiler_size`). Membership in NP and the polynomial running time of reductions and maps are standard and argued on paper; the NP-completeness claims and the equivalence with one-way functions in the cryptographic sense rest on them.

### Circuits and group products

A host H lists ordered triples of vertices. The public word has one product of three hidden labels per triple, in the specified order. Image membership asks whether any labelling produces that word. Inversion asks for one such labelling. Erasing a product and asking for a balanced bit of the missing value gives a third problem.

The [host map](last-gate/HOST-MAP.md) gives the hypotheses for each claim. Its tag *paper, refereed* records an independent step-by-step check as defined in that document. Some arguments completed during that check are explicitly marked as awaiting a further review. The tag alone does not establish journal or conference peer review.

| Result | Lean coverage | Paper argument or limitation |
|---|---|---|
| Monotone circuits | [Andreev’s function](lean/MonoPoly.lean) needs size $2^{\Omega(N^{1/4}/\sqrt{\log N})}$. [Clique](lean/MonoClique.lean) has a quasi-polynomial lower bound. | An exponential monotone bound for clique remains open here. |
| Limited negations | Kardeş’s [recursive majority construction](lean/NegPoly.lean) gives superpolynomial size with up to $\log_2 n - 4\log_2\log_2 n - O(\log\log\log n)$ negations. [FischPoly](lean/FischPoly.lean) gives size $2^{\Omega(n^{1/4}/\sqrt{\log n})}$ for an explicit NP family with at most $\lceil\log_2(n+1)\rceil-2$ NOT gates. | For this family, a superpolynomial size bound with [one more NOT gate](last-gate/README.md) would imply NP ⊄ P/poly. The results use abstract inverters. Their connection to timed inverters remains open. |
| From products to histories | [ImageBridge](lean/ImageBridge.lean) maps membership to existence of a history reaching the full state and transfers circuit size. | Unrestricted superpolynomial circuit lower bounds remain open. |
| Designed hosts | [Clause gadget](lean/ClauseGadget.lean), [designed hosts](lean/DesignedGadgets.lean) and [forced-choice induction](lean/SelfReduction.lean) for A₅. | Membership is NP-complete on designed hosts for non-abelian centreless groups. The nonuniform Cook–Levin step is on paper. This construction selects its hosts. |
| Random hosts | [ImageRung](lean/ImageRung.lean), [InversionRung](lean/InversionRung.lean) and [WordRung](lean/WordRung.lean) give deterministic reductions under explicit hypotheses. | The [image paper](../papers/image-hardness/main.pdf) supplies the host estimates and circuit arguments. See also the checks in [PR #48](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/48). The [quadratic paper](../papers/quadratic-tests/main.pdf) combines local lemmas in Lean with a host-level proof on paper. |
| Erased bit | `WordGauge`, `PlantedRectangle`, `Lindsey` and `BitResolution` cover the local constructions and the resolution bounds. | The bounds for modular circuits and MAJ∘THR in §3.6 of the host map leave general circuits open. |
| Decoding and direct products | `AnchorCube`, `BallDecoder`, `PortInversion`, `CosetReading`, `FourLetters`, `BeyondQuadratic`, `DirectProduct`, `PlantedReads`, `MaskCubes`, `OrbitPivots`, `CrossNormal`, `RobustRigidity` and `RootSampling` cover deterministic steps. | The expansion, counting and probability estimates in §§1.13, 3.7 and 3.8 are on paper. |

#### What the random-host bounds say

Take a random simple 4-regular host on n vertices with $m=4n/3$ ordered triples, and give vertices independent uniform A₅ labels. The following summaries refer to the high-probability host conditions in the linked papers and notes.

- **Tests of the output.** Any set of at most $n/3600$ outputs is jointly uniform. For each fixed prime p, degree-two tests over the field of p elements on the one-hot encoding have exponentially small distinguishing advantage.
- **Membership.** Depth-d AC⁰[p] circuits need size $\exp(n^{0.0967/d-o(1)})$ for each fixed prime p. The A₅ word problem projects to membership, giving NC¹-hardness under nonuniform projections. Polynomial-size ACC⁰ circuits for membership would imply NC¹ ⊆ ACC⁰.
- **Inversion.** Polynomial-size AC⁰ circuits cannot reliably invert the map. A uniform planted witness is unique with high probability. A membership oracle can recover it with high probability using O(n) queries. Section 1.13 also gives a reduction using a sufficiently accurate predictor of an erased bit.
- **Prediction.** At depth h and size $\exp(n^{0.0967/h-\varepsilon})$ for fixed positive $\varepsilon$, AC⁰[p] predictors have error at least $1/2-o(1)$. Products of local phases have exponentially small correlation. MAJ∘THR needs $\exp(n^{0.1934-o(1)})$ gates for error $e^{-\sqrt n}$. The resolution bound for the wrong bit gives linear width and exponential size.
- **Decoding.** Every fibre has bounded size and Hamming balls of radius δn admit exact nonuniform decoders. Under the expansion, joint count and propagation hypotheses, membership is in P/poly exactly when the minority-port bit predictors share a polynomial size bound.
- **Robustness.** Outside a fraction $e^{-\gamma n/2}$ of seeds, a labelling violating $t\leq\alpha m$ equations is within $2t/3$ of the witness. The direct-product argument with random roots also covers $o(n)$ violations.

#### Why the unrestricted question stays open

A superpolynomial membership lower bound for some family of A₅ hosts is equivalent to NP ⊄ P/poly through the designed-host construction. On suitable random hosts, ruling out polynomial-size prediction at error $e^{-\sqrt n}$ for infinitely many sizes would also suffice. Neither lower bound is established. The [audit of the reductions](last-gate/research-notes/2026-12-12-witness-search/frontier-audit.md) distinguishes the two circuit questions from a uniform algorithm for SAT.

The existing techniques stop at NC¹ once the seeds are fixed. Two explicit hosts share the local properties used in these arguments yet admit decoders of sizes $O(\sqrt n)$ and $O(n)$ in logarithmic depth. On the same random hosts, the group of order two has a linear decoder. The solvable groups S₃, D₅ and A₄ have polynomial-time membership with high probability despite the modular circuit bounds. The [last-gate notes](last-gate/README.md) explain what these controls rule out.

### 1. The dichotomy, for every system

**Structural half.** For any deterministic system and curriculum, if the lessons commute on reachable states, every admissible order ends at a closed formula of the curriculum, and the published listing is itself a valid history. Per curriculum, the exact line is one final versus several: two different finals require two competing lessons, but competing lessons can still share one final ({12, 34, 13, 24} on one cell). kernel-R's *room* condition — every read keeps its side of the threshold after any other eligible write — is a sufficient local test, and from threshold 2 on it holds even with competition.

**Hard half, exactly characterised.** Compose copies of a system so that a lesson may depend on a bounded number of other copies. Such compositions carry every Boolean circuit, with histories ↔ preimages and both counting inequalities, **if and only if** some lesson moves some reachable state. This is a combinatorial statement (`CircuitComplete`): the maps are explicit and of linear size, and their polynomial running time, hence the equivalence with one-way functions in the cryptographic sense, is argued on paper, not proved in Lean. It holds verbatim for systems with oracle access (`dichotomy_relativizes`); since no running time is involved, this carries no consequence for separating complexity classes. A race suffices but is not necessary; a frozen system carries nothing hard.

[`General.lean`](lean/General.lean) · [`Universal.lean`](lean/Universal.lean) · [`Headline.lean`](lean/Headline.lean) · [`archive/PAPER-learning-systems.md`](../archive/PAPER-learning-systems.md)

### 2. How hard is tracing the past?

**Worst case.** On one guarded cell (threshold 1, cap 1), the fully written state is reachable iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`). In general a writer set is lived iff its counts match, the non-writers are blocked, and its co-port multigraph is (t − 1)-degenerate (`lived_iff`; greedy peeling decides the last condition, `peel_exact`). **The order alone creates hardness:** with 2-port lessons at threshold 2, a state has a lived past iff a graph has a Hamiltonian s–t path (`twoPort_lived_iff_hamPath`), while the per-port constraint is a degree factor, in P, and threshold 1 is a perfect matching, also in P. 2-port lessons are not easy in general: the same holds for every threshold 3 ≤ t ≤ C through preload gadgets and bipartite Hamiltonian path (`bipartite_lived_iff_hamPath`), and the full classification of one-cell laws is in [`lean/notes/LearningLawDichotomy.md`](lean/notes/LearningLawDichotomy.md).

**Average case.** An adversary that recovers lived histories inverts the embedded circuit, and an inverter recovers histories, with explicit maps and both counting inequalities, for every system with a moving lesson (Lean: exact embedding of every circuit; paper: the maps run in polynomial time). Average-case hardness against all efficient algorithms is therefore exactly the existence of one-way functions, which is not proved here.

**Against proof systems, unconditionally.** For random expanding wirings, every resolution proof that a forged state has no history has size exp(Ω(n)); tree-like Res(⊕) needs 2^Ω(n) for 3-forcing predicates; polynomial calculus needs degree Ω(n); DAG-like Res(⊕) needs size exp(Ω(n)) on bounded-degree expanders and exp(Ω(n/(log¹⁰n·(log log n)²))) on random wirings, with no hypothesis, by Braun's method (arXiv:2609.23015, whose Lean code is vendored) and an alteration count of good monomials; exp(Ω(n)) on uniform random wirings, without the polylog loss, follows from our PC-degree bound and Pang's degree–size relation (Thm 1.1 of arXiv:2610.00837 with p = 2, r = 1), which Attia Ahmed has machine-checked in Lean (github.com/Attia-Ahmed/resxor-degree-size, Apache-2.0). We import it as a Lake dependency pinned to commit 108c04e, and `lean/PangBridge.lean` proves `pangDegreeSize_holds` from it (`resLin_hardness_random_unconditional`, `resLin_ext_random_unconditional`). Both papers are preprints not peer-reviewed. The constants are astronomically small.

### 3. From kernel-R's cell to SGD

kernel-R's rule has three ingredients — a silence guard, forward-only writes, whole doses — and standard learners have them too:

| kernel-R | Perceptron | SGD on the hinge loss |
|---|---|---|
| silence guard | no update on a correct prediction | zero gradient when the margin is met |
| whole doses | +1 per active input | constant learning rate, binary features |
| threshold t | θ | ⌈1/η⌉ (with minibatches, ⌈b/(η·a²)⌉) |

The bridges are exact theorems (`prun_positive`, `hrun_positive`, `hbrun_positive`): on positive examples the weights are a fixed multiple of the guarded learner's state, for every order. For Pegasos, `pegasos_invariant` shows that weight decay with η_t = 1/(λt) makes T·w the sum of all updates, whatever their order. Consequences:
- **Deniability** (`deniable_witness_iff_exactCover`): even given an honest history, deciding whether an example could have been left out is X3C.
- **Exact feasibility of hinge-SGD weights without an example is NP-complete** for every learning rate, batch size and feature value, with a bias, with L2 regularisation (Pegasos), and in the any-sequence sense of Thudi et al.

In machine-learning terms, a forgery without an example *x* is a proof-of-unlearning that never touched *x*, or a spoofed proof-of-learning.

### 4. Forgery and lattices

`forgery_gives_short_kernel_vector`: take any run whose steps add fixed update vectors, with weights in any commutative ring (ZMod 2^B is fixed point). If an honest run in which *e* updates and a forged run that never presents *e* end at the same weights, the difference of their update counts is a nonzero integer vector *z* with Σ zᵢ·uᵢ = 0 and small entries. A forger therefore solves SIS for the matrix of update vectors, which is as hard as worst-case lattice problems when that matrix is uniform.

The uniformity hypothesis was tested and fails ([`sgd-forgery/gradients/`](sgd-forgery/gradients/results.md)): fixed-point updates are small next to the weight range, and on two real datasets LLL and BKZ find vectors about 8 times shorter (median) than in uniform lattices. The SIS link says what a forger must solve; it gives no hardness guarantee for real training. For a forger who plans the run the converse matters too: on synthetic data in the undecided band, short {−1, 0, 1} vectors found by LLL and BKZ-20 do become forgeries once their halves can be ordered (section 7).

### 5. Real data: a critical density

Hinge SGD, learning rate 1, binary bag of words restricted to the k most frequent words ([`sgd-forgery/sms/`](sgd-forgery/sms/results.md)). The forger acts after training. For each sampled example that updated, the protocol decides whether a subset of the other examples has the same Σ y·x (integer programming, cross-checked with SAT) and builds a certified forgery by exact simulation.

| Dataset | Small vocabulary: deniable | Middle band: undecided | Full vocabulary: undeniable (0/1 test) |
|---|---|---|---|
| SMS Spam Collection (5,171 messages) | 50 of 50 | 41 of 50 (500 words) | 50 of 50 |
| YouTube Spam Collection (1,760 comments) | 44 of 45 | 31 of 45 (300 words) | 41 of 45 |
| Sentiment Labelled Sentences (2,983 sentences) | 45 of 45 | 45 of 45 (600 words) | 44 of 45 |

The weights are a subset sum of the data, so an audit is a multidimensional subset-sum problem. A first-moment count of forgeries predicts the edge on synthetic data, near one feature per update; the hard band widens with n (for 5 active features and n = 600 it covers k/n from 0.15 to 0.5, 96 of 96 undecided). Integer programming, SAT and lattice reduction (LLL, BKZ-10/20, written here) all fail inside the band; lattice reduction found 5 forgeries in 192 attacked writers, none among the 58 instances integer programming left undecided. "Undecided" is a solver failure within stated limits, not a proof of hardness.

**What "undeniable" certifies.** The 0/1 count condition is a valid certificate only when each example updates at most once: one epoch over a fixed order (`single_pass_nodup`, `committed_forgery_subset`). Under the any-sequence notion with labels ±1 a negative-label update lowers margins and an example can update twice, and the 0/1 test is not a certificate: an exact counterexample exists at n = 14; at n = 18, 27 of 228 writers with an infeasible 0/1 condition are any-sequence deniable; at n = 300, k = 200, 6 of 12 lose their proof with counts up to 3. The "undeniable" verdicts certify that no one-epoch forgery exists; for the any-sequence notion they are the outcome of the 0/1 test, pending an integer-system recheck with Farkas certificates. All these verdicts concern a forger who acts after training; a forger who plans the run is the subject of section 7.

### 6. The zero-port check

Reading the ports of a lesson suffices. If one reads 0, the lesson was never written, whatever the order, the other lessons or the continuation, and even if direct writes that only raise gains were mixed in (`not_written_of_zero`, `mrun_not_written_of_zero`). With a tag port carried only by that lesson, the tag is nonzero iff the lesson was written (`tag_iff`).

**Complete for what it reads.** Reading only the ports of a lesson T, with every curriculum that contains T possible, "T certainly not written" holds exactly when some port of T reads 0, for every threshold t and cap C ≥ 1 (`zero_port_exact`). Ports never exceed min(t, C) (`run_le_threshold`), and any readings in [1, min(t, C)] on the ports of T are produced by a history that writes T (`zero_port_complete`). No other conclusion about absence can be drawn from these reads.

**Signed learners.** Hinge SGD and the perceptron with labels ±1 and binary features have weights w = η(P − N), where P sums the positive-label updates and N the negative-label ones (`hrun_counters`, `prun_counters`). Stored as split counters, both never decrease (`crun_mono`), and a feature of x that reads 0 in the counter of x's label proves that x never updated, for any guard, batching, order, continuation and direct upward writes (`counter_zero_port`). On w itself the same test is unsound: a positive then a negative example on one feature both update and leave w = 0 (`hinge_weight_zero_unsound`, `perceptron_weight_zero_unsound`). Irreversibility is a choice of representation.

**Single pass.** In one epoch over a committed order, each example updates 0 or 1 times, whatever the guard (`single_pass_nodup`), the weights are a subset sum of the update vectors (`single_pass_weights`), and a forgery is a 0/1 subset relation: two sets S ∋ e and S′ ∌ e with equal sums of update vectors (`committed_forgery_subset`).

The check needs neither the data nor the order, no key and no proof system; after an honest unlearning in a committed order it concludes for 168 of 212 to 659 of 1,002 lessons (`natural/private_check.py`), and for every lesson with a tag port. It certifies that the lesson, as presented, was never written — not that the body is a retraining without it.

### 7. Threat model of the audit

The hardness above is about a forger who acts **after** training (a second preimage). A forger who **plans** the run looks for a collision ([`sgd-forgery/protocol/`](sgd-forgery/protocol/README.md); synthetic data, n = 300, s = 5, the band where the after-the-fact game is undecided; every forgery checked by exact replay).

| Order of presentation | Planned, data given (model B) | Planned, forger adds rows (model A) |
|---|---|---|
| **free** | a {−1, 0, 1} kernel vector through e, found by LLL or BKZ-20, whose halves can be ordered: 131 (k = 45), 198 (k = 60) and 105 (k = 75) of 300 examples deniable on demand on seed 1, 0 and 2 on the other two seeds at k = 75; 133–154 of 300 at k = 75 on each of 3 seeds with a steered prefix; these use repetitions (any-sequence) | – |
| **committed by the trainer** | genuine forgeries remain: up to 50 of 60 sampled examples (lower bounds) | 300 of 300 with 3 crafted rows |
| **public random, one draw after the data are committed** | 2 forgeries in 1.08 × 10⁸ updating draws at n = 300, falling steeply with n (bounds only beyond 300) | without exact duplicates, at most 1.6 × 10⁻⁴ per draw; every 3-row gadget dataset flagged by a 4-row relation test (1,440 of 1,440); 6-row gadgets pass it and forged 0 times in 7.2 × 10⁶ draws |

- **One draw only.** If the trainer can re-draw R times, success grows about as R·p.
- **Several epochs or repeated audits do not compound.** The rate stays flat or rises slightly: in 2,081 of 2,412 verified multi-epoch forgeries the two runs are already equal after epoch 1, and e, fitted, stays silent afterwards.
- **The relation test** (u_a + u_b = u_c + u_d among committed rows) gave 0 of 20 false positives per setting on honest synthetic data at n ≥ 300 with k ≥ n/5, many on small or dense data, and is untested on real data.
- **Protocol:** commit the data; ban exact duplicates; run the relation test; draw one order from public randomness revealed after the commitment; train one epoch; audit by replaying exactly the committed data without e. In one epoch a forgery is a 0/1 subset relation (`committed_forgery_subset`) and the audit is a replay, with no hardness assumption.

### 8. Down to kernel-R's native cell

| Bridge | Statement | Status |
|---|---|---|
| M1, batch lesson | from rest, a batch either fires (nothing written) or writes exactly one whole dose per port | Lean |
| M2, lesson system | spaced native lessons execute a discrete whole-dose system; dichotomy per device | Lean, ±0.3 % box and per device |
| M3, native gadget | cells with ≤ 3 ports and threshold ≤ 1 keep histories ↔ preimages for every circuit | Lean |
| M4, timing | the native network realises every lesson cell by cell (depth 5, worst slack 0.131) | Lean, b reset per lesson |
| M5, b across lessons | with the guard `oE` at 49/20, b changes nothing observable; key equivalence on the real device for lives of the honest shape | Lean, timing certificate proved for the lower cells, checked numerically for tree nodes and readouts |
| Interface | every presentation of lines ends at `post(f(x))` or fails the public check | Lean, discrete model |
| [Clocked interface](dichotomy/native-robustness/framed-interface/README.md) | one pulse per active line in a prescribed window, shared reference, two connected ports per cell | proposed timed construction through the outgoing lines, with checks |
| [Input-triggered interface](dichotomy/native-robustness/framed-interface/BURSTS.md) | one pulse per active line, burst width at most 0.29, starts at least 24 apart | internal reference for up to 8,192 lines, or any finite size with calibrated merge links and quadratic cell count |

**Fabrication model.** Each device has fixed parameters, drawn once inside the box and never changed by use. The law's centres (whole doses Δz = 0.6, Δb = 0.1, the silence guard, stop on success) do not depend on them, so fabrication mismatch carries no entropy. With design choices the bridges hold to ±7.76 % in simulation, competition survives to 5–10.8 % depending on the mechanism, and the Lean certificates cover ±0.3 %. Analog noise during a lesson is not modelled.

[`lean-native/`](lean-native/README.md) · [bridge map](lean-bridges/lean_map.md) · [`dichotomy/native-robustness/`](dichotomy/native-robustness/)

### The adversary

| Adversary | Capabilities | What holds against it |
|---|---|---|
| **full read, offline** | reads the public state and curriculum | NP-hardness and the one-way function equivalence concern efficient recovery. The certificate bounds concern specific proof systems. Exhaustive search is possible. |
| **planning trainer** (SGD audits) | chooses the run before training, possibly adds rows to the data | free or trainer-committed order: none; one public random order after data commitment, duplicates banned, relation test: measured rates in section 7, no proof |
| **limited read** | reads at most δ·n outputs, adaptively | zero advantage on every input bit for expanding wirings with a resilient predicate (paper) |
| **curriculum lessons** | drives a genuine device only through lessons of the curriculum, in honest-shape order | histories ↔ preimages on the real cell, with b carried (Lean, under the timing certificate) |
| **arbitrary lessons** | any set of lines, in any order, any number of times | discrete model only: behind the interface, every history ends at `post(f(x))` or fails the check |
| **physical control** | chooses timing, writes cells directly, probes analog residues or latency | no claim: write integrity is assumed, and firing latency leaks gains |

### Related work

- **Mikša and Nordström** give the polynomial-calculus degree method used in the [proof-complexity work](hardness/reslin-general/README.md). **Tao, Yang and Zang** (2026, preprint) study CIS graph recognition, related to the strong-clique criterion.
- For the group-product construction and the earlier block-local generator of **Barak, Brakerski, Komargodski and Kothari**, see [the quadratic tests paper](../papers/quadratic-tests/README.md) and §6 of the [host map](last-gate/HOST-MAP.md).
- **Thudi, Jia, Shumailov and Papernot** (USENIX Security 2022) define forging maps and feasibility, and show that *approximate* forgeries exist for minibatch SGD with large batches. Here forgeries are exact, and exact feasibility is NP-complete for every batch size.
- **Baluta, Nikolić, Jain, Aggarwal and Saxena** (CCS 2023) prove single SGD steps of deep networks exactly unforgeable in fixed point when there are more parameters than examples, and leave open whole traces, the regime with more examples than parameters, and the complexity of finding a forgery.
- **Kong, Roy Chowdhury and Chaudhuri** (AISec 2022) relate forgeability to membership inference; **Jia et al.** (IEEE S&P 2021) introduce proof-of-learning, and **Fang et al.** (2023) spoof it. Backdoor- or canary-based verification of unlearning (e.g. **Sommer et al.**, PETS 2022) is probabilistic; the zero-port check is exact for guarded learners.
- **Liu and Pass** (FOCS 2020) characterise one-way functions by time-bounded Kolmogorov complexity, and (CCC 2022, ECCC TR21-059) give an NP-complete problem, McKtP[ζ], whose average-case hardness is equivalent to one-way functions: the closest prior profile to history recovery.
- **Braun** (arXiv:2609.23015) proves an exponential DAG-like Res(⊕) lower bound for the bit pigeonhole principle, formalised in Lean 4; **Pang** (arXiv:2610.00837) gives the degree–size relation behind the exp(Ω(n)) Res(⊕) bound on random wirings; **Ahmed** formalised its Theorem 1.1 at p = 2, r = 1 in Lean 4 (resxor-degree-size, Apache-2.0, a pinned Lake dependency here); Braun's generic criterion (Thm 7.1, Lean code vendored in `lean/BraunPort/`, MIT) gives the unconditional exp(Ω(n)) bound on bounded-degree expanders. Both are 2026 preprints, not peer-reviewed.
- **Goldreich** (2000) proposes local one-way functions; **Impagliazzo and Naor** (1996) build one-way functions from subset sum; **Ajtai** (1996) and successors base SIS on worst-case lattice problems.
- Order independence for commuting actions: Mazurkiewicz traces and abelian networks such as chip-firing (Dhar 1990; Björner, Lovász and Shor 1991).

### Scope

- **Models.** The SGD theorems cover linear models with hinge or perceptron losses and binary features. Smooth losses, deep networks, Adam, constant-rate weight decay and Pegasos's projection step are not covered.
- **Recovery.** The omission problem can remain NP-complete even when an honest run is supplied. The average-case equivalence concerns the existence of hard families. Running times of the maps are argued on paper.
- **SIS.** The reduction is proved; the uniformity it would need was tested and fails.
- **Experiments.** n ≤ 600 synthetic (1,500 exploratory), up to 5,171 real messages, 15–24 examples per point; the audit threat model on synthetic data up to n = 1,200. Stronger attacks were not tried: BKZ with large blocks and pruning, representation techniques for subset sum.
- **Zero-port check.** It holds for records that never decrease (gains, or the split counters of signed SGD, not its weights), and certifies the lesson as presented.
- **Physical cell.** The native proofs concern kernel-R’s hybrid cell model. M5 requires histories of the honest shape and a timing certificate. The interface is proved in Lean in the discrete model. The [clocked construction](dichotomy/native-robustness/framed-interface/README.md) and its [input-triggered versions](dichotomy/native-robustness/framed-interface/BURSTS.md) require bounded input windows and stop at the driver outputs.

