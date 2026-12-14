> [!NOTE]
> **Archived manuscript.** This draft covers history recovery, proof complexity and the analog cell model.
> [Current research guide](../RESEARCH.md#training-histories) · [Proof status](../learning-manufacture/OVERVIEW.md) · [Project credits](../RESEARCH.md#credits)

# Order independence and history recovery in deterministic learning systems: circuit embeddings, proof complexity, and an analog cell model

**Nicolas Breuillaud**

Draft, December 2026.

---

## Abstract

We study the inverse problem of learning: given the final state of a learning system and the curriculum it was trained on, recover an order of lessons (a *history*) that a genuine run could have followed to reach that state. For every deterministic system, commutation on reachable states is equivalent to order independence for all lists of lessons from every reachable state. This structural property is distinct from computational hardness of history recovery. If the lessons of a curriculum commute on reachable states, every admissible order ends at the same state and every enumeration of the curriculum is a valid history, so nothing is hidden. A non-commuting pair at a reachable state is necessary for a secret past. Conversely, compositions of copies of a system, in which a lesson may depend on a bounded number of other copies, carry every Boolean circuit, with histories corresponding exactly to preimages, if and only if some lesson moves some reachable state. The compiler has linear size, and the dichotomy holds verbatim for systems with oracle access.

The hard side is established in three ways. In the worst case, recovering a history is NP-complete, and one guarded cell with threshold 1 and cap 1 already suffices: a state is reachable exactly when the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`). On average, hardness of history recovery is equivalent to the existence of one-way functions, in both directions and for every system with a moving lesson: Lean proves the exact embedding of every circuit, with explicit maps of linear size and counting inequalities that hold for every adversary, and the polynomial running time of these maps, on which the cryptographic equivalence rests, is argued on paper. Unconditionally, certificates that a public state has no lived history require exponential size in resolution, in tree-like Res(⊕) for 3-forcing predicates, and linear degree in polynomial calculus over every field for 2-stifled predicates; for DAG-like Res(⊕), exponential size follows on bounded-degree expanders by Braun's method and on almost all uniform random wirings by combining the PC degree bound with Ahmed's Lean formalisation of the relevant case of Pang's degree–size relation [Pan26, Ahm26]. The underlying preprints remain subject to peer review.

Through five bridges (M1–M5) we connect the discrete network to kernel-R's specified hybrid continuous-time analog cell model. The certified parameter box is ±0.3 %; the last bridge, with recovery carried across lessons, is conditional on a timing certificate and restricted to honest-shape histories. No fabricated device is reported. Simulation shows that the bridges survive ±7.76 % perturbations of all 41 constants of the cell by design, and that genuine competition survives 5–10.8 % depending on the mechanism. We propose MAJ5∘XOR₃ as the output predicate: it is 2-stifled, so the proof-complexity bounds apply, and 2-resilient, as required on the one-way side; the native gadget computes it. The combinatorial statements are checked in Lean 4 with only the standard axioms; running-time arguments (NP membership, polynomial-time reductions and maps) are standard and given on paper.

---

## 1. Introduction

A learning system that has finished training holds a state. Two questions about that state pull in opposite directions. The first is *prediction*: can the final state be computed from the curriculum before the run, without knowing in which order the lessons will arrive? The second is *tracing*: given the final state, can one recover an order of lessons that a genuine run could have followed? If the final state is predictable, it carries no information about the order, and the published curriculum itself is a valid history. If the past is to be untraceable, the order must leave a mark on the state, and that mark must be hard to read back.

This paper establishes two distinct structural characterisations. Commutation on reachable states characterises order independence for all curricula and reachable starting states. For a particular curriculum, non-commutation is necessary but not sufficient for multiple final states. Separately, a moving lesson suffices for exact circuit embeddings in guarded compositions of copies, even if the base system is order independent. In the guarded-network model, history recovery is NP-complete in the worst case; average-case hardness is equivalent to the existence of one-way functions under the stated efficiency assumptions. Non-reachability certificates in specified encodings have lower bounds in several proof systems.

The concrete model behind the work is the guarded learning law of kernel-R [KR]. A kernel-R cell writes only while it is silent (the *silence guard*), stops writing once it fires (*stop on success*), never decreases a gain (*forward only*), and writes in parameter-independent whole doses. Order matters exactly where pulsed lesson sets compete [KR]. kernel-R studies the predictable side: it computes a network's final memory before the run. The present work studies the other side.

A second reading motivates the cryptographic vocabulary. If a genuine device can be written only by learning (an assumption we call *write-integrity*), then producing a second device in the same state as a fully readable original means solving the inverse problem of learning. Unclonability under full read access then becomes a statement about computational hardness rather than about the substrate. We use the words *forging* for producing a history that reaches a given public state and *non-forgeability certificate* for a proof that none exists.

Each half of the dichotomy has known relatives. Order independence for commuting actions is a theme of trace theory and of abelian networks such as chip-firing [Dha90, BLS91]. Hardness of inverting local functions is the subject of Goldreich's candidate one-way functions [Gol00] and of their analysis [AIK06, AL16, AOW15, KMOW17]. Lower bounds for certificates that a string lies outside the image of a local generator are studied in proof complexity [ABRW04]. What is specific here is the combination: the two structural characterisations hold for every deterministic system; the discrete constructions are connected to a specified hybrid analog cell model; worst-case complexity, conditional average-case hardness and restricted proof complexity are treated separately; and the indicated formal statements are machine-checked.

### Contributions

Each item is tagged **[Lean]** (machine-checked, no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound`), **[Lean, assuming X]** (machine-checked from a named hypothesis X that is not proved), **[rigorous on paper]** (proof written, not formalised), or **[measured]** (simulation or exact computation, with sizes given). No running time is formalised: for each reduction, Lean proves its correctness, while its polynomial running time and membership in NP are standard and argued on paper.

1. **[Lean] The dichotomy for every deterministic system** (§3). Commuting lessons on reachable states are equivalent to order independence from every reachable state; under commutation every enumeration of the curriculum is a path to the final state; a secret past needs a non-commuting pair at a reachable state. Compositions of a system carry every Boolean circuit, with histories corresponding exactly to preimages, if and only if some lesson moves some reachable state (`owfComplete_iff_moves`). The compiler uses 2(n+G)+2m copies and 6-local enabling conditions (`compiler_size`). The dichotomy holds verbatim for oracle-augmented systems (`dichotomy_relativizes`).
2. **[Lean] NP-completeness with one cell: the reductions** (§4.1). On one guarded cell of threshold 1 and cap 1, a state is reachable iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`); exact cover by 3-sets reduces to the inverse problem by the identity map. A lived order is exactly a degeneracy order of the writers (`lived_iff`), and with 2-port lessons the order alone encodes Hamiltonian s–t path (`twoPort_lived_iff_hamPath`). Membership in NP and the polynomial running time of the reductions are standard, on paper.
3. **[Lean] Exact circuit embeddings; [rigorous on paper] one-way functions on average** (§4.2–4.3). For every circuit and every system with a moving lesson, an adversary that recovers histories yields an inverter and conversely, with explicit linear-size maps and counting inequalities for every adversary (`Embedding.transfer`, `Embedding.converse_transfer`, `circuit_transfer`, `converse_transfer`). The polynomial running time of the maps is argued on paper; with it, one-way functions exist iff history recovery is hard on average for some samplable ensemble.
4. **[Lean] Down to the native cell** (§5). M1: a native cell responds to a simultaneous batch either by one FIRE with nothing written or by exactly one whole dose per pulsed port (`native_batch_step`). M2: spaced native lessons execute a discrete whole-dose system, for every device of the ±0.3 % box and per device with a 1/8000 margin, and the dichotomy holds for it (`native_dichotomy`, `box_realises_nominal`). M3: a gadget made only of cells with at most 3 ports and threshold at most 1 keeps the key–preimage correspondence for every circuit. M4: the native network realises every gadget lesson cell by cell, so lived histories correspond to preimages for every device in the box (`native_keys_iff_preimage`), with the recovery variable b reset per lesson. M5: **[Lean, assuming a network timing certificate]** the same with b carried across lessons, for lives of the honest shape (`native_keys_iff_preimage_star`, `native_keys_iff_preimage_device`, `netCertB_sound`).
5. **[measured] Tolerance boxes** (§5.7). With all 41 constants of the cell perturbed independently, the bridges hold up to ±7.76 % with design choices; competition survives up to 5.01–10.82 % depending on the mechanism.
6. **[Lean] Unconditional lower bounds against proof systems** (§6). Resolution: size exp(Ω(n)) for almost all wirings (`hardness_exp_linear`). Tree-like Res(⊕): size 2^Ω(n) for 3-forcing predicates (`treeResLin_exp_linear_maj5`). Polynomial calculus: degree Ω(n) over every field for 2-stifled predicates (`pc_hardness_random`), through a formalisation of the Mikša–Nordström criterion. DAG-like Res(⊕): **[Lean]** size exp(Ω(n)) on bounded-degree expanders and exp(Ω(n/(log¹⁰n·(log log n)²))) for almost all wirings, by Braun's method (`resLin_braun_expanding_lin`, `resLin_braun_random_lin`, `resLin_ext_braun_expanding_lin`, `resLin_ext_braun_random_lin`); **[Lean]** exp(Ω(n)) for almost all wirings, without the polylog loss, by combining our PC-degree bound with Attia Ahmed's machine-checked proof of Pang's degree–size relation [Pan26, Ahm26] (`resLin_hardness_random_unconditional`, `resLin_ext_random_unconditional`).
7. **[Lean] and [measured] The predicate MAJ5∘XOR₃** (§7). The native gadget computes it through an extended constraint system (`mx_keys_iff_preimage`, 2n + 964m cells); it is 2-stifled for every block size (`stifled2_majXor`) and carries the PC degree bound to the learner's own encoding (`ext_pc_degree_char2`). Measured attacks scale far worse than on x₀⊕x₁⊕x₂⊕x₃x₄, its noisy-quadratic structure gives no attack at linear stretch, and block size r = 2 is broken in polynomial time.
8. **[measured] Concrete hardness** (§8): degree-3 algebra inverts small instances only; parity-aware solvers and guess-and-determine are exponential, with exponents that must be used for concrete parameters.
9. **[Lean], [rigorous on paper] and [measured] Natural learners** (§9). For a random curriculum and a greedy learner, valid secrets are exactly the exact covers of the written set (`secret_iff_cover`); uniqueness and isolation thresholds are proved on paper for the planted model; plurality above the threshold is a conjecture supported by measurement.
10. **Negative results** (§10). We record the ideas that failed, with the reason.

We do not claim new cryptography: any one-way function already yields identification and signatures [Lam79]. The contribution is an exact, machine-checked bridge between a physical learning law and the standard objects of cryptography and proof complexity.

### Organisation

Section 2 fixes the three models: abstract deterministic systems, the guarded network, and the native cell. Section 3 proves the dichotomy for every system and for oracle-augmented systems. Section 4 establishes the hard side on the guarded network. Section 5 carries the key equivalence down to the native cell, bridge by bridge, and reports tolerance boxes. Section 6 gives the unconditional lower bounds against proof systems, and Section 7 the predicate that serves both the proof bounds and the one-way side. Section 8 collects measurements that bear on concrete parameters, Section 9 treats natural, undesigned learners, and Sections 10–11 list limitations, abandoned ideas and open problems.

### Related work

- *Commutation and order independence.* The permutation lemma for commuting actions is folklore; trace theory (Cartier–Foata, Mazurkiewicz) and the abelian property of chip-firing and sandpiles [Dha90, BLS91] are the closest relatives of Theorem 3.1. kernel-R [KR] proves the guarded-network instance with an explicit formula.
- *Local one-way functions.* Goldreich proposed local functions with expanding wiring as one-way candidates [Gol00]; Applebaum, Ishai and Kushilevitz compiled one-way functions in ⊕L/poly into NC⁰ [AIK06]; algebraic attacks [AL16] and refutation algorithms with matching sum-of-squares lower bounds [AOW15, KMOW17] delimit the parameters, which is why resilience matters in §7.
- *Proof complexity of generators.* Lower bounds for proofs that a string lies outside the image of a local generator go back to Alekhnovich, Ben-Sasson, Razborov and Wigderson [ABRW04]. We use the Ben-Sasson–Wigderson width method [BSW01], the Alekhnovich–Razborov and Mikša–Nordström degree method [AR03, MN15], Res(⊕) as introduced by Itsykson and Sokolov [IS20], and Pang's degree–size relation [Pan26], machine-checked in Lean by Ahmed [Ahm26] at p = 2, r = 1. Braun [Bra26] gives an exponential DAG-like Res(⊕) lower bound for the bit pigeonhole principle, formalised in Lean 4. Both are 2026 preprints, not peer-reviewed.
- *One-way functions from NP-complete problems.* Liu and Pass characterise one-way functions by the average-case hardness of time-bounded Kolmogorov complexity [LP20], and exhibit an NP-complete problem, McKtP[ζ], whose average-case hardness is equivalent to the existence of one-way functions [LP22]. This is the closest prior profile to history recovery, which is NP-complete in the worst case (§4.1) and whose average-case hardness is equivalent to one-way functions (§4.3).
- *Hardware.* Physical unclonable functions and tamper-proof tokens [GISVW10] rest on physical randomness or stateful hardware. We found no prior treatment of computational hardness of manufacture through a learning write channel; the search was not exhaustive.

---

## 2. Models

### 2.1 Deterministic learning systems

A *system* (`General.System σ α`) is a step function `step : σ → α → σ` and an initial state `init : σ`. Elements of α are *lessons*; a *history* is a list of lessons and `run h` folds `step` over h from `init`. A state s is *reachable* with lessons from A (`Reach A s`) if some finite list over A, repetitions allowed, leads to it.

- A *curriculum* K is a multiset of lessons. A history is *admissible* for K if it enumerates K.
- K is *predictable* if all admissible histories end at the same state.
- `Paths K s` is the set of admissible histories that end at s.
- Lessons of A *commute on reachable states* (`CommuteOn A`) if `step (step s a) b = step (step s b) a` for every reachable s and all a, b ∈ A.
- A lesson a *moves* a state s if `step s a ≠ s`. A system is *frozen* if no lesson moves any reachable state.

A *composition* (`Universal.Wiring`) runs copies of a base system side by side. A composite lesson presents one base lesson to one copy, but only when an enabling condition holds; otherwise it is a no-op. The enabling condition may read only a bounded set of copies (`Wiring.Local k`). In the compiler of §3.2 a condition reads one bit per copy: whether that copy still equals its prepared state.

An *embedding* of a circuit C into a system (`Universal.Embedding`) consists of a public-state map `pub`, a decoder `dec` with `dec (pub y) = y`, an encoder `enc` sending an input x to an admissible history that ends at `pub (C x)`, and an extractor `ex` with `ex (enc x) = x`, such that every admissible history ending at `pub y` is mapped by `ex` to a preimage of y. A system is *circuit-complete* (`CircuitComplete`; `OWFComplete` is its historical name, kept as an alias) if every circuit embeds into some 6-local composition of copies prepared at a reachable state. The definition imposes no running-time condition on `enc`, `dec`, `ex` and `pub`: circuit-completeness says that every circuit embeds, with histories corresponding exactly to preimages and both counting inequalities, and nothing more. The maps built in §3.2 are explicit and of linear size (`compiler_size`); their polynomial running time, hence the equivalence with one-way functions in the cryptographic sense, is argued on paper, not proved in Lean.

### 2.2 The guarded network

The idealised guarded network `OrderNecessity.Net` [KR] is a DAG of cells. Each port carries an integer gain in [0, C], where C is a uniform cap; each cell has an integer threshold θ. A lesson is a set of external lines; pulses propagate along the DAG within the lesson.

- A cell *fires* iff the sum of its pulsed gains is at least θ.
- A pulsed cell that stays silent adds one whole dose to each pulsed port, up to the cap.
- A firing cell writes nothing.

*Competition* (`Net.Competition`) at a cell means that two pulsed sets that occur in the curriculum overlap without being equal. kernel-R proves that without competition the final state is an explicit formula of the curriculum (`final_eq_formula`) [KR]. With threshold 1 and cap 1, a lesson on a single cell writes iff all its ports are still 0, and then sets them all to 1; living a curriculum is then the greedy disjoint-packing algorithm.

### 2.3 The native cell

The physical object is the native R cell of kernel-R, specified in `model/CELL.md` [KR]. It is a three-input hybrid cell with continuous dynamics and discrete modes.

- **State.** A main charge q; three auxiliary charges m_i and three log-gains z_i (gains g_i = e^{z_i}); a recovery variable b; an energy reserve E; a main mode in {READY, FAST, SLOW} and an auxiliary mode per port in {READY, MARK, SILENT, ERROR}.
- **Firing.** In READY, q′ = κ(r − q) + Σ_i g_i p_i(t), where p_i are canonical pulses a·e^{−a(t−t₀)} on a unit interval, a = ln 4. At the first upward crossing of q_fire the cell emits a pulse, enters FAST and then SLOW, where q′ = −b·q until q reaches q_reopen. The recovery variable b therefore sets the length of the refractory period.
- **The guard.** Each port's auxiliary goes through MARK, SILENT and ERROR after its pulse. The gain moves only during ERROR and only while the main unit is READY: z_i′ = 8·v_e,i·1[READY]·1[z_i < ln C_i]. A cell that has fired is protected and learns nothing from that lesson; a cell that stays silent completes a whole ERROR section.
- **Whole doses.** A complete ERROR section adds Δz = 8(m_error − m_ready), independently of the rate constants; the nominal dose is 0.6, so one dose multiplies a gain by e^{0.6} ≈ 1.82. A complete MARK section under protection adds Δb = (m_mark − m_silent)/2 = 0.1. Both actuations are monotone and projected onto their caps (ln C_i for z, 1.1 for b).
- **Energy.** E′ = 10(100 − E) − W with non-negative work W; under the bounds checked in each proof, E stays in [50, 100] and the actuation gates stay open.

The cell has 41 constants: fixed law constants, charge thresholds and five per-port parameters. Fabrication boxes perturb them by a relative half-width (±0.3 % and ±10 % in kernel-R's theorems). Two features of this cell matter below. First, whole doses make every write parameter-independent, so fabrication mismatch carries no information about the history. Second, a native cell has three ports, its firing score is exponential in the dose counts, and e^{dose} < 2; these facts force the redesign of the gadget in §5.3.

### 2.4 Threat model and the seal

In the cryptographic reading, the attacker may read the full state of a genuine device. A genuine copy can be produced only by living a history on a genuine body; this *write-integrity* assumption is a hardware assumption, and we do not claim that it follows from physics (§10). Under it, cloning means producing a lived history that reaches a public state. Whether a history is admissible is enforced by an interface; §10.1 records what is and is not known about removing a trusted arbiter for that interface.

### 2.5 Fabrication model

Each device carries fixed parameters, drawn once at fabrication inside a tolerance box and never changed by use. The Lean bridges cover the ±0.3 % box on the constants of `CELL.md`; event-exact simulation extends the bridges to ±7.76 % by design (§5.7). The law's centres — whole doses Δz = 0.6 and Δb = 0.1, the silence guard, stop on success — do not depend on these parameters, so fabrication mismatch carries no entropy (§10.2). Firing and timing margins are certified per lesson: a uniform fire margin of 2.79 % at ±0.3 %, and a worst timing slack of 0.131 at depth 5 (M4). Analog noise during a lesson, and drift of parameters over the device's life, are not modelled.

---

## 3. Order independence and circuit-completeness

### 3.1 The structural half

**Theorem 3.1** [Lean, `General.lean`]. For every system and every set of lessons A:

1. `commuteOn_iff_orderFree`: A commutes on reachable states iff, from every reachable state, any two permutations of a list over A lead to the same state.
2. `predictable_of_commuteOn` and `published_order_is_path`: if the lessons of K commute on reachable states, K is predictable, and every admissible history, including the published listing of K, is a path to the final state.
3. `secret_needs_noncommuting`: if two admissible histories of K end at different states, there are a reachable state s and distinct lessons a, b of K with `step (step s a) b ≠ step (step s b) a`.

The three notions involved are distinct. Predictability does not imply commutation (`predictable_not_commuteOn`: an explicit system where differences cancel later), and on the guarded network competition does not imply non-commutation (`competition_not_noncommuting`). The bridge `commuteOn_of_noCompetition` shows that a guarded network without competition commutes on reachable states, which gives a second, independent proof of kernel-R's `order_trace_needs_competition`.

*Per curriculum, the line is one final versus several.* Item 3 is one direction only. On one guarded cell (threshold 1, cap 1) the curriculum {12, 34, 13, 24} has competing lessons and still a single final, so per curriculum the exact dividing line is whether all admissible orders end at the same state; competition is necessary for a second final, not sufficient. kernel-R's room condition (`TieRoom` in `dated_network_memory`: every read keeps its side of the threshold after any other eligible write) gives a sufficient local test: room implies that the lessons commute, hence a single final [proved on paper; checked on 12 000 random curricula with threshold ≤ 3 and cap ≤ 2]. At threshold 1 room coincides with the absence of competition; from threshold 2 on it can hold with competition (e.g. {01, 12}), so kernel-R's predictions extend to curricula that compete. For a fixed threshold t, room is decided in polynomial time, since a violation appears within t − 1 steps [checked].

The abstract core is folklore: the permutation lemma for commuting actions, Mazurkiewicz traces, and the abelian property of chip-firing [Dha90, BLS91]. The restriction to reachable states, the bridge to the guarded network and the two separating counterexamples are specific to this work.

### 3.2 The hard half, exactly characterised

**Theorem 3.2** [Lean, `Universal.lean`]. For every system T:

  `owfComplete_iff_moves : OWFComplete T ↔ ∃ s, T.Reach univ s ∧ ∃ a, T.step s a ≠ s`.

*Construction.* Given a lesson a that moves a reachable state s, `circuitEmbedding` uses each copy of T as a write-once flag (prepared at s, written by a). Each wire of the circuit is carried on two rails; the value of a wire is the rail written *first*. A rail of a gate wire may be written only when both input wires are readable and the gate equation holds; second rails may be written once the first rail is. The public state of y has every wire rail written and the output rail (j, y_j) written. Once both rails of a wire are written, the state no longer shows which came first: the input lives only in the order of the writes. No erasing primitive is required of the base system.

*Necessity.* In a frozen system every composite stays at its initial state, so only constant circuits embed (`not_owfComplete_of_frozen`).

*Races.* A race (the first of two lessons decides a bit that is kept forever) suffices (`owfComplete_of_race`) but is not necessary: a one-lesson counter has no race and is circuit-complete (`counter_no_race_but_owfComplete`). The non-commuting pair that Theorem 3.1 requires is created by the enabling conditions of the composite (`Embedding.not_commuteOn`).

**Theorem 3.3** [Lean, `Oracle.lean`, `compiler_size`]. For a circuit with n inputs, G gates and m outputs, the compiled composition has 2(n+G)+2m copies and as many composite lessons; every enabling condition reads at most 6 copies, so the total wiring is at most 6·(2(n+G)+2m); every admissible history, in particular the honest encoding, has exactly 2(n+G)+2m lessons.

**Theorem 3.4** [Lean, `dichotomy_all_systems`]. For every system T and curriculum K: (A) commutation on reachable states gives predictability and makes every admissible history a path; (B) a race gives circuit-completeness, with, for every circuit, a 6-local embedding satisfying both counting inequalities, the exact correspondence between histories and preimages, and non-commutation of the composite; (C) a frozen system is not circuit-complete. `dichotomy_net` instantiates (A) and (B) for one guarded cell (`netRace`).

*Scope.* The two sides are stated for different objects: (A) concerns a curriculum on the system itself, while (B) concerns compositions of copies. A system such as the counter commutes with itself and is predictable alone, yet its compositions are circuit-complete. The precise content is therefore: competition among the lessons actually presented is necessary for a secret past, and the ability to create competition by bounded composition is equivalent to embedding every circuit exactly; with the polynomial running time of the maps (on paper), it is equivalent to carrying every one-way function. Not formalised: a guarded setup phase from `init` when the prepared state differs from it, and the statement that a composite of network copies is a single `Net` (the single-network embedding is `goldEmbedding`, §4.3).

### 3.3 Systems with oracle access

**Theorem 3.5** [Lean, `Oracle.lean`]. Let the step of a system query an arbitrary oracle O : {0,1}* → {0,1}, adaptively and any number of times. For every such system and every O, `owfComplete_iff_moves`, `dichotomy_all_systems`, `secret_needs_noncommuting` and the uniqueness of finals under commutation hold verbatim (`dichotomy_relativizes`; the one-query form is `dichotomy_relativizes_oneQuery`). The guarded-network theorem `prediction_excludes_secret` holds with the Goldreich predicate given as an oracle (`prediction_excludes_secret_rel`). An oracle can decide on which side a system falls (`flip_side_depends_on_oracle`) but never breaks the dichotomy.

*Scope.* The content is combinatorial: the dichotomy and the circuit embeddings hold for oracle-augmented systems, because the proofs never inspect how a step is computed. No statement involves running time or a complexity class, so the theorem carries no Baker–Gill–Solovay-type consequence [BGS75] and places no constraint on separations of complexity classes.

---

## 4. The hard side

### 4.1 Worst case: NP-completeness with one cell

**Theorem 4.1** [Lean, `HardHalf.lean`, `oneCell_lived_iff_exactCover`]. On the guarded network with one cell of threshold 1 and cap 1 and one port per line, take a curriculum of non-empty lessons inside a port set U. The state "all ports of U written" is reachable iff the curriculum contains an exact cover of U.

The proof shows that one network step is the guarded greedy update (`oneCell_step`) and reuses the corresponding statement for the greedy learner (`lived_iff_exactCover`). Exact cover by 3-sets is NP-complete [Kar72], and the reduction to the inverse problem is the identity map. Membership in NP is immediate, since a history of the curriculum is checked by running it. Lean proves the equivalence; these two running-time facts are standard and argued on paper. Through the native gadget of §5.3, the same worst-case hardness holds for networks of native cells.

**Theorem 4.1′** [Lean, `OrderDegeneracy.lean`, `OrderHamilton.lean`, `Deniability.lean`]. In the standalone dose-1 guarded model with threshold t ≤ cap C, a writer set and a state are produced by some order of the curriculum iff the writers are non-empty curriculum lessons whose counts give the state, every non-writer is blocked, and the co-port multigraph of the writers is (t−1)-degenerate (`lived_iff`). With 2-port lessons, t = 2 and C ≥ 2, the state "1 at s and t, 2 elsewhere" has a lived past iff the curriculum graph has a Hamiltonian s–t path (`twoPort_lived_iff_hamPath`): the order alone creates hardness, while the per-port constraint is a degree factor, in P. At t = 1, adding the witness lesson W to a curriculum inside W, W is deniable iff the rest contains an exact cover of W (`deniable_witness_iff_exactCover`), so deciding deniability is NP-complete even when an honest history is given. As for Theorem 4.1, Lean proves the reductions; NP membership (a writer set is checked by greedy peeling, whose correctness is `peel_exact`) is argued on paper.

### 4.2 Average case: the Goldreich equivalence

Fix n inputs, m outputs, a wiring S : [m] → [n]⁵ and predicates P_j : {0,1}⁵ → {0,1}. Goldreich's function [Gol00] is f(x)_j = P_j(x_{S_j}). The original gadget (`OrderGoldreich`, cap 1) has 2n + 35m cells:

| Cells | Threshold | Role |
|---|---|---|
| race R_{i,v}, two per input | 1 | one port on a_i (v = 1) or b_i (v = 0), one on c_i |
| minterm M_{j,y}, 32 per output | 5 | fed by R_{S_j(k), y_k} |
| merge Z_{j,v}, two per output | 0 | collects the minterms with P_j(y) = v |
| readout O_j | 1 | records P_j |

Per input i there are three lines a_i, b_i, c_i; lessons A_i = {a_i, c_i} and B_i = {b_i, c_i} compete on c_i, so the first one lived sets x_i and stop-on-success locks the other. Minterm cells are trained by second presentations, a read lesson E fires the minterm of x restricted to S_j, and a readout records P_j. A history is admissible if E comes only after every pair has been presented twice; `xOf h` is the race-determined input, and the honest life of x presents each pair twice with letter x_i, then E.

**Theorem 4.2** [Lean, `OrderGoldreich.lean`, `OrderGoldreichL.lean`, `GoldKey.lean`]. For every n, m, S and P (one predicate per output in `OrderGoldreichL`), with IsKey(y, h) ⇔ h admissible, E ∈ h and final h = post y:

| Theorem | Statement |
|---|---|
| `soundness` | every admissible history containing E ends at post(f(xOf h)) |
| `final_hiding` | two such histories end at the same state iff they have the same f(xOf h) |
| `key_gives_preimage` | IsKey(y, h) ⇒ f(xOf h) = y |
| `preimage_gives_key` | f(x) = y ⇒ IsKey(y, honest x) |
| `public_key_inj` | post y = post y′ ⇔ y = y′ |
| `honest_length` | \|honest x\| = 2n + 1 |

**Tightness** [Lean, counting forms; rigorous on paper, running time]. Key generation samples x, lives `honest x` and publishes post(f(x)). An adversary that finds a key composes with `xOf` (one pass) into an inverter of f that succeeds on at least the same set of inputs, and an inverter composes with `honest` (linear) into a key finder that succeeds on at least the same set of inputs; there is no loss and only additive linear overhead in either direction. The counting forms of both directions are in Lean (`circuit_transfer`, `converse_transfer`); only the running-time accounting is on paper. By `final_hiding`, the public state reveals exactly f(x) and nothing else about the history.

*The guarded network has competition* (`goldNet_competition`), and `prediction_excludes_secret` in `Headline.lean` states the guarded-network form of the dichotomy: without competition every final is reached by a round-robin history built from K alone (`no_secret_without_competition`), while the Goldreich network separates histories with different f-values.

### 4.3 The universal compiler and the characterisation of one-way functions

`HardHalf.lean` compiles a fan-in-2 circuit C into a check function: one 3-local output per gate checking its equation, and one output per circuit output reading the output wire (`chkS`, `chkP`). A wire vector that satisfies every gate equation is the honest vector of its inputs (`wire_of_consistent`), so any key for `pub y` yields, from its race bits, a preimage of y (`circuit_key_inverts`).

**Theorem 4.3** [Lean, counting inequalities; rigorous on paper, polynomial-time bookkeeping]. The following are equivalent: (a) one-way functions exist; (b) some polynomial-time samplable ensemble of guarded-network instances (network, public state, honest key distribution) has history recovery hard on average; (c) the explicit circuit-learner ensemble of a polynomial-size circuit family is hard on average. The directions are `circuit_transfer` for (a)⇒(c), trivial for (c)⇒(b), and `converse_transfer` for (b)⇒(a), since the public map is efficiently computable.

The abstract version holds for every system with a moving lesson: `Embedding.transfer` and `Embedding.converse_transfer` give, for every adversary A and every inverter I, the inequalities #{x : A breaks the key of x} ≤ #{x : ex∘A inverts C at C(x)} and #{x : I inverts C} ≤ #{x : enc∘I∘dec breaks the key}. `goldEmbedding` shows that a single guarded network embeds every circuit with at least 2 wires. Network size is 2(n+G) + 35(G+m) cells in the original gadget.

*On the reach of the result.* The circuit compiler handles every one-way function with no further assumption, given the polynomial running time of its maps, argued on paper. The narrower statement for Goldreich's wiring with uniform inputs needs Applebaum–Ishai–Kushilevitz [AIK06], which applies to one-way functions computable in ⊕L/poly (including factoring, discrete logarithm and LWE candidates), not to every one-way function. The existence of one-way functions is not proved here; Theorem 4.3 identifies the average-case hard side with that standard assumption, exactly.

---

## 5. Realisation in the native cell model

The theorems of §3–4 live on the idealised network. kernel-R's native cell differs in every respect that matters: continuous time, an exponential firing score, three ports per cell, latencies, and a recovery variable that drifts. A map of both Lean developments (`lean-bridges/lean_map.md`) found no chain from the native cell to the cryptographic theorems and listed the missing bridges. We closed five of them. The native files import kernel-R's native semantics and compile inside its native package.

| Bridge | Statement | Status |
|---|---|---|
| M1, batch lesson | from rest, a batch either fires (nothing written) or writes exactly one whole dose per pulsed port | [Lean] |
| M2, lesson system | spaced native lessons execute a discrete whole-dose system; dichotomy for it | [Lean], ±0.3 % box and per device |
| M3, native gadget | cells with ≤ 3 ports and θ ≤ 1 keep histories ↔ preimages for every circuit | [Lean] |
| M2 on the gadget | every cell matches the native cell along admissible histories | [Lean] |
| M4, timing | the native network realises every lesson cell by cell (depth 5, worst slack 0.131) | [Lean], b reset per lesson |
| M5, b across lessons | b rises only in skewed FIRE batches; with the guard at 49/20 it changes nothing observable | [Lean, assuming a timing certificate], honest-shape lives |

### 5.1 M1: the batch lesson

**Theorem 5.1** [Lean, `NativeBatchClip.lean`, `native_batch_step`; uniqueness `native_batch_step_unique`]. Take a 3-port native cell at rest, fabrication parameters in the ±0.3 % or ±10 % box, ERROR entry threshold in [0.07, 0.08], FIRE level in [0.95, 1.05], b ∈ [0.07, 0.10], and a duplicate-free batch S of ports delivered simultaneously, with the next delivery at least 24 time units later. The execution reaches rest with b unchanged, and exactly one of the following holds: the cell fires exactly once and no gain changes; or the cell does not fire, every port p ∈ S ends at min(z_p + dose, ln C_p), and the other ports are unchanged. Every complete execution has the same end state and firing date.

The proof establishes that firing is monotone in the summed drive Σ_{p∈S} e^{z_p}, that no MARK section is active at the firing instant (so a fire writes no b), that overlapping ERROR sections on up to three ports each deposit exactly one dose, and that a write stops exactly at the cap.

### 5.2 M2: the native cell realises a discrete lesson system

**Theorem 5.2** [Lean, `NativeLesson*.lean`]. A native schedule of lessons spaced by at least 24 time units executes, step for step, the discrete system in which the state is the per-port dose count k (clipped at certified cap counts) and a lesson S fires iff Σ_{p∈S} e^{min(z0_p + k_p·d, ln C_p)} reaches the firing level, and otherwise adds one dose to each port of S (`native_lesson_step`, `native_lesson_run`). This system is a `General.System`; without competition every spaced native enumeration ends at an explicit formula (`native_final_formula`), and a moving lesson makes it OWF-complete (`native_owfComplete`); `native_dichotomy` combines the two.

- **Per box.** Every device in the ±0.3 % box fires exactly where the nominal design does (`t2BoxMargin`, a certified rational interval check over 1152 cases run by `decide +kernel`), so every such device realises the same discrete system (`box_realises_nominal`, `nominal_dichotomy`).
- **Per device.** Any device whose reachable scores clear its own firing level with relative margin 1/8000 realises its own discrete system and satisfies the dichotomy (`device_realises_own_system`, `device_dichotomy`). At rest the native fire decision lies in a window of relative width about 1.2·10⁻⁴, which the margin decides.
- **Agreement with `Net`.** For threshold 1 with cap 1 at fan-in at most 3, and for threshold-0 cells, the native system and a one-cell `Net` have the same runs (`agree`, `nativeRace`).
- **A limit.** A port that reaches its cap in one dose always fires (`one_dose_cap_fires`), so cap-1 cells with θ ≥ 2 have no native counterpart. The original gadget's 5-port minterms with θ = 5 are therefore not realisable.

### 5.3 M3: a gadget made only of native cells

With θ ≤ 1 a cell fires iff some pulsed port is at its threshold, so within one lesson every cell computes an OR, and no AND is available by firing. The only non-monotone operation is the write: a pulsed port of a silent cell gains a dose. The native gadget (`NativeGold.net`) therefore computes AND by *inhibiting a write*. For each output j and each 5-bit word y, a detector D(j, y) has a data port and an inhibitor port; the inhibitor is driven by an OR of the literals that disagree with y. In the read lesson E only the detector of y = x∘S_j stays silent and writes its data port. A second read lesson R carries the written minterm through binary OR trees to a readout, and erases it; a lesson F erases x from the race cells. The public state post y has every learning port at 1 except the losing readout port of each output.

The lessons are `pair i v` = {lit(i, v), c_i, e}, E = {all a_i, b_i, d, e, w}, R = {d} and F = {w, e}. The interface admits E only after every pair has been presented twice, and R and F only after some E; a key for post y is an admissible history that contains R and F and ends at post y. The honest life presents each pair twice with letter x_i, then E, R, F. The readout's guard port oE is filled by the very first lesson and holds the readout silent until R.

**Theorem 5.3** [Lean, `NativeCells.lean`, `NativeGadget.lean`]. For arbitrary per-output predicates and arbitrary wiring (no hypothesis on S), the native gadget satisfies `soundness`, `final_hiding`, `keys_iff_preimage` and `key_iff_sat`; the last states that a lived key exists iff the same constraint system `HardHalf.goldCSP` as in the original gadget is satisfiable, so every lower bound of §6 applies verbatim. The circuit compiler, both counting inequalities and a `Universal.Embedding` carry over (`circuit_transfer`, `converse_transfer`, `goldEmbedding`). Every cell has at most 3 ports and θ ∈ {0, 1} with cap 1 (`nativeCells`). Size: 2n + 159m cells (`size_bound`), keys of length 2n + 3; logic depth 2 in E and 5 in R. `Net.step_eq_cell` decomposes one network lesson cell by cell into one-cell `Net`s coupled only through their pulsed sets.

**Two findings.** (i) The original two-port race cell has no native counterpart even on reachable states: it would need one dose to at least double a gain, but e^{dose} ≈ 1.82 < 2. The native race cell has a third port, and no lesson pulses its literal port alone. (ii) Detector and readout cells are realisable only on reachable states, so M2's matching condition must be stated on an invariant set.

### 5.4 M2 on the gadget

**Theorem 5.4** [Lean, `NativeLessonOn.lean`, `GadgetTable.lean`, `NativeCellDesigns.lean`, `NativeGadgetM2.lean`]. Along admissible histories, every cell of the native gadget behaves as its `Net` counterpart (`gadget_M2CellMatchOn`). The per-cell tables of (state, pulsed set) pairs are proved (`race_table`, `det_table`, `read_table`), and native parameters per cell type are certified over the ±0.3 % box by interval checks with slack 8–25 %. The unrestricted matching statement, which also covers states reached by non-admissible orders, is false for native cells (`gadgetCells_not_M2CellMatch`); the restricted form is what the key equivalence uses (`native_keys_iff_preimage_M4On`).

### 5.5 M4: timing between cells

In the native cell, firing latency (about 0.057 to 1.0 time units, decreasing in the drive) replaces the synchronous propagation of `Net`. M4 asks that every upstream FIRE counted by `Net` reach its target cell inside the coincidence window and that no other pulse do.

**Theorem 5.5** [Lean, `lean-native/M4/`]. `phys_eq_of_cells` composes the native execution of one lesson of any `Net` cell by cell, through kernel-R's acyclic-network lemma. Seven rational latency certificates and per-layer timing certificates give FIRE windows for every cell type and lesson; in the read lesson, at depth 5, the root fires in [1.833, 2.441] and the readout in [1.96, 2.922], with worst slack 0.131. The single-cell statement for FIRE batches whose pulses arrive on several dates, `SkewedFireStep`, is proved (`skewedFireStep`, with a minimal arrival lead of 1/20; all certificates use leads ≥ 0.055). The FIRE windows, relative to the lesson date, are:

| Cell | Window, pair lessons, E and F | Window, read lesson R |
|---|---|---|
| race | (0, 1] | — |
| first OR layer | [0.075, 1.224] | — |
| second OR layer | [0.15, 1.448] | — |
| detector D | [0.341, 1.929] | [1.303, 1.321] |
| readout O | [0.807, 1.161] | [1.96, 2.922] |

Every arrival lies in [0, 5] and every activity ends long before the next lesson at 30 time units. Hence `gadget_M4CoincidenceOn` and **`native_keys_iff_preimage`**: for every device in the ±0.3 % box, lived histories of the native network correspond exactly to preimages.

*Design change.* The physical OR cells use birth gains 39/10 with cap count 1; with gains 2 the depth-5 tree spreads too much and the readout fails when one read lesson follows another. `fire_match` and `step_match` show that the `Net` model is unchanged.

*Interface caveat.* M4's native execution restarts every lesson from a canonical rest state with b = 2/25. The real device carries b from one lesson to the next.

### 5.6 M5: the recovery variable carried across lessons

**What happens to b.** b only rises, by exactly 1/10 per whole MARK section under protection, capped at 11/10, and only in FIRE batches whose pulses arrive on several dates; the earliest pulse's own MARK section is never protected (`bU_le_card`). Race cells keep b = 2/25 for their whole life.

**The guard timing, not b.** An earlier reading attributed M4's failure under carried b to the drift of b itself. The cause is the timing of the readout's guard port oE. With the guard arriving at 7/10, the readout fires at about 1.15 and the two tree roots arrive 0.78–0.90 later in every tree-active lesson; each such lesson adds two protected MARK sections at the readout, and from b ≈ 0.65 a root's ERROR outlasts the shortened refractory period and writes a wrong port. With the guard at 49/20 the roots arrive before the FIRE whatever b is; everywhere else late pulses stay within 0.30 of the FIRE, so b up to its cap changes nothing observable. The bounded interface proposed under the earlier reading is not needed by the device: its flagged failures were extra doses on oE, a port already at its `Net` cap.

**Theorem 5.6** [Lean, assuming a network timing certificate; `lean-native/M5/`]. `skewedFireStepCarried` proves the skewed FIRE step at any carried b ∈ [0.07, 1.1]; `sameDateStepWide` and `skewedFireStepBand_at` extend the same-date and banded steps; an invariant tracks b along every life. Then:

- `native_keys_iff_preimage_star`: with b carried and never reset, and assuming the per-predicate network timing hypothesis `CarriedTimingStar`, lived histories correspond exactly to preimages for lives of the *honest shape* (each pair at most twice; E, R and F at most once).
- `netCertB_sound`: a decidable network certificate `NetCertB`, with a recovery budget tracked along the life, implies the timing hypothesis; nothing is assumed about the actual value of b. `native_keys_iff_preimage_device` and `native_keys_iff_preimage_bounded` give the key equivalence for every device in the box, assuming `NetCertB` on the histories considered.
- 1944 local certificates for the x₀⊕x₁⊕x₂⊕x₃x₄ and MAJ5 per-output predicates are checked in Lean (`CertXorAnd.lean`, `CertMaj.lean`).

**Validation** [measured]. Event-exact network simulations with b carried, on corner, mixed and random devices of the box: the single-cell simulator agrees bit for bit with kernel-R's reference integrator; 36/36 bounded histories are exact on every port; 24/24 unbounded 47-lesson lives show no functional failure. Guard dates 2.45 and 2.60 work; 2.30 fails over long lives. On 352 bounded lives (11 predicates) every local and budget check of the certificate passes numerically, with minimum margin 0.40 at the readout.

**What is open.** (i) *Coverage of `NetCertB`*: covering every reachable (state, lesson) pair needs a cone abstraction and an enumeration; today the certificate is checked numerically on the lives above. No certificate valid for every predicate at once and free of b can exist, since late tree children need up to 0.37 against a cap allowance of 0.30. (ii) *Lives outside the honest shape*: a repeated E after R fires the readout 0.64 before the guard, beyond the capped allowance, so `NetCertB` is false for those lives under this design. The gadget's admissibility interface allows them; restricting it to the honest shape keeps the key equivalence in both directions, and is the natural fix. The single-cell write step for repeated lessons is stated as `SkewedFireStepWrite`.

### 5.7 Tolerance boxes

The Lean bridges cover the ±0.3 % box. We measured how far they extend when all 41 constants of `CELL.md` are perturbed independently by ±ε, with the law's centres fixed and only design parameters chosen (gains, caps, dose grids, skew, spacing, the b range and which cells learn). Validation combines an exact box certificate (corners plus monotonicity), 801 sampled devices per box, event-exact runs at the worst points and on constructed worst-case devices, and an event-exact failure just past each ceiling. All results in this subsection are [measured], except the ceiling ±8.139 %, which is a short [rigorous on paper] argument from `CELL.md`.

- **At ±0.3 %** M1, M2, M4 (depth 4) and temporal competition all hold, with a uniform fire margin of 2.79 %.
- **By design**, M1, per-device M2 and M4 at depth 4 hold up to **±7.76 %** (design A). M4 binds first: 7.79 % at depth 4, 7.40 % at depth 5, 7.02 % at depth 6, unless a clock or re-timing input is added.
- **A law ceiling.** If all devices of the box must share one fire/silent table, M2 cannot exceed ±8.139 %. At ±10 % M2 and M4 fail for every design.
- **Competition.** Designs A and B contain no non-commuting pair (exhaustive check), so they sit on the predictable side. Designs that keep genuine competition reach:

| Mechanism | Best certified box |
|---|---|
| race inside one cell, winner readable in the cell | 5.01 % (ceiling 5.04 %) |
| race inside one cell, winner stored but not readable | 8.09 % |
| composition: a flag cell drives two guarded learners | 8.139 % (the ceiling) |
| temporal competition through the refractory period, b₀ = 0.08 | 7.16 % |
| temporal competition, b₀ chosen by design | 10.82 % (law ceiling 1/9 ≈ 11.11 %) |

The temporal mechanism exceeds 8.139 % because its outcome is stored in b and read by timing; the price is a refractory time that grows like 1/b₀. If devices may differ (the per-device Lean statement), M2 has no ceiling, but each device then needs calibration. Aligning the 41-constant box with the box of the M1 statement, which perturbs fewer constants, and certifying wide boxes in Lean remain to be done.

---

## 6. Unconditional lower bounds against proof systems

By `key_iff_sat`, a public state post y has a lived key iff the constraint system goldCSP(P, S, y) over the race bits is satisfiable. A *non-forgeability certificate* for y is therefore a refutation of its canonical CNF. For m = Δn with Δ > 1, almost every target lies outside the image. The bounds below concern such certificates for almost all wirings; none uses a computational assumption.

| Proof system | Bound | Predicates | Status |
|---|---|---|---|
| Resolution (hence CDCL, through [BKS04]) | exp(Ω(n)) | x₀⊕x₁⊕x₂⊕x₃x₄ | [Lean] |
| Tree-like Res(⊕) | 2^Ω(n) | 3-forcing (maj5) | [Lean] |
| Polynomial calculus, every field | degree Ω(n) | 2-stifled (maj5, MAJ5∘XOR₃) | [Lean] |
| DAG-like Res(⊕) | exp(Ω(n)) (bounded-degree expanders), exp(Ω(n/(log¹⁰n·(log log n)²))) (random wirings) | 3-forcing (maj5), MAJ5∘XOR₃ | [Lean] |
| DAG-like Res(⊕) | exp(Ω(n)) (random wirings) | 2-stifled (maj5, MAJ5∘XOR₃) | [Lean, with Ahmed's formalisation of Pang's relation] |

### 6.1 Resolution

**Theorem 6.1** [Lean, `HardHalf.lean`, `HardHalfSize.lean`, `HardHalfExpansion.lean`]. For the predicate x₀⊕x₁⊕x₂⊕x₃x₄ and m ≤ Δn, all but a 128K⁴/n fraction of wirings (K = 4e⁵Δ) satisfy, for n ≥ 720·⌈64K⁴⌉ and every target y: every resolution certificate that post y has no lived history has at least exp(n/(1152·⌈64K⁴⌉²)) lines (`hardness_exp_linear`).

The proof formalises the Ben-Sasson–Wigderson complexity-measure argument [BSW01] (`width_lower_bound`, `width_lower_bound_of_expansion`), the flipping argument for private linear-position race bits (`gold_width_lower_bound`), the DAG-like size–width relation (`bsw_size_width`, `size_of_width`), and a first-moment count over all wirings showing that random wirings expand (`card_not_expands_le`). CDCL inherits the bound through the simulation of CDCL by resolution [BKS04]; the shape of that simulation is stated as `CDCLSimulation`, but there is no Lean model of CDCL.

*Scope.* The bound concerns certifying non-forgeability (y outside the image), not finding a key for a genuine y = f(x): on satisfiable instances a lucky run is short. The published restriction-and-closure argument for myopic DPLL on Goldreich's function transfers to the learner through `key_iff_sat` [rigorous on paper]. Lower bounds are encoding-specific; they hold for the race-bit encoding, and linking it to a direct encoding of timed histories is open.

### 6.2 Tree-like Res(⊕), and why x₀⊕x₁⊕x₂⊕x₃x₄ needs its AND term

Res(⊕) [IS20] has lines that are disjunctions of linear equations over GF(2). Its tree-like form is equivalent, with equal size, to parity decision trees (`TRes.toPDT`, `PDT.toTRes`).

A predicate is *3-forcing* if any 3 positions can be set so as to force either output bit. The threshold predicate maj5 = [x₀+…+x₄ ≥ 3] is 3-forcing (`forcing3_maj5`); among symmetric predicates it is the only one up to negation [rigorous on paper].

**Theorem 6.2** [Lean, `TreeResLin*.lean`]. For a 3-forcing predicate on a wiring with `Expands S s` and 4K ≤ 3s, every parity decision tree refuting the canonical CNF has at least 2^K leaves (`pdt_lower_bound`). For m ≤ Δn, Δ ≥ 1 and n ≥ 5, all but a 128K⁴/n fraction of wirings satisfy: every tree-like Res(⊕) certificate of non-forgeability has size ≥ 2^⌊n/(2M)⌋, M = ⌈64K⁴⌉ (`treeResLin_exp_linear`, `treeResLin_exp_linear_maj5`).

The proof is a Prover–Delayer game (`pdt_delayer`). The Delayer keeps a linear system in echelon form, fixed variables and closed outputs, with a Hall-slack invariant: every set B of open outputs has at least 3|B|+1 free neighbours. A query is reduced modulo the system; if a free variable remains, the Prover chooses its value and the Delayer scores a point, then restores Hall slack by closing a maximal tight set, giving each closed output three private inputs set to a forcing pattern (Mathlib's Hall theorem).

*The barrier.* x₀⊕x₁⊕x₂⊕x₃x₄ is not 3-forcing (`xorAnd_not_forcing`, `not_forcing3_xorAnd`). More strongly, private linear-position bits alone cannot give any tree-like Res(⊕) bound: the pure parity predicate has the same exponential resolution bounds under the same expansion hypotheses, yet every unsatisfiable instance has a parity-tree refutation with 32m + 1 leaves, which is Gaussian elimination (`xor5_pdt_refutation`). A bound for x₀⊕x₁⊕x₂⊕x₃x₄ must therefore use its AND term. It is recorded as the named statement `XorAndTreeResLinHard`, not proved.

### 6.3 Polynomial calculus: Lemma G

A predicate P of arity k is *2-stifled* if for every pair of positions and every bit b, the other k − 2 positions can be fixed so that P ≡ b. For k = 5 this is 3-forcing.

**Theorem 6.3 (Lemma G)** [Lean, `PCBasic.lean`, `PCReduce.lean`, `PCExpander.lean`, `LemmaG.lean`, `LemmaGRandom.lean`]. Let P be 2-stifled, k ≥ 3, and let the wiring satisfy |N(T)| ≥ (k−1−ε)|T| for |T| ≤ s with ε < 1/2, every variable occurring at most d₀ times. Then for every field F and every target y, every polynomial calculus refutation of the canonical CNF has degree > (1−2ε)s/(6·d₀·C(k−1,2)) (`lemmaG_degree`). For random wirings, where maximum degree is not bounded, an occurrence bound over heavy sets replaces it: all but a (128K⁴ + 144MΛ)/n fraction of wirings give degree > ⌊n/(72MΛ)⌋ for every 3-forcing P, every field and every y (`pc_hardness_random`, `maj5_pc_hardness_random`).

The proof formalises the Mikša–Nordström criterion [MN15, Thm 3.8, with no excluded clauses] (`Frame.mn_no_refutation`), in the line of Alekhnovich–Razborov [AR03]: normal forms modulo vanishing ideals under a degree-graded order, the support construction, and local satisfiability from expansion. Lemma G applies it with the (k−2)-subsets of the scopes as variable groups. The argument has two claims.

- *Respectful boundary* (`bd_card_ge`). Let u_j be the number of positions of constraint j whose variable is unique to j within T. Expansion gives Σ_j u_j ≥ (k−2−2ε)|T|, so at least (1−2ε)|T|/3 constraints have at most two non-unique positions. Each has a (k−2)-set of unique positions, and by 2-stifling an assignment to that set alone satisfies the constraint; these sets are pairwise disjoint.
- *Local satisfiability.* Every family of at most s constraints is satisfiable: peel a constraint with at most two non-unique positions, satisfy the rest by induction, then reset its unique positions, which changes no other constraint.
- *Overlap* (`nb_card_le`). A set of variables meets at most C(k−1,2) groups per occurrence, which gives the d₀·C(k−1,2) factor in the denominator. The core repair step was also checked exactly on small clusters: 0 violations on the 59 clusters where a constant repair exists [measured].

### 6.4 DAG-like Res(⊕) through Pang's relation

Pang [Pan26, Thm 1.1 with p = 2, r = 1] relates PC degree over GF(2) to Res(⊕) size: if a CNF of width w has no GF(2) refutation of degree D ≥ max(32, 8w), every Res(⊕) refutation has size ≥ exp(D²/(2048n)). We state this as the proposition `PangDegreeSize`. The preprint is not peer-reviewed, but Pang's Theorem 1.1 at p = 2, r = 1 is machine-checked in Lean by Attia Ahmed [Ahm26] (`pangThm11_dag`), which this package imports as a Lake dependency pinned to a fixed commit. `PangBridge.lean` proves `pangDegreeSize_holds : PangDegreeSize` from it. The bridge runs Ahmed's simulation (Pang's Prop. 5.1) directly on our Res(⊕) derivations, whose lines are sets rather than his lists of equations. No proof is translated, so the size factor is 1. It also shows that his standard PC from Q(F) derives nothing that our PC from the clause polynomials cannot, so our degree lower bounds give his hypothesis. Braun [Bra26], also a preprint not peer-reviewed, proves an exponential DAG-like Res(⊕) lower bound for the bit pigeonhole principle, formalised in Lean 4; Pang's relation adapts its common-multiplier idea.

**Theorem 6.4** [Lean, `LemmaGScaffold.lean`, `PangBridge.lean`, with Ahmed's formalisation of Pang's relation]. For m ≤ Δn and n ≥ 2880MΛ, all but a (128K⁴ + 144MΛ)/n fraction of wirings satisfy: for every 3-forcing P and every y, every DAG-like Res(⊕) refutation of the canonical CNF has size ≥ exp(⌊n/(72MΛ)⌋²/(2048n)) = exp(Ω(n)) (`resLin_hardness_random_unconditional`), and such a refutation certifies that post y has no lived key (`resLin_certifies_no_key`). The PC results of §6.3 do not depend on Pang's relation. On bounded-degree expanders the exp(Ω(n)) bound has an independent second proof by Braun's criterion (Theorem 6.5).

**Theorem 6.5** [Lean, no hypothesis, `BraunResLin.lean`, `BraunLinear.lean`, `BraunLinearMain.lean`, `BraunLinearRandom.lean`]. Let S have `Expands S s` and variable degree ≤ d₀, let 1 ≤ m ≤ Δn and a = (1024(5d₀)²)². If naturals M, h ≥ 2 satisfy h − 1 ≥ 1024Δa²(1 + ln M) and 72d₀(4h+2)n ≤ 64Δa²M·s, and 360d₀ ≤ s ≤ n, n ≥ 64Δa²M², then for every 3-forcing P and every y, every DAG-like Res(⊕) refutation of the canonical CNF has exp(n/(128Δa²M²)) ≤ 2(3·size + 32m) (`resLin_braun_expanding_lin`). With d₀ = O(1) and s ≥ n/σ the conditions on M and h do not depend on n (M = Θ(d₀σ log(d₀σ)) suffices), so the size is exp(Ω(n)). For uniform random wirings (unbounded maximum degree), all but a 128K⁴/n + e·n·2^−(d₀+1) fraction satisfy the same bound (`resLin_braun_random_lin`); d₀ = 2log₂n + O(1) makes the fraction O(1/n), forces M = Θ(d₀ log d₀), and gives size exp(Ω(n/(log¹⁰n·(log log n)²))). The same holds for the learner's extended CNF of MAJ5∘XOR₃ with a = (4^15(15d₀)²)² and 1092 in place of 72 (`resLin_ext_braun_expanding_lin`, `resLin_ext_braun_random_lin`). The method is Braun's [Bra26, Thm 7.1], whose Lean code (MIT) is vendored in `lean/BraunPort/`: a space of degree-k polynomials meeting the low-degree consequences of the CNF only in 0 bounds the size. The space is spanned by the multilinear monomials with empty Mikša–Nordström support, which the MN operator fixes while killing every derivable line (`Frame.mn_separated`). Their density at k = Θ(n) is proved by alteration (`card_good_ge`): a uniformly random k-set contains on average at most 32m(ρ²k/n)² witnesses (a connected constraint set of size r, counted by covering walks, with max(2, ⌈r/2⌉) of its variables in the set; `sum_wcount_le`); deleting one variable of each witness leaves a good (k−w)-set, so C(n, k−w) ≤ 2C(k, w)·#good once 64m(ρ²k/n)² ≤ w + 1. With w = Θ(k²/n) the loss C(k, w) ≤ e^{w(1+ln(k/w))} is e^{O(k²/n)} at k = Θ(n), and Braun's criterion gives exp((h−1)(k−w)²/n) ≤ 2C(k, w)(3·size + 32m) (`resLin_braun_linear`). This replaces the earlier union-bound density (`card_bad_le`, k = O(√n), size exp(Ω(√n)), `resLin_braun_expanding`). Pang's relation (now machine-checked, Theorem 6.4) is used only for exp(Ω(n)) on uniform random wirings without the polylog loss, and for 2-stifled predicates that are not 3-forcing.

### 6.5 Constants and scope

The provable constants are astronomically weak. In the resolution bound the theorem applies from n ≈ 5.7·10¹⁵Δ⁴ with exponent about n/(7.3·10²⁸Δ⁸); in the tree-like bound the exponent is about n/(1.6·10¹³Δ⁴); Lemma G gives degree about 4·10⁻¹¹·n at k = 5, Δ = 1.5. All the loss comes from the first-moment expansion range, not from the structural arguments (the tree-like bound is 2^⌊3s/4⌋ for any wiring with `Expands S s`). Measured expansion is far better: the smallest zero-boundary sets found by an adversarial greedy search have sizes 14, 42, 135 and 470 at n = 1000, 2000, 4000 and 8000 [measured; a greedy can miss worse sets]. Exact PC degrees at n ≤ 30 sit at axiom degree + 1 for every predicate, including x₀⊕x₁⊕x₂⊕x₃x₄, and show nothing at those sizes. Lower bounds against a proof system are statements about a class of algorithms: resolution lower bounds also hold for problems in P.

---

## 7. The predicate MAJ5∘XOR₃

The two sides of the work make opposite demands on the output predicate. The proof-complexity bounds of §6.2–6.4 need stifling. The one-way side needs resilience: Goldreich-type candidates at linear stretch must have no correlation with sets of at most two inputs [AOW15, KMOW17]. Exhaustively over arity 5, all 97,536 2-stifled predicates correlate with a single input (at least 1/4), and a SAT search shows that 2-stifled and 2-resilient is impossible at arity 6 [measured]. Composition resolves the conflict.

**The predicate.** P_r(x) = MAJ5(z₁, …, z₅), where z_t is the parity of the r inputs of block t; the arity is 5r. Its Walsh spectrum is supported on unions of whole blocks, so P_r is (r−1)-resilient. P₃ (arity 15) is balanced, 2-stifled, 2-resilient, of algebraic degree 4 and algebraic immunity 3 [measured, exact computation]. r = 3 is the smallest block size with resiliency ≥ 2.

| Property | r = 1 (maj5) | r = 2 | r = 3 |
|---|---|---|---|
| arity | 5 | 10 | 15 |
| 2-stifled | yes | yes | yes |
| resiliency | 0 | 1 | 2 |
| algebraic degree / immunity | 4 / 3 | 4 / 3 | 4 / 3 |
| best correlation with degree ≤ 1 | 3/8 | 3/8 | 3/8 |
| best correlation with degree ≤ 2 | 7/8 | ≥ 7/8 | ≥ 7/8 |
| polynomial-time attack at m = Θ(n) | single-input correlation (m ≥ Cn) | spectral attack, Δ ≥ 2 | none known |

**Lean** [`MajXor*.lean`, `PCSubst.lean`].
- *Gadget.* The native gadget runs unchanged on an extended constraint system in which the 5m block parities are extra race bits forced by XOR checks (`ext_csp_iff`). Lived histories correspond exactly to preimages of MAJ5∘XOR_r for r ≤ 4 (`mx_keys_iff_preimage`); the network is in the native fragment (`mx_nativeCells`); size 2n + 964m cells with keys of length 2n + 10m + 3 (`mx_size`). Logic depth is unchanged (2 in E, 5 in R), so the timing obligation of §5.5 does not grow. The naive gadget at arity 15 would need 327,679 cells per output and depth 15.
- *Stifling.* `stifled2_majXor` for every r ≥ 1: two positions touch at most two blocks, and the three untouched blocks can be set to force the majority.
- *PC degree.* On expanding wirings every PC refutation over any field has degree > s/(1092·d₀) (`majXor3_pc_degree`). A substitution theorem (`pc_subst`) carries the bound to the learner's extended CNF in characteristic 2 without loss (`ext_pc_degree_char2`) and over any field with a factor r. The random-wiring version at arity 15 is `pc_hardness_random15` and `ext_pc_hardness_random`.
- *Res(⊕)* [Lean, no hypothesis]. Substituting the block parities at the Res(⊕) level (`resLin_ext_pullback`), every Res(⊕) refutation of the extended CNF has size exp(Ω(n)) on bounded-degree expanding 15-wirings (`resLin_ext_braun_expanding_lin`) and exp(Ω(n/(log¹⁰n·(log log n)²))) for almost all 15-wirings (`resLin_ext_braun_random_lin`).
- *Res(⊕)* [Lean, with Ahmed's formalisation of Pang's relation]. Every Res(⊕) refutation of the extended CNF has size ≥ exp(⌊n/(1092MΛ)⌋²/(2048(n+5m))) for almost all wirings (`resLin_ext_random_unconditional`), and certifies that no lived key exists (`resLin_certifies_no_mxkey`). The constants are worse than at arity 5 (M ≈ 10³³Δ⁴).

**Measured** (fits at small n, n ≤ 50; every solved instance unsatisfiable).
- CDCL: log₂(time) ≈ 0.32–0.40·n at r = 3, against 0.05–0.09·n for x₀⊕x₁⊕x₂⊕x₃x₄. At equal time (about 60 s), r = 3 stops near n ≈ 45–50 and x₀⊕x₁⊕x₂⊕x₃x₄ near n ≈ 200–300.
- CryptoMiniSat with Gauss–Jordan elimination: 0.36–0.42·n, never faster than plain CDCL.
- A parity-decision-tree guess-and-determine attack: 2^{0.60–0.62·n} nodes, against 2^{0.09–0.16·n} for the linearisation attack on x₀⊕x₁⊕x₂⊕x₃x₄, which has no analogue here.
- PC degree at n ≤ 24 is 5, axiom degree + 1: the same uninformative plateau as for every other predicate.

**The noisy-quadratic structure.** Over GF(2), MAJ5 = 1 + e₁ + e₂ of the block parities except on the all-equal inputs, so each output is a quadratic equation in x that holds on 15/16 of inputs; the correlation with degree-2 polynomials is 7/8. Three attacks fail at linear stretch [measured]: degree-2 linearisation leaves an n-dimensional null space at every number of equations, because the linear variables are never pinned; the noisy outputs are unobservable, so no noiseless subsystem can be selected, and making the equations exact requires degree 4 in x (degree-4 linearisation needs about n⁴/24 equations), while the closure identity that isolates the noisy inputs has degree 7; the pairwise spectral attack sees no signal up to n = 2000 for Δ from 1.5 to 10, because 2-resilience makes every Walsh coefficient of weight at most 2 vanish. The known sub-quadratic refutation tools act only from m ≳ n^{1.5} [AOW15, KMOW17].

**r = 2 is broken** [measured]. A polynomial-time spectral attack on the Bethe–Hessian of the pair graph, followed by greedy clean-up, finds preimages of planted MAJ5∘XOR₂ at n = 5000–50000 for Δ = 3 and at n = 5000 for Δ = 2; on the same instances with r = 3 the overlap is 0.0006–0.007. The resistance of r = 3 to this particular attack is expected from 2-resilience and is not by itself evidence of security.

---

## 8. Measured hardness

All results in this section are **[measured]**. None is a lower bound, sizes are modest, and instance counts are 3–20 per cell. They serve to locate concrete parameters and to test the theorems against attacks outside the proof systems of §6.

### 8.1 Degree-3 algebra: a small-size effect

Polynomial calculus over GF(2) in degree 3 refutes random outputs and recovers planted secrets completely for x₀⊕x₁⊕x₂⊕x₃x₄ at n ≤ 62 and Δ ∈ {1.5, 2, 3}. It succeeds only above a density threshold Δ*₃(n) that rises with n, roughly like n^{0.6–0.7} over the range measured:

| n | 30 | 40 | 50 | 62 | 70 | 80 |
|---|---|---|---|---|---|---|
| Δ*₃(n) | ≈ 0.9 | ≈ 1.0 | ≈ 1.2 | ≈ 1.3 | in (1.3, 1.5] | > 1.5 |

The transition is all-or-nothing: an instance is either solved completely or yields at most a few linear facts. At Δ = 1.5 it still solves n = 70 and fails at n = 80 on all three planted instances (at most 3 linear facts out of 80). Small instances are easy because they are dense: at n = 62, 98.5 % of constraints share at least two variables with another constraint, against 2.8 % at n = 10⁴. This is consistent with the known regime of algebraic attacks on local generators [AL16] and affects no theorem. Concrete instances need n well above 45–50·Δ.

### 8.2 Parity-aware solvers and guess-and-determine

On unsatisfiable instances of x₀⊕x₁⊕x₂⊕x₃x₄ with random wiring (medians of 5, cap 600 s), CryptoMiniSat with Gauss–Jordan elimination on native XOR clauses is never faster than plain CDCL and is often 10–35× slower at the top of the range. Selected medians (seconds):

| Δ | n | plain CryptoMiniSat | CaDiCaL | CryptoMiniSat + Gauss–Jordan |
|---|---|---|---|---|
| 1.5 | 160 | 21 | 22.7 | 47.1 |
| 2 | 200 | 4.41 | 5.81 | 43.8 |
| 2 | 250 | 180 | 114 | 4 of 5 time out |
| 3 | 250 | 8.49 | 22.8 | 297 |
| 3 | 400 | 5 of 5 time out | — | — |

Times grow as log₂(time) ≈ b·n with b = 0.056–0.072 for the parity-aware solver and 0.048–0.091 for plain CDCL; the exponential fit beats the polynomial fit everywhere and the local log–log slope keeps rising.

Guess-and-determine guesses a set that meets every AND pair, which makes every output linear, then runs Gaussian elimination. Its cost is 2^{α·n}·poly with α ≈ 0.159 / 0.124 / 0.089 for Δ = 1.5 / 2 / 3, stable from n = 1000 to 16000. It is itself a tree-like Res(⊕) refutation of that size. For large Δ it is asymptotically the best attack found. Concrete security must be computed against this exponent, not against 2^n; it is also the reason the tree-like bound of §6.2 cannot hold for this predicate with a large constant, and the reason §7 replaces it.

### 8.3 The natural key and its density window

For the natural key of §9 (k = c·n random 3-sets, a random order, a greedy learner of threshold 1), the measurements locate where the lived past is hard to recover. The curriculum is always published sorted or shuffled: if lessons are indexed in lived order, CDCL replays the greedy order and needs 0 conflicts.

| Density c | Uniqueness of the lived secret | Attacks | Status |
|---|---|---|---|
| 3.0 | unique | BP lands on the secret on a fraction that shrinks with n (12/36 at n = 120, 0/108 at n = 1500); LP 0/10 from n = 300; LP probing 6/10 at n = 150, 2/10 at n = 300, 0/10 at n = 600 | exposed up to n ≈ 1000 |
| 3.2 | unique from n ≈ 240 (11/12 certified at n = 240) | BP 0 from n = 480; decimation 0; SAT median ≥ 0.98·10⁶ conflicts at n = 300; LP 0/10 at every n from 60 to 4800; LP probing 4/10 at n ≤ 150, 0/10 at n = 300 and 600; SA-1 5/10 at n = 60 | unique and hard from n ≈ 300; exposed to LP probing and SA-1 at n ≤ 150 |
| 3.35 | unique from n ≈ 480 (inferred) | BP 0/36 at every n from 240 to 3000; decimation 0; LP 0/10 up to n = 4800; LP probing 1/10 at n = 150, 0/10 at n = 300; SA-1 7/10 at n = 60 | unique and hard |
| 3.5–3.65 | plural at the sizes measured | — | fails uniqueness |
| 4–5 | plural, isolated (§9) | CDCL ×6–10 per +30 ports; SP/BP decimation 0 of 72 at n ≥ 120; LP and LP probing 0/10 at c = 4 for n ≥ 90 | hard, many secrets |

- At c = 4 the CaDiCaL median grows by about ×10 per +30 ports (130 conflicts at n = 60, over 2·10⁶ with 4/4 unsolved at n = 240).
- Low-degree statistics (24 local features of radius ≤ 2, logistic regression and boosting) give AUC 0.67–0.73 at c = 4–5, flat within ±0.01 from n = 60 to 960: no low-degree amplification.
- The survey-propagation [MPZ02] complexity is positive at c = 4–5 (+0.03 to +0.13 per port) and every SP cluster is a single isolated cover.
- The early reading that c = 3 is exposed is a finite-size effect: belief propagation's success decays with n at every density.
- Linear programming (`learning-manufacture/natural/lp-attack/`). The exact-cover LP (A x = 1, 0 ≤ x ≤ 1, random objective) has a sharp threshold at c_LP ≈ 2.5–2.6: it returns the lived cover in 10/10 keys at c = 2.25 up to n = 2·10⁴, 8/10 at c = 2.5 for n = 2·10⁴, 0/10 at c = 2.6 for n = 2·10⁴ and 0/10 at every c ≥ 2.75, with a fraction 0.34–0.51 of the coordinates fractional; the threshold does not drift up with n. LP with iterated fixing adds little. LP probing (remove each triple whose fixing to 1 makes the residual LP infeasible, to a fixed point) moves the threshold to about 2.75 at n = 600. Probing and full Sherali–Adams level 1 do reach into c ≥ 3.2 at small n (probing 4/10 at c = 3.2 for n = 60–150; SA-1 5/10 at c = 3.2 and 7/10 at c = 3.35 for n = 60), but their success decays with n, as BP's does: at n = 300 probing and radius-2 SA-1 give 0/10 at c = 3.2, 3.35 and 4, and probing gives 0/10 at c = 3.2 for n = 600. Full SA-1 could not be solved at n = 300 for c ≥ 3, so its behaviour in the window at n ≥ 300 is open.
- The hardness constant is small: about 0.06–0.11 bits per port in the unique window, so 80 bits would need n ≈ 1000–1700.

The planted regular variant (every port in exactly 4 lessons) is harder still: CaDiCaL and HiGHS both time out at 2400 s for n = 600, and message-passing fixed points are exactly uniform.

---

## 9. Natural learners: secrets are exact covers

The designed curricula of §4 settle the hard side. A separate question is whether an ordinary learner meeting random experience produces a hard inverse problem with no design at all.

### 9.1 The characterisation

Draw k = c·n uniform 3-subsets of n ports and live them in a uniformly random order through one guarded cell of threshold 1 and cap 1. The kept family P is a greedy maximal packing with union W. The public key is (curriculum, W); a secret is any reordering that keeps a family ending at W.

**Theorem 9.1** [Lean, `Plurality.lean`, a standalone model with arbitrary finite lessons].
- `greedy_maximal`, `kept_maximal_packing`: every non-empty lesson meets W; the kept family is pairwise disjoint with union W.
- `cover_reachable`: every exact cover of W by curriculum lessons is the kept family of some reordering (the cover first, then the rest).
- `secret_iff_cover`, `plurality`: valid secrets are exactly the exact covers of W; `plurality_example` exhibits two secrets by `decide`.
- `reset_trivial_secret`, `reset_secret_iff`: with free erase steps, every key is inverted by a fixed linear-time map. This covers free erasures only.
- `unguarded_order_free`, `unguarded_no_secret`: without the silence guard the final state is the union of the curriculum for every order, and no secret exists.

*Proof idea of reachability.* By maximality every lesson outside an exact cover P meets W = ∪P. Once P has been lived, every remaining lesson is blocked, whatever its position (`kept_of_packing`, `kept_of_blocked`). Since all exact covers of W are reached this way, the secret is the cover, and the order inside and after it is free.

Breaking the natural key is therefore finding an exact cover of W inside the curriculum triples contained in W. One-wayness of natural learners is equivalent to average-case hardness of this planted random exact-cover problem, which is not a standard assumption; it belongs to the family of planted constraint problems studied in [FPV15, AOW15, KMOW17]. If every efficient algorithm fails on a 1/poly fraction of keys, Yao amplification gives a one-way function [Yao82] [rigorous on paper]. Recovery is polynomial whenever attribution is local (single admissible lessons, pairwise or nested competitions, bounded-treewidth attribution) [rigorous on paper]. The attribution hypergraph is locally tree-like, so no gadget reduction from Goldreich's function or planted 1-in-3 SAT can produce this distribution [rigorous on paper].

### 9.2 Uniqueness and isolation thresholds

Let N = |W|, m = N/3, and δ the number of decoy triples inside W per port of W. In the planted model (P a fixed partition of W, δN uniform decoys), the expected number Z of other covers has an exact closed form, with exponent per port

  φ(x; δ) = H(x)/3 + (x/3)·ln(3δx²/e²) + δ·g(x/(3δ)),  g(y) = −(1−y)ln(1−y) − y,

at distance x (the fraction of P's triples a cover drops).

**Theorem 9.2 (uniqueness)** [rigorous on paper]. For δ < δ₁ = 2.1915 (2.2195 conditioned on decoy degrees), P(Z ≥ 1) ≤ E[Z] = O(N⁻²). Mapped through the measured natural density, this gives c₁ ≈ 3.65 (3.69 degree-conditioned); the use of the measured density and the natural-to-planted transfer are not rigorous.

**Theorem 9.3 (isolation)** [rigorous on paper]. At every density, with high probability no other cover lies within x_lo(δ)·m of P, where x_lo is the lower zero of φ; numerically, every other secret differs from the lived one in at least about 54 / 42 / 35 % of its triples at c = 4 / 4.5 / 5. This is why local search and swap moves never help.

| c | δ (natural) | φ* per port of W | x_lo | SP complexity (measured, n ≤ 1500) |
|---|---|---|---|---|
| 3 | 1.699 | −0.066 | — | −0.04 to −0.09 |
| 4 | 2.454 | +0.032 | 0.54 | +0.03 to +0.05 |
| 4.5 | 2.847 | +0.075 | 0.42 | +0.05 to +0.08 |
| 5 | 3.249 | +0.115 | 0.35 | +0.10 to +0.13 |

The differential-equation method gives |W|/n → 1 − (1 + 6c)^{−1/2}, which matches simulation at n = 6000 to within 0.3 %. Greedy covers high-degree ports preferentially, so real keys have 2–4 % more decoys inside W than a uniform W would; this lowers c₁ by about 0.10. Inside W nothing beyond (N, M) matters: cover counts of natural keys match a degree-preserving shuffle and uniform decoys on 250 instances at n = 60–90 [measured].

### 9.3 Plurality above the threshold

**Conjecture 9.4.** For δ > 2.2195, Z ≥ e^{(φ*−o(1))N} with high probability.

The annealed cover entropy φ* (+0.032 / +0.075 / +0.115 per port at c = 4 / 4.5 / 5) matches the measured survey-propagation complexity, and predicted overlaps match measurement [measured]. The degree-conditioned second moment fails by a small exponential factor e^{εN}, ε ≈ 0.001–0.003 [computer-assisted, not interval-certified]. Closing the gap needs a second moment conditioned on richer local data, in the spirit of BP-guided second moments [CP16], certified by interval arithmetic, followed by small-subgraph conditioning [RW94, Jan95]; Cooper, Frieze, Molloy and Reed carried out this programme for regular uniform hypergraphs [CFMR96].

| n | c = 3 | c = 3.5 | c = 4 | c = 4.5 | c = 5 |
|---|---|---|---|---|---|
| 60: instances with > 1 cover | 5/20 | 13/20 | 16/20 | 20/20 | 20/20 |
| 60: median covers | 1 | 2.5 | 29.5 | 65.5 | ≥ 1000 (capped) |
| 120: instances with > 1 cover | 0/20 | 10/20 | 20/20 | 20/20 | 20/20 |

Measured plurality [measured]: at c ≥ 4, W has more than one exact cover in almost every instance up to n = 180 (all 66,063 enumerated covers are maximal packings, as Theorem 9.1 requires). Re-living a random order reproduces W with frequency ≈ e^{−0.38n}, with 0 hits in 2.04·10⁶ re-lives at n ≥ 60, so a second secret cannot be obtained by living again, and knowing one secret gives no shortcut to another.

### 9.4 Which ingredients of the law carry the hardness

[measured] Every recovered history below was re-simulated and reproduced the public state.
- A two-level guarded learner (threshold 2) is at least as costly as threshold 1 at equal size.
- Adding weak depression to the guarded cell collapses the cost to about n^{1.7}: clears allow re-writes, the experimental counterpart of `reset_trivial_secret`.
- Guard plus per-port saturation stays exponential-looking only while doses are whole and unclipped (threshold ≤ cap); clipped variants stay near n^{2–2.5}.
- A standard stop-learning synapse of Brader–Senn–Fusi type [BSF07] is order-dependent but polynomial-preferred (about P³).

A census of 99 single-cell rules classified by Schaefer's theorem and general-factor theory agrees with measurement on 52 of 53 predicted-tractable rules and on 34 of 46 predicted-hard rules, the other cases being distributional [measured]. For threshold t ≤ cap, a writer set is reachable by some order iff counts match, non-writers are blocked, and the co-port multigraph of writers is (t−1)-degenerate [Lean, `lived_iff`; also verified on 9,000 curricula]; at t = 1 this is exactly the exact-cover condition of Theorem 9.1. At the sizes tested, exponential-looking, authorship-erasing hardness appears when a hidden per-lesson yes/no choice, whole doses and forward-only writes hold together.

---

## 10. Limitations and negative results

### 10.1 Limitations

- **Average-case hardness against polynomial-time adversaries** is equivalent to the existence of one-way functions for the ensembles in Theorem 4.3. Theorem 4.3 makes the equivalence exact: its counting core is in Lean, its running-time accounting on paper; no unconditional statement of that kind is claimed.
- **Proof-complexity constants** are astronomically small (§6.5); the bounds are exponential only asymptotically. The general Res(⊕) bound is unconditional at exp(Ω(n)) on bounded-degree expanders and at exp(Ω(n/polylog n)) on random wirings; exp(Ω(n)) on random wirings uses Pang's relation [Pan26, Thm 1.1 with p = 2, r = 1], a preprint not peer-reviewed whose statement at p = 2, r = 1 is machine-checked by Ahmed [Ahm26]. The Res(⊕) and PC bounds do not cover x₀⊕x₁⊕x₂⊕x₃x₄.
- **Encoding.** All lower bounds concern the race-bit encoding of non-forgeability; transfer to a direct encoding of timed histories is open.
- **M5.** The equivalence on the real device with b carried assumes a per-predicate timing certificate that is checked numerically on 352 lives, not proved for all reachable states, and covers only lives of the honest shape.
- **Physical scope.** The native results concern the cell of `CELL.md` within stated boxes. There is no transistor-level simulation of the gadget and no chip. Lean covers ±0.3 %; the wider boxes of §5.7 are measured.
- **Interface confinement.** The key theorems quantify over curriculum lessons in the right phase order. On the raw original gadget, single-line lessons reach post y for many y, including y outside the image of f (230 of 256 small cases) [measured]. The theorems remain correct, but the device reading needs an interface. For the native gadget, an interface built from the same discrete cells is proved in Lean for every n and m (`NativeInterface.lean`): every history of line presentations ends at the final state of an honest key or fails the public check. Its detector (θ = 2) and E gate (θ = n + 1) are not native cells, and native cells cannot detect two lines at once (`no_pair_detector`); the native and timed interfaces are open.
- **Leakage.** Firing latency is a strictly monotone function of the summed gain, so timed probes read the gains (about 1.8–5.6 bits per probe of a 7.8-bit state, by number of pulsed ports), and the energy reserve relaxes only asymptotically. "The device holds nothing but y" is proved on `Net` (`final_hiding`) but not natively.
- **The seal.** Write-integrity is a hardware assumption. Other physical write paths exist (focused ion beam, electron beam, ultraviolet). Any classical law whose state can be read and rewritten at its working precision can be cloned, so security must come from complexity, not from the substrate.
- **Natural keys.** Thresholds are proved for planted and configuration models; the natural-to-planted transfer is measured; plurality is a conjecture; sizes reach n ≤ 3000 for message passing and n ≤ 600 for complete solvers; exponential and high-degree polynomial growth cannot always be separated. The work is exploratory and was not preregistered.
- **Not new cryptography.** Any one-way function already gives identification and signatures.

### 10.2 Ideas tested and abandoned

| Idea | Why it failed |
|---|---|
| Learned strong PUF (body certification) | Whole doses make fabrication mismatch carry no entropy (H = 0 without history; 400 devices per setting, 0.3–3 % mismatch). History gives 0.6–2 bits per cell, below the 31–46-bit interface budget; a model-based attacker predicts 0.97–0.99 after 5–10 queries. |
| Partial doses as extra entropy | The opposite: every port written by a cut lesson gets the same fractional part, so a cut write signs its author. Anonymity needs whole doses. |
| Re-living as key rotation or group keys | P(W′ = W) ≈ e^{−0.38n}; 0 hits in 2.04·10⁶ re-lives at n ≥ 60. |
| Resilient predicates from random guarded networks | A guarded cell is a positive threshold gate, hence unate, so depth-1 readouts are never 1-resilient; random depth-2 networks gave at most 0.07 % 1-resilient readouts at arity 5 and 7, and 0 of 2,400 at arity 9. Resilience is obtained by design instead (§7). |
| A commitment grown by learning | Binding fails: switches of about α(c)·n ports (α = 0.035 at c = 3 down to 0.0048 at c = 8) are found at an estimated 0.006–0.09 bits per port; lattice reduction finds verified switches at every size tried. Hiding holds only for c ≥ 4.5, where binding is weakest. |
| Reading at entry into the present | Latency leaks the gains; a firing read from rest writes nothing and can be repeated without limit; a sealed present is unreachable from birth. |
| Anchor-trapdoor public-key encryption | Anchors were only 4.5–10 % of the kept packing, and peeling from them recovered nothing more. |
| "Swallow, never cut" as hardness | The attacker needs only some consistent history, and swallowing adds freedom. It survives only as the cut-free interface mechanism. |
| An interface where every read writes, as a new primitive | Essentially stateful tamper-proof hardware, where one-time memories and programs are known [GISVW10]. |

---

## 11. Open problems

1. **`NetCertB` coverage and the honest shape.** Prove the network timing certificate for all reachable (state, lesson) pairs, by a cone abstraction and an enumeration, The interface restricted to the honest shape is proved in Lean (`AdmissibleH`, `keysH_iff_preimage`), and in the discrete model a front end enforces it (`NativeInterface.lean`).
2. **Wide boxes in Lean.** Certify M1, M2 and M4 for boxes up to the measured ±7.76 %, and align the 41-constant box with the box of the M1 statement.
3. **Braun's method on uniform random wirings.** Remove the polylog loss of Theorem 6.5 (a bound on Braun's occurrence condition that tolerates a few high-degree variables), for a second proof of the random-wiring bound independent of Pang's relation.
4. **x₀⊕x₁⊕x₂⊕x₃x₄.** Prove `XorAndTreeResLinHard`, which needs a Delayer that uses the quadratic term, and the corresponding PC statement, for which every known substitution-based reducibility argument provably fails on random wirings.
5. **Constants.** Replace the first-moment expansion range by a direct bound on Hall slack, which is weaker than the expansion now used, to obtain bounds meaningful at practical sizes.
6. **Encodings.** Transfer the lower bounds from the race-bit encoding to an encoding of timed histories.
7. **Genuine keys.** Formalise the transfer of myopic DPLL lower bounds on satisfiable Goldreich instances to the learner.
8. **Natural key.** Prove plurality via a conditioned second moment and small-subgraph conditioning, prove natural-to-planted contiguity, and relate the natural ensemble to a standard assumption, or prove lower bounds for restricted algorithm classes (low-degree, statistical query, sum of squares) at c = 4–5.
9. **Interface and leakage.** Interface confinement is proved in the discrete model; build a native interface (it cannot use a θ = 2 detector), simulate the timed interface, and bound what a timed observer learns from a native device.
10. **Resource bounds.** State polynomial running time of the encoder and extractor as theorems.

---

## Reproducibility

All material is in the public repository *Kernel-R-Unforgeable-Learning* (https://github.com/HevisNico/Kernel-R-Unforgeable-Learning), under `learning-manufacture/`. Every result there is listed with its protocol in `RESULTS.md`; detailed write-ups of the Lean developments are in `lean/notes/`.

**Lean package.** Lean 4.35.0 and Mathlib v4.35.0:

```sh
cd learning-manufacture/lean
lake exe cache get   # download the prebuilt Mathlib
lake build           # builds every proof with warnings as errors, then runs the axiom audit
```

`Audit.lean` checks every declaration of the package, and of the imported modules of Ahmed's `ResXor` dependency, and fails on anything other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would appear as `sorryAx`. Continuous integration runs the same build on every push to the main branch and on every pull request. Named hypotheses that are not proved appear as explicit `Prop`s in scaffold files: `XorAndTreeResLinHard`, `CDCLSimulation`, and in the native bridges `CarriedTimingStar` and `NetCertB`.

**Native bridges.** The files in `lean-native/` (M1, M2, the gadget-level M2, `M4/`, `M5/`) import kernel-R's native cell semantics and compile inside kernel-R's `research/recursive-learning/native` package; the steps are in `lean-native/README.md`. They are not part of this repository's own Lake package or continuous integration. Interval certificates are run by `decide +kernel`, with no extra axiom.

**Simulations.** Scripts run from their own folders; those that need the kernel-R model read its location from the `KERNEL_R` environment variable. Seeds, budgets and solver versions (CaDiCaL 1.5.3, CryptoMiniSat 5.18.1, HiGHS, scikit-learn) are listed in each folder's README or results file. The main folders are `dichotomy/native-robustness/` (tolerance boxes), `hardness/` (algebraic degree, parity solvers, general Res(⊕), MAJ5∘XOR₃), `natural/` (natural learners) and `lean-native/M5/sim/` (event-exact network runs with b carried).

**Base model.** kernel-R [KR], `model/CELL.md` for the native cell and `OrderNecessity.lean` for the guarded network, of which this repository ships an unchanged copy.

---

## Acknowledgement of assistance

Nicolas Breuillaud directs the work with assistance from Claude (Anthropic) on models, code, proofs and documentation. Lean checks the proof terms against their definitions and hypotheses. Physical assumptions, cited results that are not formalised and claims outside those proofs remain subject to independent review.

---

## References

- [ABRW04] M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson. Pseudorandom generators in propositional proof complexity. *SIAM J. Comput.* 34(1), 2004.
- [AIK06] B. Applebaum, Y. Ishai, E. Kushilevitz. Cryptography in NC⁰. *SIAM J. Comput.* 36(4), 2006.
- [AL16] B. Applebaum, S. Lovett. Algebraic attacks against random local functions and their countermeasures. *STOC* 2016.
- [AOW15] S. R. Allen, R. O'Donnell, D. Witmer. How to refute a random CSP. *FOCS* 2015.
- [Ahm26] A. Ahmed. resxor-degree-size: a Lean 4 formalisation of Pang's degree–size relation for Res(⊕) (p = 2, r = 1). github.com/Attia-Ahmed/resxor-degree-size, commit 108c04e, 2026. Apache-2.0; imported here as a pinned Lake dependency.
- [AR03] M. Alekhnovich, A. A. Razborov. Lower bounds for polynomial calculus: non-binomial case. *Proc. Steklov Inst. Math.* 242, 2003.
- [BGS75] T. Baker, J. Gill, R. Solovay. Relativizations of the P =? NP question. *SIAM J. Comput.* 4(4), 1975.
- [BKS04] P. Beame, H. Kautz, A. Sabharwal. Towards understanding and harnessing the potential of clause learning. *J. Artif. Intell. Res.* 22, 2004.
- [BLS91] A. Björner, L. Lovász, P. W. Shor. Chip-firing games on graphs. *European J. Combin.* 12, 1991.
- [Bra26] K. Braun. An exponential lower bound for the bit pigeonhole principle in resolution over parities. arXiv:2609.23015, 2026. Preprint, not peer-reviewed; main results formalised in Lean 4.
- [BSF07] J. M. Brader, W. Senn, S. Fusi. Learning real-world stimuli in a neural network with spike-driven synaptic dynamics. *Neural Computation* 19(11), 2007.
- [BSW01] E. Ben-Sasson, A. Wigderson. Short proofs are narrow — resolution made simple. *J. ACM* 48(2), 2001.
- [CFMR96] C. Cooper, A. Frieze, M. Molloy, B. Reed. Perfect matchings in random r-regular, s-uniform hypergraphs. *Combin. Probab. Comput.* 5, 1996.
- [CP16] A. Coja-Oghlan, K. Panagiotou. The asymptotic k-SAT threshold. *Adv. Math.* 288, 2016.
- [Dha90] D. Dhar. Self-organized critical state of sandpile automaton models. *Phys. Rev. Lett.* 64, 1990.
- [FPV15] V. Feldman, W. Perkins, S. Vempala. On the complexity of random satisfiability problems with planted solutions. *STOC* 2015.
- [GISVW10] V. Goyal, Y. Ishai, A. Sahai, R. Venkatesan, A. Wadia. Founding cryptography on tamper-proof hardware tokens. *TCC* 2010.
- [Gol00] O. Goldreich. Candidate one-way functions based on expander graphs. *ECCC* TR00-090, 2000.
- [IS20] D. Itsykson, D. Sokolov. Resolution over linear equations modulo two. *Ann. Pure Appl. Logic* 171(1), 2020.
- [Jan95] S. Janson. Random regular graphs: asymptotic distributions and contiguity. *Combin. Probab. Comput.* 4, 1995.
- [Kar72] R. M. Karp. Reducibility among combinatorial problems. In *Complexity of Computer Computations*, 1972.
- [KMOW17] P. K. Kothari, R. Mori, R. O'Donnell, D. Witmer. Sum of squares lower bounds for refuting any CSP. *STOC* 2017.
- [KR] kernel-R: a guarded learning law. https://github.com/HevisNico/kernel-R
- [Lam79] L. Lamport. Constructing digital signatures from a one-way function. SRI Technical Report CSL-98, 1979.
- [LP20] Y. Liu, R. Pass. On one-way functions and Kolmogorov complexity. *FOCS* 2020.
- [LP22] Y. Liu, R. Pass. On one-way functions from NP-complete problems. *CCC* 2022; ECCC TR21-059.
- [MN15] M. Mikša, J. Nordström. A generalized method for proving polynomial calculus degree lower bounds. *CCC* 2015; arXiv:1505.01358.
- [MPZ02] M. Mézard, G. Parisi, R. Zecchina. Analytic and algorithmic solution of random satisfiability problems. *Science* 297, 2002.
- [Pan26] S. Pang. A degree–size relation for resolution over polynomials. arXiv:2610.00837, 2026. Preprint, not peer-reviewed. The general Res(⊕) bound of §6.4 uses its Theorem 1.1 with p = 2, r = 1, machine-checked in [Ahm26].
- [RW94] R. W. Robinson, N. C. Wormald. Almost all regular graphs are Hamiltonian. *Random Struct. Algorithms* 5, 1994.
- [Yao82] A. C. Yao. Theory and applications of trapdoor functions. *FOCS* 1982.
