# Learning-only manufacture: unclonability from the learning law

Exploration, not preregistered. The base model is the idealised guarded-cell model of
[kernel-R](https://github.com/HevisNico/kernel-R) (`research/order-necessity/closure.py`; Lean `OrderNecessity.lean`;
native laws `model/CELL.md`). Reference commit: kernel-R `b421e64ce` on branch `research/history-rewrite` (PR #213).

Results are tagged:

| Tag | Meaning |
|---|---|
| **Lean** | machine-checked, no `sorry` |
| **checked** | exhaustive or measured |
| **conjecture** | open |

Lean statements are combinatorial. For a reduction, Lean proves its correctness; membership in NP and polynomial running time are standard and argued on paper. For the one-way-function equivalence, Lean proves an exact embedding of every circuit with explicit maps of linear size (`compiler_size`); the polynomial running time of those maps, hence the equivalence in the cryptographic sense, is argued on paper.

## The model in one paragraph

- A DAG of cells. Each port carries an integer gain in [0, C].
- A lesson is a set of active external lines.
- A cell fires iff its pulsed gains sum to at least θ.
- A pulsed silent cell (an error) adds one dose to every pulsed port, up to the cap. A firing cell writes nothing: it stops on success and learns forward only.
- Order matters exactly where pulsed sets compete. This and the hidden-memory results are in kernel-R.

## Main result: cloning means inverting a one-way function

**Threat model.**
- The attacker may read the original's full state.
- A genuine copy can be written only by learning, i.e. by living a history. That is the write-integrity seal, discussed below.
- Cloning therefore means finding a lived history that reaches a public target state: the *inverse problem of learning*.

**1. The inverse problem is NP-complete** (Lean for the reduction: `oneCell_lived_iff_exactCover`, `lived_iff_exactCover`; checked; NP membership on paper).
- At one cell with t = 1, a lesson writes iff all its ports are 0, so the written lessons are pairwise disjoint.
- The all-ones state is reachable iff the 3-set curriculum has an exact cover (X3C).
- Check: 6,000 random instances, 0 disagreements (`hardness/x3c.py`).

**2. Goldreich reduction** (Lean: `lean/OrderGoldreich.lean`, 840 lines; audit `GoldAudit.lean`).
- An honest cap-1 network computes Goldreich's local function f(x)_j = P(x_{S_j}) for any n, m, subsets S and predicate P.
- Construction:
  - Each input bit is an *order race*: the first-lived lesson of pair i sets x_i, and stop-on-success locks the other.
  - Minterm cells are trained by the second presentations.
  - A read lesson E fires exactly the minterm of x restricted to S_j, and a readout records P.
- Theorems, under the side condition "no output reads the same bit in all five positions":
  - `soundness`: every admissible history containing E ends in exactly post(f(x)), where x is the race-determined input.
  - `final_hiding`: two such histories give the same final state iff they have the same f(x).
  - `realisable`: every x is reached by an honest history.
  - Phase lemmas `step_pre`, `step_E`, `step_post`.
- Axioms used: `propext`, `Classical.choice`, `Quot.sound`.
- Exhaustive Python check (`goldreich/`): n = 6–8, m = 2–4, 0 spurious finals, 0 mismatches.
- Consequence: finding a lived history that reaches the public state is as hard as inverting Goldreich's function. By Applebaum–Ishai–Kushilevitz, this extends to one-way functions computable in ⊕L/poly (which include factoring, discrete log and LWE), not to every one-way function; for every one-way function, see the circuit-compiled learner in `lean/HardHalf.lean`. The converse is trivial: average-case hard manufacture is a one-way function.
- So, given write-integrity, **objects unclonable under full read access exist iff one-way functions exist**, and learning matter realises them. The counting transfers are in Lean; the polynomial running time of the maps is argued on paper.
- Prior-art search (audited): certificates of authenticity and physical one-way functions rest on physical randomness. No computational "hardness of manufacture" through a learning write channel was found.

**3. Average-case hardness of planted X3C** (checked; `hardness/`, `quietness/`).
- Instances: planted exact cover plus configuration-model decoys, so every port lies in exactly d lessons and degrees leak nothing.
- Results at d = 4 (medians):

| Attack | n = 240 | n = 360 | n = 480 |
|---|---|---|---|
| CaDiCaL | 0.35 s | 28 s | unsolved after > 25 min |
| HiGHS MILP | 11–16 s | 205 s, or time-out at 240 s | 2/2 unsolved at 1,500 s |
| Algorithm X (MRV) | 339k nodes | — | — |
| WalkSAT-style local search | 0/5 | — | 0/5 (also 0/5 at n = 960) |
| BP + decimation | 0/6 (already 0/6 from n = 120) | — | 0/6 |
| Survey propagation + decimation + restarts | 1/5 | — | 0/5 (d = 5: 0/5 from n = 120) |

- The LP relaxation is fully fractional.
- Local leak tests: AUC of planted vs decoy triples is 0.49–0.51.
- Quietness: the plant is a typical solution (size-biased null: solution count and overlap rank all p ≥ 0.11).
- At d = 4, random instances almost never have a cover (P ≈ e^(−0.114 n)), so the plant is almost always the unique solution.
- On regular instances, BP and SP fixed points are exactly uniform (1/d), hence uninformative.
- About 40% (SP) to 80% (BP) of the plant must be revealed before message passing locks onto it.
- Large sizes (`hardness/large/`): at n = 600, both CaDiCaL and HiGHS time out after 2,400 s. Runs at n = 720 and 960 are in progress.
- Caveats: few instances per cell; sizes up to about 1,000; no algebraic attacks tried. About 80-bit security needs n in the thousands.

## One-time memory made of learning

- **Lean**, in kernel-R `research/order-necessity/Lean/OrderOTM.lean`:
  - Two keys in dual rail. The first non-empty read erases both by the learning rule (every key cell in error learns to 1).
  - Gates and outputs sit at the cap and record nothing (the saturation sink).
  - Along any read sequence, the exposed analog view depends on at most one key.
  - Exactly one write per bit.
- **Spike-level access** (checked, `one-time-memory/`): the adversary may force any source neuron and record every spike, but cannot pulse a single synapse or read sub-threshold potential.
  - 15 designs pass exhaustive adaptive checks.
  - 9 erase by cap clipping. 6 push the other key into the 0+ margin, where it is kept but no spike expresses it.
  - Boundary on 3 designs: sub-threshold injection breaks them, and so does synapse-level access.
  - With synapse access a single cell cannot work: 0 of about 2.7M tables. A firing read writes nothing, so the other key stays readable.
- **Cell-local presents** (checked, `timed-presents/`):
  - "Shield" attack: a cell inside its present admits nothing, so it escapes erasure.
  - Fix: the garble gain is at least θ, so both key cells enter their presents together. With this fix, both mechanisms (clipping and the 0+) survive with fixed presents.
  - If the present's length tracks learning, every write becomes observable and every design breaks.
- **Lemma** (paper): with identical spike transcripts, two states merge only through cap clipping. Forgetting without telling needs saturation.

## Interface-bounded strong PUF: tested and killed (checked, `puf-entropy/`)

**Idea.** The damage law and `card_traces_le` (Lean, kernel-R) bound everything an attacker can extract through the interface by B = room × log2(writer sets). If the cell's 0+ response had entropy H ≥ B + 128 bits, model-building would be impossible information-theoretically.

**Setup.** The native R cell (engine), with fabrication mismatch of 0.3–3%, 400 devices per setting.

**Results.**
- **Mismatch carries no entropy.** The full-dose identities make every whole dose parameter-independent (Δz = 0.6, Δb = 0.1). With no history, or with a shared history, all devices answer identically: H = 0.
- **Lived history gives about 0.6–2 bits of min-entropy per cell,** with a generous ceiling of 6–8 bits.
- **B is 31–46 bits per cell,** so H < B at every array size.
- **The device saturates within 20–39 queries** and then always fires.
- **A model-based sequential attacker,** using the public simulator, predicts the original device with 0.97–0.99 accuracy after 5–10 queries.

**Lesson.** R's robustness to fabrication, which is a design goal backed by theorems, is exactly what makes it a poor PUF. Individuality in R comes from history, not from the body.

## Natural learners: can a learner recover its own past? (preliminary, `natural/`)

**When the past is recoverable.** It depends on whether each written port's writer can be identified locally, not on whether history is "order" or "quantity".
- Recoverable in polynomial time when attribution is local:
  - ports with a single admissible lesson;
  - pairwise or nested competitions (Lemma L orientations);
  - acyclic or bounded-treewidth attribution hypergraphs.
- NP-hard when attribution is global: overlapping lessons that pack, as in single-cell X3C. This is order-only: at t = 1 a lesson writes once.

**Natural instances, not planted-regular.**
- Setup: a random curriculum of k random 3-sets on n ports, and a random lived order. The cell builds a random greedy maximal packing with union W.
- Recovering any history amounts to an exact cover of W by lessons inside W.
- At k/n = 1–2, CaDiCaL solves it with 0 conflicts up to n = 2,400: attribution is nearly forced.
- At k/n = 4, n = 300 (|W| ≈ 246), CaDiCaL fails on 2 of 2 instances within 2M conflicts.
- A transition seems to separate a recoverable past from a computationally sealed one once experiences overlap enough.

**Scaling** (`natural/scaling.txt`; CaDiCaL median conflicts, 4 instances per cell, budget 2M):

| k/n | n = 60 | n = 90 | n = 120 | n = 180 | n = 240 |
|---|---|---|---|---|---|
| 3 | 6 | 118 | 42 | 649 | 267,896 |
| 4 | 130 | 879 | 8,094 | 214,780 | >2M (4/4 unsolved) |
| 5 | 112 | 880 | 6,930 | 82,836 | — |

The cost grows by roughly ×10 per +30 ports at k/n = 4: exponential growth on natural, unplanted-by-design instances.

**Theory** (`natural/sim.py`, `over.py`, `sig.py`). Sections P1–P3 are proved; S1–S3 are sketches that match simulation.
- **P1, inverting = finding a cover.** Inverting the map (lessons, order) → (lessons, W) is exactly finding a perfect matching of the lessons inside W, H_W.
- **P2, weak hardness suffices.** If every efficient algorithm fails on a 1/poly fraction of instances, the map is a weak one-way function, and Yao amplification gives a standard one-way function.
- **P3, no gadget reduction.** H_W is locally tree-like, so no gadget-based reduction from Goldreich or planted 1-in-3 SAT can produce this distribution. No standard-assumption reduction is known.
- **S1, structure.** The differential-equation method gives |W|/n → 1 − (1+6c)^(−1/2), where c = k/n, and the extra-lesson density inside W, which matches simulation at n = 3,000.
- **S2, first moment.** The expected number of covers per port turns positive near c* ≈ 3.55. So k/n = 4 sits just above the point where extra covers appear, which is the regime where planted problems are typically hardest. This matches where the solver cost explodes.
- **S3, solution space.** At n = 60–90, c ≤ 3 gives 1–2 covers, and c = 4 gives 3–638 covers. Overlap with P is 0.2–0.55, and the backbone is about 0: an isolated-cluster picture.
- **Status.** One-wayness of natural learners is equivalent to average-case hardness of a "planted random X3C" problem. That problem is well defined, but it is not a standard assumption.

**Density scan** (`natural/threshold/`, 660 instances, k/n = 1.5–6, n = 60–240). Three distinct things appear, and none is a single sharp "irrecoverability" step.
- **A core transition:** the unit-propagation kernel of the attribution hypergraph goes from empty to giant around k/n ≈ 2.2. It is all-or-nothing within an instance and is necessary for hardness.
- **An exponential onset in n, from k/n ≈ 2.75:**
  - at k/n = 3, cost goes 26 → 2,930 conflicts from n = 60 to 240;
  - at k/n = 3.25, it goes 44 → over 300k;
  - for k/n from 3.25 to 6, nothing is solved within a few 10⁵ conflicts at n = 240.
- **A broad cost peak at k/n ≈ 4–4.5,** where instances have tens to hundreds of covers.
- **The true history stops being identifiable at k/n ≈ 3.3.** Below that density P is the unique cover (but the problem is easy); above it, many covers exist.
- **Honest framing:** this is a core transition followed by exponential-in-n hardness, plus loss of identifiability at about 3.3. It is not a sharp computational phase transition.

**Attacks on natural instances** (`natural/attacks/`, `natural/restart.py`). None makes the problem easy.
- **Greedy-restart attack:** rerun random sequential packing restricted to the lessons inside W, with fresh orders. 0 exact covers in 120,000 tries for each (c, n) with c = 4, 5 and n = 60–240.
- **Strongest attacks:** CaDiCaL with BP-marginal or degree-feature phases gains a constant factor of 2–4×.
  - Growth stays super-polynomial: at c = 4, 5, cost goes from about 10⁴ to about 2·10⁵ between n = 120 and 180, and n = 240 is unsolved in 170 s.
- **Other attacks also fail to scale:** MILP (zero, greedy-like and random objectives), DPLL with feature ordering, BP decimation, WalkSAT-style packing search, kernelisation, LP.
  - The kernel left after unit propagation and failed-literal probing is essentially the whole instance.
  - The LP solution is mostly fractional.
- **Greedy-bias features carry weak signal:** AUC 0.65–0.72 for degree features. BP marginals reach 0.68–0.73 at c = 4, 5, and 0.80–0.89 at c = 3, rising with n.
  - c = 3 is the most exposed density.
  - c ≈ 4–5, just above the cover-count threshold e²/3 ≈ 2.46 lessons per port of W, is the hardest.
- **Not yet tried:** survey propagation or reinforced BP at c = 3; better exactly-one encodings; larger samples.

**Open.** Three questions remain:
- whether the transition is sharp;
- whether the cost grows exponentially above it;
- whether other attacks fail too (BP, MILP, local rules exploiting the greedy bias).

If confirmed, ordinary learners would become one-way functions spontaneously, with no design.

## Candidate law: overlap erases authorship but keeps content (audited, under test)

**Statement.** In stop-on-success learning matter there is an overlap threshold c*, around 3.55 lessons per port at t = 1, such that:
- **Below c*,** the record determines the life. The authorship of every written trace (which experience wrote it) is unique and recoverable.
- **Above c*,** the learner keeps exactly what it learned (which ports are written: its competence), but irreversibly loses who taught it. Many lives fit the same self. Identical states behave identically under every future, including lesion and relearning, so no experiment can tell which life was lived. Finding even one consistent life is computationally hard.

**How it is achieved.** No erasure mechanism is involved: the learning law plus overlap does it.

**Neural prediction.** Pattern separation would keep a learner below c*, which preserves source memory. Above c*, source memory should fail sharply with input overlap, while item memory stays intact.

**What would make it a law:**
- (a) universality beyond t = 1, including an external model (Brader–Senn–Fusi);
- (b) average-case hardness surviving the attacks;
- (c) support from existing source-memory data.

## Other surviving results (paper, audited)

- **Commitments verified by re-living.**
  - Live a secret x, fire E, and publish the device in state s(f(x)).
  - To open, reveal x. Anyone re-lives x on any genuine body and checks bit-exact equality.
  - Exactness comes from R's parameter-free whole doses.
  - Binding needs f injective. Hiding rests on one-wayness.
- **Reduction for fabrication-invariant bodies.** Every proposed key reduces to one of three cases:
  - a one-way function evaluated by matter;
  - a secret distributed by a dealer or a common source;
  - a stored secret readable through the interface.

## Bridge M1: the native cell executes the batch step of the idealised network (Lean, `lean-native/`)

`native_batch_step` is proved in kernel-R's native hybrid-cell semantics, with no open obligation. It holds for a 3-port cell at rest, with fabrication parameters in the ±0.3 % or ±10 % box and thresholds in the `BatchConfig` range. For a duplicate-free batch S delivered simultaneously, the execution reaches rest with b unchanged, and exactly one of two things happens:
- **the cell fires exactly once,** and every gain is unchanged;
- **the cell stays silent,** every port of S ends at min(z + dose, log cap), and the other ports are unchanged.

**Uniqueness** (`native_batch_step_unique`). Every complete execution has the same end state, the same b and the same firing date.

**Supporting results:**
- **The monotone firing score.** Firing is monotone in Σ_{p∈S} e^{z_p} and in S (`batchFires_mono`, `batchFires_subset`).
- **A fire writes no b.** No MARK section is active at the firing instant (`early_quiet`).
- **The overlapping multi-port write.** Overlapping ERROR sections each deposit exactly one dose (`settle_write`).
- **Clipping at the cap** (`settle_write_clipped`).

**Checks.**
- No `sorry`.
- Only the axioms propext, Classical.choice and Quot.sound.
- kernel-R's native audit passes with the modules included: 6,643 declarations from 88 modules.

**Building.** These files compile inside kernel-R's `research/recursive-learning/native` package; see `lean-native/README.md`.

## Without inverter cells, guarded networks need superpolynomially many cells for clique (Lean: `lean/MonoSwitch.lean`, `lean/MonoClique.lean`, `lean/MonoNet.lean`)

**Claim.** A guarded network without inverter cells, with its state frozen, computes a monotone function and is simulated by a monotone circuit of size |Line| + n·(5 + 4Δ + 2Δ(CΔ+1)) (fan-in Δ, cap C). Every monotone circuit for transversal k-clique has superpolynomial size. So every inverter-free network for it has superpolynomially many cells. No computational assumption is used. With inverter cells, kernel-R networks express every Boolean function.

**Proved in Lean** (no `sorry`; the audit checks 5831 declarations, standard axioms only; details in `lean/notes/Monotone_results.md`).
- **Monotonicity and simulation.** `fires_mono`, `netFn_mono`: more active lines never silence a cell. `thr_seq`: a weighted threshold over d inputs costs 2 + 2d(V+1) AND/OR gates. `net_circuit`: the whole network, with the cost above; |Line| + 29n in the native fragment.
- **Switching lemma.** `switch_cnf_dnf`, `switch_dnf_cnf`, `or_approx`: Jukna's monotone switching lemma, by depth-d branching, with no sunflower lemma.
- **Approximation method.** `approx`, `criterion`: CNF approximators of clause size r; only OR gates err.
- **Lower bound.** `clique_lower_bound`: with positive tests the transversal cliques and negative tests the complete (k−1)-partite graphs, (k−1)^t ≤ s·r^(r+1) or m^t ≤ 2s(2r)^(r+1) whenever 2t² ≤ r+1 and 2r ≤ m². `clique_superpoly`: with m = (2t)^(8t), k = m+1, N ≤ (2t)^(48t) variables, s ≥ (2t)^(4t²−2)/2 and N^(t/13) ≤ 2s, that is N^Ω(log N / log log N).
- **Networks.** `net_clique_lower_bound` for every fan-in and cap; `native_clique_superpoly`: a native network computing transversal k-clique has (2t)^(4t²−2) ≤ 2(N + 29n).

**Scope.**
- To our knowledge the first monotone circuit lower bound in Lean. Thiemann's Isabelle entry (AFP `Clique_and_Monotone_Circuits`, 2022) proves Razborov's exponential bound with sunflowers; the bound here is quasi-polynomial.
- One frozen state, not the training process. Nothing is said about networks with inverter cells.

## Without inverter cells, guarded networks need exponentially many cells for an explicit NP function (Lean: `lean/MonoPoly.lean`)

**Claim.** Every monotone circuit for Andreev's polynomial function (does a `p × p` Boolean matrix contain the graph of a polynomial of degree < t over ZMod p?) has at least 8^t / 2 gates, for a prime p ≤ 128t²(log₂ t + 1). With N = p² variables this is 2^Ω(N^(1/4) / √(log N)). So every inverter-free network computing it has exponentially many cells. No computational assumption is used.

**Proved in Lean** (no `sorry`; the audit checks 7577 declarations, standard axioms only; details in `lean/notes/Monotone_results.md`, §5).
- **Same method.** `criterion` from `MonoSwitch.lean`, unchanged: only the tests change. For clique, r edges force only about √(2r) vertices; for polynomials, r entries force r independent conditions.
- **Counting.** `graph_unique`, `pos_monomial_poly` (Vandermonde: s entries lie on at most one graph), `pos_clause_poly`, `neg_clause_poly`, `bad_card`.
- **Lower bound.** `poly_lower_bound`: M^s ≤ 2sc(s−1)^s or p^s ≤ 2sc(2(s−1))^s whenever 2(s−1) ≤ p and 2p^s(M−1)^p ≤ M^p. `poly_exp`: t^t ≤ 2sc for a prime 9t⁴ < p ≤ 18t⁴. `poly_exp_sharp`, `poly_exponential_sharp`: 8^t ≤ 2sc for a prime 64t²L < p ≤ 128t²L, t ≤ 2^L.
- **Networks.** `net_poly_lower_bound` for every fan-in and cap; `native_poly_exp`: a native network computing the function has 8^t ≤ 2(p² + 29n).

**Scope.**
- The bound is classical: Andreev (1985) 2^Ω(N^(1/8−o(1))), Alon–Boppana (1987) 2^Ω(N^(1/4)√(log N)). New here: the machine-checked proof by the switching lemma, without sunflowers, and its transfer to kernel-R networks.
- For clique the bound stays quasi-polynomial. One frozen state, not the training process. Nothing is said about networks with inverter cells.

## With at most log n − 4 log log n inverter cells anywhere, networks still need superpolynomially many cells (Lean: `lean/NegPoly.lean`)

**Claim.** Kardeş's recursive majority (arXiv 2612.00464, 2026, Lemma 2.1) seeded with Andreev's polynomial function gives a monotone NP function on n inputs such that every circuit with at most j NOT gates has at least 8^t / 2 gates, with n = (2^(j+1) − 1)p² and p ≤ 128t²(log₂ t + 1). Up to log₂ n − 4 log₂ log₂ n − O(log log log n) NOT gates, the size is superpolynomial. The bound transfers to guarded networks with that many inverter cells placed anywhere. No computational assumption is used.

**Proved in Lean** (no `sorry`; standard axioms only; details in `lean/notes/NegLimited_plan.md`).
- **Model.** `NSeq l k`: straight-line programs over variables, constants, AND, OR and NOT, with exactly k NOT entries; `HasNegCircuit f s t`; `nseq_zero_iff`: no NOT is exactly `MonoSeq`.
- **Recursive majority.** `recMaj h (j+1) (X, Y, Z) = maj3 (recMaj h j X) (recMaj h j Y) (h Z)` on disjoint blocks (`Blk`, `card_blk`). `recMaj_lower`: if h 0 = 0, h 1 = 1 and every monotone circuit for h has at least S gates, every circuit for `recMaj h j` with at most j NOT gates has at least S gates. Key steps: `NSeq.subst`, `NSeq.first_neg` (the oldest NOT gate reads a strictly shorter monotone program; fixing a block makes it constant).
- **Instance.** `recMaj_poly_sharp`, `recMaj_poly_exponential`: seeded by `poly_exp_sharp`, 8^t ≤ 2s with at most j NOT gates; the function is monotone (`recMaj_mono`).
- **Networks.** `NetInv`: `OrderNecessity.Net` with a set of inverter cells anywhere in the DAG (`fires_of_inv_empty`: none gives back `Net`). `netInv_circuit`: |Line| + n(Δ + 1 + cellCost) gates with at most |inv| NOTs. `nativeInv_recMaj_lower`: a native network with at most j inverter cells computing the function has 8^t ≤ 2((2^(j+1) − 1)p² + 33n).
- Also kept from a first approach: `boundary_cover` (Amano–Maruoka's decomposition, generalised to comparable pairs), `approx_dichotomy`, `MonoSeq.orRestrict`.

**Scope.**
- Amano–Maruoka (2005) reached (1/6) log log n NOT gates for clique; Andrades (arXiv 2611.41792, 2026) ½ log n − log log n for clique; Kardeş (2026) log n − (4+ε) log log n with perfect matching as seed, whose monotone bound (Rao 2026) is not formalised. Here the seed is Andreev's function, whose monotone bound is machine-checked. Both 2026 papers are preprints.
- Not P vs NP: a superpolynomial bound at ⌈log₂ n⌉ − c NOT gates for an NP function would give NP ⊄ P/poly (contrapositive of Kardeş, Thm 5.2: monotone families in P/poly have polynomial circuits with ⌈log₂ n⌉ − c NOTs); this stays about 4 log log n below. The function is in NP, not shown NP-complete.
- `NetInv` is a frozen-state Boolean model of inverter cells anywhere in the network; kernel-R's present inverters are timed front-end cells (`research/learned-coincidence/Inverters.lean`), and the link is not formalised.

## One gate from NP ⊄ P/poly: exponential size at Fisch(n) − 2 NOT gates for an explicit NP function (Lean: `lean/FischPoly.lean`)

**Claim.** With Fisch(n) = ⌈log₂(n+1)⌉ NOT gates every function has circuits of polynomial overhead (Fischer). For an explicit NP function F on n = 2^m − 1 inputs, every circuit with at most Fisch(n) − 2 NOT gates has at least 8^t / 2 = 2^Ω(n^(1/4)/√log n) gates, while F does have circuits with exactly Fisch(n) − 2 NOTs. F is parity on Hamming weights ≤ 2^(m−1) − 3 and Andreev's polynomial function above (Kardeş, arXiv 2612.00464, Lemma 6.2 and Theorem 6.1, there with clique). One more NOT gate would be enough: a superpolynomial bound at Fisch(n) − 1 NOTs for an NP family is equivalent to NP ⊄ P/poly (Kardeş, Thm 6.3 / Cor 6.4).

**Proved in Lean** (no `sorry`; standard axioms only; details in `lean/notes/FischGap.md`).
- **Lexicographic NOT vector.** `NSeqZ`, `notVal` (NOT outputs read as a binary number, oldest gate most significant); `NSeqZ.lex`, `NSeqZ.lex_lt`: along x ≤ y the NOT vector does not increase, and strictly decreases where an entry drops from 1 to 0; `NSeqZ.zeroWorld`.
- **Markov's theorem, potential form.** `markov_potential_iff`: φ has a circuit with r NOTs iff some monotone potential D < 2^r makes φ monotone on each level set.
- **Lemma 6.2.** `NSeqZ.kardes_not_zero`: with parity up to weight 2^(r+1) − 3, every NOT output is 0 from there on; `kardes_restrict`: any subcube above that weight gives a monotone circuit of no larger size; `kardesFn_inversion`: exactly r NOTs are needed and suffice.
- **Instance.** `fischFn p t m`; `fisch_poly_sharp`; `fisch_poly_exponential`: for every t ≥ 2 there are p, m with n = 2^m − 1 ≤ 65536 t⁴ (log₂ t + 1)², `Nat.clog 2 (n+1) = m`, F computable with m − 2 NOTs and not fewer, and 8^t ≤ 2s for every circuit with at most `Nat.clog 2 (n+1) − 2` NOTs.

**Scope.**
- The bound is a monotone bound in disguise: parity on the low layers uses up every state of the NOT vector, so the circuit is monotone on the upper layers, where Andreev's function sits. The seed is our machine-checked Andreev bound, in place of clique with an unformalised monotone clique bound.
- Fischer's theorem, Kardeş's Thm 6.3 and the NP membership of F are cited, not formalised. Since Andreev's function is not known to be NP-complete, a bound for this F at Fisch(n) − 1 would imply NP ⊄ P/poly, but not conversely.

## The last gate pays for an inductive invariant, and the learner defines the pair it must separate (paper + checked, `last-gate/`; Lean, `lean/ArrowPair.lean`, `lean/ForestCover.lean`, `lean/PeelCover.lean`, `lean/RegularRandom.lean`, `lean/CspGadget.lean`, `lean/CspGadgetMajXor.lean`, `lean/CspGadgetFilters.lean`)

**Claim.** One NOT gate separates `FischPoly.lean` from NP ⊄ P/poly.
- **What the gate pays for.** At Fisch(n) − 1 NOTs nothing negation-specific is left: up to polynomial factors, the size is the larger of the unrestricted size and the size of an *inductive invariant*. That is a set containing 0ⁿ, closed under steps inside Z = {f = [|x| even]}, and excluding 1ⁿ.
- **Every disjoint NP pair is such a question.** A gadget turns a disjoint NP pair into f ∈ P whose last-gate cost is the pair's P/poly separation cost.
- **The pair is already on the learner.** For the natural learner, the pair is the *arrow-of-time pair*: A_C = states a lived past can produce, B_C = states from which a lived future can still complete. They are disjoint iff the curriculum has no exact cover.
- **The dictionary.** Cheap reasons for "no exact cover" map to small separators: local reasons to juntas (AC⁰), GF(q) certificates to AC⁰[q], half-weight failures to one threshold gate. A hard curriculum must avoid all three.
- **Nothing here proves NP ⊄ P/poly.** The full account, with tags for what is proved, checked, measured or open, is `last-gate/README.md`, a living document.

**Proved in Lean** (no `sorry`; the audit checks 9255 declarations, standard axioms only; details in `lean/notes/ArrowPair.md`, `lean/notes/ForestCover.md`, `lean/notes/PeelCover.md`, `lean/notes/RegularRandom.md` and `lean/notes/CspGadget.md`).
- `arrow_inter_nonempty_iff`, `arrow_disjoint_iff`: the pair meets iff some packing covers every port. No hypothesis on the curriculum.
- `exists_uncovered_of_separates`, `kappaOne_le_depth`, `depth_gt_of_covered`: every decision tree separating the pair has depth ≥ κ₁(C), the least size of a port set lying in no packing union (all-ones Delayer).
- `separates_of_free_port`: a free port is a depth-1 separator.
- `linear_separates`, `no_exactCover_of_linear`, `cover_eq_solvable_iff`: the GF(q) row of the dictionary, in both directions over a field (Fredholm alternative).
- `threshold_separates`: the threshold row, "⇒" direction.
- `forest_cover`, `covered_of_girth`, `div_lt_depth_of_girth` (`lean/ForestCover.lean`): the forest criterion (a Berge-acyclic sub-curriculum giving every port of S degree ≥ 2 covers S, by peeling), and the girth corollary: if every family of ≤ g lessons is acyclic and degrees lie in [2, d], every separating decision tree has depth > ⌊g/d⌋.
- `key_lemma`, `covered_of_expanding`, `depth_gt_of_expanding`, `coveredAvoid_of_expanding` (`lean/PeelCover.lean`, round 8): in a minimal uncovered set no lesson is private, and double counting gives 4|N(F)| + Σa + |F₂| ≤ 7|F| + 4|G|. So under 7/4 lesson expansion up to s, with degrees in [4, Δ], every set of ≤ s/Δ ports is covered and every separating decision tree has depth > ⌊s/Δ⌋. The same holds with lessons forced in or out (corrected Lemma 5′).
- `card_not_regHyps_le`, `depth_linear_random_regular` (`lean/RegularRandom.lean`): the probabilistic step. For the union of d ≥ 4 independent uniform partitions of n = 3q ports into triples (every degree is d; not the configuration model), all but a 64K⁴/n fraction, K = 2e³d/3, have no repeated lesson and 7/4 expansion up to s = ⌊n/M⌋, M = ⌈32K⁴⌉, so every separating decision tree has depth > ⌊s/d⌋. The constants are tiny (M ≈ 2.6·10⁸ at d = 4).
- `exactCover_iff_sat`, `arrow_disjoint_iff_unsat`, `depth_gt_of_locallySat`, `gadget_depth_linear` (`lean/CspGadget.lean`): a gadget turns any CSP of `HardHalf.lean` into a curriculum whose exact covers are the CSP's solutions, so its arrow-of-time pair is disjoint iff the CSP is unsatisfiable. If every ≤ s constraints are satisfiable, every separating decision tree has depth > s. For Goldreich's `xorAnd` learner this gives, for all but a 128K⁴/n fraction of wirings and every target, separating depth > ⌊n/M⌋, linear in n.
- `mxK_locallySat`, `mx_gadget_depth_linear` (`lean/CspGadgetMajXor.lean`): the same for the 15-ary MAJ5∘XOR₃ CSP, the predicate that passes every filter. A forcing peel (free bits in 3 of the 5 blocks force the output) turns expansion into local satisfiability, so for all but a 448K₁₅⁴/n fraction of wirings and every target, every separating tree has depth > ⌊n/M₁₅⌋.
- `coverSolvable_iff_affRelax`, `fracCover_iff_basicLP`, `halfWeight_of_balanced`, `gadget_filters_depth_linear` (`lean/CspGadgetFilters.lean`): the filters pull back to the CSP's basic affine and LP relaxations. A balanced CSP's gadget curriculum has the half-weight property and solvable cover equations over every field of characteristic ≠ 2. For xorAnd this holds over every field, so for all but a 128K⁴/n fraction of wirings and every target, the gadget curriculum passes every filter of the dictionary *and* every separating decision tree has linear depth.

**Proved on paper, checked by brute force** (`last-gate/`, n ≤ 7 for the gate and small N for the gadget).
- The Lex Lemma, state compression, and Prop C (the gap can only exist in the hard case n = 2^m − 1, f(0ⁿ) = 1, f(1ⁿ) = 0).
- The Last-Gate Theorem with explicit factors: max(L(f), Inv_Z(f)/(n log n)) ≤ L_{≤Fisch−1}(f) ≤ n^{6+c₀}(max(L(f), Inv_Z(f)) + 1).
- The gadget theorem and its corollary: some f ∈ P has a superpolynomial last-gate jump iff some disjoint NP pair is P/poly-inseparable.
- Depth Ω(log n) on random d-regular curricula: the probabilistic girth step. The forest criterion and the girth corollary are in Lean.
- Random regular curricula in the configuration model expand up to a linear radius (7/4 lesson expansion), by the same first-moment count. (For the layered model, the union of d uniform triple partitions, this is now in Lean, above.)
- The transfer to proofs. An invariant with S-provable closure unrolls into an S-refutation, and every circuit with Fisch(n) − 1 NOTs needs long proofs of its own correctness when the path formula is hard. The provable-correctness condition cannot be dropped: the gadget applied to the Goldreich pair gives a counterexample.

**Measured** (`last-gate/reg.py`, `dt2.c`, `kappa_cegar.py`, `prover_sim*.py`). On random 4- and 5-regular curricula that pass every filter (GF(2), GF(3), half-weight):
- exact decision-tree depth ≈ n/2 (n ≤ 18), within 0–2 of κ₁;
- κ₁ ≈ 0.43 n (n ≤ 36);
- no sublinear uncoverable set found up to n = 150.

**Scope.**
- On random regular curricula of degree d ≥ 4, linear separating depth is in Lean for the union of d uniform triple partitions (`RegularRandom.lean`, tiny constants); for the configuration model and for the filtered family it follows from the same count on paper, without a formalised transfer. For d ≥ 5 the corrected Lemma 5′ gives linear resolution width for their natural encoding, also with constants that only bite around 10¹¹ ports: at the sizes tested (n ≤ 120 at d = 4), the minimal resolution width stays at d (`last-gate/README.md` §6, §8). The gadget curricula, with linear depth and every filter in Lean, carry the route.
- Lifting to AC⁰ meets a density obstruction: sparse curricula lose degree under restriction, and at codegree ≥ n/3 only divisibility barriers remain (Keevash–Knox–Mycroft), which fall in the GF(q) row.
- Fischer's inverter and Kardeş's Lemma 5.1 are not formalised, so neither is the Last-Gate Theorem.

## Kill test of the selector-cube targets: 3-forcing predicates fall in the average case, A₅ survives at the sizes tested (checked, `last-gate/a5-killtest/`)

**Claim.** The top-down plan of `last-gate/` needs a curriculum whose lived states are hard to separate from the unlived ones on one slice. The test bed is the *selector cube*. Every port is present except the right-hand-side selectors, with exactly one selector per constraint, so all states have one weight. On the cube a state is lived iff its CSP has a solution, and its lived pasts are the solutions. A slice separator therefore decides planted against random right-hand sides. Two targets were run against generic engines.
- **3-forcing predicates fall in the average case.** These are the predicates of the affine and Res(⊕) bounds (`Statement.lean`, `PresenceHard.lean`), maj5 included.
  - A single-input vote followed by WalkSAT inverts planted b: every one tested for PA and PB, and all but one (at n = 1024) for MAJ5. A random b has no preimage. "Accept iff vote + walk finds a preimage" therefore separates planted from random, with one-sided error, at the sizes tested (n ≤ 2048).
  - The vote is not luck: every 3-forcing 5-ary predicate has an input whose correlation with the output is at least 1/4.
- **A₅ survives at the sizes tested.** The relations are xyz = b over A₅.
  - The CDCL conflicts needed to refute a random b grow from 6.6k at n = 12 to 627k at n = 48 (5-regular).
  - CDCL needs 235k conflicts to solve a planted b at n = 48.
  - Min-conflicts local search finds none of 47 planted solutions.
  - At the gadget level, the curriculum is built and checked at the letter. The LP, Sherali–Adams at level 3 and the cover equations over every field never refute, local statistics are at exact chance, and the only kill found (pair collisions) needs m ≳ 0.8·n^{3/2}.
  - The attacks of the literature on this object (CHVW's rank attack, an AOW-style spectral test) find nothing at m = Θ(n) on linear hosts.

**Prior work.** The A₅ target is not new as an object. What this section adds is the curriculum reading (lived states on the selector cube, the gadget, the invariants of `last-gate/`) and the measurements.
- **BBKK** (Barak, Brakerski, Komargodski, Kothari, EUROCRYPT 2018; IACR ePrint 2017/312 = ECCC TR17-060). Our A₅ instances are their block-local PRG candidate over a non-abelian simple group, output j = x_i ∗ x_j ∗ x_k, except that our index triples come from a random d-regular (linear) hypergraph rather than uniformly, at m = Θ(n). The abstract claims that the candidate resists Gaussian elimination and SoS whenever m = n^{1.5−ε}. In §7 the SoS part follows from KMOW, since the predicate supports a pairwise-uniform distribution. The Gaussian-elimination part rests on evidence (equations over non-abelian groups are NP-hard), and the authors say they have not studied the candidate's security extensively. Verified: the ePrint abstract, and §1.1 and §7 of the full text of ECCC TR17-060, revision 1. The ePrint PDF was not reachable, so section numbers may differ in its 2019 revision.
- **CHVW** (Chen, Hhan, Vaikuntanathan, Wee, TCC 2019; IACR ePrint 2019/1085). A subclass of the BBKK candidate is broken "using simple matrix algebra" (a rank attack). Verified: the ePrint abstract only. That it needs an efficient map of G into a matrix group (A_w, w ≥ 5, included) and a specific index pattern, found in a non-negligible fraction of uniformly drawn index layouts, is from search excerpts. The pattern used below is a reconstruction.
- **AOW** (Allen, O'Donnell, Witmer, FOCS 2015; arXiv 1505.04383; full text read). If P supports no t-wise uniform distribution, random CSP(P) is refuted efficiently from Õ(n^{t/2}) constraints (Theorem 2.4; larger alphabets in Appendix B). R_b supports a pairwise-uniform distribution but no 3-wise uniform one, so refutation needs m ≫ n^{3/2}, consistent with the pair collisions at 0.8·n^{3/2}.
- **KMOW** (Kothari, Mori, O'Donnell, Witmer, STOC 2017; arXiv 1701.04521, abstract verified) and **BGMT** (Benabbas, Georgiou, Magen, Tulsiani, Theory of Computing 8, 2012, art. 12; abstract verified). SoS, and Sherali–Adams with the canonical SDP, lower bounds for predicates that support a pairwise-uniform distribution. They hold for the Z₃ twin x + y + z = b too, which Gauss solves, so they are not calibrated: they do not separate A₅ from Z₃.
- **Bhangale–Khot** (arXiv 2009.02815 v2; v1 had an error in its soundness analysis, fixed in v2; statement verified in the v2 introduction). For every finite non-abelian G, on satisfiable 3-LIN over G it is NP-hard to satisfy more than a 1/|[G,G]| + ε fraction of the equations. For a perfect group such as A₅ this is random assignment. The 1/|[G,G]| algorithm goes through the abelianisation, the same obstruction as our cover equations. This is worst-case hardness, not hardness of random sparse instances.
- **Goldmann–Russell** (Information and Computation 178, 2002). Solving systems of equations over G is NP-complete for every non-abelian G, and in P for abelian G (from search excerpts).

**Measured, 3-forcing predicates.** Scripts: `e1`–`e5`, `step0.py`, census. PA = `0x18fb3ab` is one of the 384 3-forcing predicates of least maximal single-input correlation; the others are PB = `0x18bf1bb` and MAJ5.
- **The model** (`step0.log`).
  - Exact cover ⇔ b in the range of f, on all 1,386 states of a k = 5 instance (0 mismatches).
  - Constructed orders reach every lived state, and 0 of 31,710 random orders reach an unlived one.
- **Census** (`predstats.log`, `predcorr.log`).
  - There are 97,536 3-forcing 5-ary predicates: 384 of degree 3 and 97,152 of degree 4.
  - All are balanced, and none is 1-resilient.
  - In every one of them, some single-input Walsh coefficient is at least 8/32. PA attains exactly 8/32 on every input.
  - The degree-1 weight Σ_i Ŵ(i)² is at least 288/1024.
- **Inversion of planted b** (`summary_e4.txt`, `e5_*.jsonl`).
  - PA at Δ = 1.1, 1.25, 1.5, 2 and PB at Δ = 2: vote + walk inverted 6 of 6 planted b at each size tested (n = 64–1024), with median walk length 0.25n to 5.3n flips.
  - The near-threshold runs (PA, n = 1024–2048, Δ = 1.1 and 1.25): 12 of 12 planted b inverted.
  - MAJ5 at Δ = 1.25: 6 of 6 up to n = 512, and 5 of 6 at n = 1024.
  - The vote alone gets 71–83% of the bits right.
- **Refutation of random b.**
  - CDCL refutes random b quickly away from the threshold: PA at Δ = 2 needs a median of 13.7k conflicts at n = 1024.
  - Near the threshold it does not. At Δ = 1.25: median 56k conflicts at n = 1024, 805k (50 s) at n = 1536, and a 300 s timeout at n = 2048 (one run). At Δ = 1.1, 2 of 2 runs time out at n = 1536.
  - The exact-cover LP (the basic LP, `fracCover_iff_basicLP`) refutes every random b for MAJ5: 60 of 60 at n = 16–96, Δ = 2. For PA it refutes none.
  - The following never refute: the GF(2) cover equations and unit propagation (n ≤ 128), and the GF(3) and GF(5) cover equations (24 of 24 solvable, PA and MAJ5, n = 12–24).
  - The minimal unsatisfiable core grows like n/3, and the treewidth upper bound like 0.73n.
- **Binding** (`summary_e1e2e3.txt`).
  - PA keeps its value under a one-bit flip at 100 of the 160 (input, position) pairs, so the target is never binding curriculum-wide.
  - At the planted state, the past is unique in 5–35% of instances at Δ = 1.5, in 20–80% at Δ = 2, and in 80–100% at Δ ≥ 3 (n = 16–64, 20 instances per cell).
- **Local tests do not see the difference** (`e2`).
  - Every planted and every random state is locally covered.
  - So are all 3,600 swap neighbours of planted states. 20 of them are lived, all flips of b_j at one constraint.

**Measured, A₅.** These runs are at the CSP level (`control_a5b.py`, `control_a5_reg.py`, `summary_a5_reg.txt`).
- **Random 3-uniform, m = 1.5n.**
  - CDCL refutes every random b (20 of 20, n = 40–64). The median conflicts are 23k, 21k, 137k and 26k at n = 40, 48, 56 and 64, with a large spread (737 to 898k at n = 64).
  - Min-conflicts with 2000n steps solves 0 of 20 planted b.
- **Random d-regular.**
  - Median conflicts to refute a random b, d = 4: 9.6k, 314k and 564k (113 s) at n = 12, 24 and 36.
  - Same measure, d = 5: 6.6k, 27k, 153k and 627k (171 s) at n = 12, 24, 36 and 48.
  - Solving a planted b grows too: 197k conflicts at d = 4, n = 36, and 235k at d = 5, n = 48.
  - Min-conflicts solves 0 of 27 planted b.
- **Structure** (`ppdef.log`, `lincons.log`, `switch.log`, `expansion2.log`, `percolate.log`).
  - **pp-definitions.** Those behind the NP-completeness of the selector language check by brute force: multiplication by constants, the centre {1}, constants, inverse and the multiplication graph. R_b is pairwise uniform, and A₅ is perfect.
  - **No linear consequence.** In the one-hot encoding, the only affine relations vanishing on R_b are the three trivial ones, over GF(2), GF(3) and GF(5). In the 6-bit encoding, the affine hull of R_b is all of GF(2)¹⁸.
  - **The switch lemma, checked.** The whole-curriculum switch lemma below holds exhaustively with S₃ on 6 small hypergraphs: 0 violations among 5,238 to 3,119,040 switches per hypergraph. Without the constraint port c_j, 2-lesson switches appear.
  - **Switch size on random hypergraphs.** On random d-regular hypergraphs, the least number of variables a switch must change is between 42 and 51 at n = 90 for d = 4 (3 of 4 runs; the fourth gave only the lower bound 34). For d = 5 at n = 60 it is between 34 and 41.
  - **Guess-and-propagate.** It needs a greedy seed of about 0.10n, 0.045n, 0.026n and 0.018n variables for d = 3, 4, 5 and 6 (n = 150–600). So it costs 60^{Θ(n)} at constant d.

**Measured, A₅ gadget.** The gadget curriculum is now built and checked at the letter (`a5-killtest/gadget/`, exact commands in its README).
- **The gadget.** It uses the encoding with the constraint port c_j, `LawHub` (cap 1, t = 2) and the input cube D, of weight 1 + 182m.
  - On D, only the 3,600 lessons Con(j, a) with a₁a₂a₃ = b_j fit in the state. The state therefore holds 60n + 3,600m lessons and 182m + 1 ports.
  - H is random d-regular, d = 4, 5. It is linear where stated: two constraints share at most one vertex.
- **Step 0: the model at the letter** (`step0_run1.log`, `step0_run2.log`).
  - Exact covers (Algorithm X) and solutions (backtracking) are in bijection on all 18 states tested, planted and random. The instances are K4 (14,640 lessons, 729 ports) and n = 6, d = 3 (21,960 lessons, 1,093 ports).
  - The literal learner that runs a cover first, then every other lesson, ends exactly on s. Its writers are the cover, and every lesson is blocked at the end, including a sample of 2,000 Con lessons outside the compression. There are 0 mismatches on the 8 states of run 2; run 1 was stopped before its totals.
  - Over 240 random orders, the final state is always the hub plus a disjoint union of the writers (0 violations). An unsolvable b never reaches s.
  - So lived ⇔ exact cover ⇔ solution, with pasts ↔ solutions, as on paper.
- **The planted past is unique** (`e1_rigid_d*.jsonl`; Glucose4 with the clause x ≠ x\*).
  - d = 4: 1/1, 3/3, 3/3, 2/2 and 1/1 at n = 9, 12, 18, 24 and 30. Each proof takes at most 12.4 s.
  - d = 5: 3/3 at n = 12 and at n = 18.
  - The 43 random b that CDCL settled (CSP at d = 4 and 5, and gadget) are all unsatisfiable, as E[#solutions] = 60^{n−m} predicts.
  - At d = 3 (m = n) the past is not unique: planted states at n = 6 have 1 to 4 solutions.
  - On paper, a switch between two lived cubes changes some x_v, hence Var(v, ·) and the d lessons Con(j, ·) with j ∋ v. So it takes at least 1 + d lessons and d selectors, and this is attained.
- **Certificate sizes.**
  - **Definitions.** A presence certificate for Var(v, x\*_v) is a set of constraints whose subsystem forces x_v = x\*_v. An absence certificate forbids another value of x_v, or (without using j) another assignment of constraint j.
  - **(A) Deletion-minimal certificates** (`e1_rigid.py`, simple H). They give an upper bound on the least certificate. Presence needs most of the constraints at these sizes: 18 of 24 at n = 18, and 22–23 of 32 at n = 24 (d = 4).
  - **(B) Least peeling cores** (`e4_core.py`, linear H, SAT). They give a rigorous lower bound. By the peeling lemma (paper), a constraint with a free vertex of degree 1 can be dropped. So every certificate contains a core in which each vertex outside the fixed set has degree 0 or ≥ 2. At d = 4, the presence cores average 6.3, 9.6 and ≥ 13.8 at n = 24, 48 and 96. At d = 5 they average 5.4, 7.6 and ≥ 9.4.
  - **(C) Excess cores** (`e4b_excess.py`, linear H, MILP). These are cores with more constraints than free variables, so this is a counting heuristic, not a proof. They grow linearly: about 0.7n at d = 4 and 0.5n at d = 5 for presence, from n = 24 to 48. At n = 96 (d = 4) and n = 72 (d = 5) the MILP did not close.
  - **Small Con-absence certificates.** Those of 3 to 5 constraints come from pairs of constraints sharing two vertices, which simple H allows. On linear H the least Con-absence core is at least 4.
- **Local statistics predict presence at exact chance** (paper; `e2_local.log`).
  - **Degree 1.** Every cell lies in 119 lessons (59 Var and 60 Con), and c_j and σ_{j,b_j} lie in 3,600 each. So the multiplicities of the ports sum to the same value for the 60 lessons Var(v, ·), and for the 3,600 lessons Con(j, ·).
  - **Degree 2.** The overlap profile |L ∩ L′| is the same for every candidate. For example, Con(j, a) agrees with the other Con(j, ·) of the state on exactly 3, 2, 1 or 0 positions for 1, 0, 177 or 3,422 of them, whatever a.
  - **Consequence.** Every statistic of degree 1 or 2 predicts presence at exact chance: 1/60 for Var and 1/3,600 for Con. For the 3-forcing predicates, by contrast, the single-input vote gets 71–83% of the bits.
  - **Tree-like balls.** On a constraint hyperforest through v, the restriction of b is independent of x_v. So every predictor that sees only a tree-like ball is at chance. Radius-1 balls are mostly tree-like: from 0.68 to 0.97 at d = 4, and from 0.43 to 0.96 at d = 5, for n = 48 to 768.
- **Natural decoys** (paper).
  - The state contains 59n absent lessons Var(v, g′) and 3,599m absent lessons Con(j, a). That is about 4,857.7n at d = 4 and 6,057.3n at d = 5, so 59/60 of the state's Var lessons and 3,599/3,600 of its Con lessons.
  - At the end every port of s is set, so all of them are blocked. Var(v, g′) is blocked by d + 1 writers. Con(j, a) is blocked by Con(j, x\*|_j) and by Var(u, x\*_u) wherever a differs from x\*.
  - A decoy is ruled out only by an absence certificate, whose cores are measured above.
- **Engines, planted b against random b.** A random b is unsatisfiable w.h.p. for d ≥ 4. "Measured" refers to `a5-killtest/gadget/logs/`.

| engine | result | status |
|---|---|---|
| exact-cover LP (HiGHS) on the compressed gadget, n = 6, 9, 12, 3 instances each | feasible on planted b, and on random b proved unsatisfiable. The point y_Var = 1/60, y_Con = 1/3,600 is always feasible | measured + paper |
| Sherali–Adams, level 3 | feasible: uniform on R_{b_j} on a constraint's triple, uniform elsewhere. R_b is 2-uniform, so the marginals agree (any simple H) | paper |
| Sherali–Adams, level Ω(n) | feasible: the support is 2-independent and H expands (Benabbas–Georgiou–Magen–Tulsiani) | recalled |
| SoS | not tested: no SDP solver was available | — |
| cover equations over GF(2), GF(3), GF(5) and Q | always solvable, for every b. The marginal map R_b → G³-marginals has rank 178 = 3·60 − 2 over each field: the kernel of its adjoint solves a Pexider equation on G, and A₅ is perfect. On unsatisfiable K4 instances, rank(A) = rank(A∣1) = 716 | measured + paper |
| unit propagation, peeling of the gadget | 0 lesson literals implied. The least port multiplicity in the state is 119 | measured |
| GAC / SAC on the CSP | nothing is forced until two variables of a constraint are fixed (latin) | paper |
| guess-and-propagate (greedy seed, 30 candidates) | seed/n is 0.062 → 0.057 at d = 4 (n = 250 → 2,000) and 0.040 → 0.036 at d = 5. That costs 60^{0.057n} ≈ 2^{0.34n} and 2^{0.21n}; an independent measurement gave 2^{0.27n} and 2^{0.15n} | measured |
| BP, BP-guided decimation | overlap with x\* 0.000–0.031 (chance 0.017), max-marginal 0.0167 (uniform); decimation 0/4 at n = 24, 48, 96 | measured |
| min-conflicts, 10% random steps, 20,000n steps | d = 4: 5/5, 2/5 and 0/5 at n = 9, 12 and 18, 24, 36. d = 5: 5/5 and 2/5 at n = 9 and 12 | measured |
| CDCL (CaDiCaL) on the CSP, d = 4, median conflicts of 3 | planted: 520, 6,215, 90,410, 217,053 and 173,901 (1 timeout) at n = 12, 18, 24, 30 and 36. Random: 7,898, 13,662, 137,541 and 129,102 (1 timeout), then 2 timeouts of 3 at n = 36 (240 s). About 2^{0.4n} | measured |
| CDCL on the CSP, d = 5 | planted 2,720 → 72,193 and random 7,346 → 175,797 from n = 12 to 48. About 2^{0.13–0.19n} | measured |
| CDCL on the gadget's exact-cover CNF, d = 4, n = 6, 9, 12 | conflicts comparable to the CSP (planted 53–13,599, random 3,931–19,218), but 50–100× slower per conflict | measured |
| pair collisions (union-find on pair products) | kill only from m ≈ 0.8·n^{3/2}. There every random b is refuted, and 86–90% of the planted x is determined at c = 0.8 (99.9–100% at c ≥ 1.6), with m = c·n^{3/2}. At c = 0.4, 1 random b of 3 is refuted (n ≥ 500). At m = Θ(n) there are 0–6 collisions and no cycle | measured |
| abelian quotients, characters | none: A₅ is simple and perfect, so no linear equation follows | paper (standard) |

- **Verdict at the gadget level.** At m = Θ(n), d = 4 and 5, no polynomial engine tested inverts or refutes. The only kill found is the expected one: pair collisions at m ≳ 0.8·n^{3/2}, outside the gadget's regime. d = 4 is the best setting measured, and d = 3 loses uniqueness. Linear H is recommended: it removes the collisions behind the small Con-absence certificates.

**Measured, literature attacks** (`a5-killtest/attacks/`, exact commands and the reruns in its README). The instances are those of the gadget block, at the CSP level.
- **CHVW's rank attack is built on pair collisions.** As reconstructed (CHVW's text was not read), it uses a *rectangle*: four constraints (u_i, s, w_k), i, k ∈ {1, 2}, with a shared middle variable s. For a planted b the 8 × 8 matrix [ρ(b_{ik})] in the 4-dimensional representation has rank ≤ 4, which is the exact consequence b₁₁b₂₁⁻¹b₂₂b₁₂⁻¹ = 1. Two constraints of a rectangle share two vertices {u_i, s}. So a rectangle is made of pair collisions, it is a special case of the pair-collision attack above, and a linear host has none at any m [paper].
  - Linear d = 4 and d = 5 hosts, n = 30–240, 3 instances per cell: 0 rectangles. Simple but non-linear d = 4 hosts, n = 60 and 120: 0 rectangles.
  - Uniform triples with m = c·n^{3/2}: 0 rectangles at c ≤ 0.8 (n = 60, 120). At n = 40 and n = 60, rectangles appear in 1 and 0 of 3 instances at c = 1.6, in 2 and 1 of 3 at c = 3.2, and in all 3 at c = 6.4 (7–17 rectangles).
  - Wherever a rectangle exists, a planted b has rank 4 on each of them, and a random b is refuted (rank 6 or 8; the 4-cycle check fails).
  - The constant grows with n. A first-moment count gives about m⁴/(4n⁷) rectangles on uniform triples, so the attack needs m ≈ n^{7/4} [paper, sketch; added at integration]. It fires later than the pair collisions (≈ 0.8·n^{3/2}).
- **An AOW-style spectral test refutes nothing at m = Θ(n).** It is built from pairs of constraints that share their third vertex.
  - Linear d = 4, 5 hosts, n = 60–360, one instance each: ‖A‖ = 14–24 against thresholds 5.3–6.7, so 0 refutations.
  - Linear hosts with m = c·n^{3/2}, c ≤ 0.6 (n = 60), and uniform triples up to c = 10 (n = 40, m = 2,529): 0 refutations. At c = 10 the random ‖A‖ is still about 1.3 times the threshold, and the matrix is nearly dense.
  - No threshold value is claimed (finite-size effects). AOW's theorem puts it at m ≫ n^{3/2}.
  - The scalar-character version separates nothing up to c = 0.6 (planted/random ratio ≈ 1.0, n = 60).
  - **Normalisation caveat.** The threshold m·d/n used in the runs, with an integer, non-orthogonal basis of the representation, is not a proved certificate: with an orthogonal ρ it would reject planted b. Planted b never fell below it in the runs. With an orthogonal ρ and the Cauchy–Schwarz threshold m²/(n_piv·P), planted and random b give the same ‖A‖ at m = Θ(n) (the largest pivot degree, 3–5), so nothing is refuted either (`spectral_orth.log`, added at integration).
- **Z₃ control.** GF(3) Gauss on linear d = 4 hosts at m = 4n/3, n = 30–480: planted b consistent in 5 of 5, random b refuted in 5 of 5, at every n. The abelian twin falls at m = Θ(n) on the same hosts.
- **Scope.** Small sizes: n ≤ 480, and n ≤ 60 where rectangles appear, with 1 to 5 instances per cell. The rectangle is a reconstruction of CHVW's pattern, not checked against their text. These are the attacks on this candidate that we know of from the literature, not all attacks, and nothing here is a lower bound.

**Proved on paper.**
- **The cube.** The encoding has a constraint port c_j: Var(v, g) = {e_{v,j,h} : j ∋ v, h ≠ g}, and Con(j, a) = {c_j, σ_{j,a₁a₂a₃}} ∪ {e_{W(j,r),j,a_r}}. On the cube, lived ⇔ the system x_{W(j,1)}x_{W(j,2)}x_{W(j,3)} = b_j is solvable, and lived pasts ↔ solutions.
- **No WNU.** The selector language Γ = {R_b} pp-defines the multiplication graph and the constants. So for every finite simple non-abelian group, Pol(Γ) consists of the projections alone. There is no WNU, and the language is NP-complete (also by Goldmann–Russell, cited). Without selectors the CSP is trivial.
- **Latin.** R_b is latin: any two coordinates fix the third. So it has no proper forcing set and no one-variable switch.
- **Whole-curriculum switch lemma.**
  - Two exact covers of one state differ on a nonempty set S of variables. Every constraint that touches S is used by both covers and contains at least two variables of S.
  - So every switch changes at least s(H) variables. This is linear in n on sparse random hypergraphs, by the standard density argument (recalled, not re-derived).
- **No linear consequence (one-hot).** A vanishing affine form gives a homomorphism from A₅ to an abelian group. It is trivial because A₅ is perfect.
- **The basic LP is feasible for every b.** The uniform distribution on each R_b has uniform marginals (latin), so it is a consistent fractional solution.

**Control** (`control_k3.py`). K₃ is x + y + z = c over GF(3), with the same selector design.
- The GF(3) cover equations separate 30 of 30: they are solvable on every planted b and on no random b.
- GF(2) and the LP separate none.
- Gauss is the handle.

**Reading.** 3-forcing predicates are not targets for the top-down plan. Their Res(⊕) hardness is a proof-system statement. On average, the correlation of one input with the output already inverts them, and the flips that keep their value make the gadget non-binding. A₅ is the target that survives. It has no abelian quotient, so the linear handle that kills K₃ does not exist, and nothing tested finds its planted solutions.

**Scope.**
- **Small sizes.**
  - A₅ was run at n ≤ 64 (random) and n ≤ 48 (regular), with a few instances per size.
  - At the gadget level, CDCL on the gadget CNF reaches only n = 12. Uniqueness was checked only up to n = 30 (d = 4) and n = 18 (d = 5), and deletion-minimal certificates only up to n = 30.
  - The 3-forcing predicates were run at n ≤ 2048.
- **Survival is empirical.**
  - No lower bound of any kind (monotone, Res(⊕), PC, SoS) is claimed for A₅ on sparse hypergraphs, at the CSP or at the gadget level. A resolution width bound Ω(n) is only sketched on paper.
  - SoS was not tested.
  - The Sherali–Adams bound at level Ω(n) is recalled, not re-derived. The 2-independence of R_b does not fall directly under Chan's theorem, since R_b is not a subgroup of G³.
- **Gadget level.**
  - The gadget curriculum is built (`a5-killtest/gadget/`), and step 0 checks it at the letter on K4 and n = 6.
  - The larger runs use the compressed state (60n + 3,600m lessons) or the CSP. Step 0 and the paper bijection make these the same question on the cube.
  - The worst case at a fixed H was not studied.
- **Small exponential constants.** Guess-and-propagate costs 2^{0.27n}–2^{0.34n} at d = 4 and 2^{0.15n}–2^{0.21n} at d = 5. CDCL grows like 2^{0.13–0.19n} at d = 5.
- **Certificates and uniqueness.**
  - The rigorous cores (B) grow, but are not yet visibly linear at n ≤ 96, although expansion predicts a linear slope (the expansion step is recalled).
  - The linear excess cores (C) are a heuristic.
  - Uniqueness has no first-moment argument at the right scale yet.
- **Rigidity does not explain the survival.**
  - The paper facts above use only "latin, |G| ≥ 3". The abelian twin, x + y + z = b over Z₃ or Z₅, has them too, and it is in P by Gaussian elimination (the K₃ control).
  - It is even more rigid. On random hypergraphs with n = 8–9 (`twin.log`, partial), the least switch over S₃ and A₅ equals the hypergraph bound in every finished case, while over Z₃ it takes all n variables in 6 of 7 cases.
  - What separates A₅ from Z₃ is non-commutativity, not rigidity.
- **Logs.**
  - The e3–e5 instances are seeded by Python's per-process string hash, so reruns draw fresh instances.
  - The e5 runs and `twin.py` were stopped by hand.
  - A first A₅ run (n = 8–32) was lost and is not used.
  - The gadget scripts use fixed seeds. The reruns listed in `last-gate/a5-killtest/gadget/README.md` reproduce their records. Several gadget runs were stopped by hand or by their time budget, and that README says which.
  - Exact commands are in `last-gate/a5-killtest/README.md`, `last-gate/a5-killtest/gadget/README.md` and `last-gate/a5-killtest/attacks/README.md`.

## The top-down chain in Lean: Berkowitz on the slice, the band recurrence, Lemma T and latin hosts (Lean, `lean/SliceBand.lean`, `lean/SliceCircuit.lean`, `lean/ForcingSwitch.lean`, `lean/LatinHost.lean`; notes: `last-gate/TOPDOWN.md`)

**Claim.** Four modules formalise the deterministic skeleton of the top-down route of `last-gate/TOPDOWN.md`.
- **From the slice to the band, at a factor N^b.** Fix positives of size w on N ports. The band function f_b accepts a state that is heavier than w + b or contains a positive; f₀ is the slice function. A circuit of size s, with NOT gates anywhere, that decides the positives on the slice gives a monotone circuit for f_b of size N^b·(2s + O(N³)). Conversely, a monotone circuit for f_b gives one for f₀ with O(N·w) more gates. So for fixed b the general size of the slice separator and the monotone sizes of f₀ and f_b are polynomially related. A monotone bound 2^β for f_b with β − b·log₂N = ω(log N) is a superpolynomial general bound for the slice separator.
- **Lemma T.** If an assignment and its flip at one variable both satisfy every constraint through that variable, the two give a switch of the gadget curriculum of `CspGadget.lean`, which is then not binding. Every 3-forcing predicate has such flips. For the 5-ary CSPs of `Statement.lean`, the gadget is therefore not binding as soon as one variable is a sunflower centre (for instance, a variable read by a single constraint), for every right-hand side.
- **Latin hosts.** In a latin constraint, each position is a bijective function of the others; xyz = b over a group is the type case. Such a constraint has no one-coordinate flip and no proper forcing set, and a latin Boolean predicate is never 3-forcing. A partial assignment missing one position always extends to a solution. When the scopes peel, the number of solutions is the same for every right-hand side, so the planted right-hand side is uniform. All of this also holds for x + y + z = b over ℤ₃ (`latin_Z3`).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,424 declarations, standard axioms only).
- `lean/SliceBand.lean`. These are statements about sets x ⊆ [N], with band pos w b x :⇔ w + b + 1 ≤ |x| ∨ x contains a positive.
  - `band_succ` (the band recurrence): if every positive has size w and w + e + 1 ≤ N, then f_{e+1}(x) holds iff at least N − (w + e) ports q satisfy f_e(x ∖ {q}).
  - `band_zero_iff`: f₀ = f_b ∨ [w + 1 ≤ |x|].
  - `band_zero_slice`: on |x| = w, f₀(x) holds iff x is a positive.
  - `band_mono`: every f_b is monotone.
- `lean/SliceCircuit.lean`. Circuits are the straight-line programs of `MonoSwitch.lean` (monotone) and `NegPoly.lean` (NOT gates anywhere), and every gate is counted, inputs and constants included.
  - `not_eq_thrOut`: on the slice weight x = w, ¬x_q = T_w(x ∖ q).
  - `dual_rail`: every program with NOT gates anywhere gets a positive and a negative copy of each entry, exact on the slice, at most 2 gates per gate.
  - `berkowitz_slice` (Lemma B): a circuit of size s agrees on the slice w with a monotone circuit of size ≤ 2s + N(3 + 2N(w + 1)).
  - `sep_to_band_zero`: a monotone circuit of size s that agrees with the positives on the slice gives one for f₀ on all inputs, of size s + N + 4 + 2N(w + 2).
  - `band_succ_circuit` (the recurrence in circuit form, through `bandFn_succ`): size s for f_e gives size N·s + 2 + 2N(N + 1) for f_{e+1}.
  - `band_circuit`: size s for f₀ gives size N^b·(s + b(2 + 2N(N + 1))) for f_b, whenever w + b ≤ N.
  - `band_zero_circuit`: size s for f_b gives size s + N + 3 + 2N(w + 2) for f₀.
  - `slice_to_band`: the composition. A circuit of size s deciding the positives on the slice gives a monotone circuit for f_b of size N^b·(2s + N(3 + 2N(w + 1)) + N + 4 + 2N(w + 2) + b(2 + 2N(N + 1))).
- `lean/ForcingSwitch.lean` (Lemma T, on `CspGadget.gadgetCurr`, with binding as in `SwitchFree.lean`).
  - `gadget_switch`: suppose some constraint reads v, and both z and z with v flipped satisfy every constraint through v. Then the two stars (Var(v, ·) followed by Con(j, ·) for the constraints j through v) form a switch.
  - `gadget_not_binding`: under the same hypotheses, the gadget curriculum is not binding (`binding_iff_switchFree`).
  - `threeForcing_flip`: a 3-forcing predicate (`Statement.ThreeForcing`) on k ≥ 4 inputs has, for every position i, output b and value c, an input with x_i = c and output b whose output survives flipping position i.
  - `forcing_not_binding`: take the CSP P(x_{W j 0}, …, x_{W j 4}) = y_j with P 3-forcing. A variable v that some constraint reads, and whose constraints pairwise share only v (`Sunflower W v`), makes the gadget non-binding for every y. A variable read by a single constraint qualifies (`sunflower_of_unique`).
- `lean/LatinHost.lean` (L1, L3, L4 of `TOPDOWN.md` §5).
  - `latin_mulList`, `latin_mul3`, `latin_add3`: x₀x₁⋯x_{k−1}, xyz and x + y + z are latin over any group. `latin_A5` (xyz over A₅) and `latin_Z3` (x + y + z over ℤ₃) are instances.
  - `eq_of_flip`: a latin constraint has no one-coordinate flip. This is the opposite of `threeForcing_flip`.
  - `exists_extend` (L1): every partial assignment missing a position extends to a solution of P x = b, for every b. `latin_of_extend`: the converse, over a finite alphabet.
  - `not_forcing`: no proper set of positions forces a value. `not_threeForcing`: a latin Boolean predicate on k ≥ 4 inputs is not 3-forcing.
  - `card_sol_tree` (L3): a latin hypertree whose c scopes peel has |A|^{1+(k−2)c} solutions for every right-hand side. The variable count 1 + (k − 1)c is the hypothesis `hV`, and k ≥ 2.
  - `card_sol_uniform` (L4): with the scopes fixed and peeling, every right-hand side has the same number of solutions. Both rest on `card_sol_peel`: |Sol|·|A|^c = |A|^{|V|}.

**Reading.** Three consequences for the top-down route.
- The band is not an easier target than the slice. Up to N^b, a band bound is a general bound, so the whole difficulty is to beat that factor: β > b·log₂N + ω(log N) (`TOPDOWN.md` §2). Every known monotone bound is far below it (§3).
- Lemma T says what a host must avoid. Every 3-forcing predicate has one-variable flips, and these predicates are the ones behind the affine and Res(⊕) bounds. The kill test above agrees in the average case.
- `LatinHost.lean` shows that latin predicates avoid the flips, and also why that is not enough. Every statement in it holds for the abelian twin over ℤ₃, which Gaussian elimination solves. Latinity, flips and peeling counts therefore cannot separate A₅ from ℤ₃ (obstruction M and requirement (E8) in `TOPDOWN.md`).

**Scope.**
- **No lower bound is proved.** Lean has the transfers and the Boolean identities. A monotone bound for any band width is open.
- **Sizes.** Lean builds each threshold with `thr_seq`, at O(N²) gates. So the recurrence costs N·s + O(N²) rather than N·s + O(N log N), and the band chain costs N^b rather than the paper's Σ_{i≤b} C(N,i). Two remarks are on paper only: one polynomial-size curriculum suffices because Reach_K ∈ NP, and any slice may serve as the anchor.
- **Lemma T** is stated for the gadget of `CspGadget.lean`, and, in `forcing_not_binding`, for 5-ary wirings with a sunflower centre. That a random wiring has one is not formalised (measured flips: the kill test above). It gives non-binding only, and says nothing about hardness.
- **Latin hosts.** L3 and L4 count solutions; they do not bound any algorithm. The relative peeling L2 and Theorem C (the characterisation of hosts without handles) are on paper.

## Invariants of the learner: least and greatest invariants, closed tests, additive relaxations (Lean, `lean/ArrowInvariant.lean`)

**Claim.** For the natural learner of `ArrowPair.lean`, an *invariant* is a set of states that contains ∅, excludes the full state and is closed under lived steps w ↦ w ⊔ L (L a lesson disjoint from w). It is the object the last gate pays for (`last-gate/README.md`, Last-Gate Theorem).
- **Least and greatest.** Every invariant contains the packing unions A_C and avoids B_C, their complements. A_C is itself an invariant, and so is the complement of B_C, exactly when the curriculum has no exact cover. So an invariant exists iff there is no exact cover, and every invariant separates the arrow pair.
- **Closed tests.** I ↦ Iᶜ exchanges invariants and refuting closed tests (sets F ∋ full state with F(w ⊔ L) ⇒ F(w)). Every closed test contains B_C.
- **Relaxations give invariants.** An additive cover relaxation R (R(∅), and R(U ∖ L) ⇒ R(U) for every lesson L ⊆ U) gives the closed test w ↦ R([N] ∖ w), hence an invariant when ¬R([N]). Exact cover is one, with test B_C. The cover equations over any field are another, so unsolvable cover equations, or a linear certificate, give an invariant.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,463 declarations, standard axioms only).
- `arrowA_subset`, `invariant_disjoint_arrowB`, `subset_compl_arrowB`, `invariant_separates`: least invariant, disjointness from B_C, greatest invariant, separation.
- `invariant_arrowA_iff`, `invariant_compl_arrowB_iff`, `exists_invariant_iff`: each holds iff there is no exact cover.
- `invariant_iff_closedTest_compl`, `closedTest_iff_invariant_compl`, `closedTest_sound`: the bijection with refuting closed tests, and soundness.
- `closedTest_testOf`, `invariant_of_additive`, `additive_arrowA`, `testOf_arrowA`, `additive_coverEq`, `coverEq_univ_iff`, `invariant_of_no_coverEq`, `invariant_of_linear`: additive relaxations, exact cover and the field cover equations.

**Reading.** For circuit sizes, Sep(A_C, B_C) ≤ Inv(C) ≤ size(A_C) (paper, immediate from the above). A lower bound on every invariant is therefore at least as strong as one on A_C, which is in NP once C is given: the reformulation does not lower the bar. What invariants add is closure under lived steps on every layer of states, a property that a proof system can use only when it is provable (`last-gate/README.md` §8bis).

**Scope.** The circuit-size ladder is not formalised (no circuit model in `ArrowPair`). The exact-cover LP is not instantiated; it fits `invariant_of_additive` directly. Twins calibrate the relaxations: the GF(3) cover equations refute the Z₃ twin, while for A₅ they are solvable over every field (kill test above), so they give no invariant there.

## Linear invariants: subspace invariants are exactly unsolvable cover equations, and the fibre lemma for rank-r invariants (Lean, `lean/LinearInvariant.lean`)

**Claim.** This is the first rung of a ladder of restricted invariant classes. Each rung is calibrated: it must contain Gaussian elimination for the Z₃ twin and fail for A₅.
- **Subspace invariants.** Take a linear map u from port vectors to a K-module and a subspace V. Then {w : u(1_w) ∈ V} is an invariant iff u(1_L) ∈ V for every lesson and u(1_[N]) ∉ V.
- **Cover equations.** Such an invariant exists, for some u and V, iff the cover equations of all ports are unsolvable over K. One functional suffices (rank 1). This is the Fredholm alternative, i.e. folklore: Gaussian elimination, degree-1 Nullstellensatz. It is stated here as the calibrated base case, not as a new result.
- **Fibre lemma.** An invariant that is a union of fibres of any map f excludes f([N]) from f(A_C). In particular an invariant that depends on w only through u(1_w), for u of rank r and an arbitrary set S of values, cannot exist when u(1_[N]) ∈ u(A_C). This is the reduction behind the rank-r rung (S2).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,495 declarations, standard axioms only).
- `invariant_subInv_iff`, `invariant_linInv_iff`: characterisation of subspace and rank-1 invariants.
- `ind_eq_sum_of_cover`: solvable cover equations of U write 1_U as a combination of lesson vectors, over any semiring.
- `subInv_subset_compl_testOf`: every subspace invariant lies inside the invariant of the cover equations. `not_invariant_subInv_of_coverEq`: solvable cover equations rule out every subspace invariant.
- `exists_invariant_linInv_iff`, `exists_invariant_subInv_iff`, `coverEq_univ_iff_forall_not_invariant_subInv`: the equivalence with the cover equations (rank-1 form, and for every module M in the universe `max u v`).
- `image_univ_notMem_of_saturated`, `not_invariant_preimage`, `not_invariant_of_mem_image`: the fibre lemma and its rank-r form.

**Reading.**
- For A₅ the cover equations are solvable over every field (kill test above), so no subspace invariant exists. For Z₃ one exists over GF(3).
- The rank-r rung asks for more: for every u of rank r ≤ εn, some lived state a with u(1_{[N]∖a}) = 0. That is open, and it is the next target. (Update: the next entry settles the walk form of this rung on paper. The single-lived-state form stated here fails for large p and is open for small p.)
- Without the disjointness guard (L ∩ w = ∅), the closure of the states under adding lessons is their linear span. So everything a richer class can add beyond this rung comes from the guard.

**Scope.** Only the subspace case and the reduction are proved. No lower bound for rank r ≥ 2 with arbitrary S is claimed.

## Rank-r linear invariants: Θ(n) linear forms are needed for A₅ over F₂, one suffices for Z₃ (paper, refereed; `last-gate/LINEAR-INVARIANTS.md`)

**Claim.** This is rung S2 of the ladder of the previous entry.
- **The objects.** C_b is the instance curriculum: the group gadget of `last-gate/TOPDOWN.md` §4, restricted to one right-hand side b. Its invariants considered here depend on the state w only through r linear forms of its indicator: I = {w : u(1_w) ∈ S}, with u : F_p^N → F_p^r linear and S arbitrary.
- **The parameters.** The host H is 3-uniform of maximum degree Δ, and b is unsatisfiable. s is the largest t such that every set of t constraints is satisfiable. r_min(p) is the least r for which such an invariant exists.
- **Walk characterisation.** For a given u, some S works iff u(1_[N]) cannot be reached from 0 by steps ζ → ζ + u(1_L). A step is allowed when some state w with u(1_w) = ζ avoids L. The witness need not be lived, because closure is required at every state of an invariant.
- **Over F₂.** If Hom(G, F₂) = 0, then ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1). Equivalently, every invariant has Fourier dimension > s/Δ. For A₅ at bounded Δ, on hosts where every set of εn constraints is satisfiable, r_min(2) = Θ(n).
- **Over F_p.** Let Hom(G, F_p) = 0 (for A₅, every p) and D = Δ(|G| − 1). Then no such invariant exists when r·(max(D, 5) + k_ALM(p, r)) ≤ s (modulo Alon–Linial–Meshulam; k_ALM(p, r) ≥ p − 1), or when r·(max(D, 5) + ⌈p² r ln p⌉) ≤ s (self-contained).
- **Calibration.** For Z₃ over F₃, one linear form (Gauss) is an invariant for every unsatisfiable b, so r_min(3) = 1. The same holds for S₃ over F₂ and A₄ over F₃ whenever the abelianised system mod p is unsolvable.
- **Limits.**
  - At r = 1, once p > (2 + 3|G|)(s + 1), some linear form λ has λ(1_a) ≠ λ(1_[N]) for every lived state a, so the fibre lemma's route is closed. The walk still reaches λ(1_[N]).
  - Every lower bound fails once r·log₂ p > 2N, because a random u is injective on states.

**Proved on paper** (refereed: every step checked, with the corrections included; Theorem 1 over F₂, both bounds, and the self-contained F_p version are in Lean, with their A₅ corollaries, next four entries; the ALM version, the rank formula of the marginals and Propositions 3 and 6(a), 6(b) are not).
- **Walk.** The walk characterisation, and exact traces: blocks(T) is a disjoint union of lesson traces iff T is satisfiable.
- **Closure.** Over F₂, a greedy closure adds a lesson whenever removing it drops the rank outside the closure. Over F_p there are two closures: one by Edmonds/Nash-Williams base packing, with k disjoint bases, followed by ALM; and one by sparse dual forms, followed by a Fourier count of subset sums. The constraints met by the closure number at most s, so they are satisfiable.
- **Local integrality.** For any set T of constraints and any x satisfying T, the F_p cover equations have a solution that equals the packing of x on every lesson meeting the blocks of T. It rests on the rank 3|G| − 2 − dim Hom(G, F_p) of the marginal map F_p^{R_b} → (F_p^G)³ (Pexider argument). This is the only use of Hom(G, F_p) = 0.
- **Phase condition and walk.** First a lived path to that packing. Then lessons avoiding the closure, each step from a teleported state of the current fibre, which in general is not lived.
- **Upper bound.** A junta on the blocks of an unsatisfiable core of s + 1 constraints.
- **Limits.** The limits above.

**Reading.**
- **S2 is local s-consistency plus S1.** Against C_b, functions of r ≤ s/Δ linear forms are no stronger than s-local consistency combined with F_p Gaussian elimination. The class separates the pairs (G, p) by Hom(G, F_p), so Z₃ over F₂ is as hard as A₅.
- **Where the proof breaks.** For Z₃/F₃, S₃/F₂ and A₄/F₃ it breaks exactly at the integrality step, where a rank-1 abelian functional exists.
- **The guard.** The disjointness guard is paid for twice. The closure makes every step outside it realisable. On the closure, the walk follows an honest packing, which needs local satisfiability, the only place where s enters. Without the guard, S2 collapses to S1.
- **What this is.** A calibrated lower bound for a class of instance invariants that is not a proof system.

**Scope.**
- **Lean.** Both bounds over F₂, ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1), and the self-contained F_p version r·(max(D, 5) + ⌈p² r ln p⌉) ≤ s ⇒ no invariant, are fully in Lean, with the A₅ corollaries (next four entries). Not in Lean: the ALM version, the rank formula of the marginals, the calibration of Proposition 3 and the limits of Proposition 6(a), 6(b).
- **ALM.** The F_p version (i) rests on Alon–Linial–Meshulam, recalled from the abstract only, with the constant not re-read. Version (ii) is self-contained but weaker: rank Ω(√s) instead of Ω(s/log s).
- **Tiny-host checks only.** All hosts have ≤ 52 constraints, and A₅ was run only on the Fano host (s = 3). The checks cover the marginal ranks (36 cases), exact walk searches, the proof run as an algorithm (217 runs at p = 2, 196 + 21 at odd p) with the controls, and adversarial searches over several million labellings. They detect reasoning errors; they do not replace the proof.
- **The class is weak.** It is local consistency plus S1. The bound counts linear measurements, not circuit size. Closure is used only through the walk, and the class is learnable, so no barrier applies (`last-gate/TOPDOWN.md` §5ter). Only the satisfiability width s enters, not expansion. A literature check found no prior statement of this result.

## Walk invariants: the walk characterisation of pullback invariants, and rich fibres over ZMod p (Lean, `lean/WalkInvariant.lean`)

**Claim.** This formalises the generic parts of the previous entry. Read a state w through any feature map f, and ask for an invariant of the form {w : f(w) ∈ S}.
- **Walk closure.** Reach(f) is the least set of features that contains f(∅) and, with f(w), contains f(w ∪ L) for every lesson L disjoint from w. The step may start from any state of the current fibre, lived or not (teleportation).
- **Characterisation.** Some S makes {w : f(w) ∈ S} an invariant iff f([N]) ∉ Reach(f), and then S = Reach(f) gives the least one. The same holds for invariants that are unions of fibres of f. The packing unions map into Reach(f), so the fibre lemma of the entry before last is the case of walks that never teleport.
- **Rich fibres.** For additive features, Reach(f) lies in the additive monoid generated by the lesson features, and equals it when every step is realisable in its fibre. Over ZMod n that monoid is the span. So, over ZMod p with realisable steps, a pullback invariant exists iff u(1_[N]) lies outside the span of the u(1_L), and solvable cover equations rule out every one, whatever S.
- **Frozen part.** The same conclusion holds for walks that start at a packing union a and only step from states containing a fixed set Z ⊆ a, given realisable frozen steps and cover equations of [N] ∖ a by lessons inside [N] ∖ a. This hypothesis is stronger than what the rank-r proof supplies, and false in general for C_b; the next entry proves the variant with the weaker phase condition.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,566 declarations, standard axioms only).
- `Reach`, `reach_subset_of_invariant`, `invariant_preimage_reach_iff`, `exists_invariant_preimage_iff`, `exists_invariant_saturated_iff`: the walk characterisation.
- `arrowA_subset_preimage_reach`, `image_arrowA_subset_reach`: packing unions and the fibre lemma.
- `reach_subset_closure`, `add_closure_mem_reach`, `reach_eq_closure`, `reach_feat_eq_closure`, `not_invariant_preimage_of_coverEq`: additive and linear features, with realisable steps.
- `span_zmod_eq_closure`, `reach_eq_span_zmod`, `exists_invariant_preimage_iff_zmod`, `exists_invariant_preimage_iff_subInv_zmod`, `univ_mem_reach_zmod`, `not_invariant_preimage_zmod`: the ZMod n and ZMod p forms.
- `ReachFrozen`, `reachFrozen_subset_reach`, `reachFrozen_eq_add_closure`, `univ_mem_reach_frozen_zmod`, `not_invariant_preimage_frozen_zmod`: the frozen part.

**Reading.** With rich fibres, a rank-r linear invariant is exactly a subspace invariant: the only obstruction left is the linear one of `LinearInvariant.lean`. The rank-r lower bound therefore lives in finding, for every u of rank r ≤ s/Δ, a frozen set whose steps are realisable (next entry).

**Scope.** Generic only. The instance curriculum C_b, the closure, realisability and local integrality of the previous entry are not formalised, so no lower bound for C_b is proved in Lean. Over GF(p^k) with k > 1 the additive monoid is only the F_p-span, and the general-field statement takes the needed inclusion as a hypothesis.

## The instance curriculum in Lean: C_b, exact traces, local integrality, and the rank-r theorem reduced to closure and realisability (Lean, `lean/GadgetCurriculum.lean`)

**Claim.** This formalises the parts of the rank-r proof (entry before last) that are specific to the instance curriculum C_b.
- **C_b.** Ports c_j, σ_j and cells (j, r, h), indexed by the position r in the scope (equivalent to indexing by the variable when scopes are injective); lessons Var(v, g) and Con(j, a) for a₁a₂a₃ = b_j.
- **Exact traces and Corollary 1.** A set T of constraints is satisfiable iff blocks(T) is covered by pairwise disjoint lesson traces; a solution of T gives a packing whose union a_T is a lived state containing blocks(T). The exact covers of all ports correspond to the solutions of b, so C_b has an invariant iff b is unsatisfiable.
- **Marginals and local integrality.** Hom(G, K) = 0 (`NoHom`) iff every family of three single-position marginals with equal totals is realised by a weighting of R_β; it holds for perfect G and for |G| coprime to p. Under it, for any T and any x satisfying T, the K-cover equations have a solution that is the packing of x on every lesson meeting blocks(T).
- **Phase condition and final walk.** Hence the cover equations of [N] ∖ a_T have a solution supported on lessons disjoint from Z ⊆ blocks(T) (`PhaseEq`), which is what the final walk needs. On C_b: if Hom(G, F_p) = 0, every set of at most s constraints is satisfiable, the frozen set Z touches at most s constraints and satisfies the realisability property (R), then no pullback {w : u(1_w) ∈ S} is an invariant, whatever S.
- **A false strengthening.** The cover equations of [N] ∖ a_T by lessons *inside* [N] ∖ a_T, the hypothesis of the frozen theorem of the previous entry, fail in general: a constraint outside T whose variables all lie in vars(T) and which x violates has no admissible lesson through c_j. An explicit instance exists for every nontrivial G.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,832 declarations, standard axioms only).
- `Port`, `Label`, `ports`, `curriculum`, `Sat`, `SatisfiableOn`, `Satisfiable`, `blocks`, `packUnion`, `card_block`: the objects.
- `satisfiableOn_iff_traceCover`, `exactCover_packList`, `packUnion_mem_arrowA`, `blocks_subset_packUnion`, `disjoint_blocks_iff`: exact traces.
- `satisfiable_iff_exists_exactCover`, `exists_invariant_iff_not_satisfiable`, `exactCover_iff_packLabels`, `packLabels_image_injective`: Corollary 1 and the bijection.
- `NoHom`, `exists_marginal_iff`, `noHom_of_perfect`, `noHom_of_coprime`: the surjectivity criterion for marginals.
- `local_integrality`, `coverEq_univ`, `not_invariant_subInv`: local integrality, and rung S1 for C_b.
- `PhaseEq`, `phaseEq_of_coverEq`, `phaseEq_packUnion`, `not_invariant_preimage_frozen_phase_zmod`, `not_invariant_preimage_of_realisableFrozen`: the phase condition and the final walk.
- `SumsCover`, `realisableFrozen_of_sumsCover`, `not_invariant_preimage_of_sumsCover`, `not_invariant_preimage_of_width`: from (R) to the conclusion.
- `not_coverEq_compl_packUnion`, `exists_not_coverEq_compl_packUnion`: the false strengthening.

**Reading.** In Lean, the rank-r lower bound now reduces to one combinatorial statement: for every u of rank r ≤ s/Δ (over F₂; under the ALM or counting bound over F_p), the closure Z touches at most s constraints and satisfies (R). That is Steps 1 and 2 of the paper proof. Over F₂ they are now in Lean (next entry); over F_p they remain on paper.

**Scope.** Not in Lean: the closure and realisability (Steps 1–2), the rank formula of the marginal map and the description of its image, the upper bound, and the perfection of A₅ (`noHom_of_perfect` takes [G, G] = G as a hypothesis). The paper's phase condition (Φ) is consistent with `PhaseEq`; only the Lean hypothesis of the previous entry's frozen theorem was too strong.

## Rank-r linear invariants over F₂ in Lean: ⌊s/Δ⌋ + 1 ≤ r_min(2), with the A₅ corollary (Lean, `lean/RankClosure.lean`)

**Claim.** The lower bound of Theorem 1 of the rank-r entry is proved in Lean. Let G have no nontrivial homomorphism to F₂ (for example A₅), let every variable lie in at most Δ constraints, and let every set of at most s constraints be satisfiable. Then no invariant of the instance curriculum C_b has the form {w : u(1_w) ∈ S} with u an F₂-linear map of rank r and Δ·r ≤ s, whatever S. Equivalently, such an invariant needs r ≥ ⌊s/Δ⌋ + 1. On random sparse hosts s = Θ(n), so r = Θ(n) at bounded Δ.
- **Greedy closure (Step 1a).** Add a lesson disjoint from the frozen set whenever removing it lowers the rank of the remaining port features. Each round lowers that rank by at least 1, so there are at most rank(u) rounds, and the frozen set touches at most Δ·rank(u) constraints. The closure terminates, and the bounds hold for every run.
- **Realisability (Step 2a).** When the closure stops, removing any lesson disjoint from the frozen set keeps the span of the remaining features. Over F₂ a span is the set of subset sums, so the realisability property (R) holds, and the previous entry concludes.
- **A₅.** A₅ is perfect (from Mathlib's commutator of the alternating group), so it has no nontrivial homomorphism to any abelian group.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 9,890 declarations, standard axioms only).
- `rho`, `GreedyStep`, `GreedyStopped`, `GreedyRun`, `rho_lt_of_greedyStep`, `GreedyRun.add_rho_le`, `GreedyRun.le_of_rho_le`, `GreedyRun.card_image_le`, `exists_greedyRun_stopped`: the closure, over any ZMod p.
- `varDegree`, `card_touched_ports_le`, `card_touched_le_of_mem_curriculum`: a lesson touches at most Δ constraints.
- `spanFeat_eq_of_stopped`, `mem_spanFeat_two_iff`, `sumsCover_of_stopped`, `exists_sumsCover`: realisability over F₂.
- `not_invariant_preimage_of_rank`, `not_invariant_preimage_of_mul_le`, `lt_mul_rho_of_invariant`, `div_add_one_le_of_invariant`: Theorem 1, lower bound.
- `spanFeat_univ_eq_range`, `rho_univ_eq_finrank`, `rho_univ_le_of_fin`: the rank of u.
- `noHom_alternatingGroup_five`, `not_invariant_preimage_alternatingGroup_five`, `div_add_one_le_of_invariant_alternatingGroup_five`: the A₅ corollary.

**Reading.** This is the first rung beyond S1 whose lower bound is fully machine-checked. It is a calibrated statement: for Z₃ over F₃ one form suffices (Gauss), and the proof uses Hom(G, F₂) = 0 exactly once, in local integrality. It remains a weak class (local consistency plus S1, rank-r entry); the bound counts linear measurements, not circuit size.

**Scope.** Over F₂ only (the next entry adds the upper bound and the F_p version). Over F_p with p odd, subset sums are not the span, so a stopped greedy closure does not give (R). The rank formula of the marginals is not in Lean. The satisfiability width s is a hypothesis: that s = Θ(n) on random hosts is the recalled expansion fact, not formalised.

## Rank-r linear invariants in Lean: the upper bound, and the F_p version (Lean, `lean/RankBounds.lean`)

**Claim.** The rest of rung S2 that does not need Alon–Linial–Meshulam is proved in Lean.
- **Upper bound (junta).** For any unsatisfiable set T of constraints, the states whose trace on blocks(T) is a disjoint union of lesson traces form an invariant of C_b that depends only on the (2 + 3|G|)|T| ports of blocks(T), over every semiring with 0 ≠ 1. With an unsatisfiable core of s + 1 constraints: r_min ≤ (2 + 3|G|)(s + 1).
- **Theorem 1, both bounds.** If Hom(G, F₂) = 0: ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ (2 + 3|G|)(s + 1). For A₅: ⌊s/Δ⌋ + 1 ≤ r_min(2) ≤ 182(s + 1), with no hypothesis on the group.
- **Theorem 2, version (ii), for every prime p.** If Hom(G, F_p) = 0, scopes are injective and r·(max(Δ(|G| − 1), 5) + ⌈p² r ln p⌉) ≤ s, no invariant has the form {w : u(1_w) ∈ S} with u : F_p^N → F_p^r linear. Hence min(⌊s/(2D′ + 2)⌋, ⌊√(s/(2p² ln p))⌋) + 1 ≤ r_min(p) ≤ (2 + 3|G|)(s + 1), with D′ = max(Δ(|G| − 1), 5); for A₅, D′ = max(59Δ, 5).
- **The counting lemma.** If every nonzero linear form on an F_p-space of dimension d is nonzero on at least m ≥ p²d ln p / 2 of the vectors v_i, every vector is a subset sum of the v_i (character sums over the finite group, |1 + ω^a| ≤ 2cos(π/p) ≤ 2(1 − 2/p²)).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 10,004 declarations, standard axioms only).
- `junta`, `invariant_junta`, `card_blocks`, `exists_invariant_preimage_of_not_satisfiableOn`, `exists_core`: the upper bound.
- `HasRankInvariant`, `rMin`, `rMin_two_bounds`, `rMin_two_bounds_alternatingGroup_five`: Theorem 1.
- `formSupport`, `FourierStep`, `FourierRun`, `FourierStopped`, `rho_lt_of_fourierStep`, `FourierRun.add_rho_le`, `FourierRun.card_le`, `exists_fourierRun_stopped`: the Fourier closure.
- `counting_lemma`, `exists_subset_sum_eq_of_dual`, `sumsCover_of_fourierStopped`, `card_ports_le`: realisability over F_p.
- `not_invariant_preimage_of_fourier`, `not_invariant_preimage_fourier`, `rMin_fourier_bounds`, `min_add_one_le_of_invariant_fourier`, `not_invariant_preimage_fourier_alternatingGroup_five`, `rMin_fourier_bounds_alternatingGroup_five`: Theorem 2 (ii).

**Reading.** Rung S2 is now machine-checked except for the ALM version, which gives the stronger rank Ω(s/log s) instead of Ω(√s) over F_p. No step of the paper proof turned out false; the counting constant changed (p²d ln p / 2 instead of (2/π²)p²d ln p) without weakening the theorem, and the asymptotic corollary added at write-up is verified as stated.

**Scope.** The satisfiability width s and the degree bound Δ are hypotheses; s = Θ(n) on random hosts is recalled, not formalised. r_min is an infimum in Lean, so it reads 0 when no invariant exists; every bound on it is stated with an unsatisfiable set, which gives an invariant. Not in Lean: version (i) (Edmonds–Nash-Williams, ALM), the rank formula of the marginals, Propositions 3 and 6(a), 6(b).

## Degree-d zero-set invariants: no invariant of degree o(n) when q ∤ |G| (classical), A₅ over F₂, F₃, F₅ open (paper, refereed; `last-gate/DEGREE-INVARIANTS.md`)

**Claim.** This is rung S3 of the ladder. The invariants of the instance curriculum C_b (rank-r entry above) considered here are common zero sets {w : P₁(1_w) = ⋯ = P_k(1_w) = 0} of polynomials of degree ≤ d over F_q.
- **Designs.** A design of degree d is an F_q-valued weighting of the lived states that every set of at most d ports sees with total weight 1. It exists iff no single polynomial of degree ≤ d vanishes on the lived states and not on [N] (a separator), and then there is no degree-d zero-set invariant.
- **Inside Nullstellensatz.** A separator of degree d gives a Nullstellensatz refutation of degree d of exact cover in the lesson encoding. With the one-hot encoding the relation is one-directional: an NS pseudo-expectation of degree 3d + 3 gives a design of degree d, not conversely.
- **Theorem A (q ∤ |G|).** Let G be any finite group and q a prime with q ∤ |G|. If every set I of at most s_exp constraints has at least c|I| variables that lie in exactly one constraint of I, then C_b has a design of degree ⌊c·s_exp/(2(c + 3))⌋ over F_q. On random hosts this is about εn/8: there is no zero-set invariant, and no separator, of degree o(n).
- **Upper bounds.** A monomial separator of degree ≤ 4(s_sat + 1) exists over every field, with s_sat the satisfiability width; it is not an invariant in general. The junta of the rank-r entry is a zero-set invariant of degree ≤ (2 + 3|G|)(s_sat + 1) (immediate, noted at write-up).
- **Calibration.** For Z₃ over F₃ a degree-1 invariant exists (Gauss), and the proof of Theorem A breaks exactly there: |Sat| = 3^e ≡ 0 cannot be normalised.
- **Conjecture B.** For A₅ over F₂, F₃ and F₅, where the proof breaks in the same way (60^e ≡ 0), designs of degree Ω(n) exist on random hosts. Open.

**Proved on paper** (refereed: every claim checked, with the corrections included; the deterministic core is in Lean, next entry).
- **Cov reformulation.** Designs and separators are decided by packings of at most d lessons, with a dual condition local to each packing. Packings are split partial assignments (|G| ≥ 3).
- **Nullstellensatz.** The inclusion S3 ⊆ NS (lesson encoding), and the one-directional relation with one-hot pseudo-expectations. A global signed measure with satisfied marginals gives a design; the converse fails on K₄.
- **Theorem A.** Uniform measures on the solutions of expansion closures, peeling and consistency. q ∤ |G| is used only to invert |Sat(K)|, a power of |G|. Classical in substance (Grigoriev, Buss–Grigoriev–Impagliazzo–Pitassi, Ben-Sasson–Impagliazzo, Schoenebeck, Tulsiani, Chan; "design" from Beame–Impagliazzo–Krajíček–Pitassi–Pudlák); only the invariant reading is new.
- **Upper bound.** The monomial separator, with constant 4 (improved from 7).
- **Closure.** Ind_d, the least closed degree-d variety containing ∅: an invariant exists iff [N] ∉ Ind_d, for families of polynomials. A design suffices; at d = 1 the two conditions coincide (S1); a degree-shift lemma.

**Conjecture B: one strategy** (holed marginals; a further attack, not refereed).
- **The strategy.** Product measures with fixed local tables that depend only on b, split into holed marginals (M1) and joint nilpotence (M3) of the pair operators. It is shown on paper, not refereed, that (M1) and (M3) would give designs of degree Ω(εn/ℓ₀) on expanding hosts: branchings reduce to paths.
- **Checks.** (M1) holds for A₅ over F₂, F₃, F₅ for all 60 right-hand sides (checked on a few, and on all 60 with independent code). (M3) is impossible for S₃ over F₃ (exhaustive), fails for the conjugation-invariant tables of A₄ over F₂ and of A₅ over F₅, and is undecided for A₅ with arbitrary tables (checked). So this ansatz is probably the wrong lock; Conjecture B is neither proved nor refuted.

**Conjecture B: the integer affine route and a no-go for pairwise-independent constructions** (a second attack, refereed, with the corrections included; not in Lean).
- **The chain.** For k up to the level of Theorem A, the level-k affine relaxation has an integer solution iff it has Z_(2)-, Z_(3)- and Z_(5)-solutions (Smith normal form; Theorem A itself is a Sherali–Adams solution with values in Z[1/|G|]). These reduce mod q to F_q-solutions, and an F_q-solution of level 3d gives a design of degree d, without loss. The last two steps are not reversible a priori, so the integer lift is stronger than Conjecture B. Whether the integer affine relaxation, or AIP, refutes random latin CSPs at level o(n) appears open.
- **Proposition B.** Over any integral domain in which 60 is not invertible (F₂, F₃, F₅, Z_(q) with q | 60, Z), a solution of the base affine system of an A₅ instance whose constraint laws are all pairwise independent has point-mass single marginals and constraint laws at one assignment, which satisfies every constraint; signed measures are covered. (Only these laws are frozen, not the whole solution.) The hypotheses are a connected host and cycles with holonomy of orders 3 and 5 in an auxiliary "port graph" (order 5 alone over F₅ and Z_(5)); they hold w.h.p. on random instances, with one step, a giant component, sketched.
- **Scope.** This excludes the transport to characteristic 2, 3, 5 of the uniform-measure constructions (Theorem A, Grigoriev, Tulsiani, Chan) and of the q′-local escape of Berkholz–Grohe and Lichter–Pago. It does not exclude correlated constraint laws ((M1)/(M3)), combinations of solutions over different rings, mixtures at the level of laws, constructions PI on most constraints only, or designs not built from local measures. A real but narrow no-go: it neither proves nor refutes Conjecture B.

**Reading.**
- **Non-modular characteristic.** S3 does not see non-commutativity there: Z₃ over F₂ is as hard as A₅ over F₇.
- **Conjecture B** is at once the calibrated S3 rung (it would separate A₅ from Z₃ over F₃) and an apparently open proof-complexity target. The known "PC over every field" bounds for random CSPs assume lax templates, and a latin relation is never lax; no linear NS or PC bound for random A₅ equations in characteristic 2, 3 or 5 is known to us, and Chan–Ng–Peng's AIP bound needs a neutrality that latin relations lack. An integer solution of the level-k affine relaxation would give designs of degree ⌊k/3⌋ over every field at once (the integer affine route, now refereed; see above).
- **Closure.** At d ≥ 2 the closure of an invariant can do more than a design: on a degenerate tiny host, degree-2 separators exist but no degree-2 invariant (checked). For lower bounds a design suffices.

**Scope.**
- **Lean.** The deterministic core (duality, Lemma 1(b), Theorem A for every field in which |G| is invertible, Proposition 3, steps (i), (ii), (iv) of Proposition B) is in Lean, next entry. Random expansion and the modular case are not.
- **Tiny-host checks only** (at most 8 constraints, none in the regime of Theorem A). At d ≤ 2 a zero-set invariant exists exactly when a degree-1 one does. A₅ on K₄ has none of degree ≤ 2 over F₂, F₃, F₅, through a degree-2 dual test validated in 18 cases but not proved line by line. The TRI host shows the strictness above. Without the disjointness guard the answers collapse to d = 1. A degree-3 separator for Z₃ over F₅ on K₄ is a small-host artefact.
- **Literature.** Recalled from abstracts and HTML versions; Lichter–Pago, Berkholz–Grohe and parts of Chan–Ng–Peng were read in full.
- **The class.** No barrier applies to S3 (`last-gate/TOPDOWN.md` §5ter); Proposition B is a no-go for one class of design constructions, not a barrier in that sense. The degree of a polynomial is not circuit size: nothing here is a circuit lower bound.

## Degree-d zero-set invariants in Lean: designs, Theorem A and the frozen base solutions (Lean, `lean/DegreeDesign.lean`)

**Claim.** The deterministic core of rung S3 (previous entry) is machine-checked, for the instance curriculum C_b of any finite group.
- **Duality.** A design of degree d excludes every separator and every zero-set invariant of degree ≤ d, and a design exists iff no separator of degree ≤ d does. Designs are equivalent to solutions of the Cov equations (Lemma 1(b)).
- **Theorem A.** With injective scopes and expansion `Expands W c s` as explicit hypotheses, C_b has a design of every degree d ≤ c·s/(2(c + 3)) over every field in which |G| is invertible, hence no separator and no zero-set invariant of that degree. Over F_q this is the case q ∤ |G|. Expansion also gives s_sat ≥ s_exp.
- **Upper bound (Proposition 3).** An unsatisfiable set T₀ gives a monomial separator of degree ≤ 4|T₀|, so of degree ≤ 4(s_sat + 1). This needs only |G| ≥ 2.
- **Proposition B, steps (i), (ii), (iv).** Over an integral domain in which no divisor h > 1 of |G| is a unit, a base solution whose constraint laws are pairwise independent is frozen at a satisfying assignment. Over ℤ this holds for every G; over F_p it holds for p-groups, which covers the Z₃ / F₃ calibration.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 10,484 declarations, standard axioms only).
- `IsDesign.not_isSeparator`, `IsDesign.not_isZeroSetInvariant`, `IsZeroSetInvariant.exists_separator`, `exists_design_iff`, `exists_design_iff_covSolution`: the duality.
- `Peels.card_satSet`, `Peels.expect_eq`, `Expands.peels_empty`, `Expands.satisfiableOn`, `exists_closed`, `Closed.peels`, `expect_eq_of_closed`, `covSolution_designFun`: the steps of Theorem A.
- `theoremA`, `theoremA_not_isSeparator`, `theoremA_not_isZeroSetInvariant`, `theoremA_zmod`: Theorem A.
- `exists_monomial_separator`, `exists_separator_satWidth`, `separator_degree_bounds`: Proposition 3 and the two bounds of §4.
- `pi_law_uniform`, `BaseSolution.card_support_eq_of_connected`, `BaseSolution.frozen`, `BaseSolution.frozen_int`, `BaseSolution.frozen_zmod`: Proposition B, steps (i), (ii), (iv).

**Reading.** No paper statement had to be corrected. Two hypotheses turned out unnecessary: Proposition 3 needs only |G| ≥ 2 instead of |G| ≥ 3, and the consistency step of Theorem A needs no expansion, only closed sets of size ≤ s/2.

**Scope.** Expansion is a hypothesis; that random hosts expand (s = Θ(n)) is recalled, not formalised. For A₅ over F₂, F₃, F₅, Proposition B needs its step (iii), which is not formalised, and Conjecture B stays open. Not in Lean: §2 (the Nullstellensatz inclusion), Lemma 1(a) and the converse of Lemma 1(c), the junta invariant, Proposition 4(a), (c)–(e), §6.1–§6.6 and the rest of §6.7.

## AC⁰ and AC⁰[p] invariants: provable on a ladder host with nothing specific to A₅, open on expanding hosts beyond a depth-2 slice (paper, refereed; `last-gate/CIRCUIT-RUNGS.md`)

**Claim.** This is the AC⁰ / AC⁰[p] rung of the ladder, after S1, S2 and S3 (previous entries). The circuits read the N port bits of a state of the instance curriculum C_b (rank-r entry above), with |G| ≥ 3 and b unsatisfiable.
- **Target.** A separator is 0 on the lived states A_C and 1 on their complements B_C. Every invariant gives one, by negation, so a lower bound for separators (Sep) is one for invariants (Inv). (Sep) is the target at this level, with (Inv) as a fallback; this departs from the global closure that (E4) and (P1) of `last-gate/TOPDOWN.md` ask for on the P/poly route.
- **No easy separator.** Let D₀ be the distance from [N] to A_C and MinDel the least number of constraints whose deletion makes b satisfiable. Then MinDel ≤ D₀ ≤ 5·MinDel, so D₀ = Θ(N) w.h.p. for uniform b when m ≥ (1 + ε)n. The weights of A_C are D′-dense in [0, N − D₀] (D′ the largest lesson size), so weight does not separate. Decision trees need depth > s_sat. Local per-variable tests are depth-2 AC⁰ and decide every state except the "doubly consistent" ones.
- **Pinned splits (Theorem 2.1, Corollary 2.2).** The doubly consistent states are exactly the states w(J, P, x, τ) of a constraint cut J with pinned values x on its boundary ∂J. Such a state is lived iff J with the pins is satisfiable, and a complement iff J^c with the pins is. Up to NC⁰ and depth-3 AC⁰ reductions of polynomial size, separating A_C from B_C is computing, uniformly in J ⊆ [m], a Craig interpolant of b cut into J and J^c. For Z₃ the Gauss form gives one MOD₃ gate. The closest antecedent is the interpolation of Fleming–Pankratov–Pitassi–Robere for any unsatisfiable CNF and any partition of its variables.
- **A ladder host (Theorem 3.3).** On a host H_L with s_sat = m − 1 and s_exp = O(1), and b ≡ e except one right-hand side a of prime order q, MOD_q projects into (A_C, B_C) through pins. So every separator, hence every invariant, needs depth-h AC⁰ size exp(Ω(N^{1/(h−1)})) if G has an involution, and AC⁰[p] size exp(Ω_{p,q}(N^{1/(2h)})) if q ≠ p is a prime dividing |G|. This covers A₅ for every p and Z₃ for every p ≠ 3, and uses nothing specific to A₅.
- **Expanding hosts, AC⁰ (Theorem 5.2).** Braverman–Tal transfers to the alphabet G. If the pair (H, b) has a cut J whose two boundary projections, of Unif Sat(J) and of Unif Sat(J^c), are k-wise uniform, every depth-h AC⁰ separator has size exp(k^{Ω(1/h)}) − poly(N). Whether random hosts have such cuts is open; k-wise indistinguishability alone would not suffice.
- **Expanding hosts, AC⁰[p].** Razborov–Smolensky arguments are lower bounds on the probabilistic F_p-degree. The exact designs of rung S3 do not reach it on random b: their supports are too large for the union bound. They do give the exact-degree depth-2 slice: if q ∤ |G|, no Boolean combination of t MOD_q gates over ANDs of fan-in d separates, of any size, when t·d·(q − 1) is below about εn/8 on random hosts (Theorem A of the S3 entry). For A₅ and q ∈ {2, 3, 5} this would follow from Conjecture B.
- **Calibration.** Z₃ has a depth-2 AC⁰[3] separator and invariant (Gauss). If Hom(G, Z_p) ≠ 0, a random b has w.h.p. an AC⁰[p] invariant, one MOD_p gate. On random b the necessary condition at fixed p is Hom(G, F_p) = 0, which already implies an element of prime order ≠ p.

**Proved on paper** (refereed: every claim checked, the original checks re-run, independent ones run, and the corrections included; the deterministic core is in Lean, next entry).
- **Repairs.** Theorem 3.3(b) needs q prime: for G = Z₄ and p = 2, MOD₄ is in AC⁰[2]. The original two-query promise reduction was correct only for q = 3; a (q − 1)-copy reduction MOD_q(y) = ∧_{c=1}^{q−1} ¬P(y^{×c}) replaces it. The hypothesis of Theorem 5.2 is on the pair (H, b), not on the host (an S₃ example; for abelian G it does not depend on b). The provable cases hold on some hosts, not on arbitrary ones. The calibration condition is Hom(G, F_p) = 0, not "perfection plus an element of order prime to p". No implication between the approximate statement (P_p) and Conjecture B is known in either direction.
- **Arguments added at refereeing.** The bound MinDel ≤ D₀ ≤ 5·MinDel and the union bound; the precise reductions of Corollary 2.2; s_sat = m − 1 and s_exp = O(1) for H_L; the explicit AC⁰[p] invariant when Hom(G, Z_p) ≠ 0; abstract examples showing that exact and approximate degree properties are independent.

**Reading.**
- **The rung must be posed on expanding hosts without a channel.** H_L satisfies every host hypothesis of S2 and none of Theorem A, and there the rung is provable by Håstad and Smolensky for any G that is not a p-group. On expanding hosts nothing beyond the exact-degree depth-2 slice is proved.
- **Three open statements.** (K): k-uniform cuts with k = n^{Ω(1)} for A₅ on random 4-regular hosts (gives AC⁰); refuted w.h.p. for |G| even, see the entry "(K) is false w.h.p.". (P_p): probabilistic F_p-degree ≥ n^δ for A₅ there (gives AC⁰[p]; false for Z₃ at p = 3). (SD_q): designs of degree n^{Ω(1)} with support exp(n^{o(1)}) for b a bounded number of violations from satisfiable (gives AC⁰[q] through the union bound).
- **The twin test.** (E8) applies at AC⁰[p] for every p, not only p = 3. Since lower bounds for problems in P are legitimate there, the test becomes: the argument must fail for the twins contained in AC⁰[p]. The per-rung table of `last-gate/TOPDOWN.md` §5ter is amended accordingly.

**Scope.**
- **Lean.** The deterministic core (Theorem 2.1, Corollary 2.2 (1)–(3), Lemmas 3.1 and 3.2 with the reductions of Theorem 3.3, §1.3) is in Lean, next entry. Circuit size and depth, and the classical bounds, are not.
- **Checks.** Theorem 2.1 by the original check (360 states) and by an independent re-check (870 SAT-based trials on Z₃, S₃, A₄ and Z₅, and full enumeration on 5 tiny instances); Lemma 3.2 by the original check (32 states) and by the independent re-check (184 states, every pin pattern, up to 3,640 ports); the Z₃ interpolant, the S₃ invariant, the promise reductions and the Braverman lift. They detect reasoning errors; they do not replace the proofs.
- **Literature.** Recalled, or read in abstracts; the introduction of Bogdanov–Ishai–Viola–Williamson and the introduction and §2 of Fleming–Pankratov–Pitassi–Robere (FPPR) were read. No prior work on the AC⁰[p] separation of such NP pairs was found, without a systematic search; for monotone circuits there is (FPPR, Hrubeš–Pudlák).
- **The class.** AC⁰ and AC⁰[p] are weak and barrier-free (`last-gate/TOPDOWN.md` §5ter). Nothing here is a lower bound against a strong class, and none of this bears on P versus NP directly.

## Pinned splits in Lean: Theorem 2.1, the fixed-cut projection and the ladder host (Lean, `lean/PinnedSplit.lean`)

**Claim.** The deterministic core of §§1–3 of `last-gate/CIRCUIT-RUNGS.md` (previous entry) is machine-checked, for the instance curriculum C_b of any finite group with |G| ≥ 2.
- **Theorem 2.1.** A pinned state w(J, P, x, τ) is lived iff J with the pins is satisfiable, and a complement iff J^c with the pins is. Every doubly consistent state is the state of its decoded pinned split. The paper asked for |G| ≥ 3; the Lean proof needs |G| ≥ 2, and uses |G| ≥ 3 only for the correctness of the local tests.
- **Corollary 2.2 (1)–(3).** For a fixed cut J, y ↦ w(J, ∂J, y) is a literal projection sending U_J into A_C and V_J into B_C, so every separator of (A_C, B_C) composed with it separates (U_J, V_J). The forward map is local, and a separator of the pinned-split pair gives back a separator of (A_C, B_C).
- **The ladder host.** b^{(a)} is unsatisfiable on H_L for a ≠ 1 (Lemma 3.1). On H_{2K}, the pinned states read MOD_{ord(a)} of the pin bits (Lemma 3.2) through a literal projection; a separator computes parity when ord(a) = 2 and MOD_q through q − 1 copies. Theorem 3.3 is stated in conditional form: if a class is closed under these projections and the parity or MOD_q lower bound holds for it (an explicit hypothesis), it has no separator.
- **§1.3.** MinDel ≤ D₀ ≤ 5·MinDel; no weight threshold separates when 2·D₀ ≤ N; the weights of A_C and B_C are dense.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 10,873 declarations, standard axioms only).
- `state_mem_arrowA_of_pinSat`, `pinSat_of_state_mem_arrowA`, `state_mem_arrowA_iff`, `state_mem_arrowB_iff`, `isPinnedSplit_decode`, `state_decode`, `doublyConsistent_mem_iff`, `passA_of_mem_arrowA`, `passB_of_mem_arrowB`: Theorem 2.1.
- `cutMap_literal`, `cutMap_mem_arrowA_iff`, `cutMap_mem_arrowB_iff`, `disjoint_cutU_cutV`, `isSeparator_comp_cutMap`, `forwardState_cell_iff`, `isSeparator_comp_forwardState`, `isSeparator_backSep`: Corollary 2.2 (1)–(3).
- `ladder_not_satisfiable`, `ladderState_mem_arrowA_iff`, `ladderState_mem_arrowB_iff`, `isLiteralProjection_ladderState`, `ladder_promise`, `ladder_parity`, `mod_iff_of_promise`, `ladder_mod`, `no_separator_of_parity_bound`, `no_separator_of_mod_bound`: the ladder host.
- `minDel_le_distFull_le`, `two_mul_distFull_le`, `not_isSeparator_threshold`, `weights_dense_arrowA`, `weights_dense_arrowB`: §1.3.

**Scope.** Separators are arbitrary Boolean functions and projections are literal projections; circuit size and depth (the AC⁰ cost of the local tests, the decoding and the reductions) are not formalised, and Håstad and Razborov–Smolensky enter only as hypotheses. Not in Lean: Corollary 2.2(4), the Z₃ interpolant, D₀ = Θ(N) for random b, s_sat and s_exp of H_L, and §§4–7.

## Obstructions to (K): certificates of k-uniform cuts valid for every b stop at k ≤ max(11, n/39); (K) itself is refuted w.h.p. on random hosts for |G| even in the next entry (paper, refereed, with an erratum: the original Theorem A is false; `last-gate/CIRCUIT-RUNGS.md` §5.5)

**Claim.** (K) is the open statement of the previous entry: on random 4-regular hosts with random unsatisfiable b (G = A₅), some cut J has both boundary projections, of Unif Sat(J) and of Unif Sat(J^c), k-wise uniform with k = n^{Ω(1)}. By Theorem 5.2 it would give AC⁰ bounds. The results below obstruct it; they do not refute it.
- **Peeling is capped at k ≤ max(11, n/39) on every 4-regular host (k ≤ max(11, n/51) and k = O(n^{0.387}) by Theorem A′, in Lean: see the PeelScale entry); k ≤ 11 is open beyond n < 612.** If both sides of a cut peel relative to every set of at most k boundary variables (the closure lemma of Benabbas–Georgiou–Magen–Tulsiani and Kothari–Mori–O'Donnell–Witmer), both projections are k-wise uniform, for every G and every b. Such a cut needs |∂J| ≥ n/3 + 2k. The original Theorem A (|∂J| ≤ n/3 when both closing costs are ≥ 13) is false: a counterexample was found while formalising it in Lean (a 4-regular host with injective scopes, closing costs 13 and ∞, n = 2919N/4 and 3|∂J| = n + 3N/4), re-checked with independent code (`last-gate/kp_theoremA_cex.py`). The corrected bound, 12|∂J| ≤ 4n + τ₅ (τ₅ counts the free variables at scale 5), hence |∂J| ≤ 5n/13, caps two-sided peeling at k ≤ max(11, n/39), with no girth and no randomness; k ≥ 12 needs τ₅ ≥ 24k. Corollary A (every cut has a side with a stuck set of at most 12 private boundary variables, so k ≤ 11) lost its proof and is open; `lean/KUniform.lean` proves it on cuts with 3τ_5 ≤ 2τ(5). Exact search finds min(d_J, d_Jc) ≤ 3 on every host tested (n ≤ 90).
- **Beyond peeling (Theorem B).** A stuck tree of cost c kills c-wise uniformity for every G and b. Under incidence girth > 20, a cut whose two sides are k-wise uniform with k ≥ 12 has |∂J| ≤ n/3 + τ₅/12, hence |∂J| ≤ 5n/13, and |Sat_b(J)|·|Sat_b(J^c)| is at least |G|^{2k − (|∂J| − n/3)} ≥ |G|^{2k − 2n/39} times its average over b. If both sides peel from ∅, k ≤ max(11, n/39). On random hosts this holds w.h.p. with the same constants when |G| is even, A₅ included; for |G| odd nothing beyond the counting bound is shown (the bookkeeping k ≤ 11 + O_P(1) applied the general-degree Theorem A and is withdrawn). Before the erratum these bounds read |∂J| ≤ n/3, |G|^{2k} and k ≤ 11; those forms are unproved, not refuted.
- **Certificates valid for every b (Theorem C, repaired).** If every b ∈ G^m satisfies both sides and gives k-wise uniform projections, then k ≤ max(11, n/39), in the scope of Theorem B, and k ≥ 12 needs τ₅ ≥ 24k (k ≤ 11 before the erratum; that form now holds only on cuts with τ₅ < 288 or 3τ_5 ≤ 2τ(5), and is open in general). This covers peeling, Nielsen moves and free factors, and measure-preserving word maps. It does not cover Fourier-support (fusion) or abelian criteria, which certify uniformity only for the b that satisfy the sides.
- **Random b (Corollary B′).** In the same scope, w.h.p. no cut is k-uniform with k > 0.1385·n for A₅ (0.1129·n before the erratum: the corrected bound gives E_b |Sat_b(J)|·|Sat_b(J^c)| ≤ |G|^{2n/39} instead of ≤ 1).
- **Non-abelian structure.** For A₅ the fusion criterion certifies exactly what peeling does, on sides that peel from ∅. A single cycle of stuck constraints is non-uniform for every b, at total variation ≥ 1/4 for A₅ whatever its length; odd cycles are uniform for every b iff |G| is odd. Uniformity beyond peeling exists (a linear free-factor example), and b enters it only through the holonomy of a port graph, up to simultaneous conjugation.
- **Embeddings.** On random b the two sides of every cut are at Hamming distance ≥ MinDel/2, with MinDel ≥ 0.147726·m w.h.p. for A₅. So a projection of PARITY, MOD_q or the A₅ word problem into the pair carries O(1) crossing-sensitive bits: Barrington-type embeddings by projections are excluded there.
- **What was left** (superseded on random 4-regular hosts by the next entry). (K) for a fixed random b with k = n^{Ω(1)}. A witness needs |∂J| ≤ 5n/13, an excess of 2k − (|∂J| − n/3) ≥ 2k − 2n/39, sides with 2-cores (satisfiability depending on b) once k > n/39, and k ≤ 0.1385n. Below n/39, after the erratum, even two-sided peeling witnesses are excluded only on cuts with τ₅ < 24k, and numerically (n ≤ 90). No candidate is known.

**Proved on paper** (refereed: every claim checked, most computations re-run with independent code, and the repairs included; the original Theorem A is false, found in the Lean formalisation and independently checked, with the corrections included; part of the peeling count in Lean, see Scope).
- **Erratum.** The original proof of Theorem A uses one terminal count τ for the thresholds θ = 3 and θ = 5; at θ = 3 all terminals have scale 3, and Lemma 3 gives only 12|∂J| ≤ 4n + 3τ(3). The counterexample has L_J = 13, L_Jc = ∞ and 3|∂J| = n + 3N/4. Lemmas 1–3, (PEEL), the counting bound and Lemma 4 stand. The corrected Theorem A (12|∂J| ≤ 4n + τ₅ when min(L_J, L_Jc) ≥ 13, so |∂J| ≤ 5n/13) replaces it; the largest |∂J| under its hypothesis lies between n/3 + n/2919 and 5n/13.
- **Repairs.** Theorem B needs incidence girth > 20, not 62 or 30. On random hosts, Lemma 4′ (a connected stuck set of cycle rank ≤ 1 kills uniformity when |G| is even) gives the exact constant; it is false for |G| odd (Z₃, F₂₁). Theorem C needs both sides satisfiable for every b: read for satisfiable b only, its step min ≤ avg fails (two constraints with one scope), and fusion or abelian criteria escape it, so only cuts whose sides have 2-cores, with excess ≥ 2k, remain. "3 is attained" holds only for n ≥ 30. The holonomy is taken up to simultaneous conjugation on each component. Item (vii) of Lemma M is vacuous for k ≥ 1. The claim "min d^{Z₃} ≥ 13 ⇒ |∂J| ≤ n/3" was valid only under girth > 20, and after the erratum gives there only |∂J| ≤ 5n/13.
- **Arguments added at refereeing.** Lemma 4′, the girth 20, and the reformulation of what remains (corrected with the erratum). A sharpness of Theorem A (n/3 optimal, 12/13 an artefact) and a bookkeeping for random hosts (|G| odd), added at the same stage, are withdrawn with Theorem A.
- **Arguments added with the erratum.** The corrected Theorem A (from `boundary_bound` of `lean/KUniform.lean` at θ = 3 and 5), the peeling cap k ≤ max(11, n/39), the corrected constants of Theorems B and C and Corollary B′, and the remark that one side is not enough (a finite cover of the counterexample host of incidence girth ≥ 26 has d_J ≥ 13 and |∂J| > n/3, with d_Jc = 0; large-girth covers recalled).
- **Also refereed.** (PEEL) and the counting bound n + |∂J| − 2k ≥ m; Proposition 2, the cycle theorem and the free-factor example; the Z₃ cycle dichotomy (for isolated cycles); the refined Singleton bound for Z_p, valid for every cut, and explicit forms; Lemmas H, H′ and H1 and the constant δ*.

**Reading.**
- **Closed.** Every certificate of k-wise uniformity valid for all b, with both sides satisfiable for all b, stops at k ≤ max(11, n/39): peeling on every 4-regular host, and all-b surjective uniformity under incidence girth > 20 or w.h.p. for |G| even.
- **Reopened by the erratum.** Whether these certificates stop at k ≤ 11 (Corollary A for peeling) is open, so peeling witnesses with k = n^{Ω(1)} are excluded by no proof; exact search finds min(d_J, d_Jc) ≤ 3 on every host tested (n ≤ 90).
- **Open before the next entry.** (K) for a fixed random b was not refuted; on random 4-regular hosts it now is, for |G| even. Off random hosts, its witnesses must be cuts chosen after b, with internal dependencies on both sides. Single cycles fail for A₅.
- **Embeddings.** On random b, word-problem embeddings by projections are dead; they survive only for MinDel = O(1) or through coded AC⁰[p] reductions, both open.

**Scope.**
- **Lean.** Part of the peeling side (`lean/KUniform.lean`): the counting step of (PEEL) and two-sided k-wise uniformity (`card_extensions_eq`, `bilateral_kwise_uniform`), the counting bound (`counting_bound_kPeel`), closing costs and Lemmas 1–3 (`lt_Lside_of_kPeel`, `lemma3`), the boundary bounds (`boundary_bound`, `boundary_bound_three`) and Corollary A under the scale condition 3τ_5 ≤ 2τ(5) (`corollaryA_count`, `corollaryA_of_scale`); no `sorry`, no `native_decide`; the audit checks 11,664 declarations, standard axioms only. The corrected Theorem A and the peeling cap are in Lean too (`lean/PeelCap.lean`, entry below); Corollary A (open), Theorems B and C and Corollary B′ are not.
- **Checks.** The counterexample to Theorem A, re-checked with independent code (`last-gate/kp_theoremA_cex.py`, N = 4 and 8: closing costs by two methods, Lemma 3, the boundary identity, the corrected bound). Simulated annealing over 4-regular hosts and cuts (n = 30, 45, 60) never exceeds min(d_J, d_Jc) = 3. Exact search for two-sided peeling: no cut with min(d_J, d_Jc) ≥ 4 on any 4-regular host tested up to n = 90 (18 hosts in the original computation, and independent reruns of 12 of them and 6 fresh hosts with two independent methods); n = 120 undecided. 3-regular hosts: the original cuts with min d = 5 re-verified; the original claim that 6 is unreachable at n = 120 and 150 was not reproduced. Exact Z₃ criterion: k_max = 2 at n = 45 and 60 (original computation). Lemma 4′ on random unicyclic structures (S₃, A₄, A₅, with counterexamples for Z₃ and F₂₁), the cycle formula, the free-factor example and the A₅ fusion data (referee check). They detect reasoning errors; they do not replace the proofs.
- **Not refereed, not used.** An obstruction theorem for Z_p on random hosts and a first-moment computation for thin cuts.
- **Literature.** The closure lemmas (BGMT, KMOW), Puder–Parzanchevski and the irregular Moore bound are recalled.
- **The class.** AC⁰ only. These are obstructions to one route to AC⁰ bounds on expanding hosts; none of this bears on P versus NP directly.


## (K) is false w.h.p.: on random 4-regular hosts every cut has min(L_J, L_Jc) ≤ 5 (paper, refereed; certified twice with interval arithmetic: `last-gate/CIRCUIT-RUNGS.md` §5.5)

**Claim.** Consider random 4-regular hosts (configuration model with rejection). With probability 1 − O(1/n), every cut with J, J^c ≠ ∅ has min(L_J, L_Jc) ≤ 5, where L_S is the least closing cost of side S.
- For |G| even, A₅ included, every b and every cut, some side has Sat_b(S) = ∅ or a boundary projection that is not 5-wise uniform. So k ≤ 4, and (K) of the previous entries is false.
- The obstruction is on supports. It also excludes (K_supp) and (k, δ)-almost uniformity with δ < 1/4.
- Through Lemma 1 (d_S ≤ L_S), min(d_J, d_Jc) ≤ 5: two-sided peeling certifies at most 4-wise uniformity, for every G.

**Proof** (refereed, with independent code and an independent certificate).
- **Local form.** L_S ≥ 6 iff S has no f0 constraint, no free variable lies in two f1 constraints, and no f2 has two f1-variables. Costs 3, 4, 5 are an f0, a double f1, and a path f1–f2–f1.
- **Coarse labelling.** The half-edges get labels B / F1 / N1 / N0 per side. An admissible labelling exists iff min(L_J, L_Jc) ≥ 6, and it is then unique; the sides interact only through the boundary.
- **First moment.** E[#cuts] ≤ poly(n)·exp(n sup Φ₆). Small sides contribute 1.25/n + O(n^{−1.4}), because L_S ≥ 6 forces |F_S| ≥ 7|S|/16.
- **Certification.** sup Φ₆ < 0 on σ ∈ [1/256, 1/2], by weak duality and the vertices of boxes, re-evaluated in exact rationals and interval arithmetic.
  - The original certificate: 12,918 boxes, sup Φ₆ ≤ −0.0075, re-verified (boxes disjoint, exact volume).
  - An independent certificate: 8,367 boxes, ≤ −0.0050.
- **Images.** W.h.p. no three constraints have cycle rank ≥ 2. So a cheapest closing tree maps onto a stuck tree, a tight 2-cycle or a tight 3-cycle, and these are never surjective when |G| is even.
- **The threshold is sharp for the method.** sup Φ₅ ≥ 0.0202, so 5 is beyond the first moment. This agrees with the exact search (min(L_J, L_Jc) = 5 on 20 of 26 hosts).

**Checks** (independent code).
- The local form against the greatest fixed point on 33,568 sides.
- The coarse encoding against all 73,722 cuts of six small hosts.
- 2-cycles in all 36 slot patterns, and 3-cycles in all 216.
- Exhaustive search on 11 hosts with n ≤ 18.
- 0 mismatches throughout.

**Scope.**
- **Asymptotic.** The failure probability is about 100/n.
- **|G| odd is open.** Tight 3-cycles are uniform there, and random hosts contain about 36 cycles of three constraints.
- **Bound.** k ≤ 4, not k ≤ 3.
- **Host model.** Only random 4-regular 3-uniform hosts are covered.
- **Not affected.** (TD), (P_p), (SD_q), and the AC⁰ rung by other routes.
- **Assumption.** Correct directed rounding in mpmath.
- **Lean.** The local form, with scopes injective on S (`lean/CostLocal.lean`): the values 2 and 3 of c(v, j), the costs 3, 4 and ≤ 5 (`cost_eq_three_iff`, `cost_eq_four_iff`, `cost_le_five_iff`), and L_S ≥ 4, 5, 6 (`four_le_Lside_iff`, `five_le_Lside_iff`, `six_le_Lside_iff`), with hosts where L_S = 5 and L_S = 6 exactly. Not in Lean: the encoding, the first moment and its certificate, which is numerical (interval arithmetic).

## The native pair is universal: every disjoint pair of CNF projections is a literal projection of an arrow-of-time pair (Lean, `lean/UniversalPair.lean`)

**Claim.** Take two CNFs φU(x, w) and φV(x, w′) that share the inputs x ∈ {0,1}ⁿ, with any witness variables w, w′. There is one curriculum C = C(φU, φV), which does not depend on x, and a state s(x) of C in which every port bit is a constant, x_i or ¬x_i, such that:
- s(x) ∈ A_C iff some w satisfies φU(x, w), and s(x) ∈ B_C iff some w′ satisfies φV(x, w′);
- C has an exact cover of all its ports iff some x has both witnesses, so A_C ∩ B_C = ∅ iff the projections Sol φU and Sol φV are disjoint;
- every separator of (A_C, B_C), composed with s, separates (Sol φU, Sol φV): a literal projection, so a circuit separator loses at most n negations;
- **bit extraction**: if f is injective and the two projections are {f(z) : z_i = 1} and {f(z) : z_i = 0}, every separator of the pair recovers z_i from f(z). One curriculum per bit, so n separators invert f on its image.

**Construction.**
- **Ports.** Shared input ports p_i^0, p_i^1. Two blocks, U and V, each with private ports: one per variable of its side (inputs and witnesses), one per clause and one per occurrence of a literal in a clause.
- **Lessons of a block.** For a variable v and a value b: the port of v, the occurrences whose literal v := b makes false and, if v is the input i, the input port p_i^b in block U and p_i^{¬b} in block V. For each occurrence: the pair {port of its clause, port of the occurrence}, and its singleton.
- **The state.** s(x) is all private ports of U and the ports p_i^{x_i}; its complement is all private ports of V and the ports p_i^{¬x_i}. Block V reads the input ports reversed, which is why one curriculum serves both sides.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 10,294 declarations, standard axioms only).
- `state_mem_arrowA_iff`, `state_mem_arrowB_iff`, `compl_state_mem_arrowA_iff`: the two memberships.
- `exists_exactCover_iff`, `no_exactCover_of_disjoint`, `arrow_inter_eq_empty_of_disjoint`, `arrow_disjoint_iff_sol`: exact covers are the inputs with both witnesses, an equivalence.
- `state_literal_projection`, `u_mem_state`, `v_not_mem_state`, `inp_mem_state`, `compl_state`: s is a literal projection.
- `separator_reads`, `disjoint_bit_preimages`, `separator_extracts_bit`: every separator reads the projection and, for injective f, extracts the input bit.
- `exists_sat_of_cover`, `exists_packing_of_sat`: the two block lemmas, for a block placed in any port type. A packing whose lessons cover every private port of a block gives a satisfying assignment, and a satisfying assignment gives such a packing.

**Reading.**
- **The learner's own pair is universal.** Through Cook–Levin (recalled, not formalised), every disjoint NP pair is a literal projection of a native arrow-of-time pair, with no gadget, code or pads (compare `last-gate/README.md` §3). So some native pair is P/poly-inseparable iff some disjoint NP pair is.
- **Restricted rungs carry information only on specific families.** On general curricula the AC⁰ and AC⁰[p] rungs follow directly from Håstad and Razborov–Smolensky: take for φU, φV the two parity classes, or two MOD_q classes. Only lower bounds for specific native families, such as the instance curriculum C_b on expanding hosts, say something about the learner.
- **Bit extraction is the classical correspondence.** It is the link between disjoint NP pairs and injective one-way functions (Grollmann–Selman 1988, recalled). An explicit injective f with a proven superpolynomial circuit lower bound for inversion would already give NP ⊄ P/poly, so the reading meets the same wall. This is a clean reformulation, not progress.

**Scope.**
- **Not in Lean.** The Cook–Levin step from polynomial-time verifiers to the CNFs: in `separator_extracts_bit` the two sets are assumed to be the projections of the given CNFs. The size of the curriculum, which is linear (one port per input value, variable, clause and occurrence; one lesson per variable value and two per occurrence), is not stated.
- **Repeated lessons.** The curriculum lists each distinct lesson once, as in `lean/GadgetCurriculum.lean`. Every theorem is about that curriculum. That listing a repeated lesson once changes no packing union (every lesson contains a private port) is a remark of the docstring, not a theorem.

## Lesson switching: restrictions of a separator by lesson blocks separate the residual curriculum (Lean, `lean/LessonSwitch.lean`)

**Claim.** Let S separate the arrow-of-time pair of a curriculum c (A_C ⊆ S, S ∩ B_C = ∅), and let L be a lesson of c. The residual curriculum keeps the lessons of c disjoint from L. For every state x disjoint from L that is a packing union of the residual curriculum, or whose complement in the ports outside L is one, x ∈ S iff x ∪ L ∈ S. The separator cannot tell whether the lesson L was lived or is still to come.
- **Both cases.** A residual packing union x is lived with L off and lived with L on. If the complement of x outside L is a residual packing union, x is a complement with L off and with L on. The two complement identities are univ \ x = ((univ \ L) \ x) ∪ L and univ \ (x ∪ L) = (univ \ L) \ x.
- **Restrictions.** Both restrictions of S to the states that fix L, y ↦ [y ∈ S] (L off) and y ↦ [y ∪ L ∈ S] (L on), separate the residual pair, the packing unions of the residual curriculum from their complements outside L.
- **Blocks of lessons.** The same holds for a family F of pairwise disjoint lessons. Take the residual curriculum of the lessons disjoint from all of them. For every sub-family T ⊆ F and every such state x, x ∪ ⋃T ∈ S iff x ∈ S. The value of the separator does not depend on how the block is split between past and future.
- **Calibration: the identities alone give no lower bound.** On the odd cycle (ports Fin(2k+1), lessons the edges {i, i+1}, k ≥ 1), every packing union has even size and every complement odd size. Parity of the state therefore separates the pair and satisfies every identity above, yet it is a single GF(2) linear form, the GF(q) rung of `ArrowPair.lean`. A lower bound must use more than these identities. At the formula level the odd-cycle pair costs between N and O(N log N) leaves (the chain formula of `last-gate/FORMULA-RUNGS.md` §6.2) and lies in depth-2 AC⁰ (`last-gate/FORMULA-RUNGS.md` §6; in Lean, `lean/OddRun.lean`), so "no exact cover" and the identities together give at most O(N log N); the parity witness, at Θ(N²) leaves, overstates the pair by a factor N/log N.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 10,922 declarations, standard axioms only).
- `past_case`, `future_case`, `compl_off`, `compl_on`, `union_mem_arrowA`, `biUnion_mem_arrowA`, `union_mem_arrowA_of_residual`, `union_mem_arrowB_of_residual`: the two cases and the block lemmas.
- `separator_switch`, `IsBoolSeparator.switch`, `restrict_separates`: one lesson.
- `family_split`, `separator_family`, `IsBoolSeparator.family`: a block of pairwise disjoint lessons.
- `cycleCurriculum`, `even_card_of_mem_arrowA`, `odd_card_of_mem_arrowB`, `parity_isSeparator`, `parity_isBoolSeparator`, `parity_switch`: the odd-cycle calibration. The case k = 0 is excluded: there the only lesson is {0}, which covers the single port, so the pair meets.

**Reading.** This is the elementary case of the pinned splits of `last-gate/CIRCUIT-RUNGS.md` §2: part of the state is fixed, and the rest is read as a smaller separation problem. Here the fixed part is a block of whole lessons, and the smaller problem is the arrow-of-time pair of the residual curriculum. A lower-bound argument can restrict a separator lesson by lesson and stay inside the native family. The odd cycle shows that it must also use something these identities do not see, such as the computations the restrictions share.

## AC⁰ and AC⁰[p] programs in Lean: transfer along literal projections, and the decision-tree, AC⁰ and AC⁰[p] rungs through a MOD_q projection (Lean, `lean/ACCircuit.lean`, `lean/CircuitTransfer.lean`, `lean/CircuitRungs.lean`)

**Claim.** The circuit side of the rungs of `last-gate/CIRCUIT-RUNGS.md` is machine-checked. Håstad and Razborov–Smolensky enter as explicit hypotheses.
- **The model.** A program is a list of entries. An entry is a literal or a constant (depth 0), the NOT of an earlier entry, or the AND, OR or MOD_q of any list of earlier entries, for q in a gate set Q. A MOD_q entry is true iff the number of its true inputs is ≡ 0 mod q. Size counts every entry and depth counts every gate. AC⁰ is Q = ∅ and AC⁰[p] is Q = {p}.
- **Transfer along literal projections.** Substituting literals for the input bits keeps size and depth exactly. Take a literal projection π, in which each port bit of π(y) is a constant, y_v or ¬y_v. A separator of a pair, composed with π, separates the projected pair with the same AC size and depth. For general circuits (the straight-line programs of the spine) the cost is s + t entries, with t the number of inputs. For circuits with few negations it is s + 2t entries and t more NOT gates.
- **Promise to MOD_q.** A program that answers the promise "≡ 0 versus ≡ 1 mod q" on (q − 1)n bits decides MOD_q on n bits by querying q − 1 copies. This costs size (q − 1)s + 1 and depth h + 1. It is the repaired reduction of CIRCUIT-RUNGS §3.
- **The rungs.**
  - Decision trees: if every s constraints of C_b are satisfiable, every separating decision tree has depth > s.
  - AC⁰: suppose a literal projection on t bits sends even weights into A_C and odd weights into B_C. Then every depth-h AC⁰ separator has size ≥ exp(t^ε) for t ≥ t₀, assuming Håstad.
  - AC⁰[p]: the same with MOD_q for a prime q ≠ p, with exp(t^ε) ≤ (q − 1)s + 1, assuming Razborov–Smolensky.
  - The family versions have ε and t₀ uniform over the family.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 11,256 declarations, standard axioms only).
- `ACSeq`, `HasAC`, `HasAC.mono_gates`, `HasAC.not`, `HasAC.all`, `HasAC.litSubst`, `HasAC.andCopies`: the model and its closure properties.
- `mod_iff_forall_copies`, `promise_to_mod`: the promise reduction.
- `NSeq.replay`, `NSeq.litSubst`, `SizeLE.litSubst`, `HasNegCircuit.litSubst`, `IsLitProj.exists_litSubst`, `transfer_size`, `transfer_negCircuit`, `transfer_AC`, `SeparatesStates.comp`, `transfer_size_sep`, `transfer_AC_sep`: the transfer.
- `rung_DT`, `rung_AC0_of_proj`, `rung_AC0p_of_proj`, `rung_AC0_family`, `rung_AC0p_family`: the rungs.

**Hypotheses.** `HastadBound` and `SmolenskyBound` are propositions, never postulated. Their docstrings explain why the classical theorems give them in this model:
- pushing NOT gates to the inputs at most doubles the size and keeps the depth;
- the repeated inputs of a MOD_p gate cost at most p − 1 copies;
- "≡ 0" versus "≢ 0" costs one NOT gate;
- the existential exponent absorbs these polynomial losses.

**Not yet wired.** The ladder projection of `lean/PinnedSplit.lean` is not yet connected to these files, so the projection is still a hypothesis of the rungs. Nor are the rungs wired into the spine (next entry). Both are the next phase. `NSeq.toAC` is not done.

## The spine in Lean: from the learner to NP ⊄ P/poly and P ≠ NP, with one open hypothesis (Lean, `lean/SpineProof.lean`, `lean/Spine.lean`)

**Claim.** One machine-checked chain goes from kernel-R's learner to the class separations. Everything in it is proved except one open hypothesis, `MissingLowerBound`, and two classical facts stated as explicit hypotheses.
- **The learner.** The natural learner writes a lesson iff it is disjoint from its state, so it is one guarded cell of kernel-R's network (threshold 1, cap 1). Its lived pasts are the packing unions A_C and its lived futures their complements B_C. The two are disjoint iff the curriculum has no exact cover. Every invariant separates them, and the lived pasts form an invariant iff there is no exact cover.
- **Three strengths of lower bound** on a family of curricula. Sep (no small separator) implies Inv (no small invariant), which implies Mem (no small circuit for the lived pasts). Hard-wiring one curriculum into a circuit for the native slice keeps its size, so each strength refutes the claim that the native pair is in P/poly.
- **The hypothesis.** `MissingLowerBound` asks for a sequence of A₅ instance curricula C_b with no exact cover such that, for every degree e, some member has no separator with a circuit of size (N + |C| + 2)^e, where N is the number of ports. Circuits are straight-line programs over AND, OR, NOT, variables and constants.
- **The conclusions.**
  - `spine`: MissingLowerBound implies that the native-pair function has no polynomial-size circuits.
  - `spine_ec`: MissingLowerBound implies that Exact Cover, the native-pair language written as bit strings with a unary header, is not in P/poly.
  - `np_not_in_ppoly`: with ECinNP (Exact Cover ∈ NP), MissingLowerBound implies NP ⊄ P/poly.
  - `p_ne_np`: with ECinNP and PsubPpoly (P ⊆ P/poly), MissingLowerBound implies P ≠ NP.
- **Definitions.**
  - P and NP use Mathlib's polynomial-time multi-stack Turing machines (`Turing.TM2ComputableInPolyTime`). NP has a polynomial-time verifier and witnesses of polynomial length.
  - P/poly uses circuits of size (N + 2)^e at every length N.
  - Mathlib has no P, NP or P/poly, so these definitions are ours, written against Mathlib's API.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 11,256 declarations, standard axioms only).
- `cell_eq_learn`, `livedPast_eq`, `livedFuture_eq`, `native_disjoint_iff`, `invariant_separates`, `livedPast_invariant_iff`: the learner and its pair.
- `sep_to_inv`, `inv_to_mem`, `hardwire`, `spine_mem`, `spine_inv`, `spine_sep`: the three strengths and hard-wiring.
- `instanceCurriculum_hasExactCover_iff`, `exists_instance_noCover`, `exists_separator_circuit`, `exists_circuitSizeLE`: the hypothesis is not vacuous. Instances with no exact cover exist, separators exist, and every function has some circuit.
- `encodeEC_mem_iff`, `nativeInPpoly_of_inPpoly`, `spine`, `spine_ec`, `np_not_in_ppoly`, `p_ne_np`: the conclusions.

**Status.** This is a reduction pipeline, not a lower bound. All the difficulty is in MissingLowerBound.
- It implies NP ⊄ P/poly (with ECinNP), so the known barriers (relativisation, natural proofs, algebrisation) apply to it in full.
- Through the universal projection lemma and Cook–Levin (recalled), the Mem form for some family of curricula is equivalent to NP ⊄ P/poly. The Sep form on A₅ instances is a priori stronger.
- What the chain gives is a precise target. Every rung (S1, S2, S3, decision trees, AC⁰, AC⁰[p]) is MissingLowerBound with a weaker class of circuits.

**Not in Lean.**
- ECinNP and PsubPpoly on Mathlib's Turing machines: the first needs a hand-written verified verifier, the second a tableau simulation by circuits.
- The Cook–Levin step.
- Wiring the rungs and the universal branch (with a size bound) into the spine, a later phase.

## The host map F_H: never injective when 3 | |G|; inverting it is AC⁰-hard (folklore in substance) and AC⁰[p]-hard for A₅ at every p, membership is NC¹-hard under projections (own entries below); a doubled host with Θ(n)-uniform cuts that is not the rung of CIRCUIT-RUNGS §10 (paper, refereed; `last-gate/HOST-MAP.md`)

**Claim.** Results on the host map F_H : G^n → G^m, z ↦ (z_a z_b z_c)_j, whose image is the set of satisfiable right-hand sides b of the instance curriculum C_b, in their refereed form. The elementary part is in Lean (next entry).
- **F_H is never injective when 3 | |G|.** For t of order 3 and z ∈ C_G(t)^n, F_H(z·t) = F_H(z) on every host (the Z₃-twist). The earlier working hypothesis "F_H is probably injective when m ≥ n" is false, for every Δ. The host-independent twists are exactly x ↦ x·s with s central and s³ = e. Abelian twists inside a subgroup F_p^r exist iff ker_{F_p} M ≠ 0 (M the incidence matrix); over F₂ there is none w.h.p. (added at refereeing).
- **Position freedom (added at refereeing).** A variable that occurs only at position 1, or only at position 3, of its constraints can take any value in a collision; random hosts have about 2n·3^{−Δ} of them. So F_H is not injective even on the inputs two of whose coordinates generate A₅ ((INJ_gen) fails w.h.p.), and the hypothesis (NC_5) fails at these variables: choosing a pin of order 5 does not avoid the known collision families.
- **Stopping sets.** The support of a collision is a stopping set of the host. W.h.p. every collision differs in at least (δ_stop − o(1))n coordinates (δ_stop = 0.4924 at Δ = 4, by a direct first moment), and unit propagation inverts F_H in time 60^{(1−δ_stop+η)n}·poly(n). The other collision families (A₄ quotients, metabelian kernels in S₃ and D₅, a symmetric ansatz for generic collisions) are heuristic.
- **AC⁰ (Theorem 2.3; folklore in substance).** If every set of at most k constraints has a private variable, F_H(U) is k-wise uniform, and no depth-h AC⁰ circuit of size exp(k^{Ω(1/h)}) finds a preimage with probability above |G|^{n−m} + 2ε. Random hosts have k ≥ n/3600, for every G, Z₃ included. This is Applebaum's Proposition 4.10 (k-unique expansion ⇒ k-wise independence ⇒ AC⁰ is fooled, via Braverman), stated for latin predicates over a finite group.
- **AC⁰[p].** The rung is proved by coset projection (`last-gate/HOST-MAP.md` §3.3″, own entry below). A one-sided robust low-degree statement (R-AI_p) on (F_H(U), U(G^m)) would also give it (Lemma 3.1). Exact parts, classical in substance: for m > n a non-trivial degree-1 annihilator of Im F_H over F_p exists iff p | |G^{ab}|, so none for A₅ (Lemma 3.2); for a prime q ∤ |G| there is none of degree up to about εn/8 on random hosts (Theorem 3.3, from the proof of Theorem A of `last-gate/DEGREE-INVARIANTS.md`). (AI_p) for A₅ at p ∈ {2, 3, 5} beyond degree 2, and (R-AI_p) beyond degree 2, are open.
- **The doubled host H_ext.** Two copies of H, with the variable v* set to g in one copy and to g′ ≠ g in the other, glued along m seam variables of degree 2 (constraints of arity 3 and 4). Its curriculum has a k_H(v*)-uniform cut, with k_H(v*) = Θ(n) w.h.p. Theorem 2.1 of `last-gate/CIRCUIT-RUNGS.md` holds for mixed arities (a sketch completed at refereeing), so by Theorem 5.2 there every depth-h AC⁰ separator has size exp(k_H(v*)^{Ω(1/h)}) − poly(N). The pair is a legitimate instance iff F_H has no collision (z, z′) with z_{v*} = g and z′_{v*} = g′. For G = Z₅ this holds unconditionally on hosts with ker_{F₅} M = 0 (added at refereeing).
- **Corollary 4.2 (repaired, conditional).** For Δ ≥ 7, under (NC_5) at every v ∉ P1 ∪ P3 and a stopping-set hypothesis on the host, a failure of circuits of size 24·59·nσ + poly(n) to invert F_H with probability 1 − e^{−Ω(n)} over z gives an explicit native A₅ curriculum of the doubled host with no separator of size σ. (NC_5) away from P1 ∪ P3 is open, with low confidence. Proposition 4.1 (inversion through the universal lemma) is correct but has no instance: no domain on which F_H is proved injective is known.

**Proved on paper** (refereed: every claim checked step by step, independent code run for every computation reported, and the corrections included; the elementary part is in Lean, next entry).
- **Repairs.** Corollary 4.2 as first stated assumed (NC_5) at every v, which fails w.h.p., so it was vacuous; it is restricted to v ∉ P1 ∪ P3, with the stopping-set hypothesis and success measured over z. The pinned robust statement for the doubled host needs a threshold strictly above 1/2, posed for both pinned maps, with unsatisfiability in place of injectivity. In Theorem 2.3 the test counts the size of the circuit twice (2S). Remark (ii) of Theorem 3.3 has degree 3d + 3. The "minimum collision supports" of the first version are minimum stopping sets. The fraction of inputs with a Z₃ sibling is (10·3^n − 9)/60^n.
- **Arguments added at refereeing.** Position freedom and its consequences; the metabelian kernel family; full F₂-rank w.h.p.; the completion of Theorem 2.1 for mixed arities; the Z₅ instance; the analogy with the ladder host H_L and the assessment of the doubled-host rung; the outline of the two-host variant.

**Reading.**
- **Injectivity.** Exact injectivity, which the bit pairs of the universal projection lemma need, is false for F_H and open for every proposed variant. Collisions are far apart and, in the known families, exponentially rare.
- **Inversion.** At AC⁰ the rung is folklore in substance and holds for every finite group; at AC⁰[p] it is proved by coset projection, for A₅ at every p and for S₃, D₅ and A₄ alike (own entry below). At P/poly a proof would prove NP ⊄ P/poly, indeed UP ⊄ P/poly.
- **The doubled host is not the AC⁰ rung of `last-gate/CIRCUIT-RUNGS.md` §10.** H_ext is the template of the ladder host H_L with the two paths replaced by expanders. Its rung holds for Z₅ too, with nothing specific to A₅, and (K) of `CIRCUIT-RUNGS.md` §5.4 is untouched. What it shows: Θ(n)-uniform cuts exist on some expanding host families that are not 3-uniform and have a degree-2 seam, whereas the obstructions of `CIRCUIT-RUNGS.md` §5.5 (see its erratum) concern 3-uniform hosts whose variables all have degree ≥ 3. Whether H_ext can be brought back to 3-uniform 4-regular hosts while keeping k-uniformity is open.

**Scope.**
- **Lean.** The Z₃-twist, the host-independent twists, the abelian criterion, position freedom and Lemma 3.2 (next entry). Everything else is on paper.
- **Checks.** Referee checks with independent code: Z₃-twist and P1/P3 collisions up to n = 60,000; kernel dimensions over F₂, F₃, F₅ on 24 hosts; exact minimum stopping and stuck sets by CP-SAT (Δ = 4, n ≤ 60); exact distributions for Lemma 2.1 and its pinned version; degree-1 annihilators; Theorem 2.1 on mixed-arity curricula (300 trials, 0 mismatches) and the cut uniformity of H_ext. They detect reasoning errors; they do not replace the proofs. The scripts are in the working notes, not in the repository.
- **Literature.** Proposition 4.10 and §4.2.1 of Applebaum's survey of random local functions (ECCC TR15-027) were read; the rest is recalled (Braverman, Tal, Harsha–Srinivasan, Razborov–Smolensky, BGMT, KMOW, Grollmann–Selman, Ko). The A₅ host map is the block-local PRG candidate of BBKK.
- **The class.** AC⁰ and AC⁰[p] are weak classes. Nothing here is a lower bound against a strong class, nothing here establishes that F_H or any variant is injective or one-way, and none of this bears on P versus NP directly.

## The host map F_H in Lean: the Z₃ twist, host-independent twists, position freedom and degree-1 annihilators (Lean, `lean/HostMap.lean`)

**Claim.** The elementary part of the results on the host map F_H : G^n → G^m, z ↦ (z_a z_b z_c)_j, is machine-checked, in its refereed form. C_b is satisfiable iff b lies in the image of F_H. The paper write-up, with the parts not formalised, is `last-gate/HOST-MAP.md` (previous entry).
- **F_H is never injective when 3 divides |G|.** If t³ = 1 and every z_v commutes with t, then F_H(z·t) = F_H(z) on every host. The position form needs the commutation only at the second and third positions of each constraint. So for A₅, F_H is never injective. This corrects an earlier guess that F_H might be injective when m ≥ n.
- **Host-independent twists.** A coordinatewise map φ preserves F_H on every host with injective scopes iff φ(x) = x·s with s central and s³ = 1. The formal statement needs n ≥ 3: for n < 3 there is no such host with a constraint, and every φ qualifies. One constraint with injective scope already forces the identity φ(a)φ(b)φ(c) = abc.
- **Position freedom.** A variable v that occurs only in the first position of its constraints, or only in the last, is free in collisions. For every g, of order 5 for instance, some collision has z_v = g and z′_v ≠ g. This refutes the hypothesis (NC_5) at such variables; on random hosts they are a linear number, about 2n·3^{−Δ} (not formalised).
- **Degree-1 annihilators (Lemma 3.2 of `last-gate/HOST-MAP.md`).** On a simple host, every degree-1 polynomial c + Σ_j φ_j(y_j) over a field K that vanishes on the image of F_H is trivial when G has no nonzero morphism to (K, +). Conversely, such a morphism and a left kernel vector of the incidence matrix give one. With n < m, a non-trivial one exists iff Hom(G, (K, +)) ≠ 0. A₅ is perfect, so it has none over any field: the calibration against the Z₃ twin, which has one over F₃.
- **Abelian twists.** For G = (K, +), F_H is injective iff the incidence matrix over K has trivial kernel.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 11,480 declarations, standard axioms only).
- `forall_sat_iff`, `satisfiable_iff`: satisfiability as membership in the image.
- `hostMap_mul_const`, `hostMap_mul_const_of_pos`, `hostMap_const_mul_of_pos`, `not_injective_of_pow_three`, `not_injective_of_three_dvd_card`, `not_injective_alternatingGroup_five`: the Z₃ twist.
- `twist_iff`, `twist_of_hostMap`, `forall_host_twist_iff`: host-independent twists.
- `collision_update_of_onlyFirst`, `collision_update_of_onlyLast`, `exists_collision_of_onlyFirst`, `exists_collision_of_onlyLast`, `exists_collision_alternatingGroup_five`: position freedom.
- `degOne_const`, `annihilator_of_hom`, `degOne_iff`, `noHom_alternatingGroup_five`, `degOne_const_alternatingGroup_five`: degree-1 annihilators.
- `hostMap_eq_iff_mulVec`, `injective_iff_ker`: abelian twists.

**Scope.** Not in Lean:
- the counts (the A₄ family, kernel families), the frequency of positions that are only first or only last on random hosts, and the converse that only those variables can leave the centraliser of t;
- the failure of (INJ_gen), full rank over F₂, stopping sets and the first moments;
- the AC⁰ rung for inverting F_H (folklore in substance), Lemma 3.1, the gluing lemma and Theorem 3.3, and the doubled host H_ext;
- the equivalence between Hom(G, F_p) ≠ 0 and p dividing |G^ab|.

## The corrected Theorem A and the peeling cap in Lean: 13|∂J| ≤ 5n, and two-sided k-peeling with k ≥ 12 forces 39k ≤ n (Lean, `lean/PeelCap.lean`)

Built from the lemmas of `lean/KUniform.lean`, used as they stand. It machine-checks the correction of Theorem A and the peeling cap that follows (`last-gate/CIRCUIT-RUNGS.md` §5.5; the entry "Obstructions to (K)" above). Setting: a host with m constraints over n variables, injective scopes, every variable of degree 4, and a cut J. τ₅ counts the free variables of both sides with s₁ ∈ {3, 4}.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 11,807 declarations, standard axioms only).
- `theoremA_corrected`: min(L_J, L_Jc) ≥ 13 gives 12|∂J| ≤ 4n + τ₅, that is |∂J| ≤ n/3 + τ₅/12.
- `card_scaleTerminals_le`, `thirteen_mul_boundary_le`: τ₅ ≤ n − |∂J|, hence 13|∂J| ≤ 5n.
- `peeling_cap`, `le_max_of_kPeel`: on a host with n ≥ 1, if both sides peel past k ≥ 12 (d_J, d_Jc > k), then τ₅ ≥ 24k and 39k ≤ n. So two-sided peeling certifies at most k ≤ max(11, ⌊n/39⌋).
- `exists_bad_of_terminal_three`, `scaleTerminals_five_eq`, `mem_scaleTerminals_five_iff`, `card_terminals_five`: the τ₅ of `lean/KUniform.lean` is that of the corrected bound, and τ(5) = τ(3) + τ₅ on each side. This needs only L_S ≥ 7 and degrees ≥ 2; the paper argument uses L ≥ 13.

**Scope.** Not in Lean: Corollary A (open), hence the range k ≤ 11 of the peeling cap; Theorems B and C and Corollary B′ with the corrected constants (5n/13, max(11, n/39), 0.1385); the general-degree form of Theorem A (false); the remark that one side is not enough. The hypothesis n ≥ 1 of the peeling cap is needed: on the empty host every k peels. The counterexample to the original Theorem A meets the corrected bound (12|∂J| = 2922N ≤ 4n + τ₅ = 2931N); this check is not formalised.

## De Morgan formula separators: a linear bound for A₅ on random hosts, the classical methods capped, quadratic and cubic bounds only transported (paper, refereed; `last-gate/FORMULA-RUNGS.md`)

**Claim.** Results on the size of De Morgan formulas that separate the lived states A_C of the instance curriculum C_b from their complements B_C, in their refereed form. A separator is 0 on A_C and 1 on B_C, as in the AC⁰ entry above; L_sep is the least number of leaves of a formula for a separator. Main case: A₅, Δ = 4, uniform b on random hosts, where N = 182m and N/MinDel ≤ 1,232 w.h.p.
- **A linear bound, tight as a block count (Proposition 4.1).** Every separator reads ports of an unsatisfiable set of constraint blocks, so L_sep ≥ s_sat + 1, and every fan-in-2 circuit separator has at least s_sat gates: Ω(N) at fixed G, with the proved constant N/873,600 for A₅. The junta ¬I_T of `last-gate/LINEAR-INVARIANTS.md` Step 7 reads exactly s_sat + 1 blocks, so counting blocks cannot give more (added at refereeing). When MinDel ≥ 2, no port is read by every separator (Proposition 4.2).
- **The classical methods are capped by Lemma H′.** Every lived state differs from every complement in at least MinDel = Θ(N) ports (Lemma H′, `last-gate/CIRCUIT-RUNGS.md` §5.5). So ADV⁺ ≤ N/MinDel, which is the property-testing barrier of Høyer–Lee–Špalek, and every Khrapchenko, Koutsoupias or Laplante–Lee–Szegedy bound is at most (N/MinDel)² ≤ 1.52·10⁶, a constant, for projected promises too. Karchmer–Wigderson covers and fooling sets are at most 2N/MinDel; rank and submodular measures are O(N) for every function (Razborov). Nechiporuk's method gives only O(N) on random b (added at refereeing: the conflict graph of a block that meets fewer than MinDel constraints is bipartite), so the statement (NR_ε) is false. A non-trivial restriction leaves at least MinDel live ports with Lemma H′ intact, so shrinkage reduces the problem to itself.
- **Distance is not easiness (Proposition 2.3).** Coded parity has linear distance between its two sides and formula size Θ(N²): the caps concern methods, not the pair.
- **The polynomial route (Proposition 2.2).** k-wise indistinguishable distributions on A_C and B_C force L_sep = Ω(k²) (Beals–Buhrman–Cleve–Mosca–de Wolf and Reichardt). Their existence, (TD), follows from (K) of `CIRCUIT-RUNGS.md` §5.4; at k = N^{1/2+ε} it would give L_sep = Ω(N^{1+2ε}), and it is open, as is the KKN partition LP of the pair. Lemma H′ caps neither. The duality behind the route is that of `CIRCUIT-RUNGS.md` §5.3.
- **Transported bounds.** On the ladder host H_L, L_sep ≥ N²/529,984 for A₅ (PARITY through pins). On the doubled host H_ext of `last-gate/HOST-MAP.md`, L_sep = Ω(N²) whenever b_{g,g′} is unsatisfiable: for A₅ at v* ∉ P1 ∪ P3 with g of order 5 under (NC_5) at v* (open, low confidence), and for the Z₅ twin on hosts with ker_{F₅} M = 0, where L_sep = O(N^{log₂ 10}) also holds. For general curricula, Andreev's function through the universal lemma gives L_sep = Ω(N³/(log² N·log log N)) (Håstad, Tal). None of these uses anything specific to A₅.
- **The twins.** The Z₃ twin has a separator with O(N^{log₂ 6}) leaves on every host and for every unsatisfiable b; the twins with Hom(G, Z_p) ≠ 0 have O(N^{log₂ 2p}) on random b.
- **The odd cycle.** The odd-cycle pair of `lean/LessonSwitch.lean` has no exact cover, and every separator of it satisfies every lesson-switching identity. Yet it has a separator in depth-2 AC⁰ (in Lean, `lean/OddRun.lean`, next entry) and one with at most 2N log₂ N + O(N) leaves (added at refereeing), and it costs at least N. So "no exact cover" and the lesson-switching identities alone give at most O(N log N) for formulas.
- **Circuits.** At least s_sat gates. Gate elimination starts only at block level: no port is essential, and a chain of lesson restrictions has at most N/104 steps for A₅.

**Proved on paper** (refereed: every claim checked step by step, every computation reported re-run with independent code, and the corrections included; the parts listed under Scope are in Lean).
- **Repairs.** (NR_ε) is false; the "calibrated route to N^{1+ε}" and the open problem built on it are withdrawn. The H_ext bound holds for v* ∉ P1 ∪ P3 under (NC_5) at v*, or whenever b_{g,g′} is unsatisfiable, not "conditional on (NC_5)". The best odd-cycle formula is O(N log N), not O(N log² N). Propositions 2.1 and 3.1 are known: the duality of `CIRCUIT-RUNGS.md` §5.3 and the barrier of Høyer–Lee–Špalek. The partition number gives only L_sep ≥ χ(KW). For shrinkage the inequality is proved and "reduces the problem to itself" is a reading; "Andreev is dead for C_b" is a reading about one template. Nechiporuk on the calibrators is a sketch on H_L and a heuristic on H_ext. The calibration test is repaired: per twin and with ω, a nativeness filter that excludes coded projections by fiat, and the odd-cycle condition in a useful form. Gate elimination needs about 104c gates killed per step, not 78c.
- **Arguments added at refereeing.** Lemma N1 and the O(N) bound for Nechiporuk's method; the chain formula for the odd cycle; the identification of Propositions 2.1 and 3.1; the tightness of Proposition 4.1 as a block count; the weighted adversary bound for projections; the joint Nechiporuk variant as the only survivor (open).

**Reading.**
- **Random hosts.** For A₅ C_b only Ω(N) is proved. The classical methods are capped there. Two routes are not capped by Lemma H′, (TD) (ceiling N²) and the KKN LP (ceiling O(N²)); both are open. The calibration test of `last-gate/FORMULA-RUNGS.md` §7, repaired, is heuristic; under it nothing on random hosts is calibrated now.
- **Transported bounds.** Formula lower bounds land on native pairs through literal projections, with nothing specific to A₅. A bound above N³ for an explicit native pair would be a new explicit formula lower bound.

**Scope.**
- **Lean.** Propositions 4.1 and 4.2, the tightness as a block count, the odd-cycle separator, its depth-2 form, the O(N log N) chain formula and the lower bound N (`lean/OddRun.lean`, `lean/DeMorgan.lean`, `lean/OddRunFormula.lean`; the next two entries). The file cites `lean/UniversalPair.lean` (the universal lemma) and `lean/LessonSwitch.lean` (lesson switching and the odd cycle). It does not use the original Theorem A of `CIRCUIT-RUNGS.md` §5.5, which is false.
- **Checks.** Referee checks with independent code: the odd cycle for N = 3, …, 21 on all inputs (the original formula and the chain formula both equal OddRun) and leaf counts up to N = 4,097; Proposition 4.2 and Lemma N1 by full enumeration on Z₃ and S₃ instances with MinDel = 2 (up to 2,834,491 lived states), with sharpness at |T| = MinDel; Propositions 2.3 and 3.1 on toy codes. They detect reasoning errors; they do not replace the proofs. The scripts are in the working notes, not in the repository.
- **Literature.** Recalled, or read in abstracts (KKN; Tal's form of the cubic bound, in a search snippet); BIVW as read for `CIRCUIT-RUNGS.md`.
- **The class.** De Morgan formula size is a weak measure at the polynomial scale: the best explicit lower bounds are cubic, and superpolynomial ones are open. Nothing here is a lower bound against a strong class, and none of this bears on P versus NP directly.

## The odd cycle in Lean: the packing unions are the states with no odd run, separated in depth-2 AC⁰ with (2k+1)³ + 2 entries (Lean, `lean/OddRun.lean`)

The separator and its depth-2 form are refereed, with an independent second proof checked exhaustively for N ≤ 21 (`last-gate/FORMULA-RUNGS.md` §6; previous entry). They are formalised here on the odd cycle of `lean/LessonSwitch.lean`: ports Fin(2k+1), lessons the edges {i, i+1}. A state w has an *odd run* if w is the full state, or if some maximal cyclic run of ports on has odd length: a port i off, the ℓ ports i+1, …, i+ℓ on and i+ℓ+1 off, with ℓ odd.

**Claim.** For k ≥ 1, the packing unions of the odd cycle are exactly the states with no odd run, and the complements are the states whose complement has none. So "no odd run" separates the pair. It is not the parity separator of the lesson-switching entry. It is a local test: one OR of ANDs of literals (a DNF), or its dual CNF, computes it. So the pair is separated in AC⁰ of depth 2 with at most (2k+1)³ + 2 entries (exactly 4k³ + 6k² + 4k + 3).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 11,807 declarations, standard axioms only).
- `HasOddRun`, `run_length_add_two_le`, `card_runSet`, `mem_runSet_iff`: the definition means what it says. The two ports that bound a run are distinct, and the run has ℓ distinct ports.
- `not_hasOddRun_of_mem_arrowA`, `mem_arrowA_of_not_hasOddRun`, `mem_arrowA_iff`, `arrowA_eq`, `mem_arrowB_iff`, `hasOddRun_of_mem_arrowB`: the characterisation.
  - A packing union with a run is a packing union of the residual curriculum of the two bounding ports. The GF(2) indicator of the run vanishes on it, so the run is even.
  - Conversely, if w has no odd run, the edges {p, p+1} with p ∈ w and an even number of ports on just before p are pairwise disjoint and cover w.
- `oddRun_isSeparator`, `oddRun_isBoolSeparator`, `no_exactCover`: the separator, in set and Boolean form; the odd cycle has no exact cover.
- `hasOddRun_even_card`, `oddRun_ne_parity`: it is not the parity separator. On the 5-cycle, {0, 2} has an odd run and even size; it lies in neither A_C nor B_C.
- `oddRunBits_bitsOf`, `evenRunsBits_eq`, `oddRunBits_hasAC`, `evenRunsBits_hasAC`, `evenRunsBits_separates`, `oddRunBits_separates`, `evenRunsBits_isBoolSeparator`: the DNF and the dual CNF on port bits. Both are `HasAC ∅ _ ((2k+1)³ + 2) 2`. The CNF separates the pair in the orientation of `SeparatesStates`, the DNF in the reverse one.
- `hasAC_any`, `hasAC_term`, `hasAC_clause`, `hasAC_dnf`, `hasAC_cnf`: a DNF or CNF with t terms of at most m literals has at most t(m+1) + 1 entries and depth 2.

**Reading.** The odd-cycle pair has no exact cover and satisfies every lesson-switching identity. Parity separates it, but overstates its cost: parity is not in AC⁰ (Håstad), while the pair is separated in depth 2 by a local test. So an argument that uses only these properties gives no lower bound above (2k+1)³ + 2 entries for the programs of `lean/ACCircuit.lean`, at any depth ≥ 2 and with any gates. A lower bound for the native family must use structure the odd cycle lacks; the A₅ instance curriculum is meant to provide it.

**Scope.** Not in Lean:
- the De Morgan formula with O(N log N) leaves (N = 2k+1; the chain formula) and the lower bound N: they are in `lean/OddRunFormula.lean` (next entry);
- that parity is not in AC⁰ (`HastadBound` is not used);
- any lower bound for the pair.

## De Morgan formulas in Lean: a separator of an instance curriculum reads an unsatisfiable set of blocks, and the odd cycle costs between N and 2N⌈log₂ N⌉ + 5N leaves (Lean, `lean/DeMorgan.lean`, `lean/OddRunFormula.lean`)

From `last-gate/FORMULA-RUNGS.md` §§1, 2 and 6 (refereed). A De Morgan formula over the ports has literal leaves, constants, binary AND and OR; its size is the number of literal leaves. A separator is 0 on one side of the native pair and 1 on the other, in either orientation (`SeparatesEither`).

**Claim.**
- **Proposition 4.1.** For the instance curriculum of any finite group G and any wiring, a separator reads ports of an unsatisfiable set of constraint blocks. So if every set of at most s constraints is satisfiable, every formula separator has at least s + 1 leaves.
- **Tightness as a block count.** If b is unsatisfiable, some formula separator touches exactly s_sat + 1 blocks.
- **Proposition 4.2.** If a lived state and a complement agree outside blocks(T), then MinDel ≤ |T|. So for |T| < MinDel some separator ignores blocks(T), and with MinDel ≥ 2 no port is read by every separator. The Lean proof needs no |G| ≥ 3.
- **The odd cycle** (N = 2k + 1). The chain formula of `last-gate/FORMULA-RUNGS.md` §6.2 computes the odd-run test with at most 2N⌈log₂ N⌉ + 5N leaves and separates the pair. Every separator depends on every port, so every formula separator has at least N leaves.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,118 declarations, standard axioms only).
- `Formula`, `eval`, `leaves`, `vars`, `eval_congr`, `dependsOn_eval`, `card_vars_le_leaves`, `neg`, `exists_constFree`, `exists_eval_eq`: the model. A formula depends only on the ports it reads, reads at most as many ports as it has leaves, and can be taken without constants.
- `not_satisfiableOn_touched`, `not_satisfiableOn_touched_vars`, `succ_le_card_touched`, `succ_le_leaves`: Proposition 4.1.
- `exists_separator_card_touched`: the tightness.
- `minDel_le_of_agree`, `minDel_le_card_touched_symmDiff`, `exists_separator_disjoint_blocks`, `exists_separator_not_mem`: Proposition 4.2 and the block form of Lemma H′.
- `eval_oddRunF`, `leaves_oddRunF_le`, `leaves_oddRunF_le_clog`, `leaves_oddRunF_le_log`, `oddRunF_separates`, `exists_formula_separator`: the odd-cycle formula, with at most 2N⌈log₂ N⌉ + 5N, or 2N⌊log₂ N⌋ + 7N, leaves.
- `eq_univ_of_separates`, `le_leaves_of_separates`, `formula_cost_bounds`: the lower bound N.

**Scope.** Not in Lean: the circuit form of Proposition 4.1 (at least s_sat gates), since the repository has no fan-in-2 gate count; the constants s_sat ≥ n/3600 and L_sep ≥ N/873,600 on random hosts; the formula size of the junta of the tightness; the sensitivity remarks; the O(N log² N) formula of the first version. The Lean formula starts its chains from the empty segment and does not propagate constants, so its leaf counts are above those of the paper's chain formula (293 against 230 at N = 21); the leading term is the same. Whether the odd cycle costs Θ(N) is open. Nothing here is a lower bound beyond the linear one.

## Theorem A′ in Lean: 51|∂J| ≤ 19n, and two-sided peeling certifies only k = O(n^{0.387}) (Lean, `lean/PeelScale.lean`)

A sharpening of the corrected Theorem A, formalised on top of `lean/PeelCap.lean` (`last-gate/CIRCUIT-RUNGS.md` §5.5). Setting as in the PeelCap entry: 4-regular hosts with injective scopes, a cut J, X := |∂J| − n/3, and τ(θ) the terminals at θ on both sides.

**Claim.**
- **Scale decomposition.** If L_S ≥ θ + ⌈θ/2⌉ − 1, the terminals of scale θ are exactly the terminals at θ that are not terminals at ⌈θ/2⌉ (degrees ≥ 2 for the cover). So τ(θ) ≥ 4X + 3τ(⌈θ/2⌉) when both closing costs are ≥ 3θ − 2.
- **Theorem A′.** min(L_J, L_Jc) ≥ 13 gives 51|∂J| ≤ 19n, that is |∂J| ≤ 19n/51 (the corrected bound was 5n/13). Along θ_i = 2^{i+1} + 1, with M_i = 2·3^{i+1} − 1, min(L_J, L_Jc) ≥ 3·2^{i+1} + 1 gives 3M_i|∂J| ≤ (M_i + 2)n.
- **Peeling.** On a host with n ≥ 1, two-sided peeling past k ≥ 12 forces 51k ≤ n; so k ≤ max(11, ⌊n/51⌋), and Corollary A holds on every such host with n < 612. Past k ≥ 3·2^{i+1} it forces 3kM_i ≤ n (k = 24: n ≥ 3816), and k·3^{⌊log₂(k/3)⌋+1} ≤ n: two-sided peeling certifies only k = O(n^{log 2/log 6}) = O(n^{0.387}). This still allows k = n^{Ω(1)}, which is what Theorem 5.2 needs.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,174 declarations, standard axioms only).
- `scaleTerminals_eq_sdiff`, `card_terminals_eq_add`, `scale_step`, `card_terminals_add_le`: the scale decomposition and the step.
- `terminals_five_bound`, `theoremA_prime`: Theorem A′.
- `multiscale_terminals`, `multiscale_boundary_le`: the multiscale form.
- `fiftyone_mul_le_of_kPeel`, `not_kPeel_twelve`, `le_max_fiftyone_of_kPeel`, `multiscale_peeling`, `le_n_of_kPeel_twelve`, `le_n_of_kPeel_twentyFour`, `kPeel_log_bound`: the peeling bounds.

**Scope.** Not in Lean: Corollary A on hosts with n ≥ 612, hence the range k ≤ 11; Theorems B and C and Corollary B′ (the sharper constants n/51 and 0.1325·n are not refereed; `CIRCUIT-RUNGS.md` keeps the constants of the corrected bound); the asymptotic exponent with real powers (only the explicit form `kPeel_log_bound`). The formalisation found no error in the paper argument; the decomposition holds as an identity under weaker hypotheses than the paper's (L_S ≥ θ + ⌈θ/2⌉ − 1 instead of 3θ − 2).

## Two independent hosts have only constant collisions: the deterministic core in Lean (paper, refereed: `last-gate/TWO-HOST.md`; Lean, `lean/TwoHost.lean`)

The two-host theorem, refereed (`last-gate/TWO-HOST.md`), and its deterministic core, formalised in Lean. It carries out the two-host variant of `last-gate/HOST-MAP.md` §4.7.

**Claim.**
- **Theorem 10** [paper, refereed]. Let G be a finite group and Δ ≥ 7. Take two independent Layers hosts H, H′ (the model of `lean/RegularRandom.lean`), with indices identified block by block. With probability 1 − O(n^{2−Δ}) − e^{−Ω(n)}, the only collisions F_H(z) = F_{H′}(z′) are the constant pairs (h·1, h′·1) with h³ = h′³. So for every v* and every pin pair (g, g′) with g³ ≠ g′³, the pinned two-host system is unsatisfiable; for A₅ this covers g of order 2 or 5 and every g′ ≠ g.
- **Consequence** [paper, refereed]. The two-host doubled host H_ext(H, H′) has an unsatisfiable right-hand side and a Θ(n)-uniform cut, so the AC⁰ bound of Theorem 5.2 holds on its curricula, unconditionally for A₅. It holds for Z₅ too, and for Z₃ with two pins, and H_ext is not 3-uniform: it is not the A₅ rung of `last-gate/CIRCUIT-RUNGS.md` §10.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,295 declarations, standard axioms only). Hosts are wirings W, W′ on one index set, z, z′ assignments, and for arbitrary h, h′ the deviation sets A = {z ≠ h}, A′ = {z′ ≠ h′}.
- Lemma 6: `cube_eq_of_degree` (positional degrees ≤ Δ and Δ(|A| + |A′|) < m force h³ = h′³), `two_mul_card_touched_le` (2|T(A) ∪ T′(A′)| ≤ Δ(|A| + |A′|)), `card_add_card_ne_one`, `mem_dev_union_of_collision` (a pinned variable deviates).
- Corollary 7 and the core of Theorem 10, for every group: `eq_const_of_near`, `not_near_of_pins`; `collisions_eq` (under joint expansion JE(s) and no far collision, the collisions are exactly the constant pairs with h³ = h′³), `no_pinned_collision`, `collisions_eq_layers`.
- Lemma 11 through `Expands3`: `two_le_card_privates`, `peelsRel_of_expands3`, `card_pinned_mul` and `pinnedUniform_of_expands3` (pinned s-wise uniformity for every v* at once), `card_not_pinnedUniform_le` (at most a 64K⁴/(3q) fraction of Layers hosts fail it, K = 2e³d/3).
- Lemma 1 as a factorisation over the layers: `hostMap_layer_eq_iff`, `card_collide_layers`.
- The cube fact: `alternatingGroup_five_eq_of_cube_eq` (for g ∈ A₅ of order 2 or 5, g³ = g′³ forces g = g′).

**Scope.** Not in Lean: joint expansion w.h.p. (Lemma 8), the absence of far collisions w.h.p. (Lemmas 2–3, Propositions 4, 5, 9), the explicit probability bounds, Proposition 12, the regime Δ ≤ 6 and the AC⁰ consequence. `t ≠ 1` in Lemma 6 needs injective scopes in which every variable occurs; without them it is false. Open: Δ = 6 for A₅, the configuration model, and the one-host statement (NC_5′).

## Support obstructions to k-wise uniformity in Lean: binary cores, local deficiency, the sign obstruction (Lean, `lean/CoreDeficiency.lean`)

The binary-core and local-deficiency lemmas, refereed (`last-gate/CIRCUIT-RUNGS.md` §5.5), formalised on top of `lean/KUniform.lean`. `KWise W b S k` is the conclusion of `boundary_kwise_uniform`: every set K of at most k boundary variables of S has fibres of equal size.

**Claim.**
- **Binary cores.** If each constraint of I has exactly one position in K, on a variable private to I, then |Sat_b(I)| = |G|^{|vars(I) \ K|} for every b; if moreover |vars(I) \ K| < |I| (rank ≥ 2), the projection of Sat_b(I) on K is not onto, and any side S ⊇ I with K on its boundary and |I| ≤ k is not k-wise uniform, for every G with |G| ≥ 2 and every b.
- **Local deficiency.** For I ⊆ S, the projection of Sat_b(S) on K ⊆ vars(I) lies in that of Sat_b(I). A stuck I that peels from ∅ with |vars(I)| < |I| + |∂₁I| kills k-wise uniformity at cost |∂₁I|, for every b. A connected core of degree ≤ 2 with a leg peels from ∅, so it has |G|^{|vars(I)| − |I|} solutions.
- **Sign obstruction.** A non-trivial homomorphism from G to a group of exponent 2, with every non-private variable of even degree, fixes the product of the legs: the projection is not onto.
- **Laws.** Every law supported on Sat_b(S) has a K-marginal at total variation ≥ 1 − |Sat_b(I)|/|G|^{|K|} from uniform.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,506 declarations, standard axioms only).
- `BinaryCore.card_solSet`, `BinaryCore.card_solSet_eq`, `BinaryCore.proj_ne_univ`, `BinaryCore.not_kWise`.
- `proj_mono`, `proj_privates_ne_univ`, `not_kWise_of_subset`, `not_kWise_of_stuck`, `kWise_of_peelsRel`.
- `peelsRel_empty_of_connected`, `card_solSet_of_connected`, `three_mul_card_add_card_privates`, `connected_not_kWise`.
- `prod_privates_eq`, `sign_proj_ne_univ`, `sign_not_kWise`.
- `one_sub_card_div_le_tvUnif`, `one_sub_le_tvUnif_marginal`, `proj_eq_univ_of_marginal_uniform`.

**Scope.** Not in Lean: the character formula (Proposition F), the exact rank-1 values (TV = 1/4 for odd cycles, ≥ 2/3 for even ones), Lemma 4′ for general unicyclic sets, and whether such cores occur in 4-regular hosts. The counting statements assume |G| ≥ 2 and Sat_b(S) ≠ ∅ (otherwise `KWise` holds vacuously).

## One constraint across the cut: lesson commutation is the only relation all separators share (Lean, `lean/CutTransition.lean`)

Transition lemmas for the cut map of `lean/PinnedSplit.lean`, in Lean (`last-gate/CIRCUIT-RUNGS.md` §2). Φ_J(y) is the cut state of Corollary 2.2(1); a separator D is false on A_C and true on B_C.

**Claim.**
- **Transition.** For j ∉ J and every assignment z, Φ_{J∪{j}}(z) is Φ_J(z) plus the constraint lesson of j and the variable lessons of the variables j closes, pairwise disjoint; if z satisfies j these are at most 4 disjoint lessons of C_b. Two cut states are nested iff the cuts are nested and the boundary values agree. Disjoint cuts fuse in the same way.
- **Lesson commutation.** For every separator D and every z satisfying j, if z restricted to ∂J lies in U_J, or z restricted to ∂(J ∪ {j}) lies in V_{J∪{j}}, then D(Φ_J) = D(Φ_{J∪{j}}).
- **Freedom.** If b is unsatisfiable, (J, y) ↦ Φ_J(y) is injective and every choice of values on the neutral cut states (in neither A_C nor B_C) is realised by a separator. So a lower-bound argument that uses only properties common to all separators is an argument cut by cut: the joint structure of the interpolants can enter only through circuit size.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,506 declarations, standard axioms only).
- `cutMap_eq_biUnion`, `cutMap_insert`, `disjoint_cutMap_conLesson`, `disjoint_cutMap_closedBy`, `cutMap_subset_cutMap_iff`, `cutMap_union`: normal form, transition, nesting, fusion.
- `block_valid`, `cutMap_insert_sdiff_mem_arrowA_iff`: the lived block.
- `separator_block`, `sep_cutMap_insert`, `sep_cutMap_insert_of_cutU`, `sep_cutMap_insert_of_cutV`: lesson commutation.
- `cutMap_sigma_injective`, `exists_separator_eqOn_neutral`, `exists_separator_cutMap`, `exists_separator_ne`: freedom.

**Scope.** Separators are arbitrary Boolean functions here; nothing is said about circuit size. Further paper statements (a refutation system "one circuit for all cuts", which bounds only the invariant version (Inv), and a density-transport lemma) are in the working notes and not refereed. Numerics from the same notes: on small Z₂, Z₃ and S₃ instances, 63–92% of the pinned cut points are neutral.

## The image bridge: membership in Im F_H is a projection of the native function (Lean, `lean/ImageBridge.lean`)

A construction formalised on top of `lean/SpineProof.lean`, `lean/GadgetCurriculum.lean` and `lean/HostMap.lean` (`last-gate/HOST-MAP.md` §1.10). The input is the one-hot encoding X_{j,h} = [b_j = h] of a right-hand side b ∈ G^m.

**Claim.**
- **Projection.** For every host W and finite group G there is a substitution, which does not depend on b, that sends every incidence bit of the native slice (M, K) = ((2 + 3|G|)m, |G|n + |G|²m) to a constant or to an input bit X_{j,h} (never negated), and every state bit to 1, so that the slice decides b ∈ Im F_H on every one-hot input. The constraint lessons are indexed by (j, u, w′): the third value is forced to (u w′)⁻¹ b_j, and the cell (j, 2, h) reads X_{j, u w′ h}. For A₅ the slice has 182m ports and 60n + 3600m rows.
- **Exact covers depend only on the set of lessons**, not on their order or multiplicities.
- **Spine, image form.** A super-polynomial lower bound for circuits that decide membership in Im F_H on one-hot inputs, for some family of A₅ hosts, refutes NativeInPpoly, so (with ECinNP) it gives NP ⊄ P/poly. Here b varies in the incidence bits and the state is full: this does not give MemLowerBound for a fixed C_b. It is a second entry into ¬NativeInPpoly, parallel to MissingLowerBound.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,576 declarations, standard axioms only).
- `hasExactCover_mono`, `hasExactCover_congr`.
- `rowLabel_valid`, `exists_rowLabel`, `rowBit_oneHot`, `mem_curOf_imgSubst_iff`.
- `nativeFn_imgSubst`, `circuit_transfer`, `exists_image_circuit` (non-vacuity).
- `portCount_eq`, `rowCount_eq`, `slice_le_host` (M + K + 2 ≤ (|G| + 1)(|G| + 2)(n + m + 2)).
- `ImageLowerBound`, `ImageLowerBoundHost`, `spine_image`, `spine_image_host`, `ImageMissingLowerBound`, `spine_image_a5`, `spine_image_ec`, `np_not_in_ppoly_image`.

**Scope.** The circuits are constrained on one-hot inputs only (a promise problem); a one-hot check costs O(|G|²m) gates, not formalised. The lower bounds are hypotheses (definitions of propositions, never postulated) and are open; `ImageMissingLowerBound` implies ¬ InPpoly ExactCoverLang, so the known barriers apply. The bridge transports lower bounds against any circuit class closed under substitution of constants and variables to the native function at the same size; no such lower bound for membership in Im F_H against a strong class is known.

## Degree 1 robustly and degree 2 exactly for F_H: the local lemmas, selection, and the consequences of the bias bound (paper, refereed: `last-gate/HOST-MAP.md` §§3.2′, 3.2″; Lean, `lean/AffineLocal.lean`, `lean/AffineSelect.lean`, `lean/AffineCover.lean`, `lean/DegreeTwoLocal.lean`)

Lemma 3.2′ and its corollary (small bias of F_H(U) against one-hot F_p-characters when Hom(G, Z_p) = 0; refereed) and Theorem 3.2″ (AI_p(2): no non-zero degree-2 annihilator of Im F_H; refereed) are on paper. Their local, combinatorial and deductive steps are in Lean, in four files.

**Claim.**
- **The local lemma (L).** If Hom(G, K) = 0, then h(xyw) + a(x, y) + b(x, w) + c(y, w) is constant only when h is. For a non-constant F_p-valued Z on M points, |Σ ω^Z| ≤ |M − 1 + ω| (M − 2 at p = 2). Hence the bounds ζ_p = |N − 1 + ω|/N and ρ_p = |N³ − 1 + ω|/N³, both < 1, with the instances for A₅ (N = 60) at every prime p.
- **Selection and conditioning.** On a host of maximum degree Δ every constraint is close to at most 3(Δ − 1)(2Δ − 1) others (no simplicity needed). Every set S of constraints contains a pairwise non-close C with ⌈|S|/D_Δ⌉ ≤ |C|, where D_4 = 64. On a simple host, a constraint outside C meets at most one member of C, in at most two variables.
- **The consequences of the bias bound.** Assume every one-hot character is η-fooled by F_H. Then:
  - every one-hot affine system is η-fooled (Lemma 3.2′(d));
  - q systems contained in Im F_H and covering it satisfy 1 ≤ q(|G|^n/|G|^m + η); q systems disjoint from Im F_H and covering its complement satisfy 1 − |G|^n/|G|^m ≤ qη;
  - unions of q systems are (2^q − 1)η-fooled (Corollary 3.2′(ii));
  - |E g(L(F_H z)) − E g(L(y))| ≤ η p^{r/2} for |g| ≤ 1 and r affine forms (Corollary 3.2′(iv)).
- **The local lemmas of AI_p(2).**
  - Under Hom(G, K) = 0, for every abelian group K: ker D₂ = ker D₃ = constants.
  - The anchored form of a function of two variables exists and is unique.
  - D₃⊗D₃ and D₂⊗D₂ are injective on anchored functions.
  - The stuck 4-set carries a non-zero degree-2 annihilator for every non-trivial G and K ≠ 0; under Hom(G, K) = 0 it is not of degree ≤ 1. This holds for A₅ over every F_p.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 12,880 declarations, standard axioms only).
- `lean/AffineLocal.lean`: `local_const`, `local_nonconst`, `norm_sum_le`, `norm_sum_le_two`, `norm_natCast_sub_one_add_lt`, `zeta_bound`, `rho_bound`, `zeta_bound_avg`, `rho_bound_avg`, `card_alternatingGroup_five`, `zeta_bound_alternatingGroup_five`, `rho_bound_alternatingGroup_five`.
- `lean/AffineSelect.lean`: `exists_independent_subset`, `card_closeNbhd_le`, `exists_select`, `exists_select_ceil`, `dDelta_four`, `meet_unique`, `disjoint_vars`, `card_inter_vars_le_two`, `card_inter_biUnion_le_two`, `conditioning`, `maxDeg_card`.
- `lean/AffineCover.lean`: `indicator_system`, `abs_mass_system_sub_le`, `one_sub_le_mul_of_cover`, `mass_iUnion_le_of_null`, `abs_mass_iUnion_sub_le`, `system_inter_system`, `one_le_mul_of_host_cover`, `le_card_of_host_cover`, `one_sub_le_mul_of_host_cover_compl`, `abs_mass_host_iUnion_sub_le`, `fourier_inversion`, `sum_norm_fourier_sq`, `norm_E_comp_sub_le_sqrt`, `abs_host_comp_sub_le`. Non-vacuity: `charFooled_two`, `exists_host_cover`.
- `lean/DegreeTwoLocal.lean`: `D3D3_eq`, `const_of_D2`, `const_of_D3`, `existsUnique_decomp`, `sep_of_D3D3`, `D3D3_eq_zero_iff`, `anchored_eq_zero_of_D3D3`, `D3D3_injective`, `sep_of_D2D2`, `anchored_eq_zero_of_D2D2`, `D2D2_injective`, `simple_stuckHost`, `stuck_identity`, `stuckPoly_hostMap`, `stuckPoly_ne_zero`, `stuckPoly_not_degOne`, `exists_stuck_annihilator`, `alternatingGroup_five_noHom`, `stuck_alternatingGroup_five_zmod`.

**Scope.**
- **What stays on paper.** The bias bound itself is a hypothesis in `AffineCover` (`CharFooled`), never postulated. Proving it would need Lemma 2.1 (step (a)) and the factorisation of the conditional expectation in step (b); these are not formalised, and neither are the constants for A₅ (ρ₂ ≤ 0.98687, …). For AI_p(2), the host-level argument is on paper: the components of Q∘F_H, the competing configurations, the exceptional set E and the residue step. Random hosts and the numerical checks are on paper as well.
- **What the results say.** All of this uses only Hom(G, F_p) = 0, so it holds for Z₃ at p = 2 as well: it does not distinguish A₅ from an abelian group. It gives zero-error and small-bias statements at degrees 1 and 2. It says nothing on AC⁰[p], which would need R-AI_p at polylogarithmic degree, nor on P/poly.

## Degree 2 robustly for F_H: the pair-unit lemma, the class lemma and the locality lemma (paper, refereed: `last-gate/HOST-MAP.md` §3.2‴; Lean, `lean/MatchingLocal.lean`, `lean/BergeLocal.lean`)

Lemma 3.2‴ is the local input of the robust degree-2 results of §3.2‴: F_H(U) fools degree-2 systems on a matching and degree-2 characters of bounded interaction degree when Hom(G, Z_p) = 0. The arguments are refereed; (G) was added at refereeing. The lemma is in Lean in full, in two files.

**Claim.**
- **(P), the pair-unit lemma.** Assume Hom(G, K) = 0. Φ(λbμcν, d) + U(b, c) + V(b, d) + W(c, d) is constant for some U, V, W iff Φ is separable. Hence, for anchored h ≠ 0, h(λbμcν, ρdσ) + U + V + W is never constant, and |Σ ω^Z| ≤ |N³ − 1 + ω|, in particular over A₅.
- **(K), the class lemma.** The shifts T_{α,β}h(s, t) = h(s, αtβ) form an action of G^op × G. For anchored h ≠ 0, the shifts in Λ that make X₀ + T h separable form either the empty set or a coset of S ∩ Λ, where S is the stabiliser of the class of h modulo separable functions. S ∩ Λ is a proper subgroup of Λ for every Λ ⊇ G×1 or Λ ⊇ 1×G. So the density is ≤ 1/2, and ≤ 1/5 for A₅ in the three cases G×1, 1×G and G×G: every proper subgroup of a finite simple group of order > 24 has index ≥ 5.
- **(G), locality.** Let j lie on no Berge cycle of length ≤ 3 and d ∉ vars(j). Then all constraints through d meet j in one variable w. F = (vars(j) ∖ {w}) ∪ {d} has three elements, vars(ℓ) ∩ F = {d} for every ℓ ∋ d, and every constraint other than j reads at most one variable of F.
  - Examples show that neither the 2-cycle nor the 3-cycle half of the hypothesis can be dropped.
  - A selection count: if every variable lies in at most K of the sets F, at most 9ΔK units conflict with a given one, and a pairwise conflict-free subfamily of proportion 1/(9ΔK + 1) exists.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,053 declarations, standard axioms only).
- `lean/MatchingLocal.lean`: `const_of_pexider`, `pairUnit_iff`, `anchored_sep_eq_zero`, `pairUnit_nonconst`, `bias_bound`, `bias_bound_alternatingGroup_five`, `T_T`, `sepSet_eq_coset`, `sepSet_eq_empty_or`, `not_leftSub_le_stab`, `not_rightSub_le_stab`, `stab_inf_lt`, `two_mul_ncard_sepSet_le`, `two_mul_ncard_left_le`, `two_mul_ncard_right_le`, `two_mul_ncard_top_le`, `five_le_index`, `five_le_index_alternatingGroup_five`, `five_mul_ncard_sepSet_le`, `five_mul_ncard_left_le`, `five_mul_ncard_right_le`, `five_mul_ncard_top_le`.
- `lean/BergeLocal.lean`: `card_inter_le_one`, `exists_anchor`, `inter_triple_of_mem`, `card_inter_triple_le_one`, `card_triple`, `exists_triple`, `exists_triple_of_simple`, `card_readers_le_three`, `card_conflict_le`, `exists_select_units`, `exists_select_triples`, `treeHost_nonvacuous`, `twoCycleHost_sharp`, `triangleHost_sharp`.

**Scope.**
- **What stays on paper.** The host-level arguments: the conditioning and factorisation steps of Propositions 3.2‴A and 3.2‴C, the independence of the random sources, random hosts, Lemma 3.2‴R (cut rank), Proposition 3.2‴T and the computations.
- **The selection constant.** In the paper each F_σ lies in the variables of the outputs of σ, and units have disjoint outputs, so K ≤ Δ. That gives at most 9Δ² conflicts, within the 18Δ² used there.
- **What the results say.** Only Hom(G, Z_p) = 0 is used, so all of it holds for Z₃ at p = 2. It says nothing on AC⁰[p] or P/poly.

## Degree 2 for A₅, numerically: no distinguisher beyond small stuck sets (checked, two separate implementations: `last-gate/HOST-MAP.md` §3.2‴)

**Claim.** On random 4-regular hosts with G = A₅ (p = 2, 3, 5), every degree-2 distinguisher found is supported on a small stuck set (outputs with no private variable), and its effect vanishes quickly as n grows. Nothing global is seen.

**Checks.**
- **Exact.** A test on at most k_H outputs has advantage 0 (Lemma 2.1). For a stuck set T of t outputs whose variables have degree 2 in T, χ²(y_T, U) = Σ_{ρ ≠ 1} d_ρ^{2L−t}, with L the number of closed loops of T (dimensions 3, 3, 4, 5 for A₅), checked exhaustively for S₃, A₄ and A₅; √χ² bounds every test supported on T.
- **Finite size.** The competing stuck 4-set of Theorem 3.2″, planted, gives a degree-2 test of advantage 0.996 (p = 2) and 0.743 (p = 3). Natural hosts with a stuck set of four constraints give 0.084 (n = 24) and 0.22 (n = 30); such hosts are about 75/n² of all hosts (8.5 % at n = 30, 1.5 % at n = 60).
- **Decay.** Median minimal stuck-set size 6.5, 11, 18 and median √χ² bound 0.055, 3.4·10⁻³, 1.25·10⁻⁴ at n = 30, 60, 120; no stuck set of at most 23 outputs at n = 180 and 240.
- **Global tests.** Random, host-structured and optimised families (train/test split), logistic regression and exact kernels of degree-2 feature spaces (up to 18,468 features, n ≤ 480 at p = 2): nothing beyond noise for A₅; borderline excesses vanished on fresh, larger samples. The controls are found: Z₃ over F₃ (degree 1) and S₃ over F₂ (sign), advantage 1 at every n.
- **Z₃ at p = 2** behaves like A₅: targeted tests from minimal dual codewords decay like 0.911^w, 0.59 at n = 30 and about 0.03 at n = 120.

**Scope.** The χ² bounds cover only tests supported on one stuck set; random families are blind by construction (E|adv|² = CP(F_H(U)) − |G|^{−m} for random unary tables), so the absence of a global distinguisher is not a proof. Minimal stuck sets are not certified for n ≥ 90. Consistent with Theorem 3.2″ and Propositions 3.2‴A and 3.2‴C; unbounded interaction degree stays open.

## Solvable twins: membership in Im F_H is in P for S₃ and D₅ on random hosts (paper, refereed: `last-gate/HOST-MAP.md` §1.11; checked; Lean, `lean/DihedralTwin.lean`)

**Claim.** For a solvable G, membership in Im F_H can be decided one abelian layer of a chief series at a time; each layer is a linear system over F_p, twisted by the layers above, and the number of branches is the product of the sizes of the intermediate solution sets.
- **S₃ and D₅.** With z_v = c^{t_v} τ^{s_v}, z_a z_b z_c = c^{t_a + (−1)^{s_a} t_b + (−1)^{s_a+s_b} t_c} τ^{s_a+s_b+s_c}. So y ∈ Im F_H iff some s has Ms = σ over F₂ (M the incidence matrix) and the twisted system M_s t = θ is solvable over F₃ (over F₅ for D₅). If ker_{F₂} M = 0, s is unique and two Gaussian eliminations decide membership. Full F₂-rank holds w.h.p. for Δ ≥ 4 (HOST-MAP §1.13), so Im F_H ∈ P w.h.p. for S₃ and D₅.
- **A₄ and S₄.** A₄ has 3 branches, since dim ker_{F₃} M = 1 w.h.p. (HOST-MAP §1.13), so Im F_H ∈ P w.h.p. for A₄ too. For S₄, max_s dim ker_{F₃} M_s = 1 exhaustively up to n = 21, so at most 3 branches, although the s with a non-trivial kernel are exponentially many (those supported on the position-free variables). Bounded twisted kernels w.h.p. are a conjecture.
- **The solvable twin test.** On random hosts a proof that Im F_H is hard for P/poly must fail for S₃, D₅ and A₄; at AC⁰[p] they are hard (HOST-MAP §3.3″). It cannot rest only on Hom(G, F_p) = 0 at a fixed p, on non-commutativity, or on Z(G) = 1: it must use non-solvability. Conversely, pseudorandomness statements (FOOL, R-AI_p at every p, discrepancy) need G perfect.

**Checks.** The layer algorithm against brute force over every y ∈ G^m, with the fibre sizes: S₃ at n = 6 and 9 (Δ = 4, up to 6^{12} inputs per host), D₅ at n = 6 on four hosts; no disagreement. S₄ kernels exhaustively over s at n = 12, 15, 21 (Δ = 4, 5).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,188 declarations, standard axioms only). `lean/DihedralTwin.lean`, over `DihedralGroup k` for every k (S₃ = D₃, D₅) and every host, with no simplicity or regularity hypothesis:
- Two-layer multiplication: `sgn_mul`, `idx_mul`, `sgn_mul_mul`, `idx_mul_mul`, `eq_iff_sgn_idx`, `eps_add`, `eps_mul_self`.
- Layer formulas: `sgn_hostMap`, `idx_hostMap`, `twistForm_apply`, `twistMatrix_mulVec`, `hostMap_mk`.
- The image: `mem_range_iff` (a sign system over F₂, then a twisted system over ZMod k at that sign vector), `mem_range_iff_mulVec` (matrix form M s = sgn ∘ y, M_s t = idx ∘ y).
- No branching: `sign_unique`, `sgn_eq_of_hostMap_eq`, `mem_range_iff_of_ker` (if ker_{F₂} M = 0, membership iff the twisted system at the unique sign vector is solvable), `ker_incidence_iff`.
- Instances and encodings: `mem_range_iff_S3`, `mem_range_iff_D5`; Mathlib writes g = τ^s c^t (rows ε(s_b + s_c), ε(s_c), 1), and `mk_zero_mul_r`, `r_mul_mk_zero`, `idxMirror_mul_mul`, `idxMirror_hostMap` give the encoding g = c^t τ^s with the rows 1, ε(s_a), ε(s_a + s_b) of the paper.
- Check on D₃ by `decide`: `notMem_range_hostCube_r_one`, `mem_range_hostCube_sr_one`, and `notMem_range_hostCube_r_one_of_layers` from the layers.

**Corrections made with it.** The claw dimensions of HOST-MAP §3.2‴ are |G| − 1 at aligned positions and |G^{ab}| − 1 at the seven other pairs (59 and 0 for A₅, 5 and 1 for S₃); and R-AI_p fails for S₃ over F₂ at degree 2, not 1 (the linear annihilator vanishes with probability exactly 1/2 under U, which meets the threshold).

**Scope.** Full F₂-rank on random hosts, the running time, A₄, S₄ and the twin test are not in Lean. Full F₂- and F₃-rank are proved w.h.p. (HOST-MAP §1.13), so S₃, D₅ and A₄ are unconditional on random hosts; S₄ and deeper solvable groups are conditional on bounded twisted kernels. On designed hosts S₃ is NP-complete (next entry): the twins are easy because of properties of random hosts.

## Designed hosts and magnification: `ImageMissingLowerBound` ⟺ NP ⊄ P/poly, and Theorem M1 (paper, refereed in part: `last-gate/HOST-MAP.md` §1.12)

**Claim.**
- **NP-completeness on designed hosts** [paper, refereed; sketch for Cook–Levin]. For every non-abelian G with Z(G) = 1, 3-SAT reduces by a projection to membership in Im F_{H_n} for 3-uniform hosts H_n with O(n³) constraints. The relations xyw = g pp-define constants and the multiplication graph; when G is decomposable, polymorphisms need not be projections (S₃ × S₃), and the gadget is built in an indecomposable factor K₁ = C_G(K₂ × … × K_r) (Krull–Remak–Schmidt). With `np_not_in_ppoly_image` [Lean] and non-uniform Cook–Levin, `ImageMissingLowerBound` ⟺ NP ⊄ P/poly: the Lean target loses nothing, and the difficulty lies in the choice of hosts. The random-host version is not known to reduce to NP ⊄ P/poly.
- **Theorem M1** [paper, refereed]. For κ-ary hosts and Gap_ε (image versus εm-far), if IMG = {(H′, y′) : y′ ∈ Im F_{H′}} has circuits of size ℓ^c, then Gap_ε(H) has circuits of size O((m/n + 1)·ℓ^c), ℓ = Õ(κn/ε) (sampling, an AND of m/n copies, Adleman). So Gap bounds m^{1+γ} for hosts with n = m^δ, for every δ, give NP ⊄ P/poly; the same for formulas (NP ⊄ NC¹), TC⁰ and ACC⁰. It is vacuous in arity 3 (δ ≥ 1/3) and needs κ(δ) → ∞, for instance L three-local layers with m′ = m^{1.4} each, κ = 3^L ≈ δ^{−3.27}; its hypothesis follows from a PRG.
- **Locality** [paper, refereed; the conclusion is a sketch]. With an IMG oracle of fan-in Õ(m^δ), Gap has size m^{1+o(1)}. k-wise uniformity, small bias and the degree arguments (Razborov–Smolensky, CHOPRS Proposition 39) stay valid with such oracles, so none of them can give the weak bound.
- **Largeness** [paper, refereed]. A proof specific to A₅ that fails for Z₃ need not be non-large: usefulness already excludes the twins, at negligible cost in density. The example "no annihilator of block degree ≤ d over F₃" is constructive and large, but it also holds for the S₃ image, which is in P, so it is not useful.
- **Discrepancy** [paper, refereed; checked]. (DISC₂), small rectangle discrepancy for every balanced partition, is false for every G, A₅ included: if B contains every output that meets a set X of variables, π_A(Im F_H) × G^B has measure 1 under F_H(U) and 2^{−Ω(n)} under U (|A| − |V(A)| = 546 at Δ = 4, n = 30 000). (DISC₂′), for a uniformly random partition, is a conjecture; it would give MAJ∘MAJ bounds and is false for every non-perfect twin.
- **If F_H is a PRG** [paper, sketch, refereed]. F∘F∘F on three independent hosts has stretch > 2, GGM gives PRFs, and with subexponential security RR rules out P/poly-natural proofs useful against P/poly. These PRFs have size ≥ N^{1+1/c} ≥ N², so this instantiation does not reach bounds N^{1+γ}, γ < 1.

**Scope.** Not in Lean, except the direction ⇒ (`np_not_in_ppoly_image`) and, for A₅, the explicit
gadget (`lean/ClauseGadget.lean`; entry "Designed A₅ hosts" below). Nothing here proves a lower
bound: M1 relocates the difficulty into a weak bound for hosts of growing arity, and the known
techniques localise below its threshold.

## The slice degree bound: one-hot degree > k_H/2 for Im F_H at every p, the q^{−3d} density bound, and AC⁰[p] reduced to a threshold statement (paper, refereed: `last-gate/HOST-MAP.md` §3.3′; checked; Lean, `lean/SliceDegree.lean`)

**Claim.** Let K ≤ G be cyclic of prime order q ≠ p (for A₅, q = 3 if p ≠ 3 and q = 5 if p = 3), C = Im_{F_q} M the twin code (M the incidence matrix), α(P) = Pr_{U(C)}[P ≠ 0] and β(P) = Pr_{U(K^m)}[P ≠ 0].
- **Slice degree bound.** C has dual distance > k_H, so over F_p a function of one-hot degree ≤ k_H/2 that vanishes on C vanishes on K^m (the threshold 2d < d(C^⊥) is exact; this is the proof of Rao's bound for orthogonal arrays). An annihilator of Im F_H of degree ≤ k_H/2 therefore vanishes on (gKg⁻¹)^m for every g. For A₅ a propagation set of 0.11n variables exists w.h.p. (density evolution for the (4,3)-regular ensemble, critical marking density 0.0958), so |Im F_H ∩ K^m|/q^m ≤ e^{−0.0367n} (q = 3) or e^{−0.2631n} (q = 5), and deg(1_{Im F_H}) ≥ ⌊k_H/2⌋ + 1 at every p.
- **Non-abelian slices.** The same holds on L^m for every subgroup L with p ∤ |L|; L = G with p ∤ |G| reproves Theorem 3.3(b) of HOST-MAP with a better degree.
- **Randomised corollary and density.** A distribution over polynomials of degree ≤ k_H/2 that never errs on C accepts all of K^m. If 2d ≤ k_H and β(P) > 0, then α(P) ≥ q^{−3d}, optimal up to the constant 3.
- **(THR)** [open]: every P of degree ≤ (log n)^a with β(P) ≥ 1/2 has α(P) ≥ n^{−B_a}. (THR) implies Im F_H ∉ AC⁰[p] for A₅ at every p (Razborov–Smolensky with pointwise error, then Markov; the last gate plays no role); this is now proved without (THR), by coset projection (HOST-MAP §3.3″). It holds up to degree O(log n) by the density bound.
- **Twin test.** The theorem holds for S₃, D₅ and A₄, whose membership is in P: it uses a subgroup of order prime to p and the count, not non-solvability.

**Checks.** Restriction injectivity against d(C^⊥) > 2d by exact rank (abelian and non-abelian slices, controls with p | |L|); the recursion to 60 digits; the marking process at n = 3·10³ to 3·10⁵ (sets of about 0.097n); the extra words of Im F_H ∩ K^m on 260 hosts at n = 9; the degree-1 polynomials exhaustively (min α = 8/27 or 1/3 when β > 0).

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,284 declarations, standard axioms only). `lean/SliceDegree.lean`, for every group G, every host with injective scopes and every k such that each nonempty set of at most k constraints has a private variable; M is the incidence matrix, C = Im M ≤ (ZMod q)^m, and ι : ZMod q → G is a homomorphism:
- Dual distance (any semiring): `eq_zero_of_vecMul_eq_zero`, `eq_zero_of_vecMul_incidence`, and `lt_card_supp_of_orthogonal` (every nonzero a orthogonal to C has |supp a| > k). At a private variable v of supp λ, (λM)_v = λ_j exactly, so no hypothesis on zero divisors is needed.
- Restriction injectivity: `chr_injective`, `linearIndependent_chr`, `span_chr_eq_top`, `juntaDeg_le_fourierDeg` (one-hot degree ≤ d implies Fourier degree ≤ d), `eq_zero_of_mem_fourierDeg` and `eq_zero_of_mem_juntaDeg` (on a subgroup of dual distance > 2d, a function of degree ≤ d vanishing on it is zero), over every field with a primitive q-th root of unity.
- Transfer to the slice: `hostMap_comp_hom` (F_H(ι ∘ z) = ι ∘ Mz), `image_range_incR_subset` (ι(C) ⊆ Im F_H).
- The slice degree bound: `eq_zero_on_slice` (if 2d ≤ k, every Q : G^m → F of one-hot degree ≤ d vanishing on Im F_H vanishes on the slice ι(ZMod q)^m) and `ne_indicator_range` (so the indicator of Im F_H has one-hot degree > d as soon as one slice point lies outside Im F_H).
- The count: `ncard_slice_range_le` (if every variable is reached by propagation from R, at most |G|^{|R|} q^{n−|R|} slice points lie in Im F_H) and `ne_indicator_range_of_card` (for injective ι, |G|^{|R|} q^{n−|R|} < q^m gives one-hot degree > d).
- Density: `card_pow_le_ncard_mul` (over every field and finite alphabet X, a nonzero f of one-hot degree ≤ D has |X|^n ≤ |{f ≠ 0}| · |X|^D), `comp_mulVec_mem_juntaDeg` (P ∘ M has degree ≤ 3d) and `card_pow_le_ncard_comp_mulVec` (under the hypotheses of the slice bound, a nonzero P of degree ≤ d has P ∘ M ≠ 0 on a fraction ≥ q^{−3d} of (ZMod q)^n).

**Scope.** In Lean the private-variable and propagation hypotheses are assumptions; k_H ≥ n/3600 w.h.p. (HOST-MAP §2.2) and the propagation set are on paper. The exactness of the threshold, the non-abelian slices and the reduction to (THR) are on paper.

## MOD_q projects into Im F_H: the AC⁰[p] rung for membership, given the host properties (Lean, `lean/ImageRung.lean`)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,411 declarations, standard axioms only). `lean/ImageRung.lean`, for every finite group G, every homomorphism ι : ZMod q → G and every host; C = Im M ≤ (ZMod q)^m is the twin code and e_j the j-th unit vector:
- One-hot encoding: `oneHot`, the image pair `imgA`, `imgB`, and `separatesStates_iff` (separating the pair is deciding membership in Im F_H on one-hot inputs).
- The linear core: under (Proj_N) (e_j ∉ C, N vectors a^σ ∈ e_j + C with pairwise disjoint supports), v(x) = Σ_{σ : x_σ} a^σ satisfies v(x) + c ∈ C iff q divides the number of ones of x, for every c ∈ C (`selSum_add_mem_iff`, `nsmul_mem_iff`).
- Transfer to G: ι(C) ⊆ Im F_H (`lift_mem_range`); under (Rig) (for every b ≠ 0, fewer than a fraction 2^{−N} of the c ∈ C have ι(b e_j + c) ∈ Im F_H), a first-moment count gives a shift w with ι(v(x) + Mw) ∈ Im F_H iff q divides the number of ones (`exists_forall_not_of_card`, `exists_point_not_mem`).
- The projection: x ↦ oneHot(ι(v(x) + Mw)) is a literal projection (`isLitProj_point`), so MOD_q projects into the image pair (`exists_modProjects`; `modProjects_linear` for G = ZMod q without (Rig)).
- The rungs: under `SmolenskyBound`, for primes p ≠ q and every depth h, every depth-h AC⁰[p] program deciding membership in Im F_H has s entries with exp(N^ε) ≤ (q − 1)s + 1 (`rung_AC0p`, `rung_AC0p_linear`); under `HastadBound`, the AC⁰ version for q = 2 (`rung_AC0`, `rung_AC0_linear`).
- Trees: a ternary tree of depth d + 1 at the constraint j (`TernaryTree`) gives the vectors a^σ = e_j + M z^σ, supported exactly on the leaf constraints of σ and pairwise disjoint (`vec_ne_zero_iff`, `vec_disjoint`), hence (Proj_N) with N = 3·2^d once e_j ∉ C (`TernaryTree.isProj`); the rungs on such hosts (`rung_AC0p_tree`, `rung_AC0p_tree_linear`, `rung_AC0_tree_linear`).

**Scope.** The circuit bounds enter as the hypotheses `SmolenskyBound` and `HastadBound`. The host properties are hypotheses: the tree (a tree-like ball of radius about ½ log₆ n), e_j ∉ C, and (Rig) for G = A₅. Their verification on random hosts, and with it the statement that Im F_H ∉ AC⁰[p] for A₅ at every p on random hosts, is on paper (`last-gate/HOST-MAP.md` §3.3″, refereed; own entry below).

## Inverting F_H in AC⁰[p] computes MOD_q: the inversion rung, given the tree and Proposition P (Lean, `lean/InversionRung.lean`)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,567 declarations, standard axioms only). `lean/InversionRung.lean`, for every finite group G with an injective ι : Multiplicative (ZMod q) → G (an element g of prime order q) and every host:
- **The abstract rung.** A gauge at the constraint j is a finite set of seeds with maps z(s, x) ∈ G^n such that, for every x ∈ {0,1}^N, s ↦ z(s, x) hits every point of G^n equally often, every output i ≠ j depends on at most one bit, and F_H(z(s, x))_j = λ(s) g^{−X(x)} ρ(s). The projected point y_s(x) (output j reset to λ(s)ρ(s)) is in Im F_H when q divides X (`Gauge.point_of_dvd`) and otherwise makes z(s, x) a quasi-collision point (`point_of_not_dvd`, `z_mem_quasiColl`); x ↦ oneHot(y_s(x)) is a literal substitution (`Gauge.exists_litSubst`). Testing an inverter on y_s(x), ORing t copies and fixing the seeds by averaging gives a program of depth ℓ + 4 and size t·testSize + 1 that errs on at most 2^N((1 − β)^t + tθ) inputs (`Gauge.exists_seeds`, `Gauge.hasAC_orTest`), where β is the success of the inverter and θ the density of quasi-collision points at j (`PropositionP`). Under `SmolenskyApprox`, exp(N^ε) ≤ t·testSize + 1 as soon as (1 − β)^t + tθ ≤ 1/(4q) (`rung_inversion_of_gauge`).
- **The gauge on a ternary tree.** The block parameters with the corrected table (λ_c = ρ_b⁻¹ at position 1; `blockParam_gauge`, `gauge_mul`: z_a z_b z_c = λ_a g^{s_a + s_b + s_c} ρ_c), defined by recursion along the tree; the root output is g^{−X} up to the outer parameters (`hostMap_gaugeZ_root`), internal outputs are constant (`hostMap_gaugeZ_internal`), every other output depends on at most one bit (`dependsOnOne_gaugeZ`), and for each x the seeds hit every point of G^n exactly |G| times (`gaugeZ_injective`, `card_gaugeZ`), so a ternary tree of depth d + 1 gives a gauge with N = 3·2^d (`treeGauge`).
- **The rung.** Under `SmolenskyApprox`, for primes p ≠ q and every depth ℓ there are ε > 0 and N₀ such that, on every host with a ternary tree at j with 3·2^d ≥ N₀, every depth-ℓ AC⁰[p] inverter of size s with success β satisfies exp((3·2^d)^ε) ≤ t·testSize(G, m, s) + 1 whenever (1 − β)^t + tθ ≤ 1/(4q) and Proposition P holds at j with density θ (`rung_inversion`).

**Scope.** The circuit bound enters as the hypothesis `SmolenskyApprox`: an AC⁰[p] program that agrees with [X ≡ 0 mod q] except on a fraction ≤ 1/(4q) of the cube has size exp(N^ε) (classical, through polynomial approximation and the cube bound of Lemma 3.3″a). The tree and Proposition P are assumptions; their verification on random hosts (θ ≤ e^{−c₂n/2}) and the asymptotic reading log(S/β) ≥ n^{Ω(1/(ℓ+4))} are on paper (`last-gate/HOST-MAP.md` §§1.13, 3.3″; next entry).

## Im F_H ∉ AC⁰[p], and inverting F_H is AC⁰[p]-hard, for A₅ at every p: coset projections (paper, refereed: `last-gate/HOST-MAP.md` §3.3″; checked; Lean in part, `lean/ImageRung.lean`, `lean/InversionRung.lean`)

**Claim.** On random 3-uniform 4-regular hosts, w.h.p.:
- **The Z_q twins (Theorem 3.3″A).** For G = Z_q and primes p ≠ q, every depth-d AC⁰[p] circuit deciding membership in Im F_H = C has size exp(n^{0.0967/d − o(1)}), also on average over the cosets of C, and every depth-ℓ AC⁰[p] inverter of size S and success β has log(S/β) ≥ n^{0.0967/(ℓ+4) − o(1)}. This includes Z₃ at p = 2, whose AC⁰[2] non-invertibility was open. At p = q the proof fails, as it must (C ∈ AC⁰[q]).
- **A₅, membership (Theorem 3.3″B, R1).** Every depth-d AC⁰[p] circuit deciding membership in Im F_H has size exp(n^{0.0967/d − o(1)}), at every prime p.
- **A₅, inversion (Theorem 3.3″B, R2).** Every depth-ℓ AC⁰[p] circuit of size S that inverts F_H with success β has β ≤ max(e^{−c₂n/3}, S·exp(−n^{0.0967/(ℓ+4) − o(1)})), at every prime p.

**How.**
- **Tree representatives.** Around a constraint j whose ball of radius 2h + 1 is a tree, signed walks give N = 3·2^{h−1} = n^{0.193 − o(1)} vectors a^σ ∈ e_j + C with pairwise disjoint supports; with e_j ∉ C (no coloops, HOST-MAP §1.13), Σ x_σ a^σ ∈ C iff q divides Σx, and every one-hot wire is a literal. Smolensky's lemma on the cube (with ω^{Σx}) then bounds circuits, worst case and on average over the cosets.
- **Coset rigidity.** If N_G(K)/K has no element of order 3 (condition (N), true in A₅ for K of order 2, 3, 5), then w.h.p. #{z ∉ K^n : F_H(z) ∈ K^m} ≤ q^n e^{−cn/2}, c = 8.05·10⁻⁵, by an entropy first moment (Ψ ≤ ln q, equality only on cosets hK with h ∈ N(K), Pinsker and Fano). A union bound over the 2^N inputs then fixes a shift w with g^{Σx_σa^σ + Mw} ∈ Im F_H iff q divides Σx: MOD_q is a literal projection of membership.
- **The gauge.** For inversion, z_v = λ_v g^{s_v(x)} ρ_v on the tree, with ρ_aλ_b = ρ_bλ_c = e solved from the top, keeps z exactly uniform for every x while the root output becomes λ g^{−Σx} ρ. Changing it to λ g^r ρ is invisible unless z has a quasi-collision partner, which happens with probability ≤ e^{−c₂n/2} (Proposition P, HOST-MAP §1.13). An OR of copies of the verification test and Smolensky's lemma conclude.

**Proved on paper** (refereed).
- **Repairs.** The gauge omitted λ_c = ρ_b⁻¹ at position 1, without which the block depends on x. The pair rigidity used by R2 was only sketched (a free block, the diagonal Δ ≤ G² of non-prime order, a factor (m + 1)^{|𝒢|} of degree 7.8·10⁸): it was completed in the refereeing as Proposition P, with N_{G²}(Δ) = Δ·(1 × Z(G)) and |Δ ∩ u⁻¹Δu| = |C_G(ab⁻¹)|, and is not re-refereed. Constants: the tree lemma is 21.6·36^h/n, not 20·36^h/n; ρ₃ = 0.0618.
- **Scope of the hypotheses.** R1 holds for every G with an element of prime order q ≠ p satisfying (N): S₃, D₅ and A₄ at every p, although their membership is in P. R2 needs neither (N) nor coset rigidity, only an element of prime order q ≠ p and no element of order 3 in Z(G) (for instance Z₇ ⋊ Z₃ at p = 3). (N) is needed for rigidity: Z₉ with q = 3 has q^n spurious solutions.

**Checks.** The construction and the projection of MOD_q for Z_q at n = 600–1200, with no error; the gauge for A₅ at n = 3000 and 15,000 and for S₃ (uniformity, unique preimages, the root formula), S₃ end to end at n = 900 (288 of 288); Smolensky's lemma by exact rank over F₃, F₇, F₁₁, F₁₃ and GF(4); the constrained maximum of the entropy functional; the constants.

**Proved in Lean** (`lean/ImageRung.lean` and `lean/InversionRung.lean`, the two previous entries): the linear core, the first-moment choice of the shift, the literal projection and the rungs under `SmolenskyBound` and `HastadBound`, with the tree construction; R2 given the tree, Proposition P and `SmolenskyApprox`; the host properties and Proposition P on random hosts are on paper.

**Scope.** Neither (R-AI_p) nor the threshold statement (THR) is used. Nothing here is specific to A₅: the twins S₃, D₅ and A₄ are covered at every p, and the argument fails only for Z_p at p, where membership is in AC⁰[p]. No AC⁰[p] bound for inverting Goldreich-type local functions was found in the literature; the gauge is Kilian's randomisation in substance. The constants are asymptotic (empty below n ≈ 10⁸–10¹⁰), and AC⁰[p] is a weak class.

## Word programs project into Im F_H, given the tree, rigidity off its region and killers: the word rung (Lean, `lean/WordRung.lean`)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 13,749 declarations, standard axioms only). `lean/WordRung.lean`, for every group G, every host and every ternary tree at a constraint j (the `TernaryTree` of `lean/ImageRung.lean`, depth d + 1):
- **The solved equation and the killer.** z₀z₁z₂ = y iff z_r is the proposal at r computed from the two other values, at every position r (`solved_eq`). For g³ = e, a constraint of value h whose two other variables are at g proposes hg, g⁻¹hg⁻¹, gh at the positions 0, 1, 2, and the proposals at two distinct positions agree iff h commutes with g (`proposal_killer`, `proposal_killer_eq_iff`). F_H(h·δ_u) is h on the constraints containing u and e elsewhere (`hostMap_mulSingle`), and F_H(z·g⁻¹) = F_H(z) for g central with g³ = e (`hostMap_mul_central`).
- **Propagation (Lemma P, uniqueness half).** Two points with the same image on the tree constraints that agree off the tree agree on the tree (`eq_of_hostMap_eq`).
- **Word gadgets (Lemma W).** A word program P is split between the roots 0 and 1 and recursively along the tree (U⁻¹ = P·Q at each vertex). The explicit point z^P(x) (e off the tree, the word values on the tree, a killer vector on the subtree of the root 2) has F_H(z^P(x))_j = P(x); every daughter proposes the value of the word of its parent, so the consistency checks hold identically (`hostMap_zP_word`, `proposal_word`); for |P| ≤ 2^{d+1}, every output of y^P(x) (F_H(z^P(x)) with the output j reset to e) is constant or decided by one bit (`dependsOnOne_yP`).
- **Both directions.** P(x) = e gives y^P(x) = F_H(z^P(x)) (`yP_mem_range`). Conversely, under rigidity off the region (`RigidOff`: every z with F_H(z) = e off the region is constant off the tree, with a value g such that g³ = e) and killers for every non-central g with g³ = e (`Kills`: a good candidate, a vertex of the last level at two distinct positions among its child constraints, carries a killer value that does not commute with g), y^P(x) ∈ Im F_H forces P(x) = e: a non-central g meets its killer, a central g is twisted away, and Lemma P gives z·g⁻¹ = z^P(x) (`eval_eq_one_of_mem_range`, `yP_mem_range_iff`). Sufficient conditions for killers: `hasKillers_of_center`, `hasKillers_of_single`, `hasKillers_of_good`.
- **Projection and rungs.** For |P| ≤ 2^{d+1}, x ↦ oneHot(y^P(x)) is a literal projection of ({P = e}, {P ≠ e}) into the image pair (`projectsInto_yP`, `wordProjects`). With P = a^{x₁}⋯a^{x_N}, orderOf a = q and N ≤ 2^{d+1}, MOD_q projects (`modProjects_yP`, `exists_modProjects_word`). Under `SmolenskyBound`, for primes p ≠ q and every depth h there are ε > 0 and t₀ such that, for 2^{d+1} ≥ t₀, every depth-h AC⁰[p] separator of the image pair with s entries has exp((2^{d+1})^ε) ≤ (q − 1)s + 1 (`rung_AC0p_word`); the AC⁰ version under `HastadBound` (`rung_AC0_word`).

**Scope.** The tree, rigidity off its region and the killers are assumptions. `RigidOff` is Theorem R for U the region when the tree is a closed hypertree (Lemma T(a)). Theorem R, Lemma T and the configuration model, the finite check that one h of order 2 or 5 kills every non-trivial g ∈ Ω₃ for A₅, and the NC¹ corollary through the word problem of A₅ are on paper (`last-gate/HOST-MAP.md` §3.3‴; next entry). Compared with `lean/ImageRung.lean`, the rung needs neither (Rig) nor e_j ∉ C, and the existence half of Lemma P is replaced by the explicit solution.

## Word programs in Im F_H: MOD_q and the word problem of A₅ project, so membership is NC¹-hard under projections (paper, refereed: `last-gate/HOST-MAP.md` §3.3‴; checked; Lean in part, `lean/WordRung.lean`)

**Claim (Theorem 3.3‴).** Let G be finite, 0 < ε < 1/2 and R = ⌊(1/2 − ε)·log₆ n⌋. W.h.p. over random 3-uniform 4-regular hosts, simultaneously for every word program P over G of length L ≤ 2^{R−1} = n^{0.193 − O(ε)}, there is an assignment y^P : {0,1}^L → G^m, each output depending on at most one bit, with y^P(x) ∈ Im F_H iff P(x) = e; its one-hot encoding is a projection, computed in polynomial time from H.
- **MOD_q.** Im F_H ∉ AC⁰[p] whenever G is not a p-group (size exp(n^{Ω(1/h)}) at depth h): for A₅ at every p, by a second route that needs no condition on normalisers.
- **NC¹.** The word problem of A₅ projects monotonely, so Im F_H is NC¹-hard under non-uniform projections (Barrington), and polynomial-size ACC⁰ circuits for Im F_{H_n} w.h.p. would give NC¹ ⊆ ACC⁰ non-uniformly.

**How.**
- **Theorem R (uniform rigidity).** W.h.p., for every closed set U of at most n^{1−ε} constraints (each of its vertices has 1 or 4 constraints in U), every solution of F_{H∖U}(z) = e is constant, with value in Ω₃ = {g : g³ = e}; with U = ∅, F_H⁻¹(e) is the 21 constants of Ω₃ for A₅. By an entropy first moment over closed regions (log |Ω_N| ≤ 2m′H(ν)), a mode argument and expansion. The planted solution is rigid too: F_H⁻¹(F_H(z*)) = {z*} for A₅.
- **Tree balls and gadgets.** On a tree ball of depth R − 1 (closed, |B| ≤ n^{1/2}), the solution is propagated from the leaves; words are split recursively between the two lower vertices of each daughter, so the three daughters propose the same value from disjoint copies and the consistency checks hold identically.
- **The killer.** y = h on the four constraints of a vertex seen at two positions is F_H(h·δ_u): transparent when the leaves are e, inconsistent when they are g with h ∉ C(g). For A₅ one h of order 2 or 5 kills every non-trivial g ∈ Ω₃.
- **Limits.** The cut design (Proposition C, the `TernaryTree` of `lean/ImageRung.lean`) is optimal up to a factor 2 among disjoint representatives on a tree ball (Proposition O). Any projection of MOD_q with local solutions must read each bit in Ω(log L) constraints at mutual distance ≤ 4w − 1 (Proposition N): bounded fan-out is impossible, which is the exact form, for Im F_H, of the obstruction of `last-gate/CIRCUIT-RUNGS.md` §§4.1–4.3.

**Proved on paper** (refereed), modulo the convergence of the configuration model to simple hosts, the type bounds, Razborov–Smolensky and Barrington. Repairs: the union bound of Theorem R runs over closed regions of size ≤ n^{1−ε}, with an explicit η_s and the transfer to simple hosts written (factor e³); Proposition N needs L ≥ q + 1 for its distance statement.

**Proved in Lean** (`lean/WordRung.lean`, previous entry): the deterministic core (the killer, word gadgets and both directions of y^P(x) ∈ Im F_H iff P(x) = e, given the tree, rigidity off its region and killers), the MOD_q projection and the AC⁰[p] and AC⁰ rungs; Theorem R and Lemma T on random hosts are on paper.

**Checks.** The killer criterion for six groups; propagation against an exact CSP solver; word gadgets and the MOD₂, MOD₃, MOD₅ cuts; end to end on whole hosts for S₃ and D₅ up to n = 12,000; Theorem R for A₅ by exact enumeration up to n = 60; Barrington programs of depth 2 in a planted ball. A₅ end to end on a whole host is not checked numerically.

**Scope.** Worst-case membership only: nothing transfers to average-case inversion (§3.3″ does that at AC⁰[p]). Non-uniform (the projection depends on H). Nothing about TC⁰ or P/poly; ACC⁰ only conditionally, and calibration (Z₆: Im F_H ∈ AC⁰[6], although no AC⁰[p] contains it) shows that the group structure alone cannot reach ACC⁰. Only the NC¹ corollary uses non-solvability; whether a solvable G can give NC¹-hardness is open. Not in Lean.

## Degree 2 with unbounded interaction degree: F_H(U) fools every degree-2 test when Hom(G, Z_p) = 0 (paper, refereed: `last-gate/HOST-MAP.md` §3.2‴D; checked)

**Claim (Proposition 3.2‴D).** Let G be finite, p prime with Hom(G, Z_p) = 0, and H simple of degree ≤ Δ with k ≤ k_H and (D + 1)|B*_H| ≤ k/2, D = 3(Δ − 1)(2Δ − 1). Then for every one-hot F_p-polynomial Q of degree ≤ 2 in the outputs, with no bound on the interaction degree, |E_z ω^{Q(F_H z)} − E_U ω^Q| ≤ 5·e^{−c_{G,p,Δ}·k}. So FOOL_p(2, exp(−Ω(n))) and (R-AI_p) at degree 2 hold w.h.p. on random hosts, for A₅ at every p, p = 2 included.
- **Lemma D (the spread rank transfers).** On constraints pairwise far in the interaction graph, the operator (1 − E₁)(1 − E₂)(1 − E₃) isolates the pair terms, and since ker D₃ is the constants when Hom(G, Z_p) = 0, the cut rank of Q∘F_H on the blocks is at least that of Q; the cut-rank lemma on the alphabet G³ gives exponential decay.
- **Lemma S (low spread rank is structured).** Otherwise Q is a few products of one-hot linear forms plus a part of bounded interaction degree; for p = 2 the quadratic form lifts to Z/4.
- **Assembly.** The bounded part is handled by Proposition 3.2‴C_q, the form of 3.2‴C with values in Z/q (q = p, or q = 4 for p = 2).

**Proved on paper** (refereed). The case p = 2, left as a sketch, closes: the variant needed is the case q = 4 of 3.2‴C_q, whose five local ingredients are already in Lean for every abelian group of values (`AffineLocal`, `DegreeTwoLocal`, `MatchingLocal`), and Hom(G, Z/4) = 0 iff Hom(G, Z/2) = 0. Repairs: the constant for p = 3 (3.3·10⁻³⁴), local maximality in Lemma S (which makes it algorithmic), and a counting step in the cut-rank lemma. The full write-up of 3.2‴C_q was completed in the refereeing and then proved in a second refereeing, which repaired five imprecisions (the index argument for Λ = 1 × G, three disjointness facts, the conflict count in full, singleton units on the uniform side, a positive part) without changing the statement or the constants.

**Checks.** Lemma D with exact rank identities for Z₃/F₂, S₃/F₃, D₅/F₅ and A₄/F₂, and its failure for Hom ≠ 0; Lemma S on real hosts with exact reconstruction; the Z/4 identities exhaustively; biases exactly on small hosts and by Monte Carlo for A₅.

**Scope.** Only Hom(G, Z_p) = 0 is used: the statement holds for Z₃/F₂ and fails for Z₃/F₃, so degree 2 is not where non-solvability enters. It is the analogue, for the group-product predicate, of Applebaum's Question 4.11 (fooling degree-2 polynomials by local generators); the question itself, for Boolean predicates over F₂, stays open. Degree ≥ 3 is open. The constants bite only beyond n ≈ 10⁴¹ (about 10³⁷–10³⁹ with the tighter count of the paper [`papers/quadratic-tests`](../papers/quadratic-tests/main.pdf), which writes the proof out in full). Not in Lean, except the local facts.

## Kernels over every F_q, membership in proper subgroups in P, the unique planted witness, and search to decision for Im F_H (paper, refereed: `last-gate/HOST-MAP.md` §1.13; checked)

**Claim.** On random 3-uniform 4-regular hosts, G = A₅:
- **Kernels.** W.h.p. (at the rate 1 − Θ(n⁻²), set by pairs of variables sharing their four constraints), ker_{F_q} M = {a·1 : 3a = 0} for every fixed prime q: the constants over F₃, zero over F₂ and F₅. By an exact first moment (H(T) ≤ 2H(π), exponent −H(π)/3), the threshold n/3, and a direct count of small stopping sets that replaces the recalled expansion. Over F₂ and F₅ this is classical for (3, 4)-regular LDPC matrices; over F₃ no reference was found.
- **Membership in proper subgroups is in P.** With the host as advice, the outputs having a witness in a proper subgroup (all of which lie in a maximal S₃, D₅ or A₄) are recognised by layer elimination, exactly and in polynomial time. So Im F_H ∈ P/poly iff Im F_H ∖ E_H ∈ P/poly: a P/poly bound must be about outputs all of whose witnesses generate A₅.
- **The planted witness is unique,** with probability 1 − Θ(n⁻²) over (H, z); off a set of hosts of probability O(n⁻²), the inputs with a collision partner form a fraction ≤ e^{−cn}.
- **Rare quasi-collisions (Proposition P).** If Z(G) has no element of order 3, the inputs having a partner whose image differs in at most one output form a fraction ≤ e^{−c₂n/2} w.h.p. (c₂ = 7.876·10⁻⁵ for A₅, corrected from 8.05·10⁻⁵ and proved in full in [`papers/image-hardness`](../papers/image-hardness/main.pdf)); the same with up to three outputs.
- **Search to decision.** With probability 1 − O(1/n) over H, a membership oracle inverts F_H with success ≥ 1 − 2n·e^{−c₂n/2}, deterministically, with about 6·10³·n queries: each variable with a first and a last position is read by multiplying it by elements of orders 3 and 5 and testing the candidate outputs (wrong candidates differ in 1 to 3 outputs and are rejected by quasi-rigidity), then propagation closes, since no stopping set of size ≤ 0.45n exists.
- **One bit.** For the table b of 30 ones on A₅ given there, the conjugation code b(y s⁻¹hs) has minimum distance 18; a predictor of b(y_j) with small constant error inverts F_H (Viderman's decoding repairs the errors), and an exact membership circuit gives a predictor with error ≤ 59·e^{−c₂n/2}.
- **Consequence at P/poly.** Inversion with success 1 − 2n·e^{−c₂n/2}, or one-bit prediction with error e^{−√n}, is a sufficient target: failing it against polynomial-size circuits on good hosts gives `ImageLowerBoundHost`, hence NP ⊄ P/poly (`np_not_in_ppoly_image` with ECinNP).

**Proved on paper** (refereed). Repairs: the rates (Θ(n⁻²) on the host, exponential on the input), the small stopping sets by a direct count instead of the recalled expansion for linear hosts, the reading at up to three free outputs (density 50/81, a static closure) instead of the submitted density-evolution argument (correct asymptotically, but with a margin of 0.63 % in favourable density over 89 tree rounds), and Viderman's decoding instead of a majority repair, which fails in the worst case. The pair rigidity, the rigidity at up to three outputs, the direct count and the absence of coloops were completed in the refereeing and are not re-refereed.

**Checks.** Kernels by exact elimination on 69 hosts with n up to 6000 and their frequency at small n; collisions against brute force and a SAT solver; the layer algorithm against brute force; the reading with an exact oracle on small hosts (success 0.93–0.985 at n = 12–21); Viderman's repair at n = 10⁵; the recursion of the submitted version certified by directed rounding.

**Scope.** These are reductions and structure, not lower bounds. The search-to-decision reduction does not preserve depth, so it transports nothing at AC⁰ or AC⁰[p]. For the twins S₃ and D₅ the one-bit target is false, as it must be. The converse NP ⊄ P/poly ⇒ hardness on random hosts is open. Not in Lean.

## The word gauge with fixed root masks and the planted bit on A₅, and a wire triangle (Lean, `lean/WordGauge.lean`, `lean/WireTriangle.lean`)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 14029 declarations, standard axioms only). `lean/WordGauge.lean`, for every group G, every host and every ternary tree at a constraint j with its margin (the `TernaryTree` of `lean/ImageRung.lean`, capacity 3·2^d), for words whose letters each read one bit:
- **The cyclic split.** At a tree vertex v in position π, the children in positions π + 1 and π + 2 carry words P, Q with PQ = U_v⁻¹, also for words of length 1, so letters reach the leaves (`eval_gaugeSplit_mul`, `child_eq_gaugeSplit`, `rootVal_rootSplit`).
- **The word gauge (Lemma J).** With the block parameters of the table of §3.3″ R2 and the root row λ_{u₁} = ρ_{u₃} = e: F_H(z)_j = P(x), internal blocks are constant (the cyclic product from the parent is U·P·Q = 1), and every other output is constant or reads one bit (`hostMap_wordZ_root`, `prod_wordMid_internal`, `hostMap_wordZ_internal`, `dependsOnOne_wordZ`, `wordGauge`).
- **Proposition U.** For every x, seeds ↦ z is injective, with image the fibre {z : F_H(z)_j = P(x)}: every point of the fibre has exactly one seed (`zW_injective`, `range_zW`, `card_filter_zW`, `card_filter_zMask`).
- **The planted bit on A₅.** The table b has 30 ones (`card_bitA5`); its zeros are matched to its ones along the A₅-conjugates of α = (0 1 2 3 4), by 30 pairs checked with `decide +kernel` (`matchA5_check`, `exists_matching`); for y ∈ {1, α}, b(g·u·y·u⁻¹) = b(g) ⊕ [y = α] (`bitA5_planted`); with the root word g·u·P(x)·u⁻¹, b(F_H(z)_j) = b(g) ⊕ [P(x) = α], every point of A₅^n is reached by exactly one pair (g, seeds), and every other output reads at most one bit (`bitA5_zPlant_root`, `card_filter_zPlant`, `dependsOnOne_zPlant`).
- **A wire triangle** (`lean/WireTriangle.lean`). P₁a⁻¹Q₁ = P₂a⁻¹Q₂ iff a(P₂⁻¹P₁)a⁻¹ = Q₂Q₁⁻¹, so a completion exists iff P₂⁻¹P₁ and Q₂Q₁⁻¹ are conjugate, and there are |C(P₂⁻¹P₁)| of them (`completion_iff`, `exists_completion_iff`, `card_completion_eq`). In A₅, with x = (0 1)(2 3), y = (0 2)(1 3), u = (1, x, y) and constraints a·u_i·b = U_i, the triangle U = (1, y, x) has 4 solutions on each pair of constraints and none on all three, since no element of A₅ swaps x and y (`card_tri_01`, `card_tri_02`, `card_tri_12`, `card_tri_global`, `not_exists_swap`); the twin U = (1, y, xy) has 4 on each pair and 4 on all three; in S₅ the triangle has 8 on each pair and 4 on all three, all with a odd (`card_triPerm_global`, `sign_of_mem_triPerm_global`).

**Scope.** The deterministic core of Lemma J, Proposition U and the planting of the NC¹-bit lemma (`last-gate/HOST-MAP.md` §3.6; entry below). Tree balls on random hosts, letters in G, Barrington's theorem, the error identity for a predictor and every circuit bound are on paper. The wire triangle is a finite fact, used by nothing on paper.

## The planted inner-product rectangle on A₅, and Lindsey's lemma (Lean, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 14130 declarations, standard axioms only). `lean/PlantedRectangle.lean`, for every group, every host and every ternary tree at j (`TernaryTree`), and `lean/Lindsey.lean`, for every k:
- **The commutator word.** With [s, t] = sts⁻¹t⁻¹, the word ∏_{i<k}[s^{x_i}, t^{y_i}] has 4k letters, each reading one bit of (x, y), and value c^{#{i : x_i = y_i = 1}} with c = [s, t]; for c² = 1 this is c^{⟨x,y⟩ mod 2} (`eval_ipWord`, `prod_comm_eq_pow`, `eval_ipWord_eq`, `length_ipWord`). On A₅, s = (0 1 2), t = (0 1)(2 3) and c = (0 2)(1 3) (`commA5_check`).
- **The involution matching.** The zeros and ones of b are matched along the class of c (the 15 involutions), by 30 pairs checked with `decide +kernel` (`matchTau_check`, `exists_tauMatching`, `bitA5_plantedTau`).
- **The planted rectangle.** With the root word g·u·P·u⁻¹ of `lean/WordGauge.lean`, α replaced by c, for k ≥ 1 and every (x, y): b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩, every point of A₅^n is reached by exactly one pair (g, seeds), and, for 4k ≤ 3·2^d, at fixed (g, seeds) every other output is a function of x alone or of y alone (`bitA5_zRect_root`, `card_filter_zRect`, `dependsOnOne_zRect`, `cut_zRect`, `plantedRectangle`).
- **Lindsey's lemma.** For h(x, y) = (−1)^{⟨x,y⟩} on {0,1}^k: orthogonality (`h_eq_prod`, `h_mul_h`, `sum_h`, `sum_h_mul_h`); (Σ_{x,y} a_x b_y h(x, y))² ≤ 2^k·Σa_x²·Σb_y² over any ordered commutative ring (`sq_sum_le`, `sq_sum_le_real`); (Σ_{S×T} h)² ≤ 2^k|S||T| (`lindsey`), so the normalised discrepancy is ≤ 2^{−k/2} (`lindsey_cube`); and |Σ_{S×T}(−1)^f| ≤ ⌊√(2^{3k})⌋ + 2e when f differs from ⟨x, y⟩ on at most e pairs (`lindsey_robust`).

**Scope.** The planting and the discrepancy bound of the MAJ∘THR lemma and of the tree cut (`last-gate/HOST-MAP.md` §3.6) are in Lean. On paper: the staircase decomposition of threshold gates (MAJ∘THR), Eckart–Young (the rank bound), the averaging over masks that fixes good masks, tree balls on random hosts, the distributional statement for a predictor and the communication lower bound.

## Resolution lower bounds for the erased-bit formula, under expansion (Lean, `lean/BitResolution.lean`; classical in substance, Ben-Sasson–Wigderson)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 14204 declarations, standard axioms only). `lean/BitResolution.lean`, for every finite group G, every host with injective scopes, every bit table taking both values, every constraint j, visible values y and wrong bit β:
- **The formula.** Φ asks for F_H(z)_c = y_c for every c ≠ j and b(F_H(z)_j) = β (the 30 group values left free), over the one-hot variables [z_v = g]. An encoding is admissible if each of its clauses is implied, at the one-hot points, by at most one constraint; the one-hot clauses and the canonical width-3 clauses of each constraint are (`imp_of_mem_phiAx`, `card_le_of_mem_phiAx`).
- **Width.** Under unique-neighbour expansion (s, c) with c > 0 (`DegreeDesign.Expands`: every set I of ≤ s constraints has ≥ c|I| private variables), every resolution refutation of every admissible encoding has a clause of width ≥ c·s/2 (`erased_width_lower_bound`, from the block form `width_lower_bound` of the width argument, with `locallySat_of_expands` and `boundary_card_of_expands`).
- **Size.** With axioms of width ≤ c·s/4 − 1, every refutation has at least exp((c·s/4 − 1)²/(2n|G|)) distinct clauses of width > ⌈c·s/4⌉ − 1 (`erased_size_exp`, `erased_size_lower_bound`); for the one-hot encoding, `phi_width_lower_bound` and `phi_size_lower_bound`.

**Scope.** Expansion is a hypothesis; for random hosts it is the recalled standard statement of `last-gate/DEGREE-INVARIANTS.md` §1.4 (c = 1 − 2δ, s ≥ εn), which gives exp(Ω(n)) there. Not formalised: expansion of random hosts, the CDCL-to-resolution simulation, the completeness of the encoding. The Z₅ twin satisfies the same bound, yet Gaussian elimination solves it: the bound excludes short resolution refutations, not circuits (`last-gate/HOST-MAP.md` §3.6).

## The erased bit b(Y_j): unpredictable at AC⁰, AC⁰[p], MAJ∘THR and THR∘MAJ, up to the NC¹ ceiling (paper, refereed: `last-gate/HOST-MAP.md` §3.6; checked; Lean in part, `lean/WordGauge.lean`, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`)

**Claim.** On random 3-uniform 4-regular hosts, with G = A₅, the table b of §1.13, z uniform and Y = F_H(z), a predictor sees j and the one-hot Y_{−j} and guesses b(Y_j). At a tree-like root of depth d (incidence ball of radius 2d a tree; a fraction 1 − o(1) of the roots, N = 3·2^{d−1} = n^{0.1934 − o(1)}):
- **AC⁰ and product tests.** err ≥ 1/2 − exp(−n^{Ω(1/h)}) against depth-h AC⁰ of size exp(n^{c/h}), by k-wise uniformity (E1). For G perfect, every product of local phases ∏_{i≠j}φ_i(Y_i) has correlation ≤ max(e^{−cn}, 2^{1−k}) with (−1)^{b(Y_j)}, c = 4.65·10⁻⁷κ² for A₅ (Theorem A, through Lemma L∞), so additive summaries of o(n) bits have exponentially small advantage. The Y_i form a free basis when no two constraints share an aligned pair, so no identity of the free group expresses Y_j through the other outputs (over A₅, constant-free words compute Y_j wherever the other outputs generate A₅ and determine Y_j); for non-perfect G the twin criterion gives the exact boundary.
- **AC⁰[p].** Error 1/2 − O(1/√log n) at every p against depth-h AC⁰[p] predictors of size exp(n^{0.0967/h − ε}) (Theorem E2⁺; the constant-error forms κ₂ = 113/450, κ₃ = 3/16 are E2), through the word gauge (Lemma J, Proposition U), Razborov–Smolensky and, at p = 2, Theorem B: |E(−1)^P ω^{|x|}| ≤ 903(d/√n)^{1/2} for F₂-polynomials of degree d. S₃ calibrates the method: its optimum is 1/3, unconditionally, reached by one MOD₂ gate.
- **The NC¹-bit lemma and the ceiling.** Every f with an A₅ program of length ≤ N is planted in the bit: random literal projections π_r and bits c_r give Pr_r[D(π_r(x)) ⊕ c_r ≠ f(x)] = err_j(D) for every x and every predictor D (a statistical, perfectly private randomised encoding). Hence MAJ∘THR (correlation η_k = (2k + 2)2^{−k/2} + 2^{−k} per gate, so exp(n^{0.1934 − o(1)}) gates for error e^{−√n}, through the inner product and Lindsey's lemma) and THR∘MAJ (Forster); TC⁰ predictors with advantage 1/poly, or ACC⁰ predictors with advantage 1/polylog, would put NC¹ in TC⁰/poly or ACC⁰/poly; and Theorem W (worst case from average case). Conversely, with the seeds fixed every target is an A₅ program: no argument of the form "C_j∘π_s errs on β_s" reaches a class containing NC¹.
- **Rank across a cut.** If both sides of (A, B) are peelable (true for a random bisection w.h.p.), the "valid and bit 1" matrix has I(X_A; X_B) ≥ (n/3 − 1)log₂60 − 1 − o(1), so rank ≥ 60^{n/3−1}/2 and D(M) ≥ 1.97n, for every group (deterministic recognition only; for Z₅ the bit has a filling of rank 5). On every cut separating the x- and y-leaf blocks of the tree, a predictor with planted error ε has rank ≥ (1 − 4ε)2^k and discrepancy ≤ 2^{−k/2}, k = n^{0.1934 − o(1)}.
- **Monomials (Theorem M).** An F₂-polynomial in the outputs with error ε has S_{≥t} ≥ 60^t(E_{<t} − ε) monomials touching ≥ t outputs, with E_{<t} ≥ max(θ(b)2^{−t}, (3/8)τ(L − 1, t − 1)) and θ(b) = 1/2 for this table (a property of the table, not of balance); so multiplicative depth ≥ ⌈log₂ L⌉ at error < 2^{−L−1} (Corollary M′), tight for the toy model W_L and with no consequence for P/poly; E_{<2} ≥ 0.383 by letter transfer (Lemma M″).
- **Design constraints.** An explicit host H′, equal to H off O(√n) constraints and with the inner tree of j, has a decoder of size O(√n), depth O(log n) and error ≤ 59·12^{−t} (the wiring theorem). The host H″ keeps the whole tree, links its Θ(n) leaves by an open chain of ratio pairs, has a predictor of size O(n), depth O(log n) and error e^{−Ω(n)}, keeps every cut rectangle, and has Stallings rank m: rank m excludes identities of the free group, not circuits. So no property shared with H′ or H″ makes the bit hard for such circuits, and a proof of (VAL) must use a property of H that fails on H″ and a property of G that fails for Z₂, whose twin has an exact linear decoder. The bit is equally hard on the slice where the references of the left pads are e, up to O(n) gates.

**Proved on paper** (refereed). Repairs: the cyclic split, the margin (radius 2d) and fixed root masks in the gauge; the tree constant 21.6·36^d/n; a uniform last randomiser in Theorem W; the NC¹-bit encoding is statistical, not perfect; peelability in place of concavity and concentration for the rank across a cut; "reduce mod 2", not "remove duplicates", in Theorem M; the open chain of H″ has rank m (the closed circle m − 1). The odd-p step of E2⁺ was found in refereeing and re-derived when p = 2 was refereed. Completed in refereeing, not re-refereed: Lemma L∞ and the explicit constant of Theorem A, the free-basis theorem, the twin criterion, Lemma E. Consequence (d) of the NC¹-bit lemma (AC⁰[2] at 1/2 − n^{−0.0019}) is modulo an AC⁰ amplifier whose proof is only sketched; the tree cut is modulo the gauge of the NC¹-bit lemma. Corollary 3.2′(vi) (1 − 2ε_j ≤ 2^s·η for s AND gates) is classical in substance, and so is the slice normalization, as gauge fixing; Theorem E2-cut bounds AC⁰[2] predictors with a few cut wires.

**Proved in Lean** (`lean/WordGauge.lean`, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`, `lean/BitResolution.lean`, previous entries): the word gauge with fixed root masks, the plantings of the NC¹-bit and inner-product lemmas with exact uniformity, Lindsey's lemma with a robust form, and the resolution bound for the erased-bit formula under expansion. The staircase decomposition, Eckart–Young, the averaging over masks, tree balls on random hosts and every circuit bound are on paper.

**Checks.** κ_q over all 3600 pairs; τ_t by exact second moments; the gauge up to n = 60,000; the NC¹-bit and inner-product constructions end to end (2560 of 2560 readings); the wiring decoder on H′ at n = 1200 and 3000 (500 of 500); H″ on 48 instances, with the Stallings ranks of 24 chains and 24 circles; the free-basis rank on 680 hosts; Lemma L∞ on 21 phases; the constants of Theorem B and of θ(b); the 2-cores of random bisections.

**Scope.** Fixed-root and average-case statements against weak classes, all below the NC¹ ceiling;
nothing here bears on P/poly. Open (`last-gate/HOST-MAP.md` §8): (Corr_{2,3}) at C·d/√n, NA_d,
THR∘THR, (VAL) and its design constraint, (P_rel) ((J1) is now proved under its hypotheses, entry
below), Lemma C, Lemma RO, (W), (D_rand), (D-pel), (D) on all bisections (doubtful) and Lemma O.
Not in Lean, except the parts listed.

## Two worlds, two values and the bit on unique completions (Lean)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). `lean/TwoWorlds.lean` and `lean/UniqueBit.lean`, for every group unless A₅
is named:
- **Two worlds.** At a root j of scope (a, b, c), with a elsewhere only in first position and b only
  in last, the draw z_q (gq at a, qg⁻¹ at b, q elsewhere) with q³ = e has every visible output in
  {e, g, g⁻¹}, independent of q, and the root output gqqg⁻¹q (`hostMap_draw_off`, `visible_draw_eq`,
  `hostMap_draw_root`). Over A₅, q = g = (0 1 2) and q = h = (0 3 1) give one visible tuple with the
  root outputs e and (0 1)(2 3), in both product conventions (`two_completions`,
  `root_word_hA_rev`): every predictor of Y_j from Y_{−j}, of any complexity, errs on one of the two
  draws, with probability ≥ 60^{−n} (`predictor_floor_a5`, `err_prob_ge_a5`). Both root outputs
  have b = 0, so for the bit b(Y_j) the floor needs another pair: q = e and q = (2 3 4) give the
  roots e and (0 4 2) ((1 2 3) in the opposite convention), with bits 0 and 1 in both conventions (paper [`papers/image-hardness`](../papers/image-hardness/main.pdf); checked by
  computer, not in Lean).
- **Two values.** For e₀ ≠ s₀, on the visible tuples for which exactly one of the completions by
  e₀ and by s₀ lies in Im F_H, a membership circuit pinned at e₀ decides which, at the same size
  (`twoValue_of_membership`); so `TwoValueLowerBoundHost` gives `ImageLowerBoundHost`
  (`TwoValueLowerBoundHost.toImageLowerBoundHost`), and `TwoValueMissingLowerBound` refutes
  `NativeInPpoly` (`spine_twoValue_a5`). The promise excludes the two-world tuples
  (`visible_not_mem_promiseSet`).
- **The bit on unique completions.** On the promise Π of a unique honest completion, the OR over
  the g with b(g) = 1 of membership circuits pinned at g computes b of the completion in size
  |G|·s + |G| (`bit_of_membership`); so `BitLowerBoundHost` gives `ImageLowerBoundHost`, with the
  degree shifted by |G| + 1, and by 7 over A₅ (`BitLowerBoundHost.toImageLowerBoundHost`), and
  `BitMissingLowerBound` refutes `NativeInPpoly` (`spine_bit_a5`). Off Π the floor of the two
  worlds holds for every bit that separates the two root outputs (`bit_predictor_floor`,
  `visible_not_mem_uniquePromise`).

**Scope.** The lower bounds are hypotheses, and are open. Both rungs are sufficient for the image
bound and are not known to be equivalent to it on a given family; the existential statements are
equivalent to NP ⊄ P/poly through the designed hosts (`last-gate/HOST-MAP.md` §1.12; entry below).
The floor 60^{−n} is non-zero, not large.

## Designed A₅ hosts: the guarded clause, the reads, the padding and the greedy rule (Lean)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). `lean/ClauseGadget.lean`, `lean/DesignedGadgets.lean` and
`lean/SelfReduction.lean`, for every group unless A₅ is named:
- **Two gadgets in every group.** The lines (p, q, x) = g and (y, p, q) = h hold for some p, q iff
  y = hxg⁻¹; the lines (p, A, q) = g and (p, B, q) = h iff BA⁻¹ is conjugate to hg⁻¹
  (`transLines_iff`, `conjLines_iff`). The seven lines of the guarded clause, with nine
  auxiliaries, are solvable iff (x₁cx₂c)⁻¹kx₃⁻¹ ∈ cl(w)·cl(a) (`guardedClause_iff`).
- **The guarded clause on A₅.** With a = (2 3 4), c = (0 1 2), g₀ = (2 3 4) and g₁ = (0 1)(2 3):
  3A·3A = A₅ and 2A·3A = A₅ ∖ {e} (`inClassProd_zRead`, `inClassProd_gPres_iff`); P(x) = x₁cx₂cx₃
  is injective on {e, a}³ (`clauseProd_inj_a5`); with k = P(x*) and w ∈ {g₀, g₁}, the seven lines
  are solvable iff w = g₀ or x ≠ x* (`guardedClause_a5`, `guardedClause_unit_a5`), and in the
  other product convention with k = x*₃cx*₂cx*₁ (`guardedClause_op`).
- **Domains and constants.** Six lines cut out {e, a} given a variable forced to e, in both
  conventions (`domain_a5`, `domGadget_a5`, `domGadget_op_a5`); a four-line gadget defines the
  centraliser of g in every group (`centGadget_iff`), two of them force e on A₅ (`oneGadget_iff`),
  and constant and equality gadgets follow (`constGadget_iff`, `eqGadget_iff`); a twelve-line
  domain with y = (0 1 2), k = (0 2 3) works in Lean's convention only (`domainGadget_a5`,
  `domainGadget_op_a5`), and with y = (0 3 1 2 4), k = (0 1 2 3 4) in both
  (`domainGadget_uniform`).
- **The host H_N.** The projection of a union of gadgets with disjoint auxiliaries is the
  intersection of their projections (`proj_sysUnion`); the solutions of H_N project onto (X_i)
  exactly as the satisfying assignments of the formula, 0 ↦ e and 1 ↦ a (`hostSys_iff`,
  `hostA5_iff`, `hostA5op_iff`, `textHostA5_iff` for the 8·C(N, 3) + 2N guarded clauses of the
  text), with 7|κ| + 6N + 8 lines and 9|κ| + 8N + 11 variables for |κ| clauses
  (`card_hostLine`, `card_hostVar`).
- **The reads.** For y = (0 1 2) and z ∈ {e, a}, the unique solution x of xyz = e gives
  b(xzy) = [z = a] in Lean's convention (`bitA5_readLetter`), and not in the other
  (`bitA5_readLetter_op`); the direct read (z, e′, e″) and the commutator read with y = (1 2)(3 4)
  read z in both (`bitA5_directRead`, `bitA5_readLetter_yComm`, `bitA5_readLetter_yComm_op`).
- **The padding.** Four copies tied by lines w_kAB = e force the copies of w to agree and keep the
  completions of w (`pad_forces`, `exists_pad_iff`); copies 1–3 of the erased line (x, z, y) carry
  (x, y, z) = e, the restrictions to copy 0 are the solutions of the original system and the
  letters at the port are kept (`image_restrict_padRep`, `letters_padRep`,
  `image_restrict_padSwap`, `letters_padSwap`).
- **The greedy rule.** If an oracle is exact on forced decisions (exactly one branch extends), the
  greedy assignment satisfies φ iff φ is satisfiable, whatever the oracle answers elsewhere
  (`ext_append_oracle`, `greedy_iff`, `greedy_iff_of_agree`).
- **The counting bound.** A decoder that sees only t answers and outputs lists of size L recovers
  v bits only if 2^v ≤ L·2^t (`two_pow_le_of_fibres`, `two_pow_le_of_decoder`).

**Scope.** Not in Lean: non-uniform Cook–Levin, the simplicity and regularity counts of the padded
hosts, and the circuit envelope of the reduction. The gadget is specific to A₅ (it uses
2A·3A = A₅ ∖ {e}); for S₃, A₄ and S₄ the statement stays non-constructive. Nothing here is a lower
bound.

## Designed A₅ hosts: the bit on unique completions ⟺ NP ⊄ P/poly (paper, refereed; Lean in part)

Paper: `last-gate/HOST-MAP.md` §1.12 (refereed; repaired). Lean in part: previous entries.

**Claim.** There is a family (H*_N, j_N) of simple 3-uniform 4-regular A₅ hosts, built from the
hosts H_N of the guarded clause, such that, with the table b of §1.13, the bit b(Y_j) on unique
completions ∉ P/poly ⟺ UC_j ∉ P/poly ⟺ NP ⊄ P/poly, UC_j being the map from a visible tuple with
a unique completion to that completion. Also `BitMissingLowerBound` ⟺ `ImageMissingLowerBound` ⟺
`TwoValueMissingLowerBound` ⟺ NP ⊄ P/poly, with (e₀, s₀) = (e, [a, y]) for the two-value form.

**How.**
- **Reading.** A visible line (x, y, z) = e and the erased line j = (x, z, y), with z the
  designated Boolean variable and y a constant, give Y_j = z⁻¹y⁻¹zy: the visible tuple has a unique
  completion iff exactly one branch z ∈ {e, a} extends.
- **Self-reduction.** At round k the variables X₁ and X_k of φ are exchanged (a fixed permutation
  of the presence bits) and the prefix enters through unit clauses, so each one-hot input bit is a
  constant, a presence bit, its negation, b_i or ¬b_i. A predictor exact only on the unique
  completions suffices, and the greedy run ends with a check of φ, in size
  N·(s + O(|u|)) + O(N³): a reduction to a promise problem, valid for every oracle correct on the
  promise (Even–Selman–Yacobi [recalled]).
- **Converse.** IMG ∈ NP: if NP ⊆ P/poly, circuits for IMG with the host wired in and 60 pinned
  copies give UC_j, then the bit (`bit_of_membership`, `spine_bit_a5`, with ECinNP).

**Proved on paper** (refereed), modulo non-uniform Cook–Levin. Repairs: (i) padding to degree 4
by four copies of the host, the copies of a variable w tied by lines w_kAB = e; copies 2–4 of the
erased line carry (x, y, z) = e, since a fixed right-hand side forces z = e and dropping the line
breaks the degrees; (ii) with y = (0 1 2) the bit separates e from [a, y] only in Lean's product
convention: read z directly, or take y = (1 2)(3 4), which reads z in both; (iii) simplicity:
(x, y, z) and (x, z, y) share their support until the occurrences are separated.
Three reformulations, each equivalent to NP ⊄ P/poly (refereed; parameters recalled):
- **Parity of a unique witness.** A chain s_i = s_{i−1} ⊕ (r_i ∧ x_i) puts ⟨r, x⟩ at the port with
  a unique completion on uniquely satisfiable formulas; "for every polynomial-size C and every d,
  some uniquely satisfiable formula leaves C an advantage below n^{−d} on ⟨r, x⟩, over a uniform
  r" is equivalent to NP ⊄ P/poly (Goldreich–Levin, Adleman, Valiant–Vazirani [recalled]). The
  order ∀C ∃formula is needed, and Goldreich–Levin uses majorities, so nothing transfers below
  TC⁰.
- **A fixed exam.** With a list-decodable code on a fixed set R_v of parities, a circuit whose
  agreement lies outside a band 1/2 ± ε yields the witness, with |R_v| parallel copies.
  Corrections: RS∘Hadamard has length about (v/ε²)², not O(v); O(v/ε⁶) is AG∘Hadamard; the
  Goldreich–Levin variant needs O(v/ε²) samples but O(v²/ε²) queries. A decoder that sees only t
  answers needs 2^v ≤ L·2^t (Lean, previous entry); one that reads the formula is not bound by it.
- **A common batch.** By min-max, NP ⊄ P/poly iff for every k some batch of uniquely satisfiable
  formulas defeats every circuit of size s = n^k. The batch has O(s log s) formulas; O(s + 1) is
  open; by the table bound (entry "Parity witnesses, labelled tables and AND gates" below) it has
  more than s/(6|R_v|) formulas.

**Checks.** The read letters; toy hosts against two SAT solvers, and a regularised host with 1878
variables; n ≤ 4 exhaustively (65,536 functions, 524,304 leaves); the guarded clause by join and
projection, with negative controls; H_3 and H_4 on 12 and 19 formulas.

**Scope.** A reformulation, not a lower bound. Nothing on random hosts, where the hardness of the
bit is open and not reduced to NP ⊄ P/poly. No transfer to AC⁰ or AC⁰[p]: the reduction is
sequential, of depth N. These hosts are far from random: the padding gives every point 59
collision partners. The remark of `lean/UniqueBit.lean`, "sufficient, not known to be equivalent",
stays true family by family; it fails only for the existential statements.

## The compilation lemma: constant-free words for unique completions (paper, refereed; Lean in part)

Paper: `last-gate/HOST-MAP.md` §3.6 (refereed; repaired; checked). Lean: `lean/Compilation.lean`.

**Claim.** Let L(u) be the completion set of a visible tuple u, Π_j the visible tuples that
generate A₅ and have a unique completion, and UC_j the map from Π_j to that completion; the
decision version [g = UC_j(u)] is in promise-(NP ∩ coNP). If a circuit of size s is exact on an
Aut(A₅)-invariant Π of generating tuples on which the target is equivariant, a constant-free group
straight-line program in the other outputs, of size O(m³(s + m) + m⁶), computes the target on Π;
the constants depend only on A₅.

**How.** F_H(σz) = σF_H(z) for σ ∈ Aut(A₅), so L(σu) = σL(u), and an exact membership circuit
gives UC_j in size 60s + O(1). Frames are generating sub-tuples of at most 3 coordinates (O(m³)
candidates; 3 is needed); a constant g becomes a word c_g in the second derived subgroup of the
free group on the frame, equal to σ_v(g) on generating frames (Aut(A₅) acts freely there, and the
evaluation onto A₅^N, N = 19 orbits for pairs, is onto by Goursat) and to e elsewhere (every
proper subgroup has derived length ≤ 2); the copy of the first generating frame I is selected and
decoded as σ_I(C(σ_I⁻¹u)).

**Proved on paper** (refereed). Repairs: frames have at most 3 coordinates, not 5; the selection
gates must lie in the normal closure of the selector bit, or a non-generating frame emits garbage
instead of e; equivariance is needed on the promise only, and the symmetrisation makes the lemma
hold for every circuit exact on Π.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). `lean/Compilation.lean`: equivariance of F_H, of the completion sets and of
the target (`hostMap_comp`, `completion_comp`, `ncard_completion_comp`, `target_comp`); the free
action of Aut(G) on generating tuples (`mulAut_eq_of_eq_on`, `mulAut_unique`,
`lift_sum_elim_mulAut`); the evaluation identity behind the frame words (`evalC_map_mulAut`,
`lift_substConst`); symmetrisation and decoding (`symmetrize_eq`, `decode`,
`symmetrize_target`); on A₅, the words of the second derived subgroup vanish off the generating
tuples (`lift_eq_one_of_mem_derivedSeries`, `closure_eq_top_of_commutator_ne_one`), A₅ is not
quasi-primal (`not_discriminator_A₅`), and there are 2280 generating pairs
(`closure_pair_eq_top_iff`, `ncard_generating_pairs`). Not in Lean: the subdirect-product lemma,
the existence and size of the frame words, the polynomial completeness of A₅, the size bound.

**Checks.** No minimal generating set of A₅ of size 4, the 19 orbits on generating pairs and the
derived lengths of the 59 subgroups.

**Scope.** Bit target ⇒ (constant-free straight-line programs computing Y_j on Π_j have
superpolynomial size) ⟺ UC_j ∉ P/poly ⇒ Im F_H ∉ P/poly, with polynomial losses, the first step
modulo Proposition P and k_H = Θ(n); the converse of the last step is open on random hosts. The
gain is a normal form, not a weaker target: freeness in F(V), such as the free basis of the
erased-bit entry or (J1) (next entry), excludes no circuit. Natural proofs apply verbatim to
constant-free straight-line programs. Read-once words reduce to NA_d for the irreducible
representations of A₅ of dimension 3, 4 and 5; the Z₃ twin succeeds, so a bound must use
perfectness, and Lemma RO (`last-gate/HOST-MAP.md` §8) is open.

## (J1) repaired: one guessed letter keeps the outputs free (paper, refereed; Lean in part)

Paper: `last-gate/HOST-MAP.md` §3.6 (refereed; repaired; checked). Lean: `lean/FreeFamily.lean`.

**Claim.** On random simple 3-uniform 4-regular hosts, with probability 1 − O(1/n),
Y_1, …, Y_m is a free basis of its span and Y_1, …, Y_m, z_v is a free basis for every v outside a
set E_x of O(1) variables near short cycles (the variables of 2-cycles, and those one of whose
≤ 10 folding tokens lies in a conflicting pair; 12 to 66 per host). On a linear host the free
basis holds for every v and every order of the triples.

**How.**
- **(R1), isolated conflicts.** Before folding, the only conflicts are pairs of constraints sharing
  the ordered pair at positions (1, 2), or at (2, 3). Under the event I (their tokens disjoint, and
  no new conflict once a pair is merged) the graph is folded, so def(∅) = 0; each violation of I
  is a configuration of cyclomatic number 2, so P(not I) = O(1/n), about 1.5/n.
- **(R2), the cascade.** The loop z_v merges P_v and Q_v, then Q_c with P_b for every line
  (v, b, c) and P_a with Q_b for every line (a, b, v); if v lies in no 2-cycle and its tokens are
  singletons of the folded graph, nothing else merges, and def({v}) = def(∅).
- **(Cyc2).** Lines whose incidence components have cyclomatic number ≤ 2, with one z_v, are free
  (private letters are eliminated by automorphisms; the only blocked core at c = 2 is free in its
  216 orders). It is optimal: abc, abd, xyc, xyd satisfy Y₂⁻¹Y₁ = Y₄⁻¹Y₃.
- **The small lemma.** Positive words of length 2 or 3 are free under (L1) no two long words share
  the ordered pair at positions (1, 2), nor at (2, 3); (L2) no long word starts or ends with a
  short word; (L3) no two short words share their first letter, nor their last.

**Proved on paper** (refereed). Repairs: "near" means at most two variable steps, and the
interaction of {v} with a block was missing. The submitted proof gives (J1) for every v under the
event E that every connected subgraph of the incidence graph with ≤ 30 edges has cyclomatic number
≤ 1, with P(not E) = O(1/n); it is purely asymptotic (constant about 10⁵–10⁶): E held on none of
the hosts tested at n = 3·10³, 3·10⁴ and 3·10⁵ (0 of 20) and on 2 of 4 at n = 3·10⁶, whereas I
holds on 98 % of the hosts at n = 99 and on all from n = 3000; (R1) and (R2) explain the
numerics. The return of the erased letter: rank⟨Y, z_S⟩ ≥ rank π_S⟨Y⟩ + |S|, so def(S) is at most
the deficiency of the family with z_S erased.
- **Excludes:** decoders that guess one letter z_v with v ∉ E_x (every v under E) and then apply an
  identity of F(V) to Y_{−j} and z_v; identities of F(V) on the families of (Cyc2) and of the
  small lemma. **Does not exclude:** A₅-specific words or circuits (the compilation lemma, previous
  entry, and Theorem H″ show that statements about identities of F(V) cannot exclude circuits),
  decoders that guess two letters or more ((P_rel), open), the vertices of E_x in general, families
  of cyclomatic number ≥ 3; and it gives no advantage bound.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). `lean/FreeFamily.lean`, without folding: private-letter elimination
(`free_nielsen`, `free_option_private`, `free_option_iff_of_count`); gluing in a free factor
(`free_sum_inl_map_inr`, `free_sum_elim_of_closure`); Fact 2 in its counting form, if every t′ of
the lines touch at least 2t′ variables then the lines and one z_v are free
(`free_lines_of_privateLetters`, `privateLetters_of_card`, `free_lines_of_card`); the small lemma
under (L1)–(L3) (`free_word23`, `free_lineWord_of_L1`); and the free basis under (L1)
(`free_hostMap_of_L1`). Not in Lean: folding, (R1), (R2), the events I and E, (Cyc2), the first
moment, the return of the erased letter (the Hopfian property is not in Mathlib).
- **Excludes:** identities of F(V) on these families, with one guessed letter for Fact 2.
  **Does not exclude:** A₅-specific words or circuits; no advantage bound.

**Checks.** No failure of (J1) for every v at n = 60, 90, 150 and 300 (400 hosts each) and 600
(100 hosts), nor on the 99,990 vertices of 28 hosts with n = 999–9000; failures on 12 of 400 hosts
at n = 30; 8.8 to 9.4 2-cycles per host (9 predicted); the cascade predicts the merges exactly on
16,220 vertices; (Cyc2) on 90,334 configurations, and 23 of 51,653 fail at c = 3; the small lemma
on 85,833 families. A failure at cyclomatic number 3: the lines (a, b, c), (b, c, d), (d, e, f),
(a, e, f) give Y₂ = z_d⁻¹Y₃Y₄⁻¹Y₁z_d and Y₂ = z_a⁻¹Y₁Y₃Y₄⁻¹z_a, so on a host containing them neither
z_a nor z_d extends the outputs to a free basis; it occurred on 1 random host of 300 at n = 150,
in a later sample. Such a pattern has probability O(n⁻²), so (J1) w.h.p. is unaffected (a and d
lie on a 2-cycle, hence in E_x), but "(J1) for every v from n = 60 on" is false.

**Scope.** Properties of the host alone, in the free group, to be coupled to A₅ afterwards; no
circuit bound follows. (P_rel), with two guessed letters or more, stays open
(`last-gate/HOST-MAP.md` §8). The design constraint holds: H″ violates I, its 2-cycles being
chained.

## Parity witnesses, labelled tables and AND gates: three finite bounds (Lean)

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). `lean/ParityWitness.lean`, `lean/TableBound.lean` and
`lean/AndFourier.lean`:
- **Parity witnesses.** A parity witness against a family F of signals (maps from the rows to F₂)
  is a set S of rows on which every f ∈ F has even sum and the target odd sum. If F contains the
  coordinates of r ↦ enc(r)^k in GF(2^L) for every k < w, every witness has more than w rows
  (`exists_sum_pow_ne_zero_finset`, `lt_card_of_isParityWitness`); these signals cost (w − 1)L²
  AND gates with free XOR (`repr_pow_eq_sum_andGates`, `card_andGates`). The outputs of a last AND
  gate with left operand u over a span W form W ⊔ uW, and the target lies outside it iff some dual
  witness against W is supported on one fibre of u; that witness and that fibre have more than w
  rows (`gateOutputs_eq`, `notMem_sup_iff_exists_fiber`, `exists_fiber_witness_large`).
- **The table bound.** Any r distinct inputs, labelled arbitrarily, are labelled correctly by a
  straight-line program over AND, OR and NOT with 6(r − 1) + 1 entries (`exists_label_circuit`,
  `circuitSizeLE_mux`); so a table that defeats size s has more than s/6 rows (`Defeats.le`,
  `Defeats.div_lt`), and for honest rows with unique completions a certificate of
  `BitLowerBoundHost` at degree e has more than (n_i + m_i + 2)^e/6 rows (`BitDefeats.div_lt`,
  `BitDefeats.div_lt_a5`).
- **AND gates (Corollary 3.2′(vi)).** A circuit over binary AND, XOR and 1 with s AND gates is
  ℓ₀ + G(2s affine forms) (`XorAndCircuit.exists_affine_rep`), so the Fourier ℓ₁-norm of (−1)^C is
  at most 2^s (`l1_affine_comp_le_two_pow`, `XorAndCircuit.l1_eval_le`); against inner-product
  parities on F₂^v × F₂^v, the best value of E_x|E_r(−1)^{C(x, r) + x·r}| for t AND gates is
  exactly min(1, 2^{t−v}) (`XorAndCircuit.score_le`, `score_ipCirc`, `isGreatest_score`).

**Scope.** Finite statements, whatever the host. One polynomial preprocessing defeats every small
parity witness, so such witnesses certify nothing against it; the table bound says only how large
a defeating table must be. For Corollary 3.2′(vi) the bias bound η and the count on random hosts
are on paper (`last-gate/HOST-MAP.md` §3.2′). None of these is a circuit lower bound.

## Bounded repair sets for impossible words, and the erased bit (paper, refereed; Lean: `lean/RepairBound.lean`)

**Claim** (paper, refereed). A vertex i *repairs* a word y if erasing the four outputs incident
to i makes y possible. For every finite group G there is a constant K, independent of n, such
that, w.h.p. on random 3-uniform 4-regular hosts (failure Θ(1/n)), every y ∉ Im F_H has at most
K repairing vertices. This holds even for a y chosen after the host is seen. The proof has three
steps:
1. Patching two distant repairs forces one disagreement component linking them.
2. Expansion with eight exceptions makes that component larger than κn, with κ = 1/170.
3. A first moment over t-tuples of witnesses, with exponent (n/3)(4 log|G| − H(π)), together
   with a pigeonhole on heavy patterns, bounds the number of separated witnesses.

For A₅, K = 37449·60^{⌊60^{10/κ}⌋}. Details are in `last-gate/HOST-MAP.md` §1.13.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). The deterministic part holds for any group and any scopes:
- **Patching.** Suppose y ∉ Im F_H, w is correct off E, w′ is correct off E′, and E and E′ are
  disjoint. Then some D-vertex of a constraint of E and some D-vertex of a constraint of E′ are
  connected in the scope graph of the disagreement set D (`exists_reachable`,
  `exists_reachable_incident`). The patched assignment is a preimage (`hostMap_piecewise`).
- **One-touch constraints.** If two inputs differ at exactly one position of a constraint, its
  outputs differ (`hostMap_ne_of_oneTouch`). Hence a constraint meeting a component of D exactly
  once lies in E ∪ E′, and there are at most 8 such constraints when |E|, |E′| ≤ 4
  (`mem_union_of_closed`, `card_le_eight_of_componentOf`).
- **Entropy and pigeonhole.** Points of weight < δ carry mass at most H/log(1/δ)
  (`sum_light_le`). If t > |G|^M assignments have at most M patterns on a set S, two of them agree
  on S (`exists_ne_eqOn_of_patterns`). So t far-apart assignments of low pattern entropy number at
  most |G|^⌊1/δ⌋ (`le_pow_of_far`, `le_pow_of_entropy`).
- **The erased bit, given the bound.** The bound itself is the explicit hypothesis `StarBound`,
  never postulated.
  - If the visible outputs force the root letter g, masking the outputs of a vertex breaks
    uniqueness for at most (|G| − 1)K vertices (`card_le_of_masked_ne`).
  - Over any fixed set of more than 2(|G| − 1)K vertices, the majority of exact predictors on
    the masked instances returns b(g) on every promised input (`majority_eq`,
    `majority_eq_completion`).
  - At most (|G| − 1)K single-coordinate moves make a good input ambiguous
    (`card_directions_le`).

**Scope.**
- The expansion count and the first moment are on paper.
- The masked instances live on punctured hosts H ∖ E_i, which are neither regular nor random.
- With the anchor lemma (refereed; `lean/AnchorCube.lean`), the bound makes the good seeds of
  every fiber connected, given Proposition P.
- Nothing is specific to A₅: the Z₂ twin has the same bound and keeps its linear decoder.
- Excludes a star of Θ(n) repairs around an impossible word, even an adversarial one.
- Does not exclude any circuit for the bit or a separation of A₅ from Z₂.
- Not a lower bound.

## The anchor lemma and connected good seeds (paper, refereed; Lean: `lean/AnchorCube.lean`)

**Claim** (paper, refereed; repaired). Fix the erased line j and a letter g. The seeds of letter g
form a cube G^{n−1}; a seed is good if its visible outputs have a unique completion, and β_g is the
ambiguous fraction, at most 60·e^{−c₂n/2} by Proposition P. If the graph of good seeds (one free
coordinate changed) is not connected, some good seed has ambiguous neighbours in at least
log₆₀(1/((n − 1)β_g)) directions. Bounded repair sets cap these directions at 59K + 2, so the good
seeds of every letter are connected w.h.p., given Proposition P. A predictor exact on 60 anchors and
wrong on some good seed therefore changes its answer between two honest rows with the same letter
that differ on at most 6 outputs. Details are in `last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). The combinatorial core, for any finite alphabet and any set of ambiguous
seeds, with no host map:
- **Han's inequality** in counting form (`han`), from subadditivity (`sum_log_card_le`).
- **Edge isoperimetry** in K_q^N with the sharp constant: |∂S| ≥ (q − 1)|S|·log_q(q^N/|S|)
  (`isoperimetry`), with equality on subcubes (`isoperimetry_subcube`).
- **Hybrids and a giant component**: q^{2N} ≤ Σ_C |C|² + (N + 1)|Bad|q^N (`hybrid_bound`), and at
  most N|Bad| good seeds lie outside one component (`exists_giant`).
- **The anchor lemma** (`anchor`) and its contrapositive (`reachable_of_ambDirs_le`,
  `reachable_of_ambDirs_le_beta`).

**Scope.**
- The ambiguous fraction, Proposition P and the repair bound are on paper.
- Excludes a predictor exact on the anchors, wrong somewhere on the promise, that never flips
  between neighbouring honest rows of one letter.
- Does not exclude an exact predictor: the Z₂ twin has an exact XOR decoder of size O(n). Not a
  lower bound.

## Exact decoding in a Hamming ball, and fibres of bounded size (paper, refereed; Lean: `lean/BallDecoder.lean`)

**Claim** (paper, refereed). On random hosts, w.h.p. (failure Θ(1/n)), every set of at most κ₀n
variables meets more than 11/4 lines per variable (a = 5/2 suffices), and, for every centre y₀ at
once, a family of seeds pairwise more than ρn apart with images within δn of y₀ has at most K
members, K independent of n. A closure from the lines a reference gets wrong, followed by peeling,
then recovers every witness near the reference. So every Hamming ball of radius δn has an exact
non-uniform decoder from at most K references, and every fibre has at most K elements. This holds
for every finite group. Details are in `last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). Expansion and the joint count are the explicit hypotheses `NbhdExp`,
`OneTouchExp` and `SepBound`:
- **Closure**: it is empty or has 3|T| < 4|D| (`card_markClosure_lt`), and it contains every error
  of a witness within reach (`diffSet_subset_of_markClosed`).
- **Peeling**: two assignments that agree off T and have the same image are equal (`eq_of_peelExp`).
- **Fibres and Theorem 1**: every fibre has at most K elements (`card_fibre_le`), and for every
  centre at most K references make up the fibre of every word of the ball (`ballDecoder`).
- **The erased letter**: in a ball, the letters with an output are exactly the completion
  (`exists_decodeSet_iff`, `exists_trial_bit_iff`).
- **Threshold averaging**: some threshold has flip mass at most c/T (`exists_flipMass_le`,
  `exists_threshold`).
- **Lists through a summary**: |P| ≤ 2^r·L·|Ball(τ)| (`card_visible_le`).

**Scope.**
- Expansion, the joint count and the minimax step are on paper; the constants are double
  exponential.
- Excludes unbounded fibres and hardness of inversion or of the bit confined to one ball of radius
  δn.
- Does not exclude superpolynomial lower bounds, hard edge laws of risk Θ(1/n), or hardness of
  locating a reference. Not a lower bound.

## From port bits to exact inversion on the same host (paper, refereed, given A; Lean: `lean/PortInversion.lean`)

**Claim** (paper, refereed). Assume the expansion and joint count above (A), few variables sharing
two lines (B), and propagation from the three-to-one sites (C and its robust form). At a site lying
three times first and once last, multiplying z_i by h turns the minority output d into d·z_i⁻¹hz_i.
Since Z(A₅) = 1 and the conjugation code of the bit b is injective, exact predictors of the bit at
the minority ports read z_i and split the fibre. A deterministic, non-adaptive reduction then
enumerates every witness of every word with polynomially many queries on the same host. So
Im F_H ∈ P/poly iff these predictors have a common polynomial bound. Details are in
`last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). The used parts of A and B are explicit hypotheses:
- **Star deletion**: off a site outside B, a near assignment correct off its star is a witness
  changed at the site only (`eq_update_of_correctOff`, `exists_witness_of_patch`).
- **The operation**: the new witnesses are exactly the mutated ones (`witnesses_mutL`,
  `witnesses_mutR`), and some operation strictly splits the fibre (`exists_opWord_split`,
  `exists_settling_path`).
- **A₅**: the centre is trivial (`center_A5`), and the 60 bits at a port determine the hidden value
  (`bitA5_letterL_injective`, `bitA5_letterR_injective`).
- **Propagation**: the 95 rounded rounds of the recursion (`roundStep_iterate_95`,
  `realStep_iterate_95`).
- **Ports**: a line is the minority line of at most two sites (`card_minority_le`).

**Scope.**
- A, B, C and its robust form, and every circuit size, are on paper. C is near-critical: full
  propagation succeeds on 2/3 of simulated hosts at n = 3·10⁵.
- With letter-valued predictors the argument works for every centreless group, S₃ and D₅ included,
  so the equivalence carries no A₅-specific hardness by itself.
- Excludes image hardness while the minority-port bits are uniformly polynomial.
- Does not exclude Im F_H ∈ P/poly or an easy fixed port. Not a lower bound.

## Three letters on a coset of a 3-cycle (paper, refereed, given A; Lean: `lean/CosetReading.lean`)

**Claim** (paper, refereed). Let t = (123). A weak oracle that says 1 at the true letter v and 0 at
vt reads v with three calls, at u, ut and ut². Five probes give, for every nonzero difference of
candidate letters, a commutator of order 3, and four do not suffice. Since conjugation preserves the
host map, its image and unique completions, the port reduction runs on weak oracles. So, given A–C,
Im F_H ∉ P/poly iff some fixed coset triple of ⟨t⟩ (one of 5 up to symmetry) and a port per size
make the choice of the letter not polynomially bounded. Details are in `last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The three-bit identity** (`transition_iff`, `decode_eq`) and the reading of a triplet
  (`readTriplet_eq`).
- **Conjugation equivariance**: F_H(k⁻¹zk) = k⁻¹F_H(z)k (`hostMap_conj`), with the image and unique
  completions (`conjW_mem_range_iff`, `uniqueCompletion_conj_iff`).
- **A₅**: the five probes cover every c ≠ e (`probe_cover`), no four probes do (`no_four_cover`),
  every element of order 3 is conjugate to t (`conj_tShift`), and A₅/⟨t⟩ has 20 cosets
  (`card_cosets`).
- **Reading**: from weak oracles, the accepted hypotheses are exactly the true letter, in both
  orientations (`reading_left`, `reading_right`, `reading_host_left`, `reading_host_right`).

**Scope.**
- Hosts, the star lemma and propagation are on paper; the unique completion after the probe
  operation is a hypothesis.
- The S₃ control: the scheme works in S₃ with two probes, where the question is in P; hardness must
  use non-solvability.
- Excludes image hardness while the coset questions at the minority ports have a common polynomial
  bound.
- Does not exclude Im F_H ∈ P/poly. Not a lower bound.

## A bit on four letters, and votes of modular tests (paper, refereed; classical in substance; Lean: `lean/FourLetters.lean`)

**Claim** (paper, refereed). Let a = (234) and b = (123). On promised inputs whose completion lies
in {a, a⁻¹, b, b⁻¹}, the bit "is it a?" suffices for the port reduction: conjugation by S₅, odd
permutations included, separates every pair of candidates (3540 cases per orientation).
Independently, a threshold with real weights of q arbitrary functions of Z/60-linear forms, in
bijective recodings A₅ → Z/60 common to all gates, needs q ≥ (1/(2ε) − 1)/60 to be exact on the
promise, with ε = e^{−Ω(n)} on good hosts. This is Bruck's spectral bound with the small bias of
§3.2′ moved to Z/60. The inner product shows that one intermediate layer escapes it. Details are in
`last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The finite check**: for every d and t ≠ e some k gives an edge of the S₅-conjugation graph, in
  both orientations (`left_check`, `right_check`); the graph has 260 edges and is the same for the
  triple variant (`card_edge`, `edgeT_iff_edge`).
- **The site algebra**: the true letters (`leftLetter_eq`, `rightLetter_eq`, with t = x s⁻¹ on the
  right), conjugation by S₅ commutes with the host map (`hostMap_conjA`), and the hypothesis test
  accepts exactly the hidden value (`accepted_left`, `accepted_right`).
- **Votes**: a vote of q tests uses at most 60q + 1 characters (`vote_repr`), so
  (60q + 1)(2ε + 2δ) ≥ 1 and δ ≥ 1/(120q + 2) − ε (`vote_bound_sixty`, `err_ge_sixty`).
- **Modulo 60**: every homomorphism A₅ → Z/60 is zero (`hom_a5_zmod60_eq_zero`), and the local step
  follows (`const_of_split_a5`).
- **The inner product**: its Walsh coefficients are ±2^{−r} (`walsh_coeff_ip`), so a same-sign sum
  of s characters has s ≥ 2^r (`two_pow_le_card`).

**Scope.**
- The small bias on random hosts, Proposition P and the host hypotheses are on paper.
- Excludes such votes with q = e^{o(n)} that are exact on the promise.
- Does not exclude gates with different recodings, general MOD₆₀ gates, or any intermediate layer.
  Not a lower bound beyond this class.

## Rank beyond quadratics, and the A₄ control (paper, refereed; classical in substance; Lean: `lean/BeyondQuadratic.lean`)

**Claim** (paper, refereed). By Proposition 3.2‴D, functions of at most two outputs correlate with
the erased bit at most η = e^{−Ω(n)}. The four-phase identity
(−1)^{LR} = ½(1 + (−1)^L + (−1)^R − (−1)^{L+R}) shows that each new AND direction at most doubles
the best correlation, so a predictor with error ε needs log₂(1/η) + log₂(1 − 2ε) = Ω(n) such
directions; the route is capped near 2.95n. A decoder of k accessible bits has advantage at most
½√(2^k − 1)·M. A₄ has every ingredient of this argument and a polynomial predictor, so a
superpolynomial bound must use non-solvability. Details are in `last-gate/HOST-MAP.md` §3.7.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The four-phase identity** (`sgn_mul_eq`) and its correlation form (`phaseCorr_add_mul`).
- **Doubling and the rank bound**: M ≤ 2^d·M₀ along a run of gates (`GateRun.maxCorr_le_two_pow`),
  hence d ≥ log₂(1/η) + log₂(1 − 2ε) (`GateRun.logb_le`).
- **Joint observation**: the best decoder's advantage is exactly half the ℓ¹ mass
  (`exists_successProb_eq`), at most ½√(2^k − 1)·η for a balanced bit (`successProb_le_of_mem`).
- **Union bound** over a Hamming ball at every port (`one_sub_volume_le_good`).
- **Decoder with one erased line**, reusing the ball decoder (`exists_erasedDecoder`).

**Scope.**
- 3.2‴D is the hypothesis M₀ ≤ η; the translation from circuits to runs of gates, the A₄ control and
  the magnification question are on paper.
- Excludes such circuits with fewer than Ω(n) new AND directions; it bites only for n ≳ 10⁴¹.
- Does not exclude bounds beyond about 2.95n by this route, or polynomial circuits with many deep
  AND gates. Not a lower bound beyond linear.

## A direct product over a field, and the planting on the full ball (paper, refereed; classical in substance; Lean: `lean/DirectProduct.lean`)

**Claim** (paper, refereed). Plant the gauge of R2 on r separated tree balls, B bits per ball, with
the planting filling the whole ball and the letters outside the balls in the seed. At a fixed seed
every symbol touching the ball reads at most one bit and the centre letter is λg^{Σx}ρ. Let ω have
order 3 in F₄ and let Q_i, of degree ≤ d, read all the blocks. The set where Q_i = ω^{Σ x} on every
block of I has at most 2^{(r−|I|)B}N^{|I|} points, N the number of subsets of size ≤ (B + d)/2, so
p = N/2^B = 1/2 + O((d + 1)/√B). This is Smolensky's count, blockwise. With a binary sub-tree only,
the centre's side constraints reveal the sum in one read. Details are in `last-gate/HOST-MAP.md`
§3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only). Over any field K and any ω ≠ 0, 1:
- **The dimension argument**: on E_I the admissible monomials u_T span every function
  (`span_restrict_admissible_eq_top`), so |E_I| is at most their number
  (`card_agreeSet_le_card_admissible`).
- **The lemma**: |E_I| ≤ 2^{(r−|I|)B}N^{|I|} (`card_agreeSet_le`), its density form
  (`density_agreeSet_le`), the versions for total degree and for ω of order 3
  (`density_agreeSet_le_of_totalDegree`, `density_agreeSet_le_of_orderOf`), and F₄ has such an ω
  (`exists_orderOf_eq_three_F4`).
- **The finite check**: two blocks of two bits, affine Q_i: at most 9 of 16 points, attained
  (`twoBlocks_max`, `twoBlocks_max_F4`).
- **The full-ball gauge**: every internal triple has exponent sum 0 (`expo_triple`), every
  constraint of a non-terminal variable is internal (`expo_triples_of_nonterminal`), internal
  products are constant at fixed masks (`internal_prod_eq`), leaf letters read one bit
  (`letter_leaf_congr`), and in a binary sub-tree a side constraint of the centre reads the sum mod
  3 (`side_prod_eq_iff`).

**Scope.**
- Tree balls, their separation and the greedy count on random hosts are on paper.
- Excludes the AC⁰[2] decoders of the next entry; the bound holds for every group with an element of
  odd prime order, so it separates nothing.
- Does not exclude AC⁰[3], ACC⁰ or NC¹ decoders. Not a lower bound beyond AC⁰[p].

## Planted reads: moments, tails, advice and Razborov–Smolensky (paper, refereed; classical in substance; Lean: `lean/PlantedReads.lean`)

**Claim** (paper, refereed). At a fixed seed a depth-L adaptive tree on the planted word is a
polynomial of degree ≤ L, whatever its size, and Razborov–Smolensky turns a depth-h AC⁰[2] circuit
into polynomials of degree max(1, L)k^h with probability ≥ 0.99. With the direct product, a
polynomial-size such circuit with a advice bits finds all r centre letters with
probability ≤ (100/99)·2^a·p^r, and a fraction q > 1/2 needs a ≥ (1 − H₂(q) − o(1))r. The masks of
the planting exist, and for each fixed x the letters of the ball are uniform. Details are in
`last-gate/HOST-MAP.md` §3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Moments and tails**: if every set I of blocks is right with probability ≤ p^{|I|}, then
  E(1 + s)^J ≤ (1 + ps)^r (`moment_le`), Pr[J ≥ qr] ≤ e^{−rD(q‖p)} (`tail_chernoff`) and
  Pr[J = r] ≤ p^r (`tail_all`).
- **Advice**: the union over 2^a values and the 100/99 averaging (`combined_bound`,
  `advice_lower_bound`), with the direct-product bound as a hypothesis.
- **Reads**: decision trees and adaptive query trees of depth L compute polynomials of degree ≤ L
  (`DTree.eval_mem_lowDeg`, `QTree.eval_mem_lowDeg`).
- **Razborov–Smolensky**: the OR approximator errs with probability exactly 2^{−k} on non-zero
  inputs (`two_pow_mul_card_orApprox_ne`), and a layered circuit is computed exactly with
  probability ≥ 99/100 (`Circ.razborov_smolensky`).
- **Fresh masks**: masks following the rules exist and are injective (`exists_freshMasks_of_rules`,
  `freshMasks_injective`), the child letters are a bijection of the masks
  (`childLetters_bijective`), and on every tree shape each value of the ball's letters has exactly
  |G| mask choices (`Shape.natCard_fiber_ballLetters`, `Shape.prob_ballLetters`).

**Scope.**
- The host and the planting on random hosts are on paper; the transfer to words with few violated
  equations is in the robust-rigidity and random-roots entries below.
- Excludes polynomial-size depth-h AC⁰[2] circuits with polylog adaptive reads that find r − o(r)
  centre letters with a ≤ (1 − ε)r advice bits.
- Does not exclude AC⁰[3], ACC⁰, NC¹ or P/poly decoders, or any separation of A₅ from S₃ or A₄.

## Masks and cubes: recognition, decoding and the quantifiers (paper, refereed; classical in substance; Lean: `lean/MaskCubes.lean`)

**Claim** (paper, refereed). For the planting above, the gauge properties are proved, not assumed.
Bad masks have probability ≤ 2^Kε_H. On a good mask the cube C_M is recognised by an AC⁰ circuit of
size O(n) and decoded in linear size; the decoder computes MOD₃ of B bits, so it is in AC⁰[3], not
in bounded-depth AC⁰[2]. A union of q cubes is decoded by first-positive selection. A failure bound
per mask equals the average one up to 2^K (Fubini). S₃ and A₄ satisfy everything and have polynomial
inverters, so a compression lemma must use non-solvability. Details are in `last-gate/HOST-MAP.md`
§3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Quantifiers**: the expected error fraction on a cube is the error on a uniform witness
  (`expect_card_errSet`), ε ≤ Pr_M[some error] ≤ 2^Kε (`quantifiers`), and bad masks have
  probability ≤ 2^Kε_H (`pr_bad_le`).
- **One cube**: on a good mask whose public coordinates are constant or read one bit, every bit has
  a reading coordinate (`exists_readPlan`), the one-hot decoder recovers the input and the
  recogniser accepts exactly the cube (`cubeProposition`), as an AC⁰ program with at most 7m + 1
  entries and depth 3 (`hasAC_recogGate`).
- **Unions**: first-positive selection returns the unique witness (`firstDecode_eq_some`,
  `unionCubes`, `localCubeUnion`).

**Scope.**
- The planting on random hosts, ε_H and the twin test are on paper.
- Excludes any lower bound for inversion confined to one cube, or to polynomially many, against
  linear-size AC⁰[3].
- Does not exclude a polynomial inverter for A₅. Not a lower bound.

## Orbits of the gauge, and the cost of reads (paper, refereed; elementary; Lean: `lean/OrbitPivots.lean`)

**Claim** (paper, refereed). The masks of the planting, normalised at the root, are unique, and the
group G^K acts freely on G^n by T_q, moving only the boundary lines of the leaves: there are
|G|^{n−K} orbits of size |G|^K, the pivots parametrise each orbit, and each orbit has a unique
representative z⁰ with all pivots e, so inversion is finding z⁰. For a median motif the normalised
symbol is v⁰ = Eu⁻¹E⁻¹v with E uniform, so the best guess succeeds with probability 1/|Cl(u)|, on
average k(G)/|G| (1/12 for A₅, the commuting probability); four position pairs are deterministic
once w is revealed. With every other letter given, success e^{−o(s)} needs (59/30 − o(1))s crown
reads; the thresholds are 11/6 for A₄ and 5/3 for S₃. Details are in `last-gate/HOST-MAP.md` §3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The normalised symbol**, in any group: v⁰ = Eu⁻¹E⁻¹v (`normSymbol_eq`), and the four
  deterministic position pairs (`normSymbol_first_first`, `normSymbol_last_last`,
  `normSymbol_first_last`, `normSymbol_last_first`).
- **Guessing**: at a middle position each value of Cl(u⁻¹)v is taken |C_G(u)| times, so the best
  guess succeeds with probability 1/|Cl(u)| (`card_symbol_a`, `card_symbol_c`, `prob_symb_le`), and
  every guesser with probability ≤ k(G)/|G| (`sum_inv_classCard`, `prob_guess_le`,
  `prob_guess_inv_mul`): 1/12 for A₅, 1/3 for A₄, 1 for commutative groups (`avg_A5`, `avg_A4`,
  `avg_comm`).
- **The orbit action**: canonical masks exist and are unique (`exists_isCanon`, `isCanon_unique`),
  T_s T_q = T_{sq} and the action is free (`canon_T`, `T_T`, `T_eq_self`); the pivots parametrise
  the orbit, of size |G|^B, with a unique representative of trivial pivots (`existsUnique_param`,
  `orbitEquiv`, `card_orbit`, `existsUnique_normal`, `decompose`). B need not be a power of 2.
- **Reads**: every adaptive strategy with at most D reads succeeds with probability at most the best
  product over unresolved motifs, attained and equal to the sorted formula (`card_run_le_best`,
  `exists_strategy_eq_best`, `best_eq_value`); with no reads the average in A₅ is 12^{−s}
  (`avg_best_zero_A5`).

**Scope.**
- Hosts, several balls, the crown criterion, the binomial count of non-central pivots and the 59/30
  threshold are on paper.
- Excludes computing the normalised symbols from (u_i, v_i) alone, or from fewer than (59/30 − δ)s
  crown reads with every other letter given.
- Does not exclude any circuit (a circuit reads all of Y), or a polynomial inverter for A₅. Not a
  lower bound.

## Cross normalisation: from the symbols to inversion on the same host (paper, refereed; Lean: `lean/CrossNormal.lean`)

**Claim** (paper, refereed). Normalising one neighbour of a variable w with the public probe y_p⁻¹,
and another with y_q⁻¹, gives two symbols that determine z_w unless the centralisers C(u) and
C(wvw⁻¹) meet non-trivially: 300 bad pairs of 3600 in A₅, so success 11/12 (2/3 for A₄, 1/2 for S₃,
3/5 for D₅). The seeds have density 275/486, and with "no non-empty stopping set of size ≤ 0.45n"
(§1.13) propagation recovers the witness; nine colours and 18 normalisations suffice. So, on good
hosts, predicting the symbols at exponential precision is equivalent to inversion. It is a variant
of the search to decision of §1.13, and A₄, S₃ and D₅ pass it too. Details are in
`last-gate/HOST-MAP.md` §3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Motifs, in any group**: the identities and the solution sets, (· w) applied to C(u) ⊓ C(wvw⁻¹)
  for an outer motif and (E ·) applied to C(u) ⊓ C(E⁻¹vE) for a middle one, with unique recovery iff
  the intersection is trivial (`outer_identities`, `setOf_outerEqs`, `outer_unique_iff`,
  `middle_identities`, `setOf_middleEqs`, `middle_unique_iff`), and their host-map forms
  (`outer_host`, `setOf_outer_host`, `middle_host`).
- **The A₅ count**: 3300 of 3600 pairs, probability 11/12, for every w (`card_trivial_pairs`,
  `prob_trivial_pairs`, `card_outer_unique`, `card_middle_unique`).
- **Seeds**: 50 of 81 patterns and density 275/486 (`prob_first_last`, `seed_density`).
- **Propagation**: given no non-empty stopping set of size ≤ t, every terminal state is the witness
  (`propagation_recovers`); d + 1 colours for degree d, 9 for the primal graph, and a whole colour
  class normalised at once (`colorable_of_degree_le`, `colorable_primal`,
  `hostMap_normaliseAll_colour`); the union bound 1 − 2nε (`union_bound_two_n`).
- **Robust form and decider**: local rules spread differences by at most 9^R·k
  (`card_diffSet_run_le_nine`); with no quasi-collision as a hypothesis, the guesses an exact
  decider accepts are exactly the normalised symbols (`decider_reading`, `card_normalise_mem_le`).

**Scope.**
- The seed concentration, the stopping-set bound, expansion and Proposition P are on paper.
- Excludes inversion hard at exponential precision while these symbols are predictable at
  exponential precision.
- Does not exclude a polynomial inverter for A₅, hardness confined to middle motifs or B ≥ 2, or an
  A₅/solvable separation. Not a lower bound.

## Robust rigidity, puncturing and the transfer of the direct product (paper, refereed; classical in substance; Lean: `lean/RobustRigidity.lean`)

**Claim** (paper, refereed). On the random hosts of §1.13 with expansion, w.h.p. a set of seeds of
mass ≥ 1 − e^{−γn/2} has the following property: for every such z and every word w, t ≤ αm violated
equations imply d(z, w) ≤ 2t/3. The global half is a first moment over pair types: a far type with
few violations would have exponent Ψ ≥ ln 60 − γ, which forces mass > 1 − κ on aΔ ∩ Δa, of size
|C(gh⁻¹)| ≤ 5 or inside Δ, both impossible since Z(A₅) = 1. Puncturing a set S of centres keeps
d ≤ 2t off S. With the direct product this bounds words with few violated equations. The constants
are tiny (α ≤ 1.3·10⁻³⁰), and S₃, A₄ and D₅ satisfy every step. Details are in
`last-gate/HOST-MAP.md` §3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Cosets**: meeting cosets of the diagonal are aΔ and Δa, |aΔ ∩ Δa| = |C(h⁻¹g)|, the normaliser of
  Δ is Δ·(1 × Z), and non-identity centralisers of A₅ have order ≤ 5 (`cosets_of_meet`,
  `card_inter`, `mem_normalizer_diag_iff`, `card_centralizer_le_five`, `coset_alternative`).
- **Entropy**: H(Q) ≤ 3H(ν), D(Q‖ν⊗3) = 3H(ν) − H(Q) exactly, the averaged chain rule, a mass bound
  in place of Pinsker, the constants for κ ≤ 1/100, and the gap Ψ < ln 60 − κ²/100
  (`ent_le_three_ent`, `kld_eq`, `ent_le_chain_A5`, `mul_mass_le_kld`, `f_alpha_le`, `eta_lt`,
  `entropy_gap`).
- **The count**: the expected number of pairs of a type is exactly multinomial(n; k)·multinomial(m;
  Q)/multinomial(4n; 4k) (`card_equiv_comp`, `prob_lineCounts`, `first_moment`).
- **Rigidity and puncturing**: 3d ≤ 2t for every w, and d ≤ 2t after puncturing (`robust_rigidity`,
  `punctured_rigidity`, `hammingDist_le_ext`).
- **Transfer**: r − ⌊2t/3⌋ right root letters (r − 2t punctured), the bound through
  `PlantedReads.combined_bound`, and q ≥ 1/2 + 2ε/3 (1/2 + 2ε punctured) (`card_rightRoots_ge`,
  `transfer_bound`, `transfer_bound_punct`, `q_ge`, `q_ge_punct`).

**Scope.**
- The configuration model, simplicity, the type-count asymptotics and expansion on random hosts are
  on paper; expansion and the absence of far partners are hypotheses.
- Excludes far near-solutions on typical seeds, and the AC⁰[2] decoders of the direct product that
  output words with few violated equations.
- Does not exclude adversarial words, decoders beyond AC⁰[2], or any separation of A₅ from S₃, A₄ or
  D₅. Not a lower bound beyond AC⁰[2].

## Random roots: the transfer for o(n) violated equations (paper, refereed; classical in substance; Lean: `lean/RootSampling.lean`)

**Claim** (paper, refereed). Draw r roots greedily and uniformly among non-conflicting tree-ball
centres, independently of Z. For any fixed set D, E|R ∩ D| ≤ r|D|/(|U| − rL); by Markov and double
counting over (Z, R), Pr[≤ t violated] ≤ e^{−γn/2} + (100/99)·2^a·e^{−rD(1−δ‖p)}/(1 − β/δ),
β = (2t/3)/(|U| − rL). So t = o(n) violated equations need a ≥ (1 − o(1))r advice bits, against
t < 3r/4 with fixed roots, and the same proof gives a Hamming form with no rigidity. Details are in
`last-gate/HOST-MAP.md` §3.8.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The sampler**, as an explicit law on runs: at least |U| − kL centres stay available, each step
  lands in D with probability ≤ |D|/(|U| − (i−1)L), and E|R ∩ D| ≤ r|D|/(|U| − rL) (`card_avail_ge`,
  `stepProb_greedy_le`, `expect_hitCount_le`, `expect_greedy_le`, `sum_wt_greedy`).
- **Markov and double counting**: Pr[|R ∩ D| ≥ δr] ≤ β/δ, and (ρ − ε₀)(1 − β/δ) ≤ P (`markov`,
  `prob_roots_good`, `double_counting`).
- **The theorem**, with robust rigidity and the direct-product tail as hypotheses (`transfer`,
  `transfer_note`).
- **Consequences**: β/δ ≤ √β for δ = √β + r^{−1/2}, D(1−δ‖1/2) = ln 2 − h(δ), the linear case and
  the advice rates (`sqrt_choice`, `kl_one_sub_half`, `kl_one_sub_ge`, `transfer_sqrt`,
  `transfer_linear`, `advice_rate`).

**Scope.**
- The set U, the bound L and the direct product for each fixed set of roots are on paper.
- Excludes the AC⁰[2] decoders of the direct product that output words with o(n) violated equations,
  or within Hamming distance o(n) of Z, with a ≤ (1 − ε)r.
- Does not exclude a ≥ r advice bits, decoders beyond AC⁰[2], or any separation of A₅ from S₃, A₄,
  D₅ or Z₃. Not a lower bound beyond AC⁰[2].

## One-sample magnification: Theorem M2 (paper, refereed; classical in substance; Lean: `lean/OneSample.lean`)

**Claim** (paper, refereed). For a κ-ary host with n = m^δ, one fixed sample of
t = ⌈(2n ln q + 1)/η⌉ outputs separates every pair of image words at distance ≥ ηm. If NP ⊆ P/poly,
a search for a sample witness and a full verification give Gap_ε(H) circuits of size
O_G(n·ℓ^c) + O_G(κm). So a lower bound ω(m), or (C_{G,A} + γ)m, for every δ would give
NP ⊄ P/poly. At high stretch, the single-replacement identity makes distinct image words far
apart, and the same circuit decides exact membership. The method is the sample, search and
compare template of Oliveira–Santhanam, McKay–Murray–Williams and Chen–Jin–Williams. Details are
in `last-gate/HOST-MAP.md` §1.12.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **The single-replacement identity** in any group and for any subgroup, and its form for two
  assignments: agreement on the all-a word and on the one-replacement probes forces agreement on
  every scope (`list_prod_mem`, `prod_eq_of_probes`, `exists_differing_probe`,
  `prod_eq_of_map_pair_eq`).
- **Lemma 1**, by counting samples: at most |P|(m − k)^t samples fail, and
  t ≥ (2n ln q + 1)/η suffices (`card_bad_le`, `exists_separating`, `mul_pow_lt`,
  `exists_sample`).
- **The verifiers**: completeness and soundness of the Gap verifier, and the exact verifier
  accepts y iff y ∈ Im F, for any search that returns a sample witness when one exists
  (`accepts_of_agreeOn`, `not_accepts_of_far`, `gap_verifier`, `exists_gap_verifier`,
  `eq_of_agreeOn`, `exact_verifier`, `exists_exact_verifier`).
- **Chunks and counts**: at most ⌈κ/r⌉ chunks, a table of ≤ 2n^r products, a most frequent pair
  type, and the fraction (2q²)^{−κ} of injective tuples inside it (`exists_chunks`,
  `exists_chunks_regime`, `sum_pow_le`, `card_words_le`, `exists_frequent`, `frac_injective_in`).

**Scope.**
- Circuits, EXT, NP ⊆ P/poly and the distance bound on random hosts are on paper; the distance
  enters the Lean statements as a hypothesis.
- Excludes the targets for Z₂ and Z₃ on every host and for S₃ on random hosts (unconditional
  linear circuits), and any proof that stays valid with EXT oracle gates of fan-in Õ(n).
- Does not exclude the targets for A₅. Not a lower bound. Nothing on the 3-uniform 4-regular host.

## High stretch: counting, calibration and the two-chunk decoder (paper, refereed; classical in substance; Lean: `lean/ChunkThreshold.lean`)

**Claim** (paper, refereed). On random ordered κ-ary hosts with m = n^a and κ > 2a, distinct
suffix lists give distinct image languages for non-abelian G. Counting circuits then shows that
exact membership needs (κ/(a(d−1)) − o(1))m native gates of fan-in d w.h.p., and (κ/a − o(1))m
Boolean gates. With κ = 3(a − 1), the verifier of Theorem M2 costs 4m + o(m) native binary gates,
so (4 + γ)m for arbitrarily large fixed a would give NP ⊄ P/poly. Counting also holds with oracle
gates, so it cannot close the gap. For κ = 2r < 2a, the two-chunk decoder decides exact membership
in linear size for every finite G. Details are in `last-gate/HOST-MAP.md` §1.12.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Distinct scope functions**: equal ordered products force equal lists for a non-abelian group,
  and equal supports for a non-trivial one (`eq_of_prod_eq`, `toFinset_eq_of_prod_eq`,
  `prod_eq_iff_toFinset_eq`, `scopeFun_injective`).
- **Distinct image languages**: with a separating prefix, suffix lists map injectively to image
  languages, (n)_k^m of them (`imageLang_injective`, `image_injective`, `image_supports`,
  `card_images`, `card_images_abelian`).
- **The count**: log r! ≥ r log r − r and the exponent bound behind the circuit count
  (`log_factorial_ge`, `count_exponent`).
- **The two-chunk decoder**: one gauge on any connected chunk graph, the ratio identity, and an
  exact decoder whose candidates are exactly the witnesses (`gauge`, `gauge_prod`, `ratio`,
  `ratio_gauge`, `cand_eq`, `decoder`, `witnesses_eq`, `decoder_exists`, `decoder_tuples`).
- **Dense cuts**: the cut counts and the inequalities of the distinct-support model
  (`cut_half`, `cut_quarter`, `allowed_cut_tuples`, `crossing_fraction`, `prod_le_exp`,
  `choose_ratio_le`, `no_cross_le`).

**Scope.**
- The circuit count itself, Theorem 1, the calibrated verifiers and the random-host limits are on
  paper; the separating prefix is a hypothesis in Lean.
- Excludes counting arguments for the coefficient target (they localise), and hardness of exact
  membership for κ even below 2a.
- Does not exclude the target for A₅ at κ > 2a. A linear bound for random hosts, not an explicit
  one, and not a separation.

## Controls for the coefficient target: derived words, masked verification, the comparator (paper, refereed; classical in substance; Lean: `lean/DerivedWord.lean`)

**Claim** (paper, refereed). A fixed derived word Φ(x) = D₆(x, p) with 63 probes separates uv
from vu in A₅ and vanishes on every solvable group of order 60. So, with the witness as input, the
predicate y_j = Φ(∏_{s_j} z) separates A₅ from all its solvable twins with no search, and passing
the twin test is necessary, not sufficient. Masked packed gates keep the verifier non-constant and
non-unary on the image at no cost. In a predict-and-compare architecture the comparator alone
costs 2L − 1 gates. Details are in `last-gate/HOST-MAP.md` §1.12.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **Derived words**: D_d lies in the d-th derived subgroup, commutes with homomorphisms, and is e
  as soon as one letter is e; Φ is a path of commutators whose side branches are the probes
  (`commutator_eq`, `D_mem`, `map_D`, `D_eq_one_of_eq_one`, `phiOf_one`, `phiOf_path`).
- **Solvable groups**: each strict step of the derived series of a finite solvable group at least
  halves the order, so D₆ ≡ e on every finite solvable group of order < 64, in particular of order
  60 (`two_mul_card_le_of_lt`, `derivedSeries_bot_or`, `derivedSeries_eq_bot_of_card_lt`,
  `D_eq_one_of_card_lt`, `D_six_eq_one`, `phiOf_solvable`).
- **A₅**: on {0, …, 4}, with u = (2 3 4), v = (1 2)(3 4) and the 63 probes found in refereeing,
  every stage separator equals u, so Φ is the sixfold commutator with u;
  Φ(uv) = (1 3)(2 4) ≠ Φ(vu) = v, Φ(e) = e and the image of Φ has 7 elements; the depth-two word
  D₂(x, (2 3 4), (2 4 3), (0 1)(3 4)) also separates uv from vu (`stage_eq`, `phi_eq`,
  `u_mul_v_ne`, `phi_ne`, `phi_one`, `phi_uv_vu`, `card_image_phi`, `phi2_ne`). The kernel
  evaluates base-5 codes, proved equal to the permutations.
- **Wrapped scope functions**: on A₅, distinct lists of distinct indices give distinct functions
  z ↦ Φ(∏ z); on the solvable twins they are all e (`eq_of_wrapped`, `wrapped_ne_A5`,
  `wrapped_solvable`).
- **Masked verification**: on all inputs, the flag of any tree of packed gates is the conjunction
  of the leaf flags, so the verifier accepts iff every prediction matches; the mask table b ⊕ c is
  unary in neither input, and so is every node mask over disjoint subtrees (`Tree.eval_flag`,
  `accept_iff`, `Tree.eval_mask`, `cmp_self`, `xor_table`, `Tree.node_mask_not_unary`).
- **The comparator**: an output of a fan-in-two circuit that depends essentially on N sources needs
  N − 1 gates, so total equality of two L-vectors needs 2L − 1 (`Circuit.card_supp_le`,
  `card_le_gates_add_one`, `comparator_gates`).

**Scope.**
- The vanishing of D₂ on the solvable groups of order 60 (derived length ≤ 2), the k-wise
  uniformity of the masks, the counting of predictor circuits, Theorems 4 and 5 and every
  asymptotic statement are on paper.
- Excludes arguments that charge constant or unary aggregation gates, and separations drawn from
  the twin test alone.
- Does not exclude the target of Theorem M2 for A₅. Controls, not a lower bound.

## Degree ≤ 4 exactly for F_H: fixed shared letters, the claw and the small-error bound (paper, refereed: `last-gate/HOST-MAP.md` §3.2⁗; Lean: `lean/DegreeFourLocal.lean`)

**Claim** (paper, refereed). Let Hom(G, K) = 0 and let the outputs within Γ-distance 20 of the
incidence cycles of length ≤ 16 take every joint value on Im F_H (hypothesis (U)). Then no
non-zero function of degree ≤ 4 vanishes on Im F_H: AI_p(4) holds, w.h.p. on random hosts, for A₅
at every p. Only Hom(G, K) = 0 is used, so it holds for Z₃/F₂, A₄/F₂ and S₃/F₃ as well. The earlier
statement that perfectness enters at degree 4 is false for exact AI: it described the kernel of
the full derivative, which the proof avoids. Details are in `last-gate/HOST-MAP.md` §3.2⁗.

**Proved in Lean** (no `sorry`, no `native_decide`; the audit checks 19388 declarations,
standard axioms only):
- **One line, fixed shared letters**: for every r ≥ 1 and arbitrary fixed letters, the r-fold
  reset difference of f(a₀x₁a₁⋯x_ra_r) in the private letters vanishes only for constant f
  (r = 1 with no hypothesis); the same for every set of private slots of a ternary product
  (`const_of_lineDiff_one`, `const_of_lineDiff`, `lineDiff_injective`, `const_of_tern`,
  `tern_injective`).
- **The augmentation ideal**: I·I = I and I^r = I over a field (`augIdeal_mul_self`,
  `augIdeal_pow`).
- **The tensor form**: for any number of lines with disjoint private letters, the joint reset
  difference is the tensor product of the one-line operators and is injective on functions
  anchored in each output (`tensorOp_eq_zero`, `tensorOp_injective`, `multiDiff_eq_tensorOp`,
  `multiDiff_eq_zero`, `multiDiff_injective`).
- **The anchored decomposition**, which exists and is unique for any finite index type
  (`existsUnique_anchoredDecomp`, `blockDegLE_iff`).
- **The claw**: if the six-leaf difference of h(g, y) + l(y) vanishes for all central letters and
  leaves, in any slots and any order of the centre, then h = 0 and l = 0 (`separation`, `claw`).
- **The kernel of the full derivative**: the nine-variable reset kills every Φ(y₁⁻¹y₀, y₂, y₃),
  and the indicator [y₁⁻¹y₀ = g][y₂ = h][y₃ = k] with g, h, k ≠ e is not of block degree ≤ 3, over
  A₅ for every non-trivial ring (`clawOut_ratio`, `clawOut_ratio_update`, `nine_reset_eq_zero`,
  `not_blockDegLE_obsPoly`, `obstruction_A5`).
- **Small error**: a non-zero function of block degree ≤ D is non-zero on at least a fraction
  q^{−D} of inputs; the pullback through F_H has degree ≤ 3d in the hidden letters, so exact AI
  gives R-AI_p(4, ε₀) for ε₀ < q^{−12} (`exists_completion`, `exists_ne_zero_of_blockDegLE`,
  `pow_le_card_ne_zero`, `blockDegLE_hostMap`, `pow_le_card_pullback`, `eq_zero_of_rare`).
- **A₅ instances**: `const_of_lineDiff_A5`, `const_of_tern_A5`, `multiDiff_eq_zero_A5`,
  `claw_A5`.

**Scope.**
- The forest-cover lemma, Theorem 3.2⁗ itself and the random hosts are on paper; exact AI is a
  hypothesis of the small-error statement in Lean.
- Excludes the claw as an obstacle to exact AI_p(4), and a twin separation from exact AI at
  degree ≤ 4.
- Does not exclude (AI_p) at degree ≥ 5, nor a role for perfectness in the robust quartic
  analogue. Zero-error only: no FOOL, nothing on AC⁰[p], nothing at P/poly.

## Tree-like Res(⊕): an exponential lower bound for almost all wirings, for 3-forcing predicates (Lean: `lean/TreeResLin*.lean`)

**Claim.** For a predicate in which any 3 positions can be set to force either output bit, such as maj5, consider all but a 128K⁴/n fraction of wirings (K = 4e⁵Δ). For each of them, every tree-like Res(⊕) certificate that a public state has no lived history has size 2^(Ω(n)). No computational assumption is used.

**Proved in Lean** (no `sorry`; the audit checks 2270 declarations, standard axioms only).
- **The model.** Linear clauses over GF(2), tree-like Res(⊕) proof trees and parity decision trees, with soundness and size-preserving conversions both ways. Also a general Prover–Delayer lemma: a Delayer that scores K points forces 2^K leaves.
- **`pdt_lower_bound`.** For a 3-forcing predicate on a wiring satisfying `Expands S s`, every refutation has at least 2^K leaves whenever 4K ≤ 3s.
- **`treeResLin_exp_linear`, `treeResLin_exp_linear_maj5`.** The random-wiring statement, with size ≥ 2^⌊n/(2M)⌋ and M = ⌈64K⁴⌉. It reuses `card_not_expands_le`. Refutations exist for unsatisfiable targets (`canonCNF_pdt_complete`), so the bound is not vacuous.
- **What the bound for xorAnd must use.**
  - `xorAnd_not_forcing`: xorAnd is not 3-forcing.
  - `xor5_pdt_refutation`: pure parity has the same resolution lower bounds, yet a parity-tree refutation with 32m + 1 leaves.

  So a bound for xorAnd must use its x₃x₄ term. It is stated as `XorAndTreeResLinHard` in `TreeResLinScaffold.lean`.

**Scope.**
- **Constants.** The exponent is about n/(1.6·10¹³Δ⁴). It is consistent with the measured guess-and-determine rates for xorAnd, which are an upper bound for a different predicate.
- **maj5 and the one-way side.** maj5 correlates with its inputs, which weakens it as a one-way predicate. Joining a forcing part to a resilient part is the next step.
- **Next.** Regular and DAG-like Res(⊕).

## The dichotomy holds with oracles; the compiler has linear size (Lean, `lean/Oracle.lean`)

**Proved** (no `sorry`, standard axioms only).
- `dichotomy_relativizes`: for every system whose step may query any oracle (`List Bool → Bool`), adaptively, `owfComplete_iff_moves`, `dichotomy_all_systems` and `secret_needs_noncommuting` hold verbatim. `dichotomy_relativizes_oneQuery` covers the single-query form.
- `prediction_excludes_secret_rel`: the guarded-network theorem holds with the Goldreich predicate given as an oracle.
- `flip_side_depends_on_oracle`: an oracle can decide which side of the dichotomy a system falls on, but never breaks the dichotomy.
- `compiler_size`: the universal compiler uses 2(n+G)+2m copies, total wiring at most 6·(2(n+G)+2m), and admissible histories of exactly 2(n+G)+2m lessons. All three are linear in the circuit size.

**Scope.** The content is combinatorial: the dichotomy and the circuit embeddings hold for oracle-augmented systems. No statement involves running time or a complexity class, so there is no Baker–Gill–Solovay-type consequence and no constraint on separations of complexity classes. `compiler_size` bounds sizes, not running times.

## Bridge M5: b carried across lessons; the key equivalence on the real device for lives of the honest shape (Lean + simulation, `lean-native/M5/`)

**Claim.** b only rises, by 1/10 per protected MARK section up to 11/10, and only in FIRE batches whose pulses arrive on several dates. Race cells keep b = 2/25. With one change to M4, the guard `oE` arriving at 49/20 instead of 7/10, carrying b changes nothing observable. The native key equivalence then holds on the real device with b never reset, for lives of the honest shape.

**A correction.** An earlier reading attributed M4's failure under carried b to the drift of b itself. The cause is the guard's timing. With the guard at 7/10, the tree roots reach the readout 0.78–0.90 after its FIRE, and each such lesson adds two protected MARK sections there. The bounded interface that reading proposed is not needed by the device: its flagged failures were extra doses on `oE`, a port already at its `Net` cap.

**Validation.**
- The single-cell simulator is identical bit for bit to `cell.py`.
- Event-exact network runs with b carried: 36/36 bounded histories exact on every port, and 24/24 unbounded 47-lesson lives with no functional failure.

**Proved in Lean** (no `sorry`, standard axioms only).
- `skewedFireStepCarried`: the skewed FIRE step at any carried b in [0.07, 1.1].
- `sameDateStepWide` and `skewedFireStepBand_at`.
- The b invariant along every life.
- **`native_keys_iff_preimage_star`**: the key equivalence on the real device, for lives of the honest shape (each pair at most twice; E, R, F at most once).

**Open.**
- **`CarriedTimingStar`.** The per-predicate network timing certificate, checked numerically with minimum margin 0.40.
- **Removing the bounded-shape condition.** It is needed by the proof, not by the device.

**Update** (`M5/Cert.lean`, `NetCert.lean`, `StarB.lean`, `Device.lean`, `CertXorAnd.lean`, `CertMaj.lean`). The timing statement now follows from a decidable network certificate (`netCertB_sound`), with a recovery budget tracked along the life. 1944 local certificates for xorAnd and MAJ5 are checked in Lean, and 352 bounded lives pass numerically. `native_keys_iff_preimage_device` holds assuming the certificate on the histories considered. Two points stay open: the certificate's coverage of all reachable states, and lives that repeat E after R, which break the readout physically.

**Coverage by the lower cells** (`M5/CoverTab.lean`, `M5/Cover.lean`). Proved, with no `native_decide` and standard axioms only:
- **`netCertB_of_upper`.** On every device of the box, for every predicate and wiring, the race cells and, per output, the `U'`, `U` and detector cells meet `NetCertB` along every life of the honest shape. So the certificate of `D*` follows from that of the tree nodes and readouts (`UpperCert`), and so does the key equivalence (`native_keys_iff_preimage_upper`).
- **Method.** A cone abstraction: each lower batch is built from its sources' windows, so coverage holds by construction. `phaseB` puts the honest-shape states in closed form. In each phase every lower batch is one of 292 table entries, checked by `decide +kernel`.
- **Budget.** Allowances are at most 3/10 except one `U` batch, which needs 0.3575 for wirings that repeat a variable. That batch is paid by a budget potential.

**Still open:** `UpperCert`, the 62 tree nodes and the readout of each output, per predicate. With these windows it passes numerically on the 352 lives, with largest allowance 0.38.

## Bridge M4: timing between cells; the native key equivalence on the native network (Lean, `lean-native/M4/`)

**Claim.** Run in kernel-R's native semantics, the native gadget's network realises every gadget lesson cell by cell. Hence lived histories correspond exactly to preimages on the native network, for every device in the ±0.3 % box.

**Proved in Lean** (no `sorry`; the 29 main theorems use only the standard axioms).
- `Network.lean`: the native execution of one lesson of any `Net`, composed cell by cell through kernel-R's acyclic-network lemma (`phys_eq_of_cells`).
- `Latency.lean`: the FIRE-date window and 7 rational latency certificates.
- `Gadget.lean`: arrival and FIRE windows for every cell type and lesson (`timing_*`). In the read lesson, at depth 5, the root fires in [1.833, 2.441] and the readout in [1.96, 2.922]. The worst slack is 0.131. Then `gadget_M4CoincidenceOn` and **`native_keys_iff_preimage`**, whose only hypothesis is a `Device` in the box.
- `SkewFire.lean` (with `SkewFlow`, `SkewTimeline`, `SkewRun`): `skewedFireStep`, M1's FIRE branch for pulses on different dates, with a minimal arrival lead of 1/20. All M4 certificates use leads ≥ 0.055.
- **Design change:** the physical OR cells use gains 39/10 with cap count 1. Gains of 2 break the readout when one read lesson follows another. `fire_match` and `step_match` show the `Net` model is unchanged. No re-timing cell is needed.

**Open.**
- **Drift of b across lessons (bridge M5).** M4's interface restarts each lesson at b = 2/25. On the real device b carries over. Only the guard `oE` needs to move, to 49/20; see the M5 section above.

## The M3 gadget's cells match the native cell along admissible histories; only M4 remains (Lean, `lean-native/NativeGadgetM2.lean`)

**Claim.** Every cell of the native gadget behaves as its `Net` counterpart on every (state, lesson) pair that an admissible history presents. Hence the native gadget's key ↔ preimage equivalence holds assuming only the timing between cells (M4).

**Proved in Lean** (no `sorry`; the 42 main theorems use only the standard axioms).
- `NetMatchOn`, `agreeOn`: M2's agreement on an invariant set.
- `race_table`, `det_table`, `read_table`: the per-cell pulsed-set table along admissible histories.
- Native parameters per cell type (dose 3/5, cap 4), each certified for the ±0.3 % box by a `decide +kernel` interval check, with slack 8–25 %.
- `gadget_M2CellMatchOn` and **`native_keys_iff_preimage_M4On`**.
- `gadgetCells_not_M2CellMatch`: the unrestricted `M2CellMatch` of the M3 scaffold is false for native cells, because non-admissible orders can make a native detector fire where the `Net` cell stays silent. The restricted form is what the key equivalence needs.

**Remaining.** M4, the timing between cells along admissible histories.

## Bridge M3: a gadget made only of native cells keeps the key equivalence (Lean: `lean/NativeCells.lean`, `lean/NativeGadget.lean`)

**Claim.** There is a gadget whose cells all have at most 3 ports and threshold 0, or threshold 1 with cap 1. That is exactly the fragment the native cell realises (bridge M2). For Goldreich's function and for every circuit, the gadget keeps the same correspondence between lived histories and preimages as the original gadget.

**Proved in Lean** (no `sorry`; the audit covers 2811 declarations, standard axioms only).
- `Net.NativeCells` defines the native fragment, and `Net.step_eq_cell` decomposes one network lesson cell by cell. Each cell then acts as M2's single cell on its pulsed ports.
- **Design.** With θ ≤ 1, firing alone cannot compute an AND, so the gadget computes it with a write: a detector writes its port only when its inhibitor (an OR of the disagreeing literals) is silent. A read lesson carries the written minterm through 2-input OR trees and erases it. This works for arbitrary per-output predicates and any wiring.
- `keys_iff_preimage`, `key_iff_sat`, `gold_key_iff_sat`: histories reaching `post y` correspond exactly to preimages of y. The constraint system is the same as `HardHalf.goldCSP`, so the resolution bounds apply unchanged.
- `circuit_transfer`, `converse_transfer`, `goldEmbedding`: the circuit compiler, both counting inequalities, and a `Universal.Embedding`.
- **Size.** 2n + 159m cells (the original gadget has 2n + 35m), keys of length 2n + 3. Logic depth: 2 non-learning layers in the write lesson, 5 in the read lesson.

**Findings.**
- **The original two-port race cell has no native counterpart, even on reachable states.** It would need one dose to at least double a gain, but e^dose ≈ 1.82 < 2. The new race cell has a third port and satisfies M2's matching condition as stated.
- **Detector and readout cells are realisable only on reachable states.** M2's matching condition must therefore be stated on an invariant set.

**Open, as named statements in `NativeGadgetScaffold.lean`.**
- `M2CellMatch`: M2 at the reachable (state, pulsed set) pairs of each cell. As stated it is too strong: it also covers states reached by non-admissible orders, where a native detector fires and the `Net` cell does not. So it is false for native cells, and `native_keys_iff_preimage` in the scaffold is vacuous for them. The follow-up proves the restricted form along admissible histories, which is all the key equivalence uses.
- `M4Coincidence`: timing between cells.

`native_keys_iff_preimage`, the key equivalence for the native network, is proved from these two statements.

## Bridge M2: the native cell realises a discrete lesson system, and the dichotomy applies to it (Lean, `lean-native/NativeLesson*.lean`)

**Claim.** If lessons are spaced, kernel-R's native cell executes, lesson by lesson, a discrete system of whole doses with certified cap counts. That system satisfies the dichotomy: without competition the final gains are given by a formula of the curriculum, and with a moving lesson the system is circuit-complete. This holds for every device in the ±0.3 % box, and for any device with a 1/8000 margin around its own firing level.

**Proved in Lean** (no `sorry`; the 39 main theorems use only the standard axioms).
- `native_lesson_step`, `native_lesson_run` and their uniqueness versions: the step-for-step realisation, with b unchanged along any spaced lesson sequence.
- `native_final_formula`, `native_owfComplete`, `native_dichotomy`: the two halves for the native cell.
- `agree`, `nativeRace`: agreement with a one-cell `Net` for θ ≤ 1 at fan-in ≤ 3, including the race cell.
- `one_dose_cap_fires`: a port that caps in one dose always fires, so cap-1 cells with θ ≥ 2 need a re-design (bridge M3).
- `t2BoxMargin`, `box_realises_nominal`, `nominal_dichotomy`: every device in the ±0.3 % box realises the same nominal system. The proof is a certified rational interval check over 1152 cases, run by `decide +kernel`.
- `device_realises_own_system`, `device_dichotomy`: the per-device version, needing only a 1/8000 relative margin.

**Scope.**
- **Remaining box dependence.** It is only in M1's hypotheses: `BatchConfig` thresholds, rest, the b band, spacing ≥ 24, same-date pulses.
- **How the boxes compare.** The box in the M1 statement perturbs fewer constants than the 41-constant simulation box of `dichotomy/native-robustness/`. Aligning the two is the next step.
- **Still open.** Bridges M3 (a fan-in-3 gadget), M4 (timing at depth) and M5 (spacing in long lives) remain.

## Universality for every deterministic system (Lean: `lean/Universal.lean`)

**Claim.** Take any deterministic system and compose copies of it, where a lesson may depend on a bounded number of other copies. Such compositions can carry every Boolean circuit exactly **if and only if** some lesson moves some reachable state. With the polynomial running time of the maps, argued on paper, they then carry every one-way function.

**Proved in Lean.**
- `owfComplete_iff_moves`: `OWFComplete T ↔ ∃ reachable s, ∃ a, T.step s a ≠ s`, where `OWFComplete` is the historical alias of `CircuitComplete`: it imposes no running-time condition on the maps. The compiler `circuitEmbedding` is 6-local. Each copy serves as a write-once flag, and each wire is carried on two rails.
- `Embedding.paths_iff_preimage`, `Embedding.transfer`, `Embedding.converse_transfer`: in a compiled system, the admissible histories reaching the public state of y correspond exactly to the preimages of y. Both counting inequalities hold for every adversary.
- `owfComplete_of_race`: a race (the first of two lessons decides a recorded bit) suffices. `counter_no_race_but_owfComplete` shows a race is not necessary: composition itself creates the non-commuting pair (`Embedding.not_commuteOn`).
- `not_owfComplete_of_frozen`: a system in which no lesson moves any reachable state embeds only constant circuits.
- `dichotomy_all_systems`: the three statements together, for every system and every curriculum.
  - Without competition, the final state is predictable and every admissible history is a valid path.
  - With a race, recovering a history is equivalent to inverting an arbitrary circuit.
  - A frozen system carries nothing hard.
- `netRace`, `dichotomy_net`, `goldEmbedding`: the guarded network is an instance. Here a single native network embeds every circuit with at least 2 wires.
- `Audit.lean` checks 1938 declarations of the package (including `Universal`) and finds only the standard axioms.

**Scope** (details in `lean/notes/Universal_results.md`).
- **Resource bounds.** The maps are explicit and of linear size, with 2(n+G)+2m copies (`compiler_size`). Their polynomial running time, hence the equivalence with one-way functions in the cryptographic sense, is argued on paper, not proved in Lean.
- **Starting state.** Copies start at a reachable state. A setup phase from the initial state is not formalised; it is not needed when that state is the initial one, as in `netRace`.
- **One network.** A composite of network copies is not proved to be a single `OrderNecessity.Net`. The single-network statement is `goldEmbedding`.
- **Hardness.** Circuit-completeness is a reduction. That some circuit family is hard to invert remains the one-way-function assumption.

## MAJ5∘XOR₃: one predicate for both the proof bounds and one-way resilience (Lean: `lean/MajXor*.lean`, `lean/PCSubst.lean`; checked: `hardness/majxor/`)

**The predicate.** 15 inputs in 5 blocks of 3. Each block gives its parity, and the output is the majority of the 5 parities. It is 2-stifled, balanced, of algebraic immunity 3 and 2-resilient. r = 3 is the smallest block size with resiliency ≥ 2.

**Proved in Lean** (no `sorry`; standard axioms only; `PangDegreeSize` is now proved, see the Pang section below).
- `ext_csp_iff`, `mx_keys_iff_preimage`, `mx_nativeCells`, `mx_size`. The native gadget (`NativeGold.net`, unchanged) runs on an extended CSP in which the 5m block parities are extra race bits, forced by XOR checks. Lived histories correspond exactly to preimages of MAJ5∘XOR₃. Size: 2n + 964m cells, logic depth unchanged.
- `stifled2_majXor` for every r ≥ 1.
- `majXor3_pc_degree`: PC degree > s/(1092·d₀) on expanding wirings. With `PCSubst` (Boolean and local completeness, substitution), the bound carries over to the extended CNF (`ext_pc_degree_char2`).
- `pc_hardness_random15`, `ext_pc_hardness_random`: the random-wiring version for 15-ary scopes.
- `resLin_ext_random_unconditional` (`PangBridge.lean`, from Ahmed's formalisation of Pang's relation): Res(⊕) size exp(Ω(n)) on the extended CNF for almost all 15-wirings, and `resLin_certifies_no_mxkey`.

**Measured** (fits at small n).
- CDCL: log₂ time ≈ 0.32–0.40·n.
- Gauss–Jordan CDCL: 0.36–0.42·n, never faster than plain CDCL.
- Guess-and-determine: 0.60–0.62·n, against 0.09–0.16·n for xorAnd.
- At equal time (about 60 s), r = 3 stops near n ≈ 45–50, xorAnd near n ≈ 200–300.
- **r = 2 is broken:** a spectral attack plus clean-up finds preimages in polynomial time at Δ ≥ 2.

**The noisy-quadratic structure** (`hardness/majxor/noisy-quadratic/`). MAJ5 equals 1 + e₁ + e₂ of the block parities except on all-equal blocks, so each output is a quadratic equation true with probability 15/16. Three attacks fail at linear stretch:
- Degree-2 linearisation keeps an n-dimensional null space at every m.
- The noisy outputs are unobservable, and the exact relation has degree 7.
- The spectral attack that breaks r = 2 sees no signal up to n = 2000 for Δ from 1.5 to 10, because 2-resilience kills every Walsh coefficient of weight ≤ 2.

The known sub-n² tools act only from m ≳ n^1.5.

**Scope.**
- Pang's relation is used through Ahmed's Lean proof (a pinned dependency), not re-proved here.
- The random version covers r = 3 only.
- The general-field transfer loses a factor r.
- The constants are astronomical (M ≈ 10³³Δ⁴).

## General Res(⊕) without Pang's relation: exp(Ω(n)) by Braun's method (Lean: `lean/BraunPort/`, `lean/Braun*.lean`; notes: `lean/notes/ReslinUnconditional.md`)

**Status.** Proved in Lean with no named hypothesis (no `sorry`; the audit checks 7015 declarations, standard axioms only). Braun's generic CNF subspace criterion (K. Braun, arXiv:2609.23015 v2, Theorem 9.1; preprint, not peer-reviewed) is used through his own Lean code, vendored unmodified up to import paths in `lean/BraunPort/` (MIT, Copyright (c) 2026 Kamil Braun).

**Unconditional versions** (a = (1024(5d₀)²)² at arity 5, a = (4^15(15d₀)²)² at arity 15).
- `resLin_braun_expanding_lin`: on a wiring with `Expands S s`, variable degree ≤ d₀ and m ≤ Δn, for every 3-forcing P (maj5) and every y, every DAG-like Res(⊕) refutation of the canonical CNF satisfies exp(n/(128Δa²M²)) ≤ 2(3·size + 32m), for any naturals M, h ≥ 2 with h − 1 ≥ 1024Δa²(1 + ln M), 72d₀(4h+2)n ≤ 64Δa²M·s, 360d₀ ≤ s ≤ n, n ≥ 64Δa²M². With d₀ = O(1) and s = Θ(n) the conditions on M, h are independent of n: size **exp(Ω(n))**.
- `resLin_braun_random_lin`: uniform wirings (the model of `pc_hardness_random`), all but a 128K⁴/n + e·n·2^−(d₀+1) fraction; with d₀ = 2log₂n + O(1) one needs M = Θ(d₀ log d₀), and the size is **exp(Ω(n/(log¹⁰n·(log log n)²)))**.
- `resLin_ext_braun_expanding_lin`, `resLin_ext_braun_random_lin`: the same for the learner's extended CNF of MAJ5∘XOR₃ (15-wirings, 1092 in place of 72), via substitution of the block parities at the Res(⊕) level (`resLin_ext_pullback`).
- Parametric forms: `resLin_braun_linear`, `resLin_ext_braun_linear`: exp((h−1)(k−w)²/n) ≤ 2C(k,w)(3·size + 32m).
- Superseded: `resLin_braun_expanding`, `resLin_braun_random` (union-bound density, exp(Ω(√n)) and exp(Ω(√n/log⁵n))).

**The statement for a referee (`lean/Statement.lean`).** The file has only textbook definitions (CNF, wiring, the CSP's canonical CNF, expansion, degree, 3-forcing) and Braun's AffineDAG system, restated semantically. In that system each line is a disjunction of affine equations over 𝔽₂, implied either by one clause of the formula or by two earlier lines. This is at least as strong as DAG-like Res(⊕): `resLin_isRefutation` maps every Res(⊕) refutation to one of the same size. The file also gives the theorems, each with a one-line proof from `lean/StatementProof.lean`.
- `affine_lower_bound`: with explicit constants c = 1/(128AM²), N₀ = 64AM² (A = Δ(1024(5d)²)⁴, M = ⌈2B ln 2B⌉ + 2, B = 4620dσ), every AffineDAG refutation of size S satisfies exp(c·n) ≤ 6S + 64m.
- `affine_size_expander_asymp`: ∃ c > 0, ∃ N, ∀ n ≥ N, size ≥ exp(c·n) on bounded-degree expanders.
- `affine_size_random_asymp`: ∃ c > 0, ∃ N, ∀ n ≥ N, at most a (128K⁴+3)/n ≤ 1/2 fraction of uniform wirings have a refutation of size < exp(c·n/ln¹²n). Here d₀ = 2(⌊log₂n⌋+1) + ⌈55Δ⌉ is chosen inside the proof.
- The proved N for the random corollary is ≈ 10^101 (Δ = 1). The non-asymptotic theorem applies from n ≈ 10^85, and forces size ≥ e^100 from n ≈ 10^88.

**The chain.** Braun's criterion bounds the size by the dimension of a degree-k space separated from the low-degree consequences of the CNF. The Mikša–Nordström operator fixes the multilinear monomials with empty MN support and kills every derivable line (`Frame.mn_separated`), so these monomials span such a space. **Density at k = Θ(n) (L4)** is proved by alteration rather than by Harris/FKG and local LYM: the k-sets contain on average at most 32m(ρ²k/n)² witnesses (connected constraint sets with enough hits, counted by covering walks; `sum_wcount_le`); deleting one variable per witness leaves a good (k−w)-set, whence C(n, k−w) ≤ 2C(k,w)·#good (`card_good_ge`), and C(k,w) ≤ e^{w(1+ln(k/w))} (`choose_le_exp`) is e^{O(k²/n)} for w = Θ(k²/n), k = Θ(n).

**Scope.** exp(Ω(n)) on *uniform* random wirings, without the polylog loss (which comes from the maximum variable degree d₀ = Θ(log n) in Braun's occurrence condition), follows from Pang's relation, machine-checked by Attia Ahmed (`resLin_hardness_random_unconditional`, `resLin_ext_random_unconditional`; see below). On bounded-degree expanders the two methods give independent proofs of exp(Ω(n)). Constants are astronomical (a² ≈ 4·10¹⁷d₀⁸).

## General Res(⊕): a linear PC degree bound in Lean, and an exponential Res(⊕) bound through Pang's relation (`lean/LemmaG*.lean`, `lean/PangBridge.lean`, `hardness/reslin-general/`)

**Status.** Lemma G and its random-wiring version are proved in Lean, with no `sorry`, standard axioms only. Pang's degree–size relation (arXiv:2610.00837, Thm 1.1 with p = 2, r = 1; a 2026 preprint, not peer-reviewed) is stated as `PangDegreeSize` in `LemmaGScaffold.lean` and is now **proved** (`pangDegreeSize_holds`, `PangBridge.lean`) from Attia Ahmed's machine-checked Lean proof of Pang's Theorem 1.1 at p = 2, r = 1 (github.com/Attia-Ahmed/resxor-degree-size, Apache-2.0, a Lake dependency pinned to commit 108c04e). The bridge runs Ahmed's simulation (Pang's Prop. 5.1) on our `ResLin` derivations directly, so no proof is translated and the size factor is 1. It also shows that Ahmed's standard PC from Q(F) is contained in our PC from the clause polynomials (`std_to_pc`), so our `¬ PCRefutes` gives his hypothesis. The audit, which now also covers the imported `ResXor` modules, checks 7329 declarations.

**In Lean.**
- `PCBasic`, `PCReduce`: Polynomial Calculus over any field with Boolean axioms, its soundness, clause polynomials, Razborov's criterion, and normal forms.
- `PCExpander`: the Mikša–Nordström theorem (Thm 3.8) in the case used here (`Frame.mn_no_refutation`).
- `lemmaG_degree`: for every target and every field, PC degree > (1−2ε)s/(6·d₀·C(k−1,2)). `lemmaG_forcing3` gives degree > s/(72·d₀) for 3-forcing predicates such as maj5 on `Expands` wirings.
- `pc_hardness_random`, `maj5_pc_hardness_random`: for all but a (128K⁴ + 144MΛ)/n fraction of wirings, PC degree > ⌊n/(72MΛ)⌋. A union bound on variable occurrences replaces the bounded-degree hypothesis.
- `ResLin` (DAG-like Res(⊕)) with its soundness. `resLin_hardness_random_unconditional` gives Res(⊕) size ≥ exp(⌊n/(72MΛ)⌋²/(2048n)) for all but a (128K⁴ + 144MΛ)/n fraction of uniform random wirings, for every 3-forcing predicate, and `resLin_certifies_no_key` links refutations to "post y has no lived history".

**The chain.**
1. **The object.** A 2-stifled predicate: for every pair of positions and either output bit, the other positions can be fixed to force that bit. For k = 5 this is `Forcing3` of `lean/TreeResLin*.lean`; maj5 is an example. The wiring has bounded variable degree and |N(T)| ≥ (k−1−ε)|T| for |T| ≤ s, with ε < 1/2. `Expands` gives this with ε = 1/4.
2. **Lemma G.** For every target y, Polynomial Calculus over every field (GF(2) included) needs degree > (1−2ε)s/(6·d₀·C(k−1,2)) = Ω(n) to refute the canonical CNF. The proof applies Mikša–Nordström, Thm 3.8 (no excluded clauses; (k−2)-subsets of the scopes as variable groups). The core step was checked exactly: 0 violations on the 59 small clusters where a constant fix exists.
3. **Pang** (machine-checked by Ahmed, bridged in `PangBridge.lean`). PC degree > D ≥ max(32, 8w) gives Res(⊕) size ≥ exp(D²/(2048n)). Hence size exp(Ω(n)) for DAG-like Res(⊕).
4. **The learner.** `key_iff_sat` and the native gadget of `lean/NativeGadget.lean` cover any 5-input predicate. Certifying that a public state cannot be forged is therefore exactly refuting this CNF.

**Scope.**
- **Constants.** The provable constants are tiny: degree > 4·10⁻¹¹·n at k = 5, Δ = 1.5, from the first-moment expansion bound. The bound is exponential only asymptotically. Measured expansion is much better (smallest zero-boundary sets of size 14, 42, 135, 470 at n = 1000–8000), but that is evidence from a greedy search, not a proof.
- **Small sizes.** Exact PC degrees at n ≤ 30 sit at axiom degree + 1 for every predicate and show nothing at those sizes.
- **xorAnd.** For xorAnd the lemma stays open. Constant, affine and polynomial repair arguments all have zero boundary on random wirings up to size 200, because chains of constraints share linear variables.
- **Cost on the one-way side.** All 97,536 five-input 2-stifled predicates correlate with a single input (≥ 1/4). The composition MAJ5∘XOR_r is 2-stifled and (r−1)-resilient, at arity 5r. It is being evaluated as the learner's predicate.

## A wide tolerance box for the native bridges, with competition kept (checked, `dichotomy/native-robustness/wide-box*/`)

**Question.** How wide can the fabrication box be, all 41 constants of `model/CELL.md` perturbed independently, if the law stays fixed and only design parameters are chosen? The design parameters are gains, caps, dose grids, pulse skew, spacing, the b range and which cells learn.

**Bridges M1, per-device M2 and M4 at depth 4** (`wide-box/`).
- With design A, all three hold up to **±7.76 %**, a certified worst case. They hold at ±1 % and ±3 % with two different designs.
- **M2 has a ceiling from the law itself: ±8.139 %**, if all devices of the box must share one fire/silent table. The proof takes a few lines from `CELL.md`.
- M4 binds first: 7.79 % at depth 4, 7.40 % at depth 5 and 7.02 % at depth 6, unless a clock or re-timing input is added.
- M1 is limited by design, not by the law.
- **At ±10 %** M2 and M4 fail for every design.

**Competition kept** (`wide-box-competition/`). Designs A and B have no non-commuting pair of lessons (exhaustive check), so they fall on the predictable side. Designs that keep genuine competition:

| Mechanism | Best certified box |
|---|---|
| Race inside one cell, winner readable in the cell | 5.01 % (ceiling 5.04 %) |
| Race inside one cell, winner stored but not readable | 8.09 % (→ 8.139 %) |
| Composition: a flag cell drives two guarded learners | 8.139 % (the ceiling) |
| Temporal competition (blocked regime), b₀ = 0.08 | 7.16 % |
| Temporal competition, b₀ chosen by design | 10.82 % (law ceiling 1/9 ≈ 11.11 %) |

The temporal mechanism goes past 8.139 % because its outcome is stored in b and read by timing. The price is a refractory time that grows like 1/b₀.

**If devices may differ** (the per-device statement proved in Lean), M2 has no ceiling. The margin holds on 99.6–100 % of devices at any width, and 99.6 % of nominal devices keep competition at ±20 %. The price is that a fixed curriculum no longer gives the same table on every device: each device would need calibration.

**Validation.**
- An exact certificate.
- 801 sampled devices per box.
- Event-exact runs at the worst points and on a constructed worst-case device.
- An event-exact failure just past each ceiling.
- The event-exact runs added one M1 condition: ERROR must start after every pulse of the lesson has ended.

## The history ring: first-writer-wins as zero products does not raise the PC degree (checked, `hardness/history-ring/`)

**Question.** In the history ring, two lessons that share a port multiply to zero (x_a·x_b = 0), so monomials are packings. Does this raise the polynomial-calculus degree D needed to refute a forgery of the natural key, relative to the mode K* of the face count?

**Measured** (exact closures over F2 and F3, clean far forgeries; K* from the exact face profile, MCMC at m ≈ 96).

| m | 31.5 | 50 | 57 | 96 |
|---|---|---|---|---|
| D | 2–3 | 3 | 3 | ≥ 3, open |
| K* | 5.75 | ≈ 9.2 | 10 | ≈ 17.4 |
| D/K* | 0.41–0.43 | 0.33 | 0.30 | ≥ 0.17 |

- D/K* ≤ 0.5 on every finished instance and decreases with m; K* ≈ 0.6·ν grows linearly.
- **Why.** The conflict zeros are derivable at degree 2 from the Boolean encoding. Ring and cube give the same D and the same Hilbert function H(k) for every k ≤ D − 1, checked exactly on 5 instances: the ring removes only monomials the cube's closure has already made zero.
- **Controls.** Sparse Count3 dies at degree 1 over F3, PHP gives D = ⌈n/2⌉ + 1, satisfiable instances are never refuted, and the C++ engine matches a pure-Python one.
- **Goldreich one-hot encoding** (n = 8–14): D = 2, D/K* = 0.10–0.17, degenerate at these sizes.

**Verdict.** Closed: the ring changes the ambient count, not the derivable space.

## Parity-aware solvers on the Goldreich learner: exponential, with a guess-and-determine exponent of 0.09–0.16·n (checked, `hardness/parity-solvers/`)

**Question.** Do solvers that reason with parities (CryptoMiniSat with Gauss–Jordan elimination on native XOR clauses, which is Res(⊕)-type reasoning) exploit the linear part of xorAnd on the learner's unsatisfiable instances (m = Δn, random wiring, random output)?

**Measured** (medians of 5, cap 600 s, every solved instance UNSAT).
- The parity-aware solver is never faster than plain CDCL (CryptoMiniSat, CaDiCaL), and often 10–35× slower at the top of the range. At Δ = 2 and n = 250 it times out on 4 of 5 instances.
- Times grow as log₂(time) ≈ b·n, with b = 0.056–0.072 for the parity-aware solver and 0.048–0.091 for plain CDCL. The exponential fit beats the polynomial fit everywhere, and the local log–log slope keeps rising.
- XOR detection on the plain CNF finds no XOR, so it reduces to plain CDCL.
- **Guess-and-determine** (guess enough variables to linearise every AND, then Gaussian elimination) costs 2^(α·n)·poly, with α ≈ 0.159 / 0.124 / 0.089 for Δ = 1.5 / 2 / 3. This is also a tree-like Res(⊕) refutation of that size.

**Conclusion.**
- The predicate resists parity reasoning exponentially, but with a small exponent that decreases as Δ grows.
- Concrete security must be computed against the guess-and-determine exponent, not against 2^n.
- These are measurements. A Res(⊕) lower bound remains to be proved.

## Degree-3 algebraic attack on the Goldreich learner: a small-size effect (checked, `hardness/pc-degree/`)

**Question.** Does Polynomial Calculus over GF(2) invert the learner's constraints (xorAnd, m = Δn, public wiring and output) in bounded degree?

**Measured.**
- For n ≤ 62 and Δ ∈ {1.5, 2, 3}, degree 3 refutes random outputs and recovers planted secrets completely.
- Degree 3 succeeds only above a density threshold Δ*₃(n), which rises with n: about 0.9 at n = 30, 1.2 at n = 50, 1.3 at n = 62, above 1.5 at n = 80. At Δ = 1.5 it still solves n = 70 and fails at n = 80 (at most 3 linear facts out of 80, on three planted instances).
- At m = n, degree 3 fails from n ≈ 50.
- Over the measured range the threshold grows roughly like n^0.6–0.7.
- Small instances are easy because they are dense. At n = 62, 98.5 % of constraints share at least two variables with another constraint, against 2.8 % at n = 10⁴.

**Conclusion.**
- This is a small-size effect, consistent with the known regime of algebraic attacks on local generators.
- No theorem is affected.
- Concrete instances need n well above 45–50·Δ.

## The native cell under parameter perturbation: M1, M2, M4 and temporal competition survive a ±0.3% box (checked, `dichotomy/native-robustness/`)

**Method.**
- `pcell.py` is the native cell simulator with all 41 constants of `model/CELL.md` as parameters (global and per port). At nominal it reproduces `cell.py` exactly.
- Each box is sampled at 801 points: nominal, 600 uniform and 200 corners.
- A closed-form engine runs the sweeps, and the event-exact simulator checks it (FIRE dates agree to ≤ 5e-12 at ±0.3%).

**Results at ±0.3%.**

| Test | Outcome | Tightest point |
|---|---|---|
| T1, native batch lesson (M1) | no partial dose, no cross-port write, no b change, energy gate open (E ≥ 96.7); about 75k event-exact runs | fire time − end of MARK window ≥ 0.0092 (three capped ports, skew 0.01) |
| T2, fire margin (M2) | uniform margin μ = 2.79% between G and G* | S = {0,2}, k = (1,2), silent side; the margin vanishes beyond ±0.81% |
| T3, temporal competition | merged → blocked → leak → free at 131 of 131 points; whole doses outside the edge windows | blocked range (0.173, 8.158) by sampling |
| T4, timing at depth (M4) | depth 4 works with 2-input coincidence cells that do not learn; margins ≥ 26% | 3-input coincidence cells keep 13% |

**At ±10%, M1, M2 and M4 fail.**
- **M1:** 38% of points give a partial b dose.
- **M2:** G* ranges over [1.33, 1.95].
- **M4:** no fixed chain keeps both margins at depth 4.
- **Temporal competition:** keeps its order at 117 of 131 points.

**For the Lean bridges.**
- **What to prove.** State M1, M2 and M4 for boxes up to about ±0.8%. The M1 hypotheses are:
  - skew ≤ 0.01;
  - b ∈ [0.07, b_max];
  - latency ≥ 0.0499 against MARK end ≤ 0.041;
  - ERROR onset ≥ fire time + 0.35;
  - aux cycle end ≥ pulse end + 0.24.
- **Cap margin.** Port 1's initial gain puts one grid level 0.4% under the cap. Move it, or certify the per-port cap counts.
- **Blocking writes one b dose per knocking port.** `native_block_step` must therefore carry b, and the blocked window shrinks as b grows: upper edge 8.2 at b = 0.08, 2.2 at b = 0.3.
- **Not tested here:** M3 (the fan-in-3 gadget) and multi-lesson histories.

## The two halves of the dichotomy, proved in general (Lean: `lean/General.lean`, `lean/HardHalf.lean`, `lean/OrderGoldreichL.lean`)

The full package builds with warnings as errors and no `sorry`. The audit covers 1,513 declarations and finds only propext, Classical.choice and Quot.sound. Details are in `lean/notes/`.

**Structural half, for every deterministic transition system (`General.lean`).**
- **Commuting lessons and predictability.** Lessons commute on reachable states iff the final state is order-independent from every reachable state (`commuteOn_iff_orderFree`).
- **No secret without competition.** A predictable system has no secret path: every admissible order, including the published listing of the curriculum, is a path to the final (`published_order_is_path`).
- **A secret past needs non-commuting lessons** at some reachable state (`secret_needs_noncommuting`).
- **Bridge to the guarded Net.** No competition implies commuting lessons, which implies predictability (`commuteOn_of_noCompetition`). This re-proves `order_trace_needs_competition` independently.
- **Two proved counterexamples separate the notions.** Predictability does not imply commutation, and competition does not imply non-commutation.

The abstract core is known: the permutation lemma, Mazurkiewicz traces and abelian-sandpile arguments. The bridge and the separations are new here.

**Hard half, in three forms (`HardHalf.lean`, `OrderGoldreichL.lean`).**
1. **Unconditional lower bound against resolution and CDCL.**
   - *Lean:* an abstract Ben-Sasson–Wigderson width theorem (`width_lower_bound`, `width_lower_bound_of_expansion`); forgery as constraint satisfaction (`key_iff_sat`); and the learner instance (`gold_width_lower_bound`). With predicate x0⊕x1⊕x2⊕x3x4 and an expanding wiring, every refutation has a clause of width at least e.
   - *Paper:* random wiring with m = Δn expands with high probability, and size ≥ exp(Ω(width²/n)).
   - *Consequence:* with random wiring and Δ > 1, almost every public state is not an image, and every CDCL solver needs 2^Ω(n) steps to certify that it cannot be forged.
   - *Limit:* there is no such bound on satisfiable (genuine) keys, and the bound is specific to the race-bit encoding.
2. **One-way functions exist iff recovering a guarded learner's past is hard on average.**
   - *Lean:* every Boolean circuit compiles into a guarded network with locality-3 checks, and success-counting transfer holds in both directions (`circuit_transfer`, `converse_transfer`).
   - *Paper:* only the polynomial-time bookkeeping.
   - *Consequence:* guarded learning with competition is complete for one-way functions.
3. **NP-hardness on the native model.** On `OrderNecessity.Net` with one cell of threshold 1 and cap 1, the all-ports state is lived iff the curriculum contains an exact cover (`oneCell_lived_iff_exactCover`). Exact cover by 3-sets reduces to the inverse problem by the identity map.

**Open.**

| Item | Effort |
|---|---|
| Lean proof of random-wiring expansion | 2–4 weeks |
| Lean proof of the size–width relation | 1–3 weeks |
| Linking the race-bit and timed-history encodings | — |
| Resolution lower bound for the natural keys' exact-cover encoding | — |
| Average-case hardness of the natural key from a standard assumption | — |

## Unconditional resolution size bound for almost all wirings (Lean: `lean/HardHalfSize.lean`, `lean/HardHalfExpansion.lean`)

**Claim.** On the Goldreich-wired guarded learner with predicate x₀⊕x₁⊕x₂⊕x₃x₄ and m ≤ Δn outputs, consider all but a 128K⁴/n fraction of wirings, with K = 4e⁵Δ. For each of them, every resolution proof that a public state has no lived history has exp(Ω(n)) lines, for every target. No computational assumption is used.

**Proved in Lean.**
- `bsw_size_width`, `size_of_width`: the Ben-Sasson–Wigderson size–width relation, in the general DAG form, for the resolution system of `HardHalf.lean`.
- `gold_size_lower_bound`: the width bound of `gold_width_lower_bound` turned into a size bound.
- `privLin_ge`, `expands_peel`, `card_not_expands_le`: random wirings expand. This is the first moment as an exact count over all wirings, together with unique-neighbour counting.
- `hardness_exp_linear`: the combination. For n ≥ 720·⌈64K⁴⌉, the size bound is exp(n/(1152·⌈64K⁴⌉²)).
- `Audit.lean` checks 1645 declarations, with only the standard axioms.

**Scope.**
- **Constants.** They are explicit but weak: the bound applies from n ≈ 5.7·10¹⁵Δ⁴, with exponent ≈ n/(7.3·10²⁸Δ⁸). Sharpening them is a next step.
- **CDCL.** CDCL inherits the bound through the published simulation of CDCL by resolution (Beame–Kautz–Sabharwal; Pipatsrisawat–Darwiche). Its shape is stated as `CDCLSimulation` in `HardHalfScaffold.lean`, but there is no Lean model of CDCL.
- **Existence of certificates.** `CanonComplete`, completeness of resolution for the canonical CNF, is stated but not proved. The lower bound does not need it.
- **Certifying non-forgeability vs. finding a key.** The bound is about certifying non-forgeability (y outside the image). Hardness of finding a key for y = f(x) against myopic DPLL is the next step on this route (`notes/HardHalf_results.md`).

## A window where the lived past is unique and hard to find: c ≈ 3.2–3.35 (checked, `natural/unique-hard-window/`)

**Question.** Is there a density where the natural greedy learner's past is both the *only* valid history of its final state and hard to find? If the past is unique, a second path does not exist at all.

**Protocol.**
- **Densities and sizes:** c ∈ {3.0, 3.2, 3.35, 3.5, 3.6, 3.65, 4.0} at n = 120–480, with 12 keys per cell. n = 960 and 1,500 were run for c = 3.0, 3.2 and 3.35 only.
- **Attacks:** random-initialisation BP up to n = 3,000; CaDiCaL up to n = 360.
- **Checks:** the curriculum is published sorted, and every recovered cover is checked as an exact cover of W.

**Results.**

| c | Uniqueness | Attacks (BP landing on P, decimation, SAT) | Status |
|---|---|---|---|
| 3.0 | unique | BP lands on P on a fraction that shrinks with n (12/36 at n = 120, down to 0/108 at n = 1,500) | exposed up to n ≈ 1,000 |
| **3.2** | unique from n ≈ 240 (11/12 certified at n = 240) | BP 0 from n = 480; decimation 0; SAT median ≥ 0.98M conflicts at n = 300 | **window** |
| **3.35** | unique from n ≈ 480 (median E[Z_i] = 6·10⁻⁴) | BP 0/36 at every n from 240 to 3,000; decimation 0; SAT 177k conflicts at n = 240 | **window, best c** |
| 3.5–3.65 | plural at the sizes measured | 0 | fails uniqueness |

**Further findings.**
- **"c = 3 is exposed" is a finite-size effect.** BP's success decays with n at every density.
- **Each key's planted first moment E[Z_i] predicts plurality,** with AUC 0.946 on 84 keys.
- **LP probing and Sherali–Adams level 1 reach the window at small n** (4/10 at c = 3.2 for n ≤ 150; 7/10 at c = 3.35 for n = 60), and give 0/10 from n = 300; see the next section.

**Limits.**
- Hardness is exponential-looking but with a small constant: about 0.06–0.11 bits per port, so 80 bits would need n ≈ 1,000–1,700.
- Uniqueness beyond n = 240 is inferred, not certified.

## Linear programming against the natural key: threshold c_LP ≈ 2.5–2.6; the window holds from n ≈ 300 (checked, `natural/lp-attack/`)

**Question.** Does the exact-cover LP, or a strengthening of it, return the lived cover, and does it reach the window c ≈ 3.2–3.35?

**Protocol.**
- **Keys:** the keys of `natural/unique-hard-window/` (same generator, same seeds), 10 per cell; triples inside W published sorted. Every cover returned is checked.
- **Attacks:** plain LP (random objective, a vertex) up to n = 2·10⁴; LP with iterated fixing and analytic-centre decimation up to n = 1,200; LP probing (remove each triple whose fixing to 1 makes the residual LP infeasible, to a fixed point, then the LP) up to n = 600; Sherali–Adams level 1, full at n ≤ 150 and radius 2 at n = 300.

**Results.** Lived cover returned / keys.

| c | Plain LP | LP probing | SA-1 | Status |
|---|---|---|---|---|
| 2.25 | 10/10 at every n from 1,200 to 2·10⁴ | — | — | broken |
| 2.5 | 4/10 (n = 300), 9/10 (n = 4,800), 8/10 (n = 2·10⁴) | 9/10 (n = 300), 10/10 (n = 600) | full: 10/10 (n = 150) | broken |
| 2.6 | 1/10 (n = 10⁴), 0/10 (n = 2·10⁴) | — | — | LP fails |
| 2.75 | 0/10 at every n to 2·10⁴ | 2/10 (n = 600) | — | — |
| 3.0 | 0/10 from n = 300 | 6/10 (n = 150), 2/10 (n = 300), 0/10 (n = 600) | full: 9/10 (n = 90); radius 2: 0/10 (n = 300) | exposed at small n |
| **3.2** | 0/10 at every n from 60 to 4,800 | 4/10 (n = 60–150), 0/10 (n = 300 and 600) | full: 5/10 (n = 60); radius 2: 0/10 (n = 300) | **window from n ≈ 300** |
| **3.35** | 0/10 to n = 4,800 | 1/10 (n = 150), 0/10 (n = 300) | full: 7/10 (n = 60); radius 2: 0/10 (n = 300) | **window** |
| 4.0 | 0/10 | 0/10 from n = 90 | full: 1/10 (n = 60); radius 2: 0/10 (n = 300) | hard |

**Findings.**
- **The plain LP threshold is sharp and does not drift up with n.** Above it, a fraction 0.34–0.51 of the coordinates stays fractional at every n.
- **Iterated fixing adds little:** at n = 1,200 it gives 8/10 at c = 2.5 and 0/10 at every c ≥ 2.75.
- **The strengthened relaxations do reach into c ≥ 3.2, at small n only.** Their success decays with n, like BP's: a finite-size exposure, not a break of the window at the sizes where it is unique.

**Limits.**
- Full SA-1 could not be solved at n = 300 for c ≥ 3 with HiGHS (about 10⁵ pair variables). Its behaviour, and that of higher levels, in the window at n ≥ 300 is open.

## The cell's own present is a native, temporal competition (checked in the native simulator, `dichotomy/native-competition/`)

In the event-exact native simulator (`dichotomy/read-at-entry/cell.py`), lesson A fires the cell and lesson B arrives Δ later. Four regimes appear:

| Δ | Regime | What B does |
|---|---|---|
| < 0.14 | merged | joins A's single fire |
| 0.16–8.3 | blocked | writes no z, adds two whole b doses |
| 8.9–12.55 | leak | learns z and still knocks b |
| > 12.65 | free | acts as an independent lesson |

**Doses.** Partial doses appear only in two narrow edge windows: 9 of 69 offsets scanned, of widths about 0.03 and 0.5.

**What it means.**
- **The blocked lesson leaves only an anonymous count in b.** This is D1's "counts plus blocked non-writers" structure, produced natively.
- **The blocking window is itself learned.** Each knock shortens later presents.
- **It could replace wired race cells.** The refractory present could stand in for part of the wired race cells in the physical-dichotomy plan, provided lesson schedules keep a certified margin from the edge windows.

**Coincidence check.** A twin pulse recognised inside the merge window writes no z and no b: the cell ends bit-identical to one that recognised nothing (native forgetting). But the coincidence advances the firing date continuously (0.1948 → 0.1785), so any listener can see it. No secret comes from it.

## Lean map and two more missing bridges (`lean-bridges/`)

Both Lean trees are mapped in `lean_map.md`. The cryptographic Lean (`OrderGoldreich`, `GoldKey`, `Plurality`, `Headline`) lives on the idealised `Net`. Its only bridge goes to the discrete `Layered.Cell`; nothing connects it to kernel-R's native cell yet.

**Missing bridges.**
- **M1–M5** are listed in `physical_dichotomy_lean_vision.md`. M1, the native batch lesson, comes first.
- **M6, interface confinement.** The key theorems cover curriculum histories in the right phase order. On the raw Goldreich gadget, simple single-line lessons reach `post y` for many y, including y outside the image of f: 230 of 256 cases at n = 6–9 (`forge_raw_gadget.py`). The Lean theorems remain correct. "Unforgeable" holds only behind an interface. For the native gadget an interface is now proved in the discrete model, for every n and m (`NativeInterface.lean`, see "Interface built from the learning law"); its native and timed versions are open.
- **M7, leakage:** firing latency, and the energy reserve's slow relaxation.

**Anchor-trapdoor public-key encryption: killed.** Anchors were only 4.5–10 % of the kept packing, and peeling from them recovered nothing more (`anchor_test.py`).

## Dichotomy D2: polymorphism census of 99 learning rules (checked, `dichotomy/polymorphism-census/`)

**Rules.** 99 Boolean single-cell rules:
- guarded with t = 1–6 and C = 1–3, with clipped or all-or-none doses;
- unguarded;
- hidden external gate.

Each was run at lesson size k = 2, 3 and 4. Further rules covered graded doses, erasure and parity.

**Classification.** Each history language was classified by Schaefer's theorem (k ≥ 3) or by general-factor theory (k = 2). A computer search for Siggers polymorphisms agreed with Schaefer on all 99 rules.

**Measurement.** CaDiCaL cost at n = 60–240, with the curriculum always published sorted. Every solution was re-simulated: 5,299 of 5,299 reproduced the final state.

**Agreement.**
- **Predicted P (53 rules):** 52 measured easy or polynomial. The exception, parity at k = 4, is solved instantly by Gaussian elimination.
- **Predicted NP-hard (46 rules):** 34 measured hard, once the three-ingredient k = 4 rules are re-measured at overlap density. The other 10 easy cases are distributional: random curricula almost never produce the hard relation, as with clipped guards at t > C, although the worst case is still NP-hard.

**Corrections to the roadmap's claim.**
- **"P iff weak near-unanimity polymorphism" is false at k = 2.** Three-ingredient rules with 2-port lessons have no polymorphism, yet their per-port constraint is polynomial (perfect or b-matching). The theorem must be indexed by (Γ_R, k): Schaefer and Bulatov–Zhuk for k ≥ 3, edge-CSP and general-factor theory for k = 2. This does not make 2-port lessons easy: with the order included, the guarded rule at k = 2 is known to be polynomial only for t = 1 or t ≥ 2C; it is NP-complete for 2 ≤ t ≤ C and open for C < t < 2C ([classification below](#guarded-learning-laws-on-one-cell-recovering-the-past-is-in-p-or-np-complete-lean-leanlawlean-checked-dichotomylearning-laws)).
- **Order collapse fails for guarded t ≥ 2,** consistent with D1. The history language there must include ordering, which puts it outside the finite-template dichotomy.
- **The k = 2 predictions ignore the order.** Rules 11 and 20 (guarded, t = 2, C = 2 or 3, k = 2) were predicted P from Γ_R, an exact degree factor. In the worst case they are NP-complete through the order condition alone ([below](#the-lived-order-alone-can-make-the-past-np-hard-2-port-lessons-at-t--2-lean-leanorderhamiltonlean-checked-dichotomyorder-collapse)). Their measured costs are on random curricula. So k ≥ 3 is not needed for hardness once t ≥ 2.
- **The silence guard as such is not necessary for hardness.** Unguarded all-or-none rules, where a write is vetoed if any port is saturated, are NP-hard; at C = 1 such a rule is literally the t = 1 guard. What is needed is a hidden per-lesson yes/no choice, whole doses and k ≥ 3, plus forward-only writes for the rule-to-constraint map to exist.
- **Graded doses {0, 1, 2}.** Exact and clipped graded sums are NP-hard; max-level, min-level and mod-3 rules are P. Only continuous doses (an LP) are tractable in general.
- **Erasure.** Signed overwrite is solved by reverse peeling in milliseconds.

**BSF.** Its final state with depression is not a function of who wrote. With depression off, its count language is "at least one writer", which is dual-Horn and so predicted P, consistent with the measured ≈ P^2.85.

## Read at entry into the present (0+): not a one-bit, write-on-read interface in the native law (checked, `dichotomy/read-at-entry/`)

**Hypothesis.** The only read of the lived (the learned gains z) is the entry into the present at 0+, each read writes a whole dose into b, and a cell kept in the present seals its lived.

**Simulator.** A new event-exact integrator of the CELL.md equations, with exact threshold crossings, cap projection and energy tracking. It reproduces the full-dose identities exactly (Δz = 0.6, Δb = 0.1), MARK at [0.020, 0.040] after onset, and SLOW lasting ln(2.5)/b. Energy stayed at or above 96.7 in every run.

**T1, one bit per read: killed.**
- From rest, the cell fires iff the summed gain of the pulsed ports G ≥ 1.614.
- Firing latency is then a strictly monotone, continuous function of G (h(L) = 0.9/G).
- Bits per probe out of 7.755: 1.79 with one port, 3.84 with two, 5.57 with three. For continuous z, a single probe gives about 6.3 / 9.5 / ≥ 11.6 bits at timing resolution 10⁻² / 10⁻³ / 10⁻⁴.
- Exact readout of z takes 3–6 probes; half of the states are read without any write.

**T2, each read writes b: killed.**
- The triggering pulse's MARK ends at 0.04, before the earliest firing (0.057), so a read that fires from rest writes nothing. 1,512 runs gave Δb = Δz = 0, and repeated identical reads gave identical results.
- A failed read writes exactly one z dose per pulsed port.
- b grows only from MARK sections that overlap protection: knocks during the present (whole doses), pre-charged entries (partial or whole doses, depending on timing) and re-admission. b caps after about 10–11 doses.

**T3, sealed present: impossible from any reachable state.**
- Reopen happens when ∫b dt over SLOW reaches ln 2.5. Since b ≥ 0.08 and never decreases, the present always ends.
- b = 0 locks the cell, but that state is unreachable from birth.
- Inputs during the present shorten it rather than lengthen it.
- Natively, re-entry needs no reset and erases nothing.

**Leak channels:**
1. firing latency;
2. reopen time;
3. reads that fire from rest, which change no state and can be repeated without limit;
4. failed probes as a staircase (+0.6 each);
5. residual sub-threshold charge, which shifts the next latency;
6. b doses, which are partial or whole depending on timing.

**What holds:** the output pulse carries nothing beyond its firing date, SLOW duration says nothing about z, all writes are monotone, and a firing read from rest never writes z.

**Consequence.** "Reading is living" is not a property of the native law. It would need a modified interface:
- output quantised to "fired within a window";
- firing gated by energy;
- MARK starting no earlier than the fire.

Even then, analog probing (the clone barrier) remains.

## Dichotomy D1: order collapses only at t = 1; for t ≥ 2 the order becomes a degeneracy condition (checked, `dichotomy/order-collapse/`; Lean, `lean/OrderDegeneracy.lean`)

**Question.** For which rules is the inverse problem of learning just a per-port constraint problem (CSP) over writer variables, i.e. where every count-consistent writer set is reachable by some lived order?

**Method.** Exact enumeration of every writer assignment: 9,000 random curricula, n = 8–12, k = n–1.5n. A subset DP decides reachability. Three independent cross-checks (all lived orders on small instances, random orders, closed forms) gave 0 mismatches.

**Theorem** (dose 1, t ≤ C; proved, then verified). A writer set S is the writer set of some lived order iff:
1. each port's final value equals the number of writers covering it;
2. every non-writer has summed final state ≥ t;
3. the co-port multigraph G(S) is (t − 1)-degenerate. G(S) has one vertex per writer, and |T ∩ U| edges between writers T and U.

**Proof idea.** The last writer sees exactly its degree in G(S), so greedy peeling decides reachability.
- **At t = 1,** condition 3 says "no edges", which is the exact-cover condition of `Plurality.lean`: order collapses.
- **At t = 2,** condition 3 says G(S) is a forest. This is M1's forest condition, now characterised.

**Lean** (`lean/OrderDegeneracy.lean`; dose 1, every t ≤ C, lessons of any size, repeated lessons allowed).
- `lived_iff`: (c, g, S) is lived iff S is a sub-family of nonempty curriculum lessons, g counts its writers, every non-writer is a no-op at g, and G(S) is (t − 1)-degenerate. Degeneracy is stated by its definition: every nonempty sub-family has a member of degree < t inside it. For nonempty lessons and t ≤ C, "no-op at g" is condition 2.
- `load_cnt_eq`: the degree used is Σ_U |T ∩ U|, the degree in G(S).
- `peel_exact`: removing any writer of degree < t keeps degeneracy, so greedy peeling decides it.
- `degenerate_one_iff`: at t = 1, degeneracy is "at most one writer per port". This is order collapse.
- Check (`dichotomy/order-collapse/check_lean_statement.py`): the Lean statement, with degeneracy by its definition, against every order of 3,000 random curricula (t ≤ 3, C ≤ 3, n ≤ 7, k ≤ 7, repeated and empty lessons included): 0 mismatches.

**Results.**

| Rule | Order collapses? | Instances with spurious solutions |
|---|---|---|
| t = 1, any lesson size (2, 3, 4) | yes: exact cover | 0 / 1,800 |
| dose 2 on an empty state, else 1 | yes, reduces to t = 1 | 217 / 800 (unary constraint only) |
| t = 2, C = 2 or 3, dose 1 | no: forest condition | 633 / 900 (C = 2), 632 / 900 (C = 3) |
| doses {1, 2} (fixed or hidden) | no | 827 / 900 and 794 / 800 |
| t = 3, C = 3 | no: 2-degenerate | 702 / 900 |
| guard with per-port saturation, (3, 2) and (4, 2) | no, and the count CSP is very loose | 899 / 900 and 900 / 900 |

- **Explicit counterexample families.** At t = 2, the cycle family of every length L is count-consistent and fully blocked, but unreachable. At t = 3, writers on 3-regular graphs (K4, prism) do the same.
- **Minimal obstructions grow with n:** up to 4 lessons at t = 2, 8 at t = 3, 11 at (4, 2), for n = 12.
- **The order condition carries real weight.** Spurious count-solutions are 8–9 % of the reachable ones for dose-1 rules, 33–50 % with doses {1, 2}, and 4.8–15.7× as many as the reachable ones under saturation.

**Consequence for the dichotomy programme.** For t ≥ 2 the inverse problem is CSP(Γ_R) plus a global hereditary order constraint: (t − 1)-degeneracy, or capped peeling under saturation.
- **It stays in NP,** because the order constraint is checkable in polynomial time for a given S.
- **It is not a finite-template CSP,** because the minimal obstructions are unbounded. So the polymorphism dichotomy applies as stated only to the order-collapsing class (t = 1 and rules reducing to it).
- **The hardness side is unaffected.** The three kernel-R ingredients still give "exactly one of k ≥ 3".
- **Lemma for D4,** now in Lean (`lived_iff`): every (t − 1)-degenerate solution of Γ_R is reachable.

## The lived order alone can make the past NP-hard: 2-port lessons at t = 2 (Lean, `lean/OrderHamilton.lean`; checked, `dichotomy/order-collapse/`)

**Question.** By D1, for t ≥ 2 the inverse problem is CSP(Γ_R) plus a degeneracy condition. Can the order condition alone create hardness where CSP(Γ_R) is easy?

**Setting.** Dose 1, t = 2, any cap C ≥ 2, lessons of two ports: the curriculum is the edge set of a graph on the ports. Γ_R says "port p has exactly g_p writers", an exact degree factor, which is polynomial (Cornuéjols). This is how the polymorphism census classifies rules 11 and 20.

**Theorem** (`twoPort_lived_iff_hamPath`, Lean). For ports s ≠ t, the public state with g = 1 at s and t and g = 2 everywhere else has a lived past iff the curriculum graph has a Hamiltonian s–t path. Repeated lessons are allowed.

**Proof idea.**
- By D1, a lived writer set has these degrees, and its co-port graph is 1-degenerate, i.e. a forest. With 2-port lessons, writers that form a cycle of the graph form a cycle of the co-port graph.
- Degrees 1, 2, …, 2, 1 with no cycle leave a single s–t path through every port (`path_of_degrees`, by removing s and its edge).
- Conversely, the edges of a path lived in path order form a write order: each edge sees at most one dose (`validOrder_path`). Every other lesson sees at least two doses and is blocked.

**Consequence.**
- **Deciding whether a public state has a lived past is NP-complete for this rule.** Hamiltonian path between two given vertices is NP-complete (Garey–Johnson GT39), and a proposed writer set is checked in polynomial time by greedy peeling (`peel_exact`).
- **The hardness comes from the order alone.** The per-port constraint is in P, and so is the same rule at t = 1, where the inverse problem is perfect matching (`lived_iff` with `degenerate_one_iff`).
- **Worst case only.** On random curricula such instances are easy, which is what the census measured. Nothing here is claimed on average.
- A classification of learning rules by the status of their past must therefore be indexed by Γ_R *and* its degeneracy order, as D1 anticipated. This is a first explicit separation.

**Check** (`check_hamilton.py`). 1,259 random graphs with n ≤ 7. Reachability is decided by exact search over every order, not through D1; Hamiltonian paths by brute force. 0 mismatches (428 graphs with a path, 831 without). On the same graphs, every t = 1 state agrees with "perfect matching of its support, every edge blocked": 0 mismatches.

## Guarded learning laws on one cell: recovering the past is in P or NP-complete (Lean, `lean/Law*.lean`; checked, `dichotomy/learning-laws/`)

**Question.** For a guarded law on one cell (threshold t, cap C, dose d, lessons of at most k ports), when is it hard to decide whether a public final state has a lived past?

**Reductions** (Lean, `LawReduce.lean`). Dose d ≥ C behaves as (⌈t/C⌉, 1, 1) and d ∣ C as (⌈t/d⌉, C/d, 1), states scaled (`finals_sum_dose_ge`, `finals_sum_dvd`). The max guard with t ≤ C is the veto at cap t; with t > C it is no guard (`finals_max_eq_veto`, `finals_max_eq_none`). All are equalities of the sets of final states. Doses 1 < d < C with d ∤ C are not reduced.

**Classification** (sum guard, dose 1; full table and proofs in [`lean/notes/LearningLawDichotomy.md`](lean/notes/LearningLawDichotomy.md)).

| Cell | Complexity | Status |
|---|---|---|
| t ≥ kC, or k = 1 | P, unique final state | Lean (`orderFree_unique`) |
| t = 1, k ≤ 2 | P, perfect matching | Lean reduction (`thresholdOne_lived_iff`); Edmonds cited |
| t = 1, k ≥ 3 | NP-complete | Lean (`thresholdOne_lived_iff`, `oneCell_lived_iff_exactCover`) |
| k = 2, t = 2 ≤ C | NP-complete | Lean (`twoPort_lived_iff_hamPath`) |
| k = 2, 3 ≤ t ≤ C | NP-complete, new | Lean (`preload_lived_iff`, `bipartite_lived_iff_hamPath`) |
| k = 2, 2 ≤ C < t < 2C | open | counts in P (Cornuéjols); the order bites (K_{C+1,C}) |
| k ≥ 3, C ≥ 2, 2 ≤ t ≤ kC − 1 | NP-complete, new for t > k | Lean gadget correctness (`band_lived_iff`, `band_cover`); SAT encodings of bands 1 and 2 on paper |
| C = 1, k ≥ t + 2 | NP-complete | Lean (`hub_lived_iff_exactCover`) |
| C = 1, k = t + 1, t ≥ 2 | open (t = 2: CHF3) | conjecture |

No guard is P (`finals_none`). Veto and max guards are P for k ≤ 2 (exact f-factor, Tutte) and NP-complete for k ≥ 3 (cap 1 in Lean, `finals_veto_one`).

**New reductions.**
- **k = 2, 3 ≤ t ≤ C.** Preload one side of a bipartite graph with t − 2 doses, each the root edge of a private gadget that cannot be peeled while the vertex keeps an original writer and peels completely once it does not. The target "1 at s, s′, 2 elsewhere, plus t − 2 on one side" is lived iff the graph has a Hamiltonian s–s′ path. Gadgets exist for every t ≥ 3: a double edge for t = 3, two hubs with triple-edge connectors for t ≥ 4 (`gadget_exists`).
- **k ≥ 3, C ≥ 2, every t ≤ kC − 1.** Exact ports (target below C), colours (target C, one dummy short) and free ports, padded with dummies on private ports: the order never matters (`count_collapse`), and band j (j exact ports per option) is lived iff some options cover every exact port once and every colour. Every t lies in a band j ∈ [1, k] (`band_cover`). The three bands j ∈ {k, 2, 1} alone leave gaps (k = 5, C = 2, t = 6).
- **C = 1, k ≥ t + 2.** Pad every option with the same t − 1 hubs: after the first write, an option writes iff none of its elements is set, so the all-ones target is lived iff an exact cover exists.

**Open cells.**
- **CHF3 line** (C = 1, k = t + 1, t ≥ 2). At t = 2: does a 3-uniform family contain a Berge-acyclic sub-family covering W? Conjectured Gallai-type identity: if a covering Berge-forest exists, some maximum one covers W. 0 counterexamples in about 34,600 YES instances (random families and adversarial search). The per-vertex shortcut is false ({012, 023, 024}). A parity lemma (a Berge-tree with e triples has 2e + 1 ports) rules out triple-only gadget encodings into spanning hypertrees; MSO₂ gives P on bounded treewidth.
- **Capped k = 2** (2 ≤ C < t < 2C). The counts are a general factor with gaps ≤ 1 (P), but K_{C+1,C} with all targets C is count-feasible and not lived; the pseudoforest-witness conjecture is false (5 of 1,589).

**Conjectured dichotomy.** P iff the order is irrelevant (t ≥ kC or k = 1) or t = 1, k ≤ 2; NP-complete otherwise.

**Check** (`dichotomy/learning-laws/`). The order-free solver equals brute force over all orders on 24,000 law–curriculum pairs; every reduction agrees with brute force on its instances (Hamiltonian path t = 2..6, 297 or 298 graphs per cell; bands, 32 cells × 80 instances), and every YES witness is replayed through the simulator (1,915 replays).

## Deniable lessons: could the state have been reached without a given lesson? (Lean, `lean/Deniability.lean`; checked, `dichotomy/order-collapse/`, `natural/deniability.py`)

**Question.** When can a training history be forged? Asked the way an audit of machine unlearning asks it: given the curriculum and the public state, could the state have been reached without lesson T? For SGD such forgeries are easy (Thudi et al., USENIX Security 2022), which is why unlearning cannot be audited from the weights alone and why proof-of-learning (Jia et al., IEEE S&P 2021) can be spoofed. The model here is the discrete guarded learner, not SGD.

**Definition.** T is *deniable* at (c, g) if g has a lived past in c without one copy of T (`Deniable`).

**Lean.**
- `deniable_of_nonwriter`: a lesson that is a non-writer in some lived past is deniable.
- `lived_of_deniable`: a deniable lesson that is blocked at g is a non-writer in some lived past of the full curriculum. Blocking is needed: in the check below, 32 deniable lessons would write at g and are writers in every lived past of the full curriculum.
- **Control without the guard** (`runU_order_free`, `unguarded_deniable_iff`). Every order ends in min(C, cnt c). Forging a history is trivial (any order), and deniability is one count check.
- **Guarded, t = 1** (`witness_lived`, `deniable_witness_iff_exactCover`). Add the witness lesson W to a curriculum of nonempty lessons inside W. The state "one dose on W" is lived with W as its only writer, and W is deniable iff the other lessons contain an exact cover of W. With 3-port lessons this is X3C: **deciding deniability is NP-complete, even when an honest history is handed over.**

**Checks** (`dichotomy/order-collapse/check_deniability.py`, exact search over every order):
- guarded learner: 4,649 (state, past, lesson) triples, 0 mismatches;
- unguarded control: every order of 400 curricula, 0 mismatches;
- witness gadget: 400 curricula (83 with an exact cover), 0 mismatches.

**Natural keys** (`natural/deniability.py`). Natural t = 1 learner as in `natural/`: 30 keys per cell, every lived lesson tested by exact cover (Algorithm X), no budget hit. Share of lived lessons that are deniable:

| n \ c | 2.0 | 2.5 | 3.0 | 3.25 | 3.5 | 3.75 | 4.0 | 4.5 | 5.0 | 6.0 |
|---|---|---|---|---|---|---|---|---|---|---|
| 30 | 2.4 % | 14.9 % | 55.6 % | 73.0 % | 62.5 % | 72.2 % | 89.1 % | 100 % | 100 % | 100 % |
| 60 | 0 % | 2.4 % | 22.0 % | 40.9 % | 57.0 % | 74.3 % | 93.3 % | 99.8 % | 99.4 % | 100 % |
| 90 | 0 % | 0 % | 9.9 % | 30.7 % | 39.9 % | 88.0 % | 91.6 % | 99.6 % | 100 % | 100 % |
| 120 | 0 % | 0.2 % | 8.1 % | 20.5 % | 45.3 % | 84.0 % | 95.7 % | 99.8 % | 99.9 % | 100 % |

- **A transition that sharpens with n.** Below it the share falls with n (c = 3: 55.6 % → 8.1 %); above it, it rises (c = 4: 89.1 % → 95.7 %). The crossing lies between c = 3.5 and 3.75 at these sizes, near the first-moment point c* ≈ 3.55 of `natural/`.
- **Reading.** Below the transition, almost every lesson that wrote leaves an undeniable trace: the state certifies who taught it. Above it, almost every such lesson is deniable, and a denial is an exact cover of W, the search measured as hard in `natural/`.
- **Limits.** n ≤ 120 and 30 keys per cell; Algorithm X still finishes at these sizes, so nothing here measures hardness.

**What this says.** For the order-free control, a history is forgeable by anyone and deniability is decided by counts. For the guarded learner, deniability is NP-complete in the worst case. On natural keys, overlap decides between undeniable traces and deniable lessons whose denial is a hard search.

**Not done:** continuous doses and depression for this question (the classification tests suggest both make it easy); a realistic rule, such as a binary-weight perceptron; anything about SGD.

## Rosenblatt's perceptron is the guarded learner on positive examples (Lean, `lean/Perceptron.lean`; checked, `dichotomy/order-collapse/check_perceptron.py`)

**Question.** Do the results on deniable lessons hold for a rule that machine-learning readers recognise?

**Rule.** Rosenblatt's perceptron with binary inputs (an example is the set of its active inputs, with a label), integer weights, threshold θ and learning rate 1. It predicts 1 iff the active weights sum to at least θ. A missed positive adds 1 to its active weights; a false positive subtracts 1. A learning rate η > 0 only rescales weights and threshold.

**Lean.**
- `prun_positive`: on positive examples, for every order, the perceptron's weights are the state of the guarded learner with t = θ and any cap C ≥ t. A mistake is "summed state below threshold", and the update is one whole dose on every active input.
- `perceptron_witness`, `perceptron_deniable_witness_iff_exactCover`: at θ = 1, the witness construction of the previous section carries over. Deciding whether a perceptron's weights could have been trained without a given example is **NP-complete**, already with positive examples only. Data with negative examples contain these instances.
- `second_pass_idle`: at θ = 1, a second pass over the training set, in any order, changes no weight. Training to convergence is one pass, so these statements hold for trained perceptrons, not only for single passes.

**Checks** (`check_perceptron.py`):
- the bridge with η = 3/7 in exact rationals, every order of 300 training sets: 0 mismatches;
- second pass at θ = 1: 0 mismatches; at θ = 2 it changed the weights in 4,245 of 10,749 runs, so convergence in one pass is specific to θ = 1;
- the witness gadget for the perceptron: 300 training sets (78 with an exact cover), 0 mismatches.

**What carries over.**
- **The deniability table of the previous section is a perceptron table.** By `prun_positive`, the natural t = 1 learner is a perceptron at θ = 1 trained on random sparse positive patterns, each with 3 active inputs out of n. Below about 3.5 patterns per input, almost every pattern that caused an update leaves an undeniable trace in the weights. Above it, almost every such pattern is deniable, and the denial is a hard search.
- **Synaptic resolution.** A perceptron with binary synapses (weights clipped at 1) and θ = 2 is the regime t > C. There M1b measured flat costs: row (2, 1) of the unguarded control, 28–145 conflicts. With two weight levels, row (2, 2), they look exponential (×4.9–8.7 per +30 ports). Hardness needs synapses fine enough to hold whole doses up to the threshold.

**Small experiment with negative examples** (exhaustive search over orders; n = 9 inputs, 3 active inputs per example, P = 5 or 7 examples, 200 training sets per cell). An example that caused no update is always deniable, so only updating examples are counted. At θ = 1 and 2, 1.6–7.3 % of updating examples are deniable. Negative examples (30 % or 50 %) did not raise the share. These sizes are far below the transition, so this says little beyond them.

**Not done:** the classical perceptron with negative examples at scale; several epochs at θ ≥ 2; real-valued graded updates (SGD), where forgeries are known to be easy.

## SGD on the hinge loss is the guarded learner (Lean, `lean/HingeSGD.lean`; checked, `dichotomy/order-collapse/check_hinge.py`)

**Rule.** A linear model trained by SGD on the hinge loss max(0, 1 − y⟨w, x⟩). Batch size 1, constant learning rate η > 0, binary features (an example is the set of its active features), labels ±1, no bias, no regularisation, subgradient 0 at the kink. A step adds η·y·x when y⟨w, x⟩ < 1 and does nothing otherwise.

**Dictionary.**

| Guarded learner | Hinge SGD |
|---|---|
| silence guard | the flat part of the hinge loss: an example classified with margin has zero gradient |
| whole doses | constant learning rate and binary features |
| forward-only writes | updates of one sign (positive examples) |
| threshold t | ⌈1/η⌉ |

**Lean.**
- `hrun_positive`: on positive examples, for every order, the weights are η times the guarded state with t = ⌈1/η⌉ and any cap C ≥ t.
- `hinge_reach_iff`: some order of the training set reaches the weights η·g iff g is lived.
- `hinge_deniable_witness_iff_exactCover` (η = 1): the witness construction carries over. **Deciding whether hinge-SGD weights could have been trained without a given example is NP-complete, even when an honest history is handed over.**
- `hinge_twoPort_iff_hamPath` (η = 1/2, two active features per example): **deciding whether some order of the training set produces given weights is NP-complete** (Hamiltonian s–t path).
- `hinge_anySequence_iff_exactCover` (η = 1): the same holds for the feasibility notion of Thudi et al., where a model is feasible from a dataset when *some sequence* of its examples, with repetitions and not necessarily using all of them, produces it. Exact (ε = 0) feasibility without a given example is NP-complete.
- Data with negative examples contain these instances, so these statements hold for labelled data.

**Checks** (`check_hinge.py`, exact rationals):
- the bridge for eight learning rates from 1/7 to 2, every order: 10,493 orders, 0 mismatches;
- the witness gadget at η = 1: 300 training sets (62 with an exact cover), 0 mismatches;
- η = 1/2: 259 graphs (111 with a Hamiltonian s–t path), 0 mismatches;
- any sequence with repetitions, η = 1: 300 datasets (43 with an exact cover), 0 mismatches.

**Natural data.** By the bridge, the deniability table of *Deniable lessons* is a table for hinge SGD with η = 1 on random sparse positive examples, with 3 active features out of n.

**Related work.**
- Thudi et al. (USENIX Security 2022) define feasibility and forging maps, prove that approximate (ε > 0) forging exists for minibatch SGD with large batches, and build approximate forgeries on LeNet5. They note that they do not show what forging examples look like.
- Baluta et al. (CCS 2023) study exact forgery of a *single step* in fixed-point arithmetic. A step is unforgeable when the least significant bits of the per-example gradients have full rank over GF(2), which their checkpoints of deep networks satisfy. They leave open forgery of whole traces and final models, the regime with more examples than parameters, and the complexity of finding a forgery when one exists.
- The statements here address those three points for one model: exact forgery of the *final weights*, with more examples than features, and NP-completeness of finding a forgery. In this model single steps are degenerate: an example with zero gradient is replaced by any other, and distinct examples that update give distinct steps. The arithmetic is exact (multiples of η), as Baluta et al. require.
- Kong et al. (AISec 2022) relate forgeability to membership inference; proof-of-learning (Jia et al., IEEE S&P 2021) and its spoofs (Fang et al., 2023) are further neighbours.

**Not done here:** minibatches (next section); weight decay; smooth losses (logistic, squared), where every example updates the weights; real data.

## Minibatch SGD on the hinge loss: exact feasibility is NP-complete for every batch size and learning rate (Lean, `lean/MinibatchSGD.lean`; checked, `dichotomy/order-collapse/check_minibatch.py`)

**Why this matters.** Thudi et al. obtain approximate forgeries through the averaging of large batches. Does exact forgery stay hard when batches are used?

**Model.** A linear model trained by minibatch SGD on the hinge loss:
- mean reduction, learning rate η > 0, batch size b ≥ 1, no bias, no regularisation, subgradient 0 at the kink;
- an example is a set T of active features with value a > 0, so x = a·1_T, and a label ±1;
- one step on a batch B, all examples read at the same weights: w ← w + (η/b)·Σ over the members with y⟨w, x⟩ < 1 of y·x;
- weights are *feasible* from a dataset when some sequence of batches of size b produces them from zero. Each batch is a sub-multiset of the dataset, and batches may repeat across steps, as in the sampling of Baluta et al. This is the exact (ε = 0) feasibility of Thudi et al.

**Lean.**
- `hbrun_positive`: on positive examples the weights are (η/b)·a times the state of a guarded learner that reads each batch at one state, with threshold t = ⌈b/(η a²)⌉.
- `cover_of_brun`, with no hypothesis on η, b, a or the data: if a run ends at one dose on W, its writers are distinct examples of the dataset whose features partition W.
- `hinge_minibatch_pads_iff_exactCover`: if the dataset holds b − 1 examples with no active feature, the weights (η/b)·a·1_W are feasible iff the dataset contains an exact cover of W.
- `hinge_minibatch_witness`: with the example W added, one honest step reaches these weights.
- `hinge_minibatch_uniform_iff_exactCover`: without featureless examples, the same equivalence holds when every example has s active features and b·s divides |W|. X3C restricted to 3b ∣ |W| stays NP-complete: add forced disjoint triples on new elements.
- **Consequence.** Deciding whether minibatch-SGD weights could have been trained without a given example is NP-complete, **for every batch size, every learning rate and every feature value**. Exact forgery stays hard where approximate forgery is easy.

**Checks** (`check_minibatch.py`, exhaustive search over batch sequences, exact rationals, b ∈ {1, 2, 3}, η ∈ {1/10, 1/2, 1, 3}, a ∈ {1/2, 1, 2}):
- with featureless examples: 167 datasets (35 with an exact cover), 0 mismatches; the honest step: 167, 0 mismatches;
- uniform sizes: 153 datasets (28 with an exact cover), 0 mismatches;
- outside both hypotheses: "feasible ⇒ exact cover" held on all 356 datasets; the converse failed on 27 of the 53 with a cover, because a batch forces examples to update together;
- 24 runs were skipped (more than 20,000 reachable weight vectors).

**With a bias term** (Lean, `lean/BiasSGD.lean`). Every example also activates a bias input of value c ≥ 0, and the model has a bias weight β. The bias couples all examples, because every update raises β. `hinge_bias_uniform_iff_exactCover`: in the uniform setting, if (η/b)·c²·|W| < 1, the weights ((η/b)·a·1_W, (η/b)·c·q), with q = |W|/s, are feasible iff an exact cover exists. Checked: 395 datasets (54 with an exact cover), 0 mismatches.

**Limits.**
- Worst case only. The hard instances are reached honestly, but they are built to be hard.
- Constant-rate weight decay is not covered; Pegasos, the standard SGD for the regularised SVM, is (next section).
- Hardness on natural data with small learning rates and batches is not measured.

## Pegasos: with L2 regularisation, exact feasibility is still NP-complete (Lean, `lean/Pegasos.lean`; checked, `dichotomy/order-collapse/check_pegasos.py`)

**Rule.** Pegasos (Shalev-Shwartz, Singer, Srebro and Cotter) minimises (λ/2)‖w‖² plus the mean hinge loss by minibatch SGD with learning rate η_t = 1/(λt). Step t ≥ 1 on a batch B of size b, all examples read at the same weights, without the optional projection:

w ← (1 − 1/t)·w + (1/(λ t b))·Σ over the members with y⟨w, x⟩ < 1 of y·x, with w = 0 before step 1.

The factor 1 − 1/t is the weight decay of the regulariser.

**The key fact** (`pegasos_invariant`). After T steps, T·w = (1/(λb)) times the sum of all updates, whatever their order. Weight decay with this schedule turns the weights into an order-free average, so the counting argument of the minibatch section applies unchanged.

**Feasibility.** The number of steps T fixes the schedule η_t and is logged, so weights are feasible when some T batches of size b from the dataset produce them.

**Lean** (positive examples, features of value a; every λ > 0, b ≥ 1, a > 0):
- `pegasos_pads_iff_exactCover`: with b featureless examples and T ≥ |W|, the weights (a/(λ b T))·1_W are produced by T steps iff the dataset contains an exact cover of W.
- `pegasos_witness`: with the example W added, the honest run reaches these weights in T steps.
- `pegasos_uniform_iff_exactCover`: without featureless examples, the same holds when every example has s active features and b·s·T = |W|.
- **Consequence.** Deciding whether Pegasos weights could have been trained without a given example is NP-complete, with L2 regularisation, for every regularisation strength, batch size and feature value.

**Checks** (`check_pegasos.py`, exhaustive search over T-step batch sequences, exact rationals, b ∈ {1, 2, 3}, λ ∈ {1/10, 1, 3}, a ∈ {1/2, 1, 2}):
- the order-free average, with labels ±1: 1,500 runs, 0 mismatches;
- featureless examples: 753 datasets (155 with an exact cover), 0 mismatches; the honest run: 753, 0 mismatches;
- uniform sizes: 319 datasets (55 with an exact cover), 0 mismatches.

**Not covered:** the optional projection step of Pegasos; weight decay at a constant rate, where weights keep a trace of when each update happened; smooth losses.

## Real data: exact deniability for hinge-loss SGD on three text datasets (checked, `sgd-forgery/sms/`)

**Question.** The SGD theorems are worst case. On a real dataset, can a training example be denied exactly after training: could the final weights of hinge-loss SGD have been obtained without it? (A forger who plans the run before training is measured in the section "Audit threat model" below.)

**Setting.**
- 5,171 distinct SMS messages (653 spam), binary bag of words restricted to the k most frequent words.
- Linear model, no bias, no regularisation, batch size 1, learning rate 1, one epoch; integer weights.
- For 20 examples that updated, per setting: a necessary *count condition* (a subset of the other examples with the same Σ y·x), decided by HiGHS and cross-checked with CaDiCaL, and certificates of forgery checked by exact simulation.
- Full protocol and tables in `sgd-forgery/sms/results.md`.

**Results.**

| words | deniable | undeniable (0/1 test) | undecided | median solver time |
|---|---|---|---|---|
| 30, 50 | 20, 20 | 0, 0 | 0, 0 | 0.1–0.2 s |
| 100, 200 | 15, 11 | 0, 0 | 5, 9 | 0.2 s |
| 300 | 8 | 0 | 12 | 27.6 s |
| 500 | 4 | 0 | 16 | ≥ 60 s |
| 1,000 | 1 | 7 | 12 | ≥ 60 s |
| 2,000, 3,000, all 8,745 | 0, 2, 0 | 20, 18, 20 | 0 | 0.06–0.08 s |

- **Three regimes.** With few words, every sampled example is deniable, with a certified forgery. With many words, every non-trivial example is undeniable by the 0/1 test: rare words make each contribution unique, and a counting bound or an infeasible count condition proves that no one-epoch forgery exists. In between, most cases are undecided.
- **The cost peaks between the regimes,** as for the natural keys.
- **At a fixed ratio of words to messages (10 %),** the median time on the count condition grows from 0.03 s (1,000 messages) to 5 s (2,000) to the 60 s limit (3,000 and 4,000). With 1,200 s, two of four 3,000-message cases were solved, in 525 s and 592 s, and two were not.
- **Cross-checks with CaDiCaL.** 5 of 5 undeniable verdicts at 2,000 words were confirmed; at 1,000 words, 2 of 5 (3 unknown after 300 s). All undecided cases tried stayed unknown after 300 s.

**Robustness** (three datasets, three seeds; `sgd-forgery/sms/results.md`). The YouTube Spam Collection (1,760 comments) and the Sentiment Labelled Sentences (2,983 sentences) give the same three regimes, with 15 examples per run:

| dataset | small vocabulary: deniable | middle band: undecided | full vocabulary: undeniable (0/1 test) |
|---|---|---|---|
| SMS (5,171) | 50 of 50 (50 words) | 41 of 50 (500 words) | 50 of 50 |
| YouTube (1,760) | 44 of 45 (20 words) | 31 of 45 (300 words) | 41 of 45 |
| sentiment (2,983) | 45 of 45 (20 and 50 words) | 45 of 45 (600 words) | 44 of 45 |

In every dataset the median solver time reaches the 60 s limit in the undecided band, against 0.02–0.2 s at both ends.

**Soundness of "undeniable"** (`sgd-forgery/sms/results.md`, section "Soundness of the undeniable verdicts"; scripts in `sgd-forgery/protocol/`). The 0/1 count condition is a valid certificate of undeniability only when each example updates at most once: one epoch over a fixed order (Lean `single_pass_nodup`, `committed_forgery_subset`). Under the any-sequence notion with labels ±1 it is not: a negative-label update lowers margins and the same example can update again.
- Counterexample (n = 14, s = 3, k = 10, seed 2, writer 3): no subset of the other 13 examples sums to V, and the sequence (6, 7, 11, 7) without e updates at every presentation and ends at V.
- At n = 18 (exhaustive, counts ≤ 2), 27 of 228 writers with an infeasible 0/1 condition are any-sequence deniable. At n = 300, k = 200, 6 of 12 such writers are no longer refuted with counts up to 3 (undecided at 10 s).
- The undeniable verdicts above (U0, U1) therefore certify that no one-epoch forgery exists; for the any-sequence notion they are the outcome of the 0/1 test, pending a recheck of the integer system {c ∈ ℕⁿ : c_e = 0, Σ cᵢuᵢ = V} with Farkas certificates. No number is changed.

**Reading.** On real text data, exact forgery of an SGD training history after the fact is either certifiably impossible in one epoch (rich features), certifiably possible (poor features), or, in a band in between, beyond exact solvers, for both the forger and the audit, within the limits tested. This holds across three datasets and three seeds. Undecided verdicts are solver failures within the limits given, not proofs of hardness. None of this covers a forger who chooses the run before training.

**Limits.** 15–20 examples per point. The deniable cases are certified in the any-sequence sense only, the undeniable ones in the one-epoch sense only. Ordering is heuristic. No bias, no regularisation, one epoch.

## A critical density for exact audits: features per update (checked, `sgd-forgery/sms/`, section "A critical density")

**Idea.** With hinge or perceptron losses, every update adds the fixed vector y·x of its example, so the final weights are a subset sum of the data. An exact audit asks whether another subset has the same sum: a multidimensional subset-sum problem. Subset sum is hardest near a critical density (Impagliazzo–Naor). This suggests that the deniability transition is governed by k/u, the number of features per update.

**Prediction.** A first-moment count of forgeries (`first_moment.py`) on a synthetic model (n examples, s active features out of k, labels from a linear teacher) predicts an existence edge linear in n: k*/n ≈ 0.50 for s = 3 and ≈ 0.38 for s = 5.

**Test** (`law.py`; n = 150, 300, 600; s = 3, 5; 3 datasets × 8 writers per point).
- **Measured edges** (s = 3, n = 150 and 300): k/n ≈ 0.59, ratio 1.17–1.19 to the prediction. Where the edge cannot be measured, the predicted edge lies inside the observed bracket in 4 of 5 cases.
- **In k/u, the edge does not depend on s:** k/u ≈ 1.2 for s = 3 and 0.8–1.3 for s = 5, while in k/n it moves from 0.59 to about 0.35.
- **Hardness concentrates at the edge and grows with n.** For s = 3, the median solver time at the edge goes from 0.28 s (n = 150) to 20 s (300) and to the 60 s limit (600). For s = 5 the undecided band widens until, at n = 600, it covers k/n from 0.15 to 0.5 (96 of 96 writers). Certified infeasibility always starts at k/n = 0.7.
- **The real datasets fit the frame.** The count condition is always feasible up to k/u ≈ 1.15, undecided cases concentrate at k/u ≈ 0.6–1.2, and infeasibility dominates from k/u ≈ 2. The edge sits at k/u ≈ 1.6–1.9, against ≈ 1–1.3 on synthetic data.

**Reading.** Exact audits of hinge-SGD training have a critical density near one feature per update. Below it, forgeries exist; above it (from k/u ≈ 2), the absence of one-epoch forgeries is certified quickly; around it, exact solvers fail for both sides, increasingly so as data grow. The location is predicted by a first-moment count.

**Limits.** The first moment predicts existence, not hardness, and ignores the order constraint. Sizes are small. Lattice reduction is tested in the next section.

## Kill test passed: the hard band resists lattice reduction (checked, `sgd-forgery/sms/`, section "Kill test: lattice reduction")

**Question.** Is the undecided band an artefact of the solvers? Lattice reduction is the classical attack on subset sum.

**Attack.** LLL and BKZ-10/20 written here (`latred.c`, no external library), on the Lagarias–Odlyzko embedding of each forgery problem. Every hit is verified exactly.

**Calibration.** On planted instances of the same shape (N = 150), the attack solves low-density cases (k/N = 1: 24 of 24; k/N = 0.5 with 5 planted vectors: 11 of 12) and fails at high density (k/N ≤ 0.25: 0 of 24). This is the expected behaviour for subset sum.

**Result** (192 writers of the synthetic law runs, n = 150 and 300):
- the lattice found 5 forgeries, all on instances the integer program had also solved;
- on the 58 instances the integer program left undecided, LLL, BKZ-10 and BKZ-20 found nothing (0 of 58).

**Reading.** For a forger who acts after training, the hard band resists the three attack families tried: integer programming, SAT and lattice reduction. Each of them works outside the band. Not tried yet: larger BKZ blocks, representation techniques (Howgrave-Graham–Joux, Becker–Coron–Joux), generalised birthday attacks.

## Forging a training run yields a short vector of the update lattice: SIS (Lean, `lean/ForgerySIS.lean`; checked, `dichotomy/order-collapse/check_sis.py`)

**Setting.** Weights in `α → R` for any commutative ring R. The case of interest is R = ZMod q: fixed-point weights with B-bit two's-complement wrap-around (q = 2^B), the arithmetic in which Baluta et al. show exact forgery to be well defined. Each example i has a fixed update vector u_i; for hinge or perceptron loss on a linear model, u_i = η·y_i·x_i. A run presents batches; at each step an arbitrary rule decides which members update, and the step adds their update vectors. This covers batch size 1, minibatches and any stop-on-success rule.

**Lean.**
- `brunG_eq`: the final weights are Σ (number of updates of i)·u_i, whatever the rule.
- `forgery_gives_short_kernel_vector`: suppose an honest run in which e updates and a forged run that never presents e end at the same weights. Then z = (update counts of the honest run) − (update counts of the forged run) is a nonzero integer vector with Σ z_i·u_i = 0, and |z_i| ≤ the larger number of updates of the two runs.

**Consequence.** A forger outputs a short nonzero vector of the lattice {z : Σ z_i·u_i ≡ 0 (mod q)}, i.e. a solution of the Short Integer Solution problem (SIS) for the matrix whose columns are the update vectors.
- When those columns are uniformly random modulo q, SIS is as hard on average as standard lattice problems are in the worst case: Ajtai (1996), Micciancio–Regev (2007), Gentry–Peikert–Vaikuntanathan (2008), and Micciancio–Peikert (2013) for q = 2^B. This is the hardness assumption of post-quantum lattice cryptography; it is assumed, not proved here.
- This is also the regime Baluta et al. leave open, with more examples than parameters: forgeries then exist, and the reduction says that finding one solves SIS.

**Check** (`check_sis.py`). Random runs in Z_q (q ∈ {3, 4, 5, 8}, random batches, a guard that depends on the weights):
- the final weights are the sum of updates: 3,000 runs, 0 mismatches;
- 2,000 forged runs reaching the same weights were found by random search, and every one gave a nonzero short kernel vector: 0 violations.

**What is proved and what is not.**
- Proved: the reduction (forgery ⇒ short kernel vector), for every update rule of this form.
- Not proved: that the update vectors of real training behave like uniform columns modulo q. That is the hypothesis under which forging becomes as hard as lattice problems. It was tested next, and it fails.

## Kill test: real update vectors are not uniform SIS columns (checked, `sgd-forgery/gradients/`)

**Question.** Do the fixed-point update vectors of real training behave like uniform columns modulo q, as SIS hardness requires? Kill criterion, fixed before the runs: if lattices from real updates are markedly easier to attack than lattices from uniform matrices of the same shape, the hypothesis falls and only the proved reduction is kept.

**Protocol** (`gradient_sis.py`).
- Two real datasets bundled with scikit-learn: breast cancer (569 × 30) and digits (1,797 × 64).
- Linear model, update y_i·x_i (the case of the reduction), and a one-hidden-layer ReLU network (per-example gradients at a checkpoint; outside the reduction).
- Fixed point with r = 6, 10, 14 bits of dynamic range, q = 2^16.
- 216 lattices L(A) with N = 60–100 examples and k = 8–16 parameters, reduced by LLL, BKZ-10 and BKZ-20. Null models: uniform modulo q, and the real matrix with each parameter's values shuffled across examples.

**Result: the kill test fires.**
- **Entries.** Not uniform modulo q: the total variation distance is 0.85–0.997, since gradients are small next to the weight range. Low bits deviate from uniform for the linear models (2.4–18 times the sampling noise); for large network gradients they are close to uniform.
- **Lattices.** Reduction found a shorter vector for the real matrix than for the uniform one in 214 of 216 instances; the median ratio is 0.12, ranging by group from 0.04 (network) to 0.99 (linear, r = 14).
- **Cause.** Mostly magnitude: the shuffled matrices are almost as easy (median ratio real/shuffled 0.97). Real structure adds to it: real was shorter than shuffled in 117 instances, equal in 96, longer in 3. On digits, repeated columns on the sampled parameters give vectors of norm √2.
- **Silent examples.** At the network checkpoint, the whole update of 18–47 % (breast cancer) and 29–70 % (digits) of examples rounds to zero: presenting them leaves no trace. No linear-model example is silent.

**Reading.**
- The reduction stands: every forgery is a short vector of L(A).
- The argument "forging real training is as hard as lattice problems" is dropped.
- This does not show that forging is easy: a short vector of L(A) is a forgery only if it splits into two admissible update-count vectors, and that direction is not proved. The measured hard band of `sgd-forgery/sms/` is a direct test of after-the-fact forgery and is unaffected. For a forger who plans the run, short {−1, 0, 1} vectors found by LLL and BKZ-20 do split into forgeries on synthetic data (section "Audit threat model").

**Limits.** Two small datasets, one network and one checkpoint, random subsets of k parameters, one global fixed-point scale per source, BKZ up to block size 20.

## Irreversible counters: upward forgery, second door and single door (checked, `sgd-forgery/sms/upward.py`, `cheater.py`)

**Question.** In an irreversible substrate a signed weight is a pair of counters that only grow: P_f counts the +1 updates on feature f, N_f the −1 updates (w = P − N). Reading the body gives (P, N). Can a cheater who trained with e make the body read as a state reached without e?

**Two cheaters**, for every writer of `runs_law/` and `runs_robust/` (1,728 writers):
- **second door:** the cheater writes counters directly, upward only (irreversibility), up to the counters (P', N') ≥ (P, N) of a sequence of examples without e, each updating when presented (a witness);
- **single door:** the cheater can only present lessons of its choice (any features, any label) through the learning rule, and must reach the counters of a witness exactly.

Two searches (`sgd-forgery/sms/runs_upward/`, `runs_cheater/`):
- `upward.py`: greedy witnesses, one single-door target per writer;
- `cheater.py` (stronger): exact forgery of the counters ordered from the integer-program solution; the honest order without e as a seed; up to 40 witness targets per writer (the updating prefix and the full epoch of each greedy restart); 5 randomised single-door attempts per target.
Every cheat found is verified by exact simulation.

**Results.**

| | count |
|---|---|
| writers | 1,728 |
| signed weights: undeniable by the 0/1 test (U0, U1) | 666 |
| counters: exact forgery certified impossible (0/1 integer program infeasible) | **1,119** |
| of the 644 writers undecided for the signed weights, now certified | 417 |
| certified writers, second door: cheat found (either search) | **62 (5.5 %)** |
| certified writers, second door: impossible by counting | 573 |
| certified writers, single door: cheat found (stronger search) | **8 (0.7 %)** |

- The 8 single-door cheats: 7 at low density (n = 150, k = 22 and 38; writers deniable or undecided for the signed weights), 2 to 17 lessons each; 1 at n = 600, k = 573, a writer undeniable for the signed weights (U1), hidden with 2 lessons: the body plus these lessons reads exactly as the honest order without e.
- Over all writers the stronger single-door cheater succeeds for 306, almost all where an exact forgery of the counters is feasible or undecided.

**Reading.**
- Irreversible counters record much more than the weights: 1,119 traces certified against 666.
- Irreversibility alone does not certify: through a second door, 5.5 % of the certified traces can be covered.
- A single door divides that rate by about 8 but does not make it zero for this rule: 8 certified traces were hidden through the learning rule alone, one of them undeniable for the signed weights.
- **Pumping.** The rule admits lessons that only add to the record: with differential counters, +{f} when w_f ≤ 0 then −{f} when w_f ≥ 0 raises P_f and N_f and leaves w unchanged. The guard confines this to weights near 0 and the target must be hit exactly, which is why most attempts fail. A certificate that holds for every writer needs a single door **and** a rule without such lessons; that is a property of the rule, to be proved.

**Limits.** Heuristic cheaters: "not found" is not impossibility (in the stronger search, 494 certified writers have no second-door verdict). Single-door lessons are unrestricted; restricting them to the training examples would only make cheating harder.

## Private data: the zero-port check (Lean, `lean/OwnerCheck.lean`, `lean/ZeroPort.lean`; checked, `dichotomy/order-collapse/check_owner.py`, `natural/door.py`, `natural/committed.py`, `natural/private_check.py`)

**Question.** Can anyone verify that a body has unlearned a lesson T? Natural learner of `natural/`: one guarded cell, threshold 1, cap 1, keys = c·n random 3-sets on n ports, one epoch.

**Free order is trivial** (`door.py`). If the prover may choose the order of the epoch without T, the body can be brought to the state of such an epoch through its only door, with 0 to 3 extra lessons, for almost every lived lesson (n = 30 and 60, c = 2 to 6; for example 136 of 136 at n = 60, c = 2, where none passes as is). The check "reachable without T" is the deniability notion criticised by Thudi et al.

**Committed order** (`committed.py`; about 24,000 lived lessons, n = 30 to 120, 30 instances per cell). The target is unique: the epoch without T in the committed order, recomputed by one replay.
- It is never reached as is (0 or 1 lesson per cell), and in place, through the door, for only 2 to 5 % of lessons.
- For 95 to 98 % a fresh body is needed: removing T leaves a written port unwritten, and gains never decrease.
- Removing T changes the fate of 2 to 5 other lessons in median, up to 33.
- The verifier needs the rest of the data to recompute the target.

**Private data: the zero-port check.** Only the ports of T are read.
- **Lean** (every threshold, cap ≥ 1):
  - `run_writer_ports`: a written lesson leaves every one of its ports at 1 or more, at the end of any run;
  - `not_written_of_zero`: if a port of T reads 0, T was never written, whatever the order, the other lessons or the continuation;
  - `mrun_not_written_of_zero`: the same when the life mixes lessons with direct writes that only raise gains (a second door that cannot lower a gain);
  - `tag_iff`: with a tag port carried by T only, the tag is nonzero iff T was written.
- **Completeness** (Lean, `ZeroPort.lean`; every threshold t, cap C ≥ 1, T nonempty, every curriculum that contains T possible):
  - `run_le_threshold`, `run_le_cap`: a port never exceeds min(t, C);
  - `zero_port_complete`: if every port of T reads a value in [1, min(t, C)], the history "T, then singletons on its ports" contains T, writes T and produces exactly these readings on the ports of T;
  - `zero_port_exact`: hence, reading only the ports of T, "T certainly not written" holds iff some port of T reads 0. The check is complete for this position, not only sound.
- **Signed learners: split counters** (Lean, `ZeroPort.lean`; labels ±1, binary features, each update adds a fixed vector ±η·1_x):
  - `hrun_counters`, `prun_counters`: hinge SGD (batch size 1, every learning rate) and the perceptron (every threshold) have weights w = η(P − N) and w = P − N, where P sums the positive-label updates and N the negative-label updates;
  - `crun_mono`: in a life of minibatches with any guard (any function of the counters, hence of the weights), mixed with direct writes that only raise counters, P and N never decrease;
  - `counter_zero_port`: if some feature of x reads 0 in the counter of x's label, x never updated, for every order, batching and continuation (`counter_zero_port_prefix`: a zero read later excludes every earlier update);
  - `hinge_weight_zero_unsound`, `perceptron_weight_zero_unsound`: the same test on w is unsound. With one feature, a positive then a negative example both update and leave w = 0, while P = N = 1.
- **Single pass over a committed order** (Lean, `ZeroPort.lean`; any guard, any batching, weights in any commutative ring):
  - `single_pass_nodup`, `run_single_pass_nodup`: if each example is presented at most once, it updates 0 or 1 times;
  - `single_pass_weights`: the final weights are the initial weights plus the sum of the update vectors over a set of presented examples;
  - `committed_forgery_subset`: an honest epoch in which e updates and a forged epoch that never presents e, ending at the same weights, give two sets S ∋ e and S′ ∌ e with ∑_{i∈S} u_i = ∑_{i∈S′} u_i. Under a committed order, deciding whether a forgery exists is a 0/1 subset question.
- **Check** (`check_owner.py`): 20,000 random lives (half with direct upward writes), 14,760 zero-port cases, 0 violations of any statement.
- **How often it concludes** (`private_check.py`; about 13,000 lived lessons): after an honest unlearning in the committed order, the check concludes for 66 to 84 % of lessons. With one private tag port per lesson, it concludes for 100 %.

**Reading.**
- The check needs neither the data nor the order, no key and no proof system; three bits are read. Irreversibility makes it sound: a gain never returns to 0.
- With information, a weight reset to 0 proves nothing about the past; the same guarantee needs a committed log and a zero-knowledge proof.

**What it does not certify.**
- That the body is the state of a retraining without T: that needs the data, or a proof.
- A modified copy of T (a port removed, or the tag stripped) escapes the check. This limit is shared by every approach in which the provider encodes the data.
- The check concerns the body in hand.
- Scope: the check rests on records that never decrease. It holds for guarded learners and for the perceptron on positive examples. For hinge SGD and the perceptron with negative examples it holds on the split counters (P, N), not on the weights w = η(P − N), which can fall back to 0 after updates (`hinge_weight_zero_unsound`). Irreversibility is a property of the stored representation, not of the learning rule.
- Novelty: "an intact fuse proves no write" is known in hardware, and backdoor- or canary-based verification of unlearning (Sommer et al., PETS 2022) is known in machine learning, with probabilistic guarantees. The exact, proved check for guarded learners was not found in the sources searched.

## Audit threat model: planned forgeries, committed and public random orders, and a protocol (checked, `sgd-forgery/protocol/`)

**Question.** The hardness results above concern a forger who acts after training (a second preimage). A forger who plans the run before training looks for a collision. What does an exact audit of hinge SGD guarantee against such a forger, depending on who fixes the order of presentation?

**Setting.** Synthetic model of `sgd-forgery/sms/` (n examples, s = 5 binary features out of k, random linear teacher), hinge SGD, learning rate 1, batch size 1. n = 300, k = 45, 60, 75, 105 (k/u ≈ 0.55–0.91), seeds 1–3; the random-order runs add n = 50 to 1,200. Threat models: after the fact or planned; in model B the data are given, in model A the forger may add teacher-consistent rows; the order is free, committed by the trainer, or drawn from public randomness after the data are committed; histories are any-sequence or single-epoch. Every forgery is checked by exact replay; 385 committed-order certificates and every Monte Carlo dump were re-verified independently.

**Results.**
- **Free order.** A {−1, 0, 1} kernel vector z through e (LLL or BKZ-20 on the update matrix) whose halves can each be ordered so that every member updates gives two runs, a full epoch with e and a sequence without e, ending at the same weights for every continuation. Planted forgeries: 131 of 300 examples (k = 45, LLL), 198 of 300 (k = 60, BKZ-20), 105, 0 and 2 of 300 (k = 75, three seeds); with sums of two reduced vectors, up to 273 of 300 at k = 60. On the k = 75, seed 1 instance the after-the-fact count condition is undecided for 4 of 4 writers. These forgeries use repetitions (104 of the 105 at k = 75 make an example update twice). Steering a common prefix, which lowers an order-free energy bound linear in the starting weights, raises the deniable examples at k = 75 to 154, 137 and 133 of 300.
- **Trainer-committed order.** Model A: three crafted rows give a committed forgery for 300 of 300 targets on all 12 instances. Model B: genuine forgeries remain, as lower bounds: 0–16 of the covered examples per instance at default effort, 0–50 of 60 sampled at high effort, 27–67 of 300 with steering.
- **Public random order, one draw.** Model B: 2 forgeries in 1.08 × 10⁸ draws in which e updates at n = 300; at k = n/5 the rate per updating draw is 3.2 × 10⁻³ (n = 50), 3.1 × 10⁻⁵ (100), 6.7 × 10⁻⁶ (150), then 0 at n = 300, 600 and 1,200 (95 % bounds 1.2–3.2 × 10⁻⁷). Model A without exact duplicates: at most 1.6 × 10⁻⁴ per draw (instance means); a copy of e gives 1.0–2.6 × 10⁻², but leaves e's content in the data. Grinding over R draws gives about R·p, so only one draw is allowed.
- **Several epochs, repeated audits.** The rate stays flat or rises slightly with 2 and 5 epochs and with 3 independent audits. In 2,081 of 2,412 verified multi-epoch forgeries on data without duplicates, the two runs are already equal after epoch 1 and stay equal; e, fitted, is silent afterwards.
- **Detection.** The 4-row relation test (u_a + u_b = u_c + u_d among committed rows) flags 1,440 of 1,440 datasets built with 3-row gadgets and no duplicates, and 0 of 20 honest datasets per setting at n = 300 (k = 60, 75, 105), n = 600 (k = 120) and n = 1,200 (k = 240); it gives many false positives on small or dense data (for example 20 of 20 at n = 50, k = 10; 15 of 20 at n = 1,200, k = 60). 6-row gadgets evade it but forged 0 times in 7.2 × 10⁶ one-epoch draws, and a 6-row test counts 3–6 relations in each of 4 such datasets (0–8 on 6 honest ones). Not tested on real data.

**Protocol.** Commit the data; ban exact duplicates; run the relation test; draw one order from public randomness revealed after the commitment; train one epoch; audit the removal of e by replaying the committed data without e in that order. In one epoch a forgery is a 0/1 subset relation (`committed_forgery_subset`), and the audit is a replay.

**Reading.** Against a forger who plans the run, a free order gives no protection in the band where the after-the-fact game is undecided, and a trainer-committed order gives none against a forger who also chooses the data. A single public random order drawn after the data are committed, with duplicates banned and the relation test, reduced the measured forgery rates to 2 in 10⁸ (data given) and to 0 in 7.2 × 10⁶ draws for the gadgets that pass the test. These are measurements on synthetic data, not guarantees.

**Limits.** Synthetic data, n ≤ 1,200; search counts are lower bounds; zero rates are 95 % bounds; the relation test is untested on real data and against an adaptive forger; hinge SGD with binary features only.

## Verifiable deletion, deniable membership: absence certifiable without order, presence without receipt in free order (Lean, `lean/ReceiptFree.lean`; notes: `lean/notes/ReceiptFree.md`)

**Question.** The zero-port check certifies absence of a lesson T in a few bits. Is presence ("T was necessary: no admissible past without T reaches the public state") hard to certify, so that a trainer cannot hand a coercer a receipt? And does this survive the committed-order audit protocol of `sgd-forgery/protocol/`?

**Lean** (guarded model of `OrderDegeneracy.lean`; no `sorry`, no `native_decide`, standard axioms).
- `undeniable_iff_no_history`: T is undeniable iff no order of the curriculum without T reaches g; `undeniable_writer`: then T writes in every lived past ending in g.
- `undeniable_witness_iff_noExactCover`, `witness_presence`: on the witness gadget (t = 1), W is undeniable iff the rest of the curriculum has no exact cover of W, while a lived history with W as writer is in hand. With 3-port lessons this is co-X3C: certifying presence is coNP-complete (paper), so a short receipt would give NP = coNP.
- `lived_writer_deniable`, `lived_writer_not_undeniable`: in `{ {0,1}, {0}, {1} }` at t = C = 1, the lived history writes `{0,1}` yet `{0,1}` is deniable. The trainer's lived history certifies that a past with T exists, not that T was needed.
- `committed_admissible_eq`, `committed_deniable_iff_replay`: under a duplicate-free committed order π, the only admissible history without T is `π.erase T`, for any deterministic learner. `committed_undeniable_iff`: presence at replay(π) is `Mattered` (replay(π) ≠ replay(π.erase T)), decidable; `mattered_written`: a lesson that mattered was written; `written_not_mattered` (t = 2, C = 1): the converse fails.
- **The pair.** `free_order_receipt_free`: absence by a zero port (sound and complete for the port-only reader, `zero_port_exact`), presence coNP-hard on the gadget, lived histories are not receipts. `committed_order_auditable`: presence is two replays (linear in the data), absence still a zero port.
- **Free deletion.** `free_deletion_complete` (t ≤ C): a lived past of the curriculum without T whose writers avoid a port p of T ends with p at 0, and that reading certifies for every history that T is not written; `free_deletion_iff`: some order without T leaves a port of T at 0 iff some lived writer set without T avoids a port of T. On the one cell (t = C = 1): `oneCell_free_deletion_complete`, `oneCell_free_deletion_iff` (iff some maximal packing of the rest avoids a port of T, via `lived_iff_maxPacking`), `oneCell_free_deletion_iff_not_strong` (iff some port of T has a non-strong clique in the rest, via `fixed_iff_strong`).
- **Deniable membership.** `deniable_no_receipt` (abstract), `no_receipt_of_indistinguishable` (same public view as a world without T: no sound certificate accepts, unconditionally), `presence_sound_iff`, `deniable_no_receipt_free`, `lived_writer_no_receipt`.
- **Design theorem.** `verifiable_deletion_deniable_membership` (t ≤ C, 1 ≤ C): deletion certified by a zero port, exactly characterised, the reader exact, and every sound presence certificate rejects every deniable state. Contrast `committed_membership_receipt`: on `{0}, {1}, {0,1}` with committed order `{0}, {1}, {0,1}`, `{0}` mattered (a replay receipt) and is deniable in free order on the same public data.

**Reading (corrected).** An earlier reading said that receipt-freeness and committed-order auditability exclude each other, so the primitive does not survive. That conflated two audits: unlearning needs an audit of absence, and the zero-port audit uses no order. In free order the primitive lives: deletion verifiable unconditionally, membership without receipt; above c* deniability makes receipt-freeness information-theoretic, below c* it is computational (worst case, NP ≠ coNP). A committed order with public data gives presence receipts (one replay), so the primitive needs the order to stay free. Lessons with a private tag port have a one-read receipt (`tag_iff`).

**Limits.** Presence hardness is worst case (the gadget); on natural keys above c* ≈ 3.55 almost every lesson is deniable (no receipt exists), and below c* average-case hardness of presence is not measured. For Res(⊕), the Lean reduction from keyed CSPs to undeniability is now proved (section "Presence of a lesson is exponentially hard to certify in Res(⊕)", `lean/PresenceHard.lean`): presence certificates there have size exp(Ω(n)) on random wirings, unconditionally. Absence needs records that never decrease: weights of guarded learners, split counters (P, N) for hinge SGD and the signed perceptron. The zero port certifies the published state: a seal and write integrity are assumed. A modified copy of T that differs on the zero port escapes the certificate. Deletion is uncertifiable when every port of T is in a strong clique of the rest. Discrete natural-learner model; nothing measured on SGD.

## The boundary of the dichotomy is a strong-clique condition (Lean: `lean/StrongClique.lean`; checked: `dichotomy/strong-clique/`)

**Setting.** One guarded cell, threshold 1, cap 1. The competition graph has the lessons as vertices and an edge between lessons that share a port. `C_v` is the clique of lessons that contain port `v`. A clique is *strong* if it meets every maximal independent set.

**Proved in Lean** (lessons non-empty; also stated on the native cell):
- The finals are exactly the unions of maximal packings, i.e. of maximal independent sets (`lived_iff_maxPacking`).
- Port `v` is written in every final iff `C_v` is strong (`fixed_iff_strong`).
- `v` has the same value in every final iff no lesson contains `v` or `C_v` is strong (`determined_iff`).
- The curriculum has a single final iff every non-empty `C_v` is strong (`predictable_iff`), iff every maximal packing covers every covered port (`predictable_iff_perfect`).
- A missable port has a short certificate (`not_strong_iff`).
- With lessons of at most 2 ports, missability is a matching-saturation question (`twoPort_not_strong_iff`). It is therefore polynomial, by Edmonds' algorithm.
- With lessons of at most 3 ports, port `v` of `H ∪ {{v,u} : u ∈ U}` is fixed iff `H` has no exact cover of `U` (`gadget_fixed_iff`). So deciding whether one bit is fixed before the run is coNP-complete.

**Paper, from Tao–Yang–Zang 2026 (CIS recognition is coNP-complete, arXiv:2608.11289, preprint, not peer-reviewed).** With unbounded lessons, deciding whether a curriculum has a single final is coNP-complete. The curriculum is built as follows:
- lessons are the vertices of their graph;
- ports are the clause clique plus one maximal clique per edge, which makes polynomially many ports.

**Checked** (`check_strong_clique.py`):
- The Lean statements agree with all orders on 4,000 random curricula (22,267 ports).
- The 2-port test agrees with brute force on 20,117 ports.
- The X3C gadget agrees on 600 instances.
- For the reduction above, single final ⇔ CIS ⇔ UNSAT on 120 3-SAT instances.

**Open.** It is not known whether deciding a single final is coNP-complete with lessons of at most 3 ports (conjectured). The Tao–Yang–Zang joins need large lessons. The one-port gadget with patches runs into a mod-3 zero-sum obstruction. A search of 1,988 symmetric and 60,000 random patch families found none that works. Details are in `lean/notes/StrongClique.md`.

## Lived commitment, B1: binding fails the kill test (checked, `lived-commitment/binding/`)

Binding asks whether a cheater can find a *switch*: two disjoint families of lessons that exactly cover the same ports, on an unplanted random curriculum.

**Protocol.**
- k = c·n distinct uniform triples; c ∈ {3, 4, 5, 6, 8}; n from 60 up to 600–1,200.
- Attacks, run on the 2-core:
  - CDCL (CaDiCaL);
  - dedicated growth search;
  - LP dive;
  - LLL and BKZ-20 on the integer kernel;
  - GF(2) even covers with repair;
  - dense core.
- Every reported switch was verified.

**Result.**
- **No attack is polynomial.** The cost per switch grows exponentially in n for every attack. Large-n points separate this from a power law (LP dive: 0/32 at n = 450 for c = 4).
- **But the security constant is tiny, and it falls as c grows.** The smallest switch has about α(c)·n ports, with α = 0.035 / 0.0195 / 0.012 / 0.0085 / 0.0048 at c = 3 / 4 / 5 / 6 / 8, and the growth search pays a few bits per extra lesson pair. Estimated cost per port:

| c | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|
| bits per port | 0.04–0.09 | 0.023–0.052 | 0.014–0.033 | 0.010–0.023 | 0.006–0.013 |

  A meet-in-the-middle variant would roughly halve these values.
- **Lattice reduction is polynomial per run** and finds verified switches at every size tried (BKZ-20: four 27-port switches at c = 4, n = 300 in about 5 minutes). Its yield decays at roughly 0.016–0.022 bits per port.
- **Finite sizes are worse.** Six-port switches exist with constant probability whenever n ≲ 9c², and are found in milliseconds.

**Verdict.**
- **The window clashes.** Inside the hiding window (c ≥ 4.5, from B2), binding is at most about 0.03 bits per port, so the kill clause (< 0.03 bits per port) triggers. Binding is strongest at c = 3, which is below the hiding threshold c₁ ≈ 3.65: hiding and binding pull in opposite directions.
- **Cost of 80-bit security:** about 2,500–4,000 ports at c = 4, before meet-in-the-middle.
- **The lived commitment is not a viable cryptographic primitive at useful parameters.** It remains a valid, exponentially binding construction with a small constant.

## Lived commitment, B2: hiding holds for c ≥ 4.5 (checked, `lived-commitment/hiding/`)

The lived commitment hides the lived packing P behind the public state W. Hiding is measured by H∞(P | W), with the exact greedy posterior over the exact covers of W.

**The exact weighting.** A random order outputs a cover P′ iff every lesson outside P′ comes after some P′ lesson it meets. This gives a recursion:
- f(∅) = 1;
- f(T) = Σ_{x∈T} f(T∖x) / (|T| + a(T)), where a(T) is the number of non-P′ lessons all of whose P′-neighbours lie in T.

It is computed exactly for |P′| ≤ 21 and by tuned importance sampling above that. Against 10⁸ simulated orders on three instances, χ² p = 0.34 / 0.65 / 0.78.

**Results** (570 instances, n = 30–120, c = 3.5–6).
- **The greedy weighting barely concentrates the posterior.** The heaviest and lightest covers differ by at most ×30, and log₂Z − H∞ ≤ 2.5 bits. Hiding is governed by the number of covers.
- **H∞/|W| (bits per port of W), at n = 90 / 120:**

| c | n = 90 | n = 120 |
|---|---|---|
| 3.5 | 0.015 | 0.007 (→ 0) |
| 4 | 0.065 | 0.058 |
| 4.5 | 0.097 | 0.095 |
| 5 | 0.146 (≈0.155 by estimate) | — |
| 6 | ≈0.26 (estimate) | — |

  Values with c ≥ 4.5 at n = 120 hit the enumeration cap and are lower bounds.
- **Backbone** (lived lessons present in every cover): it rises at c = 3.5 (0.33–0.54); falls to 0.004 at c = 4 (n = 120); and is about 0 at c ≥ 4.5.
- **The lived P is a typical draw from the posterior,** not its most likely cover. Its mean marginal is 0.09–0.43.
- **Parity bias of a public XOR hash of P:** median 0.004–0.009 at c ≥ 5 (n ≥ 60), heavy-tailed at c = 4, and 0.2–0.5 at c = 3.5.

**Verdict.**
- **c ≥ 4.5 passes:** about 0.10–0.26 bits per port, no backbone, negligible bias.
- **c = 4 passes marginally:** about 0.03 bits per port projected asymptotically.
- **c = 3.5 fails,** as expected below c₁ ≈ 3.65.
- **Caveat:** the asymptotic statements assume log Z per port converges to the first-moment rate, i.e. the open plurality conjecture.

## M2 on paper: the uniqueness threshold is proved; plurality is not yet (`natural/moments/`)

**Setup.**
- N = |W|, m = |P|, and δ = decoys inside W per port of W.
- Planted model: P plus δN uniform decoy triples inside W.
- x = fraction of P's triples that a cover drops, i.e. its distance from P.

**First moment.** E[Z], the expected number of covers other than P, has an exact closed form, a sum over the number of dropped P-triples. Its exponent per port of W is

  φ(x; δ) = H(x)/3 + (x/3)·ln(3δx²/e²) + δ·g(x/3δ),  where g(y) = −(1−y)ln(1−y) − y.

**What is rigorous.**
- **Theorem 1 (uniqueness).** For δ < 2.1915 (2.2195 conditioned on the decoy degrees), P(another cover exists) ≤ E[Z] = O(N⁻²). Mapped to the natural key with δ measured at n = 6,000, this gives **c₁ ≈ 3.65** (3.69 conditioned on degrees). The older estimate c* ≈ 3.55 came from a cruder model.
- **Theorem 2 (no nearby cover).** At any δ, with high probability no other cover lies within x_lo·m of P. Every other secret differs from the lived one in at least about 54 / 42 / 35 % of its triples at c = 4 / 4.5 / 5. This explains why local swaps never work.

**Above the threshold.**
- **Cover entropy φ\*:**

| c | φ\* per port of W | SP complexity Σ (stress test) |
|---|---|---|
| 3 | −0.066 | negative |
| 4 | +0.032 | +0.03–0.05 |
| 4.5 | +0.075 | +0.05–0.08 |
| 5 | +0.115 | +0.10–0.13 |

  φ\* matches Σ, and each SP cluster is a single isolated cover, so there is no sign of condensation.
- **Typical overlap with P:** other covers keep 19 / 15 / 13 % of P's triples at c = 4 / 4.5 / 5, against 20 / 17 / 12–14 % measured.

**What is not proved: plurality (c₂).**
- **The gap.** The second moment fails by a small exponential factor, e^{εN} with ε ≈ 0.001–0.003 after degree conditioning. The excess shrinks as δ grows and is borderline at c = 5.
- **Where it comes from.** Some P-triples are kept preferentially beyond their degrees, which matches the extra signal BP picks up over degree features.
- **What would close it.** A second moment conditioned on richer local data (e.g. BP fields), certified by interval arithmetic, plus small-subgraph conditioning.
- **Until then,** c₂ = c₁ is a conjecture. It is supported by the agreement with SP, by ln Z = ln E[Z] − O(1), and by a quenched–annealed gap of at most about 0.001 per port.

**Greedy bias.**
- **Decoy density:** real keys have 2–4 % more decoys inside W, which shifts c₁ by about −0.10.
- **Inside W, nothing else:** cover counts are the same for natural keys, a degree-preserving shuffle, uniform decoys, and natural decoys with P redrawn (250 instances, n = 60–90). So the planted-vs-null signal of the stress test sits in the triples outside W, which do not affect the secrets.

**Prediction.**
- **Measured agreement:** E[Z] matches the measurements, e.g. 4.1·10³ predicted vs a median of 6,934 measured at n = 90, c = 4.5.
- **Testable consequence:** c = 3.5 is pre-asymptotic. "Half unique" at n ≤ 180 should become "unique with high probability" for n ≳ 500.

## M2 in Lean: secrets of the natural key are exactly the exact covers of W (Lean, `lean/Plurality.lean`)

**Standalone model.**
- Ports are any type with decidable equality, and lessons are Finsets.
- Greedy t = 1 law: a lesson is kept iff it is disjoint from the current state.
- A secret is any reordering of the curriculum whose greedy run keeps P and ends at w.

The file builds warning-free, has no `sorry`, and every theorem depends only on the axioms propext, Classical.choice and Quot.sound.

**What is proved.**
- **Maximality:** `greedy_maximal`, `kept_maximal_packing`. Every nonempty lesson meets W.
- **Plurality:** `cover_reachable`. Any exact cover of W by curriculum lessons is kept by some reordering (the cover first, then the rest), and that reordering ends at the same W.
- **Key characterisation:** `secret_iff_cover`, `plurality`. Valid secrets are exactly the exact covers of W. `plurality_example` gives a 4-port curriculum with two distinct valid secrets, checked by `decide`.
- **Monotonicity is needed:** `reset_secret_iff`, `reset_trivial_secret`. If per-port erase steps are free, every reachable key is inverted by a fixed linear-time map, and the reachable keys are exactly the subsets of the union. This holds only for free erasures. Erasures that are public curriculum steps are not formalised.
- **The silence guard is needed:** `unguarded_order_free`, `unguarded_no_secret`. Without the guard the final state is the union of the curriculum whatever the order, so no secret exists.

## M2 in Lean: a lived past is unique iff the curriculum has no switch (Lean, `lean/SwitchFree.lean`)

**Claim.** Take the greedy t = 1 learner of `Plurality.lean` and a curriculum of distinct nonempty lessons. Every public state has at most one lived secret, up to order, iff the curriculum has no *switch*. A switch is two lesson-disjoint packings drawn from the curriculum, the first nonempty, with the same union. Without a switch, presence is binding: a lesson of the lived secret is in every lived secret of the same state, and it cannot be denied. Two local checks need no uniqueness at all. A port of W that lies in only one curriculum lesson inside W certifies that lesson's presence. A lesson with a port outside W is certainly absent. This is the deterministic core of a "verifiable deletion, binding presence" primitive.

**Proved in Lean** (no `sorry`; the audit checks 8006 declarations, standard axioms only; details in `lean/notes/SwitchFree.md`).
- **A switch is a collision.** `switch_collision`: a switch (M₁, M₂) gives two orders, M₁ then M₂ then the rest, and M₂ then M₁ then the rest. Both end in the same public state. They keep M₁ ++ G and M₂ ++ G, which are different families. The proof reuses `kept_of_packing`, `kept_of_blocked` and `kept_append`.
- **No switch, no collision.** `exactCover_perm_of_switchFree`, `binding_of_switchFree`: two exact covers P₁ and P₂ of the same state differ by the switch (P₁ ∖ P₂, P₂ ∖ P₁). Without a switch they are the same family. This direction needs only distinct lessons.
- **Equivalence.** `binding_iff_switchFree`. `switch_example`: the 4-port curriculum of `plurality_example` has a switch and is not binding.
- **Presence and absence.**
  - `mem_of_binding`: presence is binding.
  - `mem_of_degree_one`: if a port p ∈ W lies in exactly one curriculum lesson inside W, that lesson is in every lived secret of W. This holds in every curriculum.
  - `not_mem_of_port`: a lesson with a port outside W is in no lived secret of W. This is the zero-port check of `ZeroPort.lean`, in this model.
- **Deniability.** This is the bridge to `Deniability.lean`, at threshold 1, cap 1, with one dose on every port of W.
  - `exactCover_of_deniable`: a denial of T is an exact cover of W that avoids T.
  - `not_deniable_of_switchFree`: without a switch, the lessons of a lived secret are not deniable.
  - `not_deniable_of_degree_one`: a lesson with a degree-one port inside W is not deniable, in any curriculum of distinct lessons.
- **Inverting is decoding, for 3-port lessons.** `card_le_of_cover`: a family of 3-port lessons that covers W has at least |W|/3 lessons. `card_eq_iff_exactCover`: for curriculum lessons inside W that cover W, equality holds iff the family is an exact cover of W. By `secret_iff_cover`, that is a lived secret when W is a genuine public state.

**Scope.**
- **Random curricula are not switch-free.** In the hard window, random curricula have switches. B1 (`lived-commitment/binding/`) found and verified switches at every size tried. Their existence at every size rests on a first-moment estimate (`fm.py`), not on a proof. Binding against a committer who picks the order is therefore collision resistance. That is a computational assumption, which B1 measured as exponential with a small constant; it is not proved here.
- **An honest random order needs less.** It needs uniqueness only at the lived state, not at every state. "M2 on paper" proves that the lived packing is then the only exact cover of W with high probability, for c below c₁ ≈ 3.645 (`natural/moments/`). The proof is rigorous for the planted model, and the map to c uses a measured density. This statement is not formalised.
- **Receipts are partial.** Degree-one receipts need no uniqueness, but not every lived lesson has one. They cover about 1 − (1 − e^(−3δ))³ of lived lessons, where δ is the number of decoys inside W per port of W (`natural/receipts/degree_one.py`, `degree_one.txt`). At n = 3000, 20 keys per density, 196 of 15,596 lived lessons have a receipt at c = 3.2 and 122 of 15,652 at c = 3.35, against 1.13 % and 0.82 % predicted. At c = 2.5 the count is 786 of 14,973; at c = 4.0 it is 22 of 15,976.
- Only the greedy t = 1, cap 1 law is covered. No hardness statement is proved.

## Every switch is large in an expanding curriculum (Lean, `lean/SwitchRadius.lean`)

**Claim.** Take the greedy t = 1 learner and a curriculum of distinct k-port lessons, k ≥ 3, that expands up to s: every family of 1 ≤ r ≤ s lessons covers more than (k − 5/4)·r ports, the inequality of `Statement.Expanding`. Then every switch has more than s lessons. Two lived secrets of one public state are the same family, or each has more than s/2 lessons outside the other. A denial of a lived lesson replaces more than s/2 lessons of the lived secret. The past can be replaced, but not edited locally.

**Proved in Lean** (no `sorry`, standard axioms only; details in `lean/notes/SwitchRadius.md`).
- `switch_balanced`: the two sides of a switch of k-port lessons have the same length.
- `switch_radius`: a switch (M₁, M₂) has s < |M₁| + |M₂|. Both sides tile the same 3r ports with 2r lessons, which expansion forbids when 2r ≤ s.
- `perm_or_switch`, `perm_or_far`, `secret_perm_or_far`: two exact covers, or two lived secrets, of one state are the same family or differ in more than s/2 lessons on each side.
- `denial_far`: in the counter model of `Deniability.lean` (threshold 1, cap 1, one dose on W), a denial of a lesson T of a lived secret P is an exact cover of W without T that misses more than s/2 lessons of P.

**Scope.**
- **Expansion of random 3-port curricula is proved** in `lean/SwitchRandom.lean` (next section): for all but a 64K⁴/n fraction of random 3-port curricula with m ≤ Δn lessons, the hypothesis holds with s = ⌊n/⌈32K⁴⌉⌋, K = 2e³Δ.
- **Measured radius** (`natural/receipts/minrad.py`, `minrad.txt`; radius = lessons of the denial outside the lived secret). On natural keys (10 keys per cell, all searches exact) the minimum denial radius grows with n at c ≤ 5: at c = 3.5 it is 3, 5, 14 lessons for n = 30, 60, 90; at c = 3.0 it is 2, 9, 18. At n = 60, no denial of radius ≤ 3 was found for c = 3.0 to 5.0, against 7 to 12 per cell at n = 30. At c = 6.0, n = 60, 2 of 166 denials have radius 2, consistent with an expansion radius ε(c)·n that shrinks as c grows.
- **A large switch is not a hard one.** The theorem bounds the size of every collision, not the time to find one. Collision search remains the computational assumption of the binding statement above.

## Random 3-port curricula have a rigid past (Lean, `lean/SwitchRandom.lean`)

**Claim.** Draw m ≤ Δn lessons, each a uniform injective 3-tuple of ports (Δ ≥ 1). Let K = 2e³Δ, M = ⌈32K⁴⌉, n ≥ 2M and s = ⌊n/M⌋. Then for all but a 64K⁴/n fraction of curricula, a fraction that tends to 0, the conclusions of the previous section hold with no hypothesis on the curriculum: every switch has more than s lessons, two lived secrets of one public state are the same family or each has more than s/2 lessons outside the other, and every denial of a lived lesson misses more than s/2 lessons of the lived secret.

**Proved in Lean** (no `sorry`, standard axioms only; details in `lean/notes/SwitchRandom.md`).
- `card_not_expands3_le`: with m ≤ Δn and 32K⁴s ≤ n, at most a 64K⁴/n fraction of 3-port wirings fail expansion up to s (every set T of 1 ≤ |T| ≤ s lessons covers more than 7|T|/4 ports). This is the first-moment count of `card_not_expands_le` with 5 ports replaced by 3; the exponent of the bad event is t/4 in both cases.
- `curr_nodup`, `lessonExpanding_curr`: an expanding wiring (s ≥ 2) has distinct lessons, and its curriculum satisfies `LessonExpanding 3`.
- `pastRigid_of_expands`, `card_not_pastRigid_le`: the combination with `switch_radius`, `secret_perm_or_far` and `denial_far`. `exceptional_fraction3_tendsto`: the exceptional fraction tends to 0.

**Scope.**
- **Model.** The Lean model draws m independent uniform injective 3-tuples, so lessons may repeat; a repeated lesson violates expansion, so such curricula fall in the exceptional fraction. The experiments in `natural/` use c·n distinct random 3-sets. Transferring the bound by conditioning on distinct lessons is not formalised.
- **Constants.** M ≈ 8.3·10⁷·Δ⁴: the statement applies from n ≈ 1.7·10⁸·Δ⁴, with radius s ≈ n/(8.3·10⁷·Δ⁴). The theorem says nothing at the sizes of the measured radii of the previous section (n ≤ 90).
- As in the previous section, the radius bounds the size of every collision, not the time to find one.

## Presence of a lesson is exponentially hard to certify in Res(⊕) (Lean, `lean/PresenceHard.lean`; notes: `lean/notes/PresenceHard.md`)

**Claim.** Take a `maj5` instance: m ≤ Δn random injective 5-scopes S (Δ ≥ 1) and a target y. Build the indicator-gadget curriculum E(S, y): for each variable v, lessons A_v = {u_v} ∪ {(j,i,0) : S_{j,i} = v} and B_v = {u_v} ∪ {(j,i,1) : S_{j,i} = v}; for each constraint j and each z with maj5(z) = y_j, the lesson {q_j} ∪ {(j,i,z_i)}. Add the full-port lesson W*. For the guarded learner at t = 1, the state "one dose on every port" is lived with W* as its only writer, W* is undeniable iff the instance has no solution, and, outside a vanishing fraction of wirings, every Res(⊕) proof of that undeniability (a refutation of the exact-cover CNF G of E) has size exp(Ω(n)).

**Proved in Lean** (no `sorry`, no `native_decide`, standard axioms only).
- `gadget_to_canon`: over any field, a degree-D PC refutation of G gives a degree-5·max(D, 2) PC refutation of the canonical CNF of the instance. The substitution is s_{A_v} ↦ x_v, s_{B_v} ↦ 1 − x_v, s_{(j,z)} ↦ ∏_i [x_{S_{j,i}} = z_i]; each substituted clause vanishes on the cube (`bool_complete`) or depends on one constraint and vanishes where it holds (`local_complete`).
- `gCNF_maj5_width`, `gN_maj5`: G has width 16 and 2n + 16m variables.
- `presence_hard_random`: with K = 4e⁵Δ, M = ⌈64K⁴⌉, Λ = ⌈288eM + 20eΔ⌉ + 4 and n ≥ 46080MΛ, all but a (128K⁴ + 144MΛ)/n fraction of the wirings have, for every y, every Res(⊕) refutation of G of size at least exp(⌊⌊n/(72MΛ)⌋/5⌋² / (2048(2n + 16m))). This composes `maj5_pc_hardness_random`, the transfer and `pangDegreeSize_holds`.
- `undeniable_iff_unsat`, `refutation_certifies_presence`: W* is undeniable iff G is unsatisfiable iff the instance has no solution (`exactCover_iff`, `gCNF_sat_iff`, `exact_iff_sat`, on top of `witness_presence`); a Res(⊕) refutation of G certifies presence.
- `card_sat_targets_le`: for every wiring, at most 2^n of the 2^m targets are satisfiable.
- `presence_receipt_random`: the combination, stated for the learner.
- `presence_absence_gadget`, `absence_cheap_presence_hard_random` (`lean/PresenceAbsence.lean`): the same state with added decoy lessons, where absence of every decoy has a one-port certificate and presence of W* keeps the Res(⊕) bound (see Scope).

**Reading.** On this curriculum the asymmetry between absence and presence is unconditional for one proof system: the trainer holds the lived history with W* as only writer, yet every Res(⊕) proof that W* was necessary has exp(Ω(n)) lines. This supplies, for Res(⊕), the Lean reduction from keyed CSPs to undeniability. The hardness itself comes from the CSP: the curriculum embeds a refutation of a random maj5 instance into a presence certificate, and the size bound is the Res(⊕) bound for that instance. The hard lesson W* covers every port.

**Scope.**
- **Encoding.** The bound is for Res(⊕) refutations of the stated CNF G; encodings with extension variables and stronger proof systems are not covered, and a general efficient verifier remains conditional.
- **Targets.** The size bound holds for every y and is meaningful when the instance is unsatisfiable, which holds for all but 2^n of the 2^m targets (a vanishing fraction when m ≥ n + ω(1), e.g. Δ ≥ 2).
- **Absence, in the same state (`lean/PresenceAbsence.lean`).** In W* + E alone every port carries one dose, so no lesson has a zero port. Add r fresh ports ⊥_i outside W* and, for every lesson L of E and every i, the decoy L ∪ {⊥_i}. The published state is still "one dose on every port of W*" (fresh ports at 0), lived with W* as its only writer. `absence_cheap_presence_hard_random` (same constants and exceptional fraction as `presence_hard_random`, any r): in that one state, every decoy has the one-port certificate "⊥_i reads 0", sound for every history and reached by the retraining without it (`free_deletion_complete`); the zero-port reader is exact and certifies exactly the decoys (`presence_absence_gadget`); W* is undeniable iff the instance has no solution, and every Res(⊕) refutation of G has size exp(Ω(n)). A decoy can never enter an exact cover because its fresh port reads 0 (`exactCover_decoy_iff`), so the presence CNF is literally G and the bound transfers unchanged. The absent lessons with a cheap certificate are these added decoys; the lessons of E, also unwritten in the honest history, have no zero port and no one-port certificate.
- **Constants.** At Δ = 1, MΛ ≈ 4.9·10²⁸: the statement applies from n ≈ 2.3·10³³, and the exponent is about 8.6·10⁻⁶⁸·n. Only the asymptotic form exp(Ω(n)) has content.

## Presence of a typical lesson: the honest cover, with natural absent lessons (Lean, `lean/PresenceTypical.lean`; notes: `lean/notes/PresenceTypical.md`; measured, `natural/receipts/frozen_lessons.py`)

**Claim.** The previous section needs an added full-port lesson W* (and, for absence, added decoys). Here neither is used. Plant y from a hidden point x* (y_j = maj5(x*_{S_j})) and train E(S, y) honestly: the learner writes the exact cover of x* (A_v or B_v for every variable, L_{j, x*|S_j} for every constraint), and the state is one dose on every gadget port. Add r extra ports and any family R of q further lessons that meet the gadget ports and stick out of them (each has an extra port); in the honest run they meet the state and are blocked, so the extra ports stay at 0. In that one state: a lesson of the honest cover is undeniable iff it is frozen (every solution selects it); for all but a vanishing fraction of wirings, every Res(⊕) proof of the presence of a frozen lesson has size exp(Ω(n)), for every x*; and every further lesson has a one-port certificate of absence.

**Proved in Lean** (no `sorry`, no `native_decide`, standard axioms only).
- `lemmaGX`: Lemma G with one exceptional constraint. If constraint j0 is strengthened by a clause C0 on its variables, implied by a local condition that the other four positions can enforce whenever one position i ≠ p0 is left free, the canonical CNF plus C0 has no PC refutation of low degree under the expansion of `lemmaG_forcing3` (4|N(T)| > 15|T|). The boundary loses at most one cluster, and small sets (|T| ≤ 2) are handled exactly (`bd_card_geX`: |T| ≤ 12|bd T|). This covers a unit literal x_v = c (`unit_hQ`) and a forbidden local pattern x_{S_j} ≠ z (`pattern_hQ`).
- `pcHardX_random`: with Λ' = ⌈960eM + 20eΔ⌉ + 4 and n ≥ 1200MΛ', all but a (128K⁴ + 480MΛ')/n fraction of the wirings have, for every y and every lesson L whose variable occurs in a scope, PC degree > ⌊n/(240MΛ')⌋ for the canonical CNF plus the clause "L is not selected" (`unsel`).
- `undeniable_iff_frozen`, `undeniable_iff_presCNF_unsat`, `lived_honest`: the honest past lives the state; a gadget lesson is undeniable iff it is frozen iff the presence certificate CNF (exact-cover clauses on the gadget ports over all lessons, further lessons included; ¬s_L for every lesson with an extra port; ¬s_{L0}) is unsatisfiable. Further lessons never enter an exact cover.
- `pres_to_canon`: a degree-D PC refutation of the certificate CNF gives a degree-5·max(D, 2) refutation of the canonical CNF plus "L0 is not selected" (substitution of `gadget_to_canon` on gadget lessons, s_R ↦ 0 on further lessons; the unit ¬s_{L0} becomes that clause exactly).
- `absence_natural`, `zero_port_natural`: every further lesson is in the curriculum, the retraining without it lives the same state, an extra port of it reads 0 and certifies for every history that it is not written; the zero-port reader is exact and certifies exactly the further lessons.
- `presence_typical_random`: the combination with `pangDegreeSize_holds`. With a = ⌊n/(240MΛ')⌋ and at most r0 further lessons through each gadget port, 128 + 8r0 ≤ ⌊a/5⌋, all but a (128K⁴ + 480MΛ')/n fraction of the wirings satisfy, for every x*, every lesson L0 of E(S, y), every such R and every cap C ≥ 1: every Res(⊕) refutation of the certificate CNF of L0 has at least exp(⌊a/5⌋² / (2048(2n + 16m + q))) lines.

**Measured** (`natural/receipts/frozen_lessons.txt`, exact solution sets by enumeration; m = round(Δn) uniform injective 5-scopes, planted target). Frozen lessons among all lessons of the honest covers:

| n | Δ = 1 | Δ = 1.5 | Δ = 2 | Δ = 3 | Δ = 4 |
|---|---|---|---|---|---|
| 16 (200 instances) | 2032 / 6400 | 5432 / 8000 | 8023 / 9600 | 11812 / 12800 | 15743 / 16000 |
| 20 (100 instances) | 1473 / 4000 | 3645 / 5000 | 5337 / 6000 | 7737 / 8000 | 9892 / 10000 |
| 24 (40 instances) | 560 / 1920 | 1741 / 2400 | 2425 / 2880 | 3789 / 3840 | 4800 / 4800 |

**Reading.** The hard lesson is no longer an added lesson: it is any frozen lesson of the past the learner actually lived, and at Δ ≥ 2 most lessons of that past are frozen at the measured sizes. The absent lessons with a cheap certificate are no longer copies of gadget lessons: they are arbitrary lessons that stick out of the learned ports, exactly the lessons the guarded learner blocks, as in the natural keys of `natural/`. In one published state, absence of each of them has a one-port certificate, while presence of a frozen lesson of the honest past needs exp(Ω(n)) Res(⊕) lines.

**Scope.**
- **Proof system.** Res(⊕) refutations of the stated certificate CNF; extension variables and stronger systems are not covered.
- **Which lessons.** The bound concerns the frozen lessons of the honest cover; the non-frozen ones are deniable. That frozen lessons exist, or form a majority, is measured only at n ≤ 24, not proved.
- **Designed.** The curriculum is the indicator-gadget curriculum of a planted maj5 instance. The further lessons must stick out of the gadget ports (a non-gadget lesson inside them could create new exact covers), at most r0 ≤ ⌊a/5⌋/8 − 16 of them may pass through each gadget port, and their number q enters the exponent, so q = O(n) is needed for exp(Ω(n)). The unwritten gadget lessons outside the honest cover have no zero port and no one-port certificate.
- **Constants.** At Δ = 1, MΛ' ≈ 1.65·10²⁹; the statement applies from n ≈ 2.5·10³⁴ and the exponent is about 6.9·10⁻⁷⁰·n (m = n, q = 0). Only the asymptotic form exp(Ω(n)) has content.

## Control M1b: the silence guard is necessary but not sufficient; doses must be whole (checked, `classification/unguarded-control/`)

All recovered histories were re-simulated and verified. The curriculum was always published sorted.

- **B. No guard ("write unless saturated"):** g_p = min(C, number of lessons containing p) for every order, so there is no secret. SAT needs 0 conflicts up to n = 960.
- **C. Guard plus per-port saturation:**

| (t, C) | Regime | Median conflicts | Scaling |
|---|---|---|---|
| (1, 1) | t ≤ C | 648k at n = 180, c = 4 | ×1.8–5.2 per +30 ports |
| (2, 2) | t ≤ C | 801k at n = 150 (c = 3), censored at n = 180 | ×4.9–8.7 per +30 ports |
| (3, 2) | t > C | 28k–59k at n = 360 | ~n^2–2.5 |
| (4, 2) | t > C | ≤ 12k at n = 300 | ~n^1.2–2.3 |
| (5, 2) | t > C | ≤ 40 at n = 300 | trivial |
| (2, 1) | t > C | 28–145 at n = 180 | flat |

  Every row is fully order-dependent: 100 random orders give 100 different final states. Only the unclipped rows (t ≤ C, where every write is a whole +1 on all ports) look exponential.
- **A. BSF with depression off (λ = 4):** still order-dependent (100/100 distinct finals at P = 160), but cheaper than with depression. Fits P^2.85, with 64k conflicts at P = 128. BSF's margin gate is in the clipping regime.

**Reading.** At the sizes tested, the hardness ingredients appear to be the silence guard, monotone writes and whole, unclipped doses (t ≤ C). This connects with the partial-dose law, where a cut write signs its author. Exponential and high-degree polynomial growth cannot be told apart at n ≤ 180; the evidence is the 3–5 decade cost gap between regimes with the same order dependence.

## Classification test M1: guarded laws vs depression (checked, `classification/`)

The Classification Conjecture says that guarded learning laws make history recovery exponential above an overlap threshold, while other laws stay polynomial. M1 tests it with three experiments, cost measured as median CaDiCaL conflicts, with every recovered history re-simulated and verified.

**Two-level guarded learner (t = 2, C = 2).** The inverse is to find lessons covering each port exactly g_p times, such that lessons that share a saturated port form a forest.
- Its cost grows by about ×5–8 per +30 ports, as at t = 1, and is at least as high as t = 1 at the same size.
- At c = 4: 98k conflicts at n = 150, 240k at n = 180, 755k at n = 210 (2/6 unsolved).
- The exponential fits slightly better at c = 3–4. A power-law fit would need an exponent of 6–7.
- **Kill test "t = 2 is polynomial": not triggered.**

**Guards plus weak depression (t = 1).** A firing non-target lesson resets masked dosed ports, with probability q per port.

| q | Median conflicts | Fit |
|---|---|---|
| 0 (control, same instances) | 786k at n = 180, ≥ 2M at n = 240 | exponential preferred |
| 0.2 | 1.4k at n = 240, 7.7k at n = 960 | ~n^1.7 |

- **Depression destroys hardness even with the guards in place,** so the kill test "guards plus depression stay exponential" is not triggered.
- **Monotone (forward-only) writes are a necessary ingredient.** That is consistent with the polynomial BSF control, which has depression.
- **Untested:** the half "unguarded but monotone laws are easy" has no control yet. It needs BSF with depression off, or a cell that writes whether or not it fires.

**BSF control scaled to P = 80** (λ = 4).
- Power law P^3.04 (R² 0.978) against exponential (R² 0.896).
- Still polynomial-preferred, with a growing hard tail. P = 96–128 could not be reached.

**Methodological warning.** If lessons are numbered in lived order, CaDiCaL's default choices replay the true greedy order, with 0 conflicts at every size. Every SAT-cost measurement must publish the curriculum in an order unrelated to the lived order (sorted or shuffled). The leaky run is kept as `classification/exp1_leaky_order.jsonl`.

**Verdict.** The conjecture survives M1. The hardness ingredients look like guards plus monotone writes. Telling an exponential apart from a high-degree polynomial needs larger n.

## Stress test of the natural key: c = 4–5 survive, c = 3 is exposed (checked, `natural/lsa-stress/`)

Natural greedy ensemble, c = k/n ∈ {3, 4, 4.5, 5}, n up to 1,500–2,000.

**Survey propagation with decimation.**
- **SP collapses to BP** on the useful fixed point (all variables frozen).
- **Complexity Σ per port of W:**

| c | Σ per port of W |
|---|---|
| 3 | −0.04 to −0.09 |
| 4 | +0.03 to +0.05 |
| 4.5 | +0.05 to +0.08 |
| 5 | +0.10 to +0.13 |

  A positive Σ means exponentially many isolated, frozen solution clusters, the classical hard phase.
- **Decimation:**
  - c = 4 and 4.5: 0 of 72 instances solved at n ≥ 120;
  - c = 5: 0 solved at n ≥ 300;
  - c = 3: BP/SP lands exactly on P for about 8–17% of keys, still seen at n = 1,500. **c = 3 is exposed.**

**Low-degree features** (24 local features, logistic regression and gradient boosting, n = 60 to 960).
- **Test AUC for "triple ∈ P" is flat in n:**

| c | Logistic regression | BP marginal |
|---|---|---|
| 3 | 0.77 | 0.85 |
| 4 | 0.705 | 0.725 |
| 4.5 | 0.69 | 0.70 |
| 5 | 0.67 | 0.68 |

- **Most of the signal is port degree inside W:** 0.65–0.68 on its own. Richer features add only 0.02–0.03.
- **Recovery is weak:** taking the top |P| triples recovers 23–30% of P, against base rates of 9–12%.

**Real keys against a planted null.**
- **What is detectable:** real keys can be told apart from a null in which all other triples meet W and the count inside W is matched. The AUC rises from 0.67–0.74 at n = 120 to 0.97–0.99 at n = 1,920, and the effect grows like √n.
- **Cause:** greedy covers high-degree ports preferentially, so fewer outside triples meet W in exactly one port, and there are about 2% more triples inside W per port.
- **What it means:** the full natural key is not a quiet planting, and a reduction must use a degree-corrected null. The signal is global and has given no gain for recovery so far.

## Plurality: one public key, many valid secrets, no second lived secret (checked, `natural/plurality/`)

Natural greedy key: a random curriculum of k = c·n triples, a random order, greedy maximal packing P, and W = ∪P.

**Theorem: every exact cover of W can be reached by greedy.** P is maximal, so every curriculum triple meets W. It therefore meets some triple of any exact cover P′ of W, which makes P′ a maximal packing. Living the triples of P′ first then makes greedy produce P′. As a check, all 66,063 enumerated covers are maximal packings.

**Measured results.**
- **W has many exact covers.**
  - At c = 3, W usually has a single cover; at c = 3.5 it is about half and half.
  - At c ≥ 4, W has more than one cover in almost every instance, up to n = 180. Examples: 20/20 at n = 90, with a median of about 7,000 covers at c = 4.5; 60/60 at n = 120, where most instances reach the 1,000-cover cap.
  - At n ≥ 240 no solver finds even one cover within 20–30 s, so plurality there is inferred from the trend, not measured.
- **Re-living almost never gives back the same W.** The probability falls like about e^(−0.38n): roughly 10⁻² at n = 12 and 10⁻⁶ at n = 45, with 0 hits in 2.04 million re-lives at n ≥ 60. When W does come back (small n only), the secret differs 70–98 % of the time.
- **Knowing P does not help find a second cover.**
  - The nearest other cover differs in about 50–70 % of P's triples, e.g. median 56–68 triples at n = 240–300.
  - Finding a second cover given P takes as long as finding any cover from scratch.
  - At n ≥ 240 and c ≥ 3.5 both searches time out.

**What this means for the key.**
- **What holds: ambiguity.** For c ≥ 4, the public key does not determine which secret was lived.
- **What fails: "many lived secrets".** A second secret cannot be obtained by living again, so a group key or key rotation by re-living is ruled out.
- **The holder has no shortcut.** A second secret is as hard to find for the holder as breaking the key is for an attacker.

## The learned key is exactly as hard to break as Goldreich's function is to invert (Lean, `lean/GoldKey.lean`)

**Setting.**
- Public key: the wiring S, the predicate P and the learned state post(f(x)).
- Secret key: an admissible lived history containing E that ends at that state.

**Proved theorems.**
- `key_gives_preimage`: any secret key gives a preimage of y.
- `preimage_gives_key`: any preimage gives a key, its honest life.
- `key_exists_iff`: a public state has a secret key iff it is the image of some input.
- `public_key_inj`: the public state determines y and nothing else.
- `honest_length`: the honest key has 2n + 1 lessons.

The proofs have no `sorry` and depend only on the axioms propext, Classical.choice and Quot.sound. They hold for every n, m, S, P with every output reading at least two distinct inputs, so the standard XOR-AND predicate is allowed.

**Audit.**
- On keygen's distribution the reduction is tight in both directions.
- Both conversion maps run in linear time.
- The model is the atomic one with cap 1.
- Grade: major as a learning-theory result. As cryptography it is neat, but not new, because any one-way function already gives identification and signatures.

**Not covered: the natural random key.** That is the key from a random curriculum and greedy packing. Covering it is the next target.

## Partial doses: the present notarises the past (audited, paper)

Question: do partial doses, where the cell's own present cuts an ERROR section, make key recovery harder?
Answer: no. They make it easier.

- **A cut write is signed.** Every port written by a lesson that is cut gets the same fractional part, fixed by one arrival gap. Ports that share a fraction share an author, so each cut triple of P can be read straight off the analog state.
- **The leak compounds.** Labelled triples are fixed, and propagation shrinks what is left of the exact cover. Even a few labels break the isolated-cluster structure that makes c = 4 to 5 hard.
- **Order leaks too.** A fraction encodes a gap between two lessons, which is a partial-order constraint.

**Law.** Authorship erasure needs anonymous writes: every author leaves an identical whole dose. Quantisation into whole doses is what keeps the past plural and private, and wherever the present cuts a write, it re-signs that write.

**Design rule for K1.**
- Use the atomic, integral variant. The public key is integer data only (curriculum plus W).
- A physical device must guarantee that no write is ever cut, by using a refractory entry and delayed delivery.
- The device must never be open to analog readout.

**Kill test, not run yet.** In the timed simulator:
- measure the fraction of cut lessons;
- check that attribution from fractional parts has an AUC of about 1;
- show that the quantised interface brings the cut rate to 0.

## Control: a standard stop-learning synapse (Brader-Senn-Fusi type) is not one-way (checked, `bsf-comparison/`)

We ran the same inverse problem ("given the initial and final states, find an order that reproduces the final state") on a standard stop-learning network. It has binary synapses, potentiation or depression gated by a margin δ, and patterns with exactly 10 active inputs. The rule is the discrete form of the Brader, Senn & Fusi 2007 rule, taken from memory and not checked against the paper.

- **The final state depends on order.** This holds for 100% of instances once the overlap λ = mP/N ≥ 1, and still holds at convergence. Depression turns the network into a recency palimpsest.
- **Recovery gets harder with overlap.** At equal size, cost is about 20× higher at λ ≥ 3 than at λ = 0.25. The effect then levels off.
- **The cost grows polynomially, not exponentially.** CaDiCaL conflicts grow like P^3.2–3.6, measured up to P = 64 patterns. The power law fits better than an exponential at every overlap, and there is no sharp transition. The only hint of a hard tail is 2 failures out of 7 instances at λ = 4, P = 64.
- **The inverse is very degenerate.** Many orders reproduce the same final state, and the solver almost never returns the true order.

**Reading.** Making the past costly to recover is generic. Making it exponential and authorship-erasing is not, at least at these sizes. That stronger behaviour comes from the kernel-R guards: a cell writes only while silent, stops on success, and writes whole doses. The control suggests the one-way behaviour belongs to the kernel-R law rather than to stop-learning in general, but larger BSF sizes could still turn exponential, so this is not settled.

## Ideas tested and killed (and why)

| Idea | Killer |
|---|---|
| Remainder ρ as a key | A timed teacher steers it; latency reads it. |
| Twins that resemble each other (shared remainder, native cell) | A positive secrecy rate needs an eavesdropper coarser than about 0.05 pulse-width. At fine timing, a perfect nominal cell beats the imperfect twins. |
| Twins that tune to each other (sum public, difference secret) | Speed-up-only learning moves the meeting point to the fastest cell; the transient leaks. Prior art: KLJN. |
| Write-side no-cloning by the room budget | An emulator needs no room; physical constants are measurable. |
| Learning-consumed strong PUF (body certification) | Mismatch carries no entropy (full-dose identities); history gives only a few bits per cell, below the interface budget. |
| "Identity = history" as a key | Per cell, B > H makes the state readable; after E only f(x) remains. |
| SIS hardness for real training (update vectors uniform modulo q) | Real fixed-point updates are small and structured; lattice reduction finds vectors about 8 times shorter (median) than for uniform matrices. |

General lesson: classical physics prices manufacture but never forbids it. Unclonability here therefore rests on computational hardness (one-way functions), not on a physical law.

## Interface built from the learning law (checked, `interface/`)

The trusted arbiter is removed in the atomic model.

**Design.** Every line and preset is public and identical on every device. All cells are capped (C = 1).
- One external line per lesson, plus a hardwired line L_E.
- Capped OR gates feed the gadget's lines.
- Five copies of a capped "two or more lines" detector (θ = 2).
- Every writable cell has garble ports from these detectors, with total garble gain ≥ θ.

**What the design achieves.**
- Any lesson with two or more lines is a no-op: every pulsed writable cell fires, so nothing writes. A static per-cell check shows this holds in every state, not only in reached states.
- Rules "one lesson per read" and "only these lessons" therefore become unreachable violations.
- "E only after two presentations" cannot be enforced by a monotone, inhibition-free law. But an early E is always publicly detectable, through the gadget's own 01/10 readout check. An optional tamper-bit latch makes it explicit.

**Exhaustive BFS over all 2^(2n+1) − 1 subsets of lines, in every order, for n = 3, 4, 5 and m = 1, 2.**
- Every final is either exactly s(f(x)), where x is set by the first-lived lesson of each pair, or fails the public check.
- 0 violations and 0 leaking multi-line lessons.
- Every x is reachable, and the state still depends only on f(x).
- Control without protection, n = 3: 8 and 24 wrong-x histories land on valid finals.

**Timed caveat.** The timed version needs four additions with known delay and jitter bounds:
- refractory entry cells;
- a detector window covering interaction plus writing;
- delayed delivery of data behind the garble;
- refractory gadget cells.

These must exclude partial doses. This has not been simulated.

**In Lean, for the native gadget (discrete model, every n and m).** `NativeHonest.lean` and `NativeInterface.lean` carry the design over to the native gadget of M3 (lessons `pair i v`, E, R, F) and prove it.
- **The honest shape.** `AdmissibleH` = `Admissible` with each pair at most twice and E, R, F at most once. The key equivalence holds on it in both directions (`keysH_iff_preimage`, `keyH_iff_sat`), and on every admissible history a final of the form `post y` has y = f(xOf h), with or without R and F (`admissible_post`).
- **The front end** (`ifront`, 7n + 13 cells, cap 1). One external line per lesson; capped OR drivers for the gadget lines; a θ = 2 detector over all lines with ports preset at 1; two-stage presentation counters per pair and one counter per E, R, F, whose firing (third presentation of a pair, second of E, R or F) feeds a garble OR; an E gate (θ = n + 1) armed by the second presentation of each pair; R and F gates armed by an E that passed. Every gadget cell gets one garble port preset at 1 (`Net.front`, `NetFront.lean`).
- **What is proved.** One lesson of the composite, with any set of lines, is a step of an explicit abstract machine (`iface_step`); a lesson with two or more lines writes nothing anywhere (`iface_step_multi`). The curriculum lessons that reach the gadget always form an admissible history of the honest shape (`effective_admissibleH`), and every such history, presented line by line, passes unchanged (`effective_iff`). Hence every history of line presentations ends with the gadget at `post(f(x))`, the final state of the honest key of x, or not of the form `post y` for any y (`iface_post_or_fail`), where x is the letter of the first single-line presentation of each pair (`xI_eq_first`). The key equivalence and the CSP form of forging hold through the interface (`iface_keys_iff_preimage`, `iface_forge_iff_sat`); after an honest key the whole state, front end included, depends on x only through f(x) (`iface_honest`).
- **Differences from `iface.py`.** E before the pairs are complete is not merely detectable: it consumes the single E and the device never passes the public check. R and F before an effective E are consumed the same way. No tamper latch is needed.
- **Scope of the negative result.** With thresholds at most 1, firing in `Net` is an OR of the presented lines (`Net.fires_union`, `Net.no_pair_detector`). The detector (θ = 2), the E gate (θ = n + 1) and the fan-in 4 of garbled gadget cells are outside the certified `NativeCells` fragment.
- **Clocked front end, 22 December 2026.** A [two-port construction](dichotomy/native-robustness/framed-interface/README.md) uses T4 coincidence gates, separate stored bits for E and a timed veto on each driver. It proposes the same optional lesson at the output for every sequence of framed line sets. The argument uses a trusted clock, a design-specific parameter box and bounded link delays. It includes rational inequalities and finite checks.
- **Input-triggered front end, 22 December 2026.** A [follow-up](dichotomy/native-robustness/framed-interface/BURSTS.md) derives the reference from the incoming lines. It assumes one pulse per active line, burst spread at most 0.29 and first arrivals at least 24 apart. A binary collector supports up to 8,192 lines. A second construction allows arbitrary finite size with calibrated merge links and quadratic cell count. Both stop at the driver outputs.

## Open
- **Native timing.** Formalize the framed construction, establish the timing contract at the receiving gadget, and determine what can be guaranteed without an externally imposed frame.
- **The timed native cell:** partial doses must be excluded. Otherwise the inverse problem becomes a linear programme.
- **Scale:** n ≥ 1,500; algebraic attacks.
- **The seal:** write-integrity is a hardware assumption. A substrate where the state is reachable only through history would remove this assumption.

## Files

| Folder | Contents |
|---|---|
| `lean/` | the Lean package (`lake build` runs every proof and the axiom audit); `notes/` holds detailed write-ups |
| `lean-native/` | bridges M1–M5 in kernel-R's native cell semantics; build steps in its README |
| `lean-bridges/` | Lean map and missing bridges |
| `dichotomy/` | order collapse, polymorphism census, learning laws on one cell, native competition, read at entry, tolerance boxes |
| `hardness/` | planted generator and attacks (CDCL, Algorithm X, local search, BP, MILP, X3C), algebraic degree, parity solvers, Res(⊕), MAJ5∘XOR₃ |
| `natural/` | natural learners: plurality, stress tests, moments, the unique-and-hard window, deniable lessons |
| `classification/` | guarded laws against depression, and the unguarded control |
| `sgd-forgery/` | exact deniability of training examples for hinge-loss SGD on real data (SMS, YouTube and sentiment datasets); `gradients/`: are real update vectors uniform SIS columns?; `protocol/`: the audit threat model, planned forgeries and a measured protocol |
| `lived-commitment/` | binding and hiding tests |
| `interface/` | interface built from the learning law |
| `goldreich/` | Python and C exhaustive checks of the gadget and its relaxations |
| `quietness/` | quietness test, survey propagation, basin test |
| `bsf-comparison/` | control: a standard stop-learning synapse |
| `puf-entropy/`, `one-time-memory/`, `timed-presents/`, `keys/` | closed explorations (PUF entropy, one-time memories, cell-local presents, twin cells) |

**Running the scripts.**
- Scripts that use the kernel-R model look for kernel-R in the `KERNEL_R` environment variable. By default they look for a `kernel-R` checkout next to this repository.
- Run each script from its own folder, e.g. `cd hardness && python3 x3c.py 1 200`.
- For Lean, see [Reproduce a build](../RESEARCH.md#reproduce-a-build) in the research guide.
