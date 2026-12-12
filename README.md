# Kernel-R-Unforgeable-Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Predictable before the run, or untraceable after it — never both.**

A learning system whose final state can be computed before the run cannot hide its past. A system that can hide its past has no such formula. This repository proves where that boundary lies and how hard the hidden side is. It then follows the hardness as far as it goes: from one analog cell of kernel-R, through the perceptron and hinge-loss SGD, to a single open question about circuits for a product map over $A_5$. Answering that question would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

Here, **forging** means producing *some* admissible history that reaches the public state exactly. "Lean" means machine-checked against the standard axioms; "paper" means a written proof, refereed where stated. 

## Main results at a glance

| | Result | Status |
|---|---|---|
| 1 | **The dichotomy.** For every deterministic learning system, a final state computable before the run and an untraceable past exclude each other. A system can hide its past iff one of its lessons moves a reachable state. | Lean |
| 2 | **Forging a past is NP-complete**, already on one guarded cell; with 2-port lessons the order alone suffices. On average, forging is equivalent to inverting a one-way function. | Lean reductions; NP membership on paper |
| 3 | **Proofs that a forged state has no past are exponentially long.** On expanding wirings, resolution and DAG-like resolution over parities need size exp(Ω(n)), and polynomial calculus needs degree Ω(n). | Lean |
| 4 | **Circuits of kernel-R cells.** Exponential size for an explicit NP function with Fisch(n) − 2 NOT gates, one gate from $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. | Lean |
| 5 | **The perceptron and hinge-loss SGD are on the hard side.** Deciding whether an example could have been left out is NP-complete, and one zero port certifies that a lesson was never written. | Lean; measured on real data |
| 6 | **Down to the physical cell.** kernel-R's native analog cell executes the discrete model within a ±0.3 % box. | Lean |
| 7 | **The $A_5$ host map is the bridge to P/poly.** Recognising its outputs is the native question, and on designed hosts it is NP-complete. A superpolynomial circuit bound for some family of $A_5$ hosts is therefore *equivalent* to $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. | Lean bridge; paper, refereed |
| 8 | **On random hosts, restricted circuits fail.** Membership is outside AC⁰[p] for every prime p and NC¹-hard under projections. Fibres have constant size, and the image is in P/poly iff exact predictors of one bit have a common polynomial bound. | paper, refereed; Lean in part |

The [status table](#what-is-proved-what-is-checked-what-is-not-done) gives the exact scope of each formalisation.

## The learning side

### 1. The dichotomy, for every deterministic learning system (Lean)

Without competition between lessons, every admissible order ends at a closed formula of the curriculum: the final state is known before the run, as kernel-R computes it. With competition, composing copies of a system embeds every circuit exactly, and this happens exactly when some lesson moves a reachable state.

On one cell the boundary is exact: a curriculum has a single final iff every covered port's clique of lessons is strong. No polynomial-time test captures this for unbounded lessons unless P = NP; kernel-R's *room* condition is a sufficient local test. [`archive/PAPER-learning-systems.md`](archive/PAPER-learning-systems.md)

### 2. Forging or recovering a past is NP-complete (Lean reductions)

One guarded cell already suffices, and with 2-port lessons the order alone does. Across the grid of guarded laws on one cell, history recovery is in P or NP-complete, with two families open. On average, forging is equivalent to inverting a one-way function, in both directions. NP membership and the running times are on paper.

### 3. Proofs that a forged state has no past are exponentially long (Lean)

These bounds hold for random-like wirings with 3-forcing predicates, including the MAJ5∘XOR₃ learner.

- **Resolution:** size exp(Ω(n)).
- **Polynomial calculus:** degree Ω(n).
- **DAG-like resolution over parities:** size exp(Ω(n)).
  - On bounded-degree expanders there are two independent proofs, neither using an unproved degree–size relation.
  - On uniform random wirings the bound goes through a pinned Lean proof of Pang's degree–size relation. Braun's generic subspace criterion applies with a separated space given by the Mikša–Nordström operator, and an alteration argument supplies its density.

[`hardness/reslin-general/`](learning-manufacture/hardness/reslin-general/README.md)

### 4. Circuits made of kernel-R cells (Lean)

- **No inverters:** size 2^Ω(N^(1/4)/√log N) for Andreev's polynomial function, and quasi-polynomial size for clique.
- **Up to log n − 4 log log n inverters anywhere:** superpolynomial size for a monotone NP function.
- **Fisch(n) − 2 NOT gates:** exponential size for an NP function, one gate from NP ⊄ P/poly.

### 5. The perceptron and hinge-loss SGD (Lean, measured on data)

kernel-R's cell writes only while silent, never lowers a gain, and writes whole doses. The perceptron and hinge-loss SGD do the same, by exact theorems covering minibatches, bias and Pegasos. Consequences:

- deciding whether an example could have been left out is NP-complete, even given an honest history;
- any forgery yields a short vector of the update lattice;
- one zero port certifies that a lesson was never written, without the data and without the order.

A forger who plans the run is [measured separately](learning-manufacture/sgd-forgery/protocol/README.md). [Overview](learning-manufacture/OVERVIEW.md) · [real data](learning-manufacture/sgd-forgery/sms/results.md)

### 6. Down to the physical cell (Lean, within tolerance boxes)

Five bridges (M1–M5) prove that kernel-R's native analog cell executes the discrete model within a ±0.3 % box. The dichotomy and the hardness therefore hold for networks of real cells. [`lean-native/`](learning-manufacture/lean-native/README.md)

## The circuit side: the host map over $A_5$

Give each of $n$ vertices a hidden label in $A_5$, the group of even permutations of five objects. A host $H$ lists $m = 4n/3$ ordered triples of vertices, each vertex in four triples. Each output of $F_H$ is the ordered product of the labels on one triple. Given only the output list, **could any labelling have produced it?**

### 7. The native question, and an equivalent form of NP ⊄ P/poly

- **The bridge (Lean).** For the curriculum built from the list, the answer is yes exactly when an admissible history reaches the full state, and the reduction preserves circuit size. [`ImageBridge.lean`](learning-manufacture/lean/ImageBridge.lean)
- **Designed hosts (paper, refereed; gadget in Lean).** For every non-abelian centreless group, membership is NP-complete on designed hosts. For $A_5$ the gadget is explicit and formalised, except non-uniform Cook–Levin. So a superpolynomial circuit lower bound for some family of $A_5$ hosts is equivalent to $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.
- **Search to decision (paper, refereed; parts completed in refereeing).** On random hosts the planted labelling is unique with high probability. A membership oracle recovers it with O(n) queries, and so does a predictor of one bit of an erased output with small constant error.

### 8. What is proved on random hosts (paper, refereed; Lean in part)

All statements hold with high probability over random 3-uniform, 4-regular hosts.

- **Local uniformity.** Every set of at most n/3600 outputs is jointly uniform, so AC⁰ circuits cannot invert the map. This is folklore in substance.
- **AC⁰[p] for every prime p.** By coset projection, deciding membership needs depth-d size exp(n^{0.0967/d − o(1)}) with mod-$p$ gates, for each fixed prime $p$. Lean checks the deterministic projection (`ImageRung.lean`), with the host properties and the circuit bound as hypotheses.
- **NC¹-hardness.** The word problem of $A_5$ projects into the image, so membership is NC¹-hard under non-uniform projections. Polynomial-size ACC⁰ circuits for it would give NC¹ ⊆ ACC⁰. A self-contained paper with full proofs of this bullet, of the previous one and of the erased bit below: [`papers/image-hardness`](papers/image-hardness/main.pdf).
- **Low-degree tests.** Every degree-two test over $\mathbb F_p$ on the one-hot encoding has exponentially small distinguishing advantage. A self-contained paper with full proofs: [`papers/quadratic-tests`](papers/quadratic-tests/main.pdf).
- **Constant fibres and local decoders.** Every fibre has at most a constant number K of elements. Every Hamming ball of radius δn has an exact non-uniform decoder, so hardness of the erased bit must be non-local.
- **One bit suffices.** Given expansion and the joint count, the image is in P/poly iff exact predictors of one bit at the minority ports have a common polynomial bound.
- **Robust rigidity.** Outside a fraction $e^{-\gamma n/2}$ of the seeds, a labelling that violates t ≤ αm equations is within 2t/3 of the witness. With random roots, the direct-product bound then extends to labellings with o(n) violated equations.
- **The erased bit.** Erase one output and ask for a fixed balanced bit $b(y_j)$ of the missing permutation.
  - If every polynomial-size predictor has error at least $e^{-\sqrt n}$ on a family of good hosts for infinitely many sizes, then $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. The rarity of incompatible completions behind this is proved in full, and refereed again, in [`papers/image-hardness`](papers/image-hardness/main.pdf).
  - On random hosts the bit has error 1/2 − o(1) against AC⁰, and against AC⁰[p] for every p at size exp(n^{0.0967/h − ε}).
  - Products of local phases correlate with it at most $e^{-cn}$.
  - MAJ∘THR circuits need exp(n^{0.1934 − o(1)}) gates for error $e^{-\sqrt n}$.
  - Resolution refutations of its wrong value need width Ω(n) and size exp(Ω(n)).

[Host map](learning-manufacture/last-gate/HOST-MAP.md) (§0 summarises every statement with its tag) · [`PAPER.md`](PAPER.md) · [quadratic tests paper](papers/quadratic-tests/main.pdf) · [image paper](papers/image-hardness/main.pdf)

## The open question

A superpolynomial lower bound for unrestricted circuits would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$, for either target: membership, or the erased bit at error $e^{-\sqrt n}$. It is open. Four facts constrain any proof:

- **The NC¹ ceiling.** With the seeds fixed, every target above is a program over $A_5$, so these techniques stop at NC¹.
- **Hosts that look random but are easy.** Explicit hosts $H'$ and $H''$ share every local property used so far, yet have decoders of size $O(\sqrt n)$ and $O(n)$ in depth $O(\log n)$.
- **The $\mathbb Z_2$ twin.** It has an exact linear decoder on the same random hosts.
- **The solvable twins.** For $S_3$, $D_5$ and $A_4$, membership is in P on random hosts, although every AC⁰[p] bound above holds for them too.

So a proof must use a property of the host that fails on $H''$, and a property of the group that fails for every solvable twin, such as non-solvability. [`last-gate/`](learning-manufacture/last-gate/README.md)

## What is proved, what is checked, what is not done

| Claim | Proved in Lean | Checked | Not done |
|---|---|---|---|
| Predictable and untraceable exclude each other; competition is the boundary | every deterministic system | | |
| The exact boundary on one cell: a port is fixed iff its clique is strong; a single final iff every covered clique is strong | `StrongClique.lean` | brute force | single-final coNP-hardness with ≤ 3-port lessons (conjecture) |
| Composites of a system embed every circuit exactly iff a lesson moves a reachable state | every deterministic system; maps of linear size | | polynomial running time of the maps in Lean |
| Recovering or forging a past is NP-complete | the reductions: one guarded cell; the order alone already suffices with 2-port lessons | brute force | NP membership and running time in Lean (standard, on paper) |
| Guarded laws on one cell: history recovery is in P or NP-complete across the parameter grid; with 2-port lessons the order alone makes it NP-complete from threshold 2 | reductions and gadgets for every closed cell (`LawReduce`, `LawBands`, `LawPreload`, `LawHub`) | brute force | two open families (the CHF3 line; capped 2-port lessons) |
| Certificates that no history exists are large | resolution exp(Ω(n)); tree-like Res(⊕); polynomial-calculus degree Ω(n); DAG-like Res(⊕) exp(Ω(n)) on bounded-degree expanders (two independent proofs) and on uniform random wirings (with Attia Ahmed's Lean proof of Pang's relation, a pinned dependency) | parity-aware solvers | DAG-like Res(⊕) exp(Ω(n)) on uniform random wirings without Pang's relation |
| Inverter-free kernel-R networks need exponential size for an explicit NP function, superpolynomial size for clique | 2^Ω(N^(1/4)/√log N) for Andreev's polynomial function; quasi-polynomial for clique | | an exponential monotone bound for clique |
| With few inverter cells, kernel-R networks still need superpolynomial size | up to log n − 4 log log n inverters anywhere for a monotone NP function (Kardeş's recursive majority over Andreev's function), abstract inverter model; exponential size at Fisch(n) − 2 NOT gates for an NP function, one gate from NP ⊄ P/poly | | link to kernel-R's timed inverters; the last gate |
| Perceptron and hinge SGD are guarded learners; exact audits without an example are NP-complete | minibatches, bias, Pegasos | three text datasets: three regimes, edge near one feature per update | smooth losses, deep networks |
| A zero port proves a lesson was never written | every threshold; signed SGD and perceptron on split counters | 20,000 random lives | a test on the weights themselves (unsound) |
| Host-image membership reduces to deciding whether the full state has an admissible history | `ImageBridge.lean`, including circuit-size transfer | | superpolynomial size for unrestricted circuits |
| On designed hosts, A₅ host-image membership is NP-complete | the explicit gadget, the reading and the greedy self-reduction (`ClauseGadget`, `DesignedGadgets`, `SelfReduction`) | | non-uniform Cook–Levin in Lean |
| On typical A₅ hosts, image membership is outside AC⁰[p] for each fixed prime p and is NC¹-hard under projections | deterministic MOD projection in `ImageRung.lean` and the word rung in `WordRung.lean`, conditional on host properties and the circuit bound | paper proofs and checks in [#48](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/48) | unconditional separation from ACC⁰ or P/poly |
| On random A₅ hosts the erased bit has error 1/2 − o(1) against AC⁰ and AC⁰[p]; MAJ∘THR and resolution bounds | the word gauge, the planted inner-product rectangle and Lindsey's lemma, the resolution width and size bounds (`WordGauge`, `PlantedRectangle`, `Lindsey`, `BitResolution`) | paper proofs, refereed, with numerical checks | any bound beyond NC¹; unrestricted circuits |
| On random A₅ hosts: constant fibres, exact decoders in Hamming balls, P/poly membership iff exact one-bit port predictors have a common polynomial bound; direct products and robust rigidity | the deterministic cores (`AnchorCube`, `BallDecoder`, `PortInversion`, `CosetReading`, `FourLetters`, `BeyondQuadratic`, `DirectProduct`, `PlantedReads`, `MaskCubes`, `OrbitPivots`, `CrossNormal`, `RobustRigidity`, `RootSampling`) | paper proofs, refereed, with numerical checks | the random-host estimates in Lean; any unrestricted bound |
| kernel-R's native cell realises the discrete system | ±0.3 % box; honest-shape lives | ±7.76 % in simulation | wide boxes in Lean; a native interface |

The [detailed overview](learning-manufacture/OVERVIEW.md) gives the Lean names for the learning results, and [HOST-MAP §5](learning-manufacture/last-gate/HOST-MAP.md) those for the host map.

## Scope

- **Average case:** forging is equivalent to inverting a one-way function, in both directions. Lean proves the exact embedding of every circuit and both counting inequalities; the polynomial running time of the maps is argued on paper.
- **Proof complexity:** the constants are astronomically large. The bound exp(Ω(n)) for DAG-like Res(⊕) on uniform random wirings combines our PC-degree bound with Pang's degree–size relation (a preprint). Its Theorem 1.1 at p = 2, r = 1 is machine-checked in Lean by Attia Ahmed; without it, Braun's method loses a polylogarithmic factor there.
- **Machine learning:** linear models with hinge or perceptron losses and binary features. The lattice link is a reduction; real update lattices are measured, not assumed uniform.
- **Physical cell:** kernel-R's native cell model (`CELL.md`), lives of the honest shape for M5, the interface in the discrete model.
- **Host map:** the random-host estimates are on paper and refereed. Lean checks the deterministic cores, with the host properties as hypotheses. The techniques used stop at NC¹.

## Related work

Each half of the dichotomy has known relatives: order independence in abelian networks, Goldreich's local one-way functions, forged training histories in machine unlearning. What is specific here is the combination: the dichotomy for every deterministic learning system, unconditional proof-complexity bounds on its hard side, its transfer to the perceptron and hinge-loss SGD, and its realisation in a physical analog cell.

- **Preprints used here (not peer-reviewed).**
  - Braun (2026) on DAG-like Res(⊕) lower bounds and the generic subspace criterion. Its Lean code is vendored here under its MIT licence.
  - Pang (2026) on a degree–size relation for resolution over polynomials.
- **Lean formalisation used here.** Ahmed (2026) formalises Pang's relation at p = 2, r = 1; it is used here as a Lake dependency under its Apache-2.0 licence.
- **Proof complexity.** Mikša and Nordström on polynomial-calculus degree.
- **Average-case hardness.**
  - Liu and Pass (FOCS 2020, CCC 2022) on an NP-complete problem whose average-case hardness is equivalent to one-way functions.
  - Goldreich (2000) on local one-way functions.
- **Graph recognition.** Tao, Yang and Zang (2026, preprint) on recognising CIS graphs.
- **Forged training histories.** Thudi et al. (USENIX Security 2022) and Baluta et al. (CCS 2023) on forging SGD traces.
- **Order independence.** Mazurkiewicz traces and chip-firing.

Details in the [overview](learning-manufacture/OVERVIEW.md) and in [HOST-MAP §6](learning-manufacture/last-gate/HOST-MAP.md).

## How to check it

```sh
cd learning-manufacture/lean
lake exe cache get   # prebuilt Mathlib (Lean 4.35.0, Mathlib v4.35.0)
lake build           # every proof, warnings as errors, then the axiom audit
```

`Audit.lean` fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` would show up as `sorryAx`. GitHub Actions runs it on every push and pull request. Simulations and experiments run from their own folders; see [`RESULTS.md`](learning-manufacture/RESULTS.md).

## Repository map

| Path | Content |
|---|---|
| [`PAPER.md`](PAPER.md) | research draft: erased-bit prediction for the A₅ host map (full version: `papers/image-hardness`) |
| [`papers/quadratic-tests/`](papers/quadratic-tests/README.md) | paper: random group-product local functions fool quadratic tests (LaTeX and PDF) |
| [`papers/image-hardness/`](papers/image-hardness/README.md) | paper: the image of a random group-product map: AC⁰[p] at every prime, NC¹-hardness, the erased bit (LaTeX and PDF) |
| [`archive/PAPER-learning-systems.md`](archive/PAPER-learning-systems.md) | the write-up of the dichotomy and its hard side |
| [`learning-manufacture/OVERVIEW.md`](learning-manufacture/OVERVIEW.md) | every claim with its Lean names; adversaries; native bridges |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |
| [`learning-manufacture/key-between-two-lessons/`](learning-manufacture/key-between-two-lessons/README.md) | discrete M2 experiment on transient order bits and shared keys under bounded observation |
| [`learning-manufacture/last-gate/`](learning-manufacture/last-gate/README.md) | host maps, circuit lower bounds and the open P/poly question |
| [`learning-manufacture/last-gate/HOST-MAP.md`](learning-manufacture/last-gate/HOST-MAP.md) | the A₅ host map: every statement with its tag and its Lean files |
| [`learning-manufacture/lean/`](learning-manufacture/lean/) | the Lean package (Braun's code in `BraunPort/`) |
| [`learning-manufacture/lean-native/`](learning-manufacture/lean-native/README.md) | bridges in kernel-R's native cell semantics |
| [`learning-manufacture/hardness/`](learning-manufacture/hardness/) | proof-complexity bounds and attacks |
| [`learning-manufacture/sgd-forgery/`](learning-manufacture/sgd-forgery/sms/results.md) | exact audits on real and synthetic data, and the audit protocol |
| `learning-manufacture/dichotomy/`, `natural/` | checks and natural learners |

## Origin, AI assistance and license

Companion of [kernel-R](https://github.com/HevisNico/kernel-R), which computes a network's final memory before the run; here, the other side: when the past can be secret, and how hard it is to recover. Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses; physical assumptions and results cited without formalisation (such as Pang's degree–size relation) remain subject to independent review.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).
