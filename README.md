# Kernel R — Unforgeable Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**What can a learned state reveal about its past?**

Suppose a cell has two empty memory slots, called ports. Lesson A fills the first and lesson B fills the second. Both AB and BA leave the same state. Anyone can give an order that works. Even with unlimited computation, an observer who sees only the final state cannot tell which order actually ran.

Kernel R studies what changes when lessons compete for the same ports. Given the public list of lessons and the final state, **forging a history** means finding *any* allowed ordering of that list that reproduces the state exactly. In a training audit, a related question matters. Could the same model have been trained without a particular example?

[Try a repair](#try-a-repair) · [Main results](#main-results-at-a-glance) · [Open questions](#open-questions) · [Cryptographic research](#cryptographic-research) · [Check the proofs](#how-to-check-it)

## Try a repair

In the M2 model, a lesson writes all its ports if every one is empty. Otherwise it writes nothing. A run succeeds if it fills every port. The lessons that write then form an exact cover.

Two successful recordings differ only in the order of the first two lessons. Their states agree after four attempts. The last lesson fills a single port. Remove that lesson and reset the cell. Keep the first two attempts of one recording and reorder the rest. **Which opening can still fill every port?**

Run the [repair experiment](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md) from the repository root with Python 3.10 or later. It uses only the standard library.

```sh
python3 learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/repair.py
```

The [19,824 checks](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/repair-results.txt) compare both openings against truth tables and replay every repair found. The search can take exponential time.

## Main results at a glance

| Question | Result | Evidence |
|---|---|---|
| When is forging easy? | If every admissible order gives the same final state, the published order itself is a witness. Commutation on reachable states guarantees this. | [Lean](learning-manufacture/lean/General.lean) |
| What can a network express? | Copies of a deterministic system with bounded local control can encode every Boolean circuit exactly if and only if a lesson changes a reachable state. | [Lean](learning-manufacture/lean/Universal.lean) |
| How hard is recovery? | Deciding whether a history exists is NP-complete even on one guarded cell. Families with average-case hardness for recovery exist if and only if one-way functions exist. | [Reductions in Lean, complexity arguments on paper](archive/PAPER-learning-systems.md) |
| How large is a proof that no history exists? | On the specified expanding instances, resolution and DAG-like resolution over parities require exponential size. Polynomial calculus requires linear degree. | [Proofs and hypotheses](learning-manufacture/hardness/reslin-general/README.md) |
| Can a training example be omitted? | Exact omission audits are NP-complete for the linear perceptron and hinge-loss SGD models studied here. A zero in a counter that never decreases can certify that a lesson never wrote. | [Lean reductions](learning-manufacture/OVERVIEW.md) and [three datasets](learning-manufacture/sgd-forgery/sms/results.md) |
| How close is the model to a physical cell? | The native hybrid-cell equations implement the discrete rule under explicit timing and parameter conditions, including a ±0.3% tolerance box. | [Lean and simulations](learning-manufacture/lean-native/README.md) |
| What do circuit lower bounds cover? | For an explicit NP function, circuits with at most $\lceil\log_2(n+1)\rceil-2$ NOT gates need stretched-exponential size. On typical A₅ hosts, image membership is outside AC⁰[p] for each fixed prime p and is NC¹-hard under projections. | [Lean](learning-manufacture/lean/FischPoly.lean) and [paper](papers/image-hardness/main.pdf) |

The detailed tables for [learning systems](learning-manufacture/OVERVIEW.md#what-is-proved-what-is-checked-what-is-not-done) and [circuits](learning-manufacture/OVERVIEW.md#circuits-and-group-products) separate formal proofs, paper arguments, finite checks and open claims.

## Open questions

**Can one algorithm choose the right opening?** Given the lessons and both recordings, the algorithm must always return a bit in deterministic polynomial time. It must choose correctly whenever exactly one opening works. Such a rule exists **if and only if P = NP**.

The [repair construction](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md) makes the two openings stand for the two values of a Boolean variable. [Apply the rule one variable at a time](learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/frontier-audit.md). If the formula still has a solution, either the next choice is forced or both choices preserve a solution. Check the final assignment to decide SAT. Conversely, a polynomial-time SAT solver could test whether an opening admits a completion. See also [safe deletion](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md) and the proposed bounds for specific proof methods in [PR #66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66).

**Can polynomial-size circuits recognise a possible output?** Label vertices by elements of A₅, the even permutations of five objects. A public list of ordered triples, the *host*, specifies which three labels to multiply for each output. Could *any* labelling have produced the observed products? [ImageBridge](learning-manufacture/lean/ImageBridge.lean) translates this question into the existence of a history.

Membership is NP-complete on specially designed hosts. A superpolynomial lower bound for unrestricted Boolean circuits on some family of A₅ hosts is **equivalent to NP ⊄ P/poly**. The [random-host results](papers/image-hardness/README.md) cover restricted circuits. Both P versus NP and the unrestricted circuit question remain open.

## Cryptographic research

Two experiments are under review. They rely on different assumptions.

- **Inverting public products.** Given a public host and its products, how hard is it to find a compatible labelling? [PR #65](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/65) reports an independent count that found one solution in each of six small A₅ examples, including two where the first solver timed out. One-wayness on large random hosts remains conjectural.
- **Shared secrets from private observations.** [PR #64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/64) studies readers who observe a transient order bit before two states merge. Privacy depends on private randomness and explicit limits on what an observer can record. A full record of the order reveals the bit.

Neither experiment establishes a security guarantee for deployment or a public-key encryption scheme.

## How to check it

Use [Lean 4.35.0](learning-manufacture/lean/lean-toolchain) and [Mathlib v4.35.0](learning-manufacture/lean/lakefile.toml). Start at the repository root.

```sh
cd learning-manufacture/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[CI](.github/workflows/lean.yml) builds this package with warnings treated as errors. The [axiom audit](learning-manufacture/lean/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound` in the audited declarations. A `sorry` introduces `sorryAx` and fails the audit. The [native proofs](learning-manufacture/lean-native/README.md) have separate build instructions.

## Repository map

| Path | Content |
|---|---|
| [Learning systems](archive/PAPER-learning-systems.md) | Order independence, circuit embeddings and history recovery |
| [Quadratic tests](papers/quadratic-tests/README.md) | When random group products fool degree-two tests |
| [Quadratic tests of random local functions](papers/boolean-quadratic-tests/README.md) | Sharp thresholds for polynomial output lengths, the Tri-Sum-And case and bounds for general predicates |
| [Image hardness](papers/image-hardness/README.md) | Modular circuit bounds, NC¹-hardness and an erased bit. This paper corrects the [earlier draft](PAPER.md). |
| [Detailed overview](learning-manufacture/OVERVIEW.md) | Proof status, model assumptions, experiments and related work |
| [`learning-manufacture/RESULTS.md`](learning-manufacture/RESULTS.md) | every result, with its protocol |
| [`learning-manufacture/key-between-two-lessons/`](learning-manufacture/key-between-two-lessons/README.md) | discrete M2 experiment on transient order bits and shared keys under bounded observation |
| [`learning-manufacture/last-gate/`](learning-manufacture/last-gate/README.md) | host maps, circuit lower bounds and the open P/poly question |
| [Host map](learning-manufacture/last-gate/HOST-MAP.md) | Statements, review notes and Lean modules |
| [Lean package](learning-manufacture/lean/) | Proofs, dependencies and the axiom audit |
| [Proof complexity](learning-manufacture/hardness/) | Lower bounds and solver experiments |
| [Training audits](learning-manufacture/sgd-forgery/protocol/README.md) | Threat models and experiments with planned forgeries |

## Origin, AI assistance and license

This repository is a companion to [kernel-R](https://github.com/HevisNico/kernel-R), which studies when a network’s final memory can be computed before the run.

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [proof credits](learning-manufacture/OVERVIEW.md#related-work) include Braun’s vendored Lean code and Attia Ahmed’s formalisation of the case of Pang’s degree–size relation used here.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).
