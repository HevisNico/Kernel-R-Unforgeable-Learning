# Kernel R — Unforgeable Learning

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**What can a system remember that an observer cannot see?**

[Six cells](#can-a-hidden-past-still-choose-an-action) · [The graph invariant](#what-can-a-graph-hide) · [Selected results](#selected-results) · [Current research](#current-research) · [Open questions](#where-do-we-go-from-here) · [All papers](RESEARCH.md#manuscripts) · [Run Lean 4](RESEARCH.md#reproduce-a-build) · [AI use](#research-roles-and-ai-use) · [Review](#independent-review)

Kernel R began with [*The Reset Operator*](https://zenodo.org/records/23176699). How can a system keep crossing a threshold under sustained input? The [learning cell](https://github.com/HevisNico/kernel-R/blob/main/model/CELL.md#main-unit) briefly closes its input gate when it fires. What survives that interruption? How could we tell?

## Can a hidden past still choose an action?

Train two copies of a six-cell network. Each sees the same nine presentations of five lessons, A through E, in a different order. Replay those familiar lessons in any sequence. In the nominal equations, **every cell fires at exactly the same times in both copies**. Now give both copies the same new command.

| Training order | First output under command P | First output under command Q |
| --- | --- | --- |
| `AABEACCDB` | Right | Left |
| `AACEABBDC` | Left | Right |

All six cells fire. Under command P, seeing the right output fire first identifies the first history. Seeing the left output fire first identifies the second. The commands leave the learned parameters intact, so we can ask again. A reader who sees only **which** cells fire loses that timing information.

[Paper, pp. 3–7](papers/hidden-actions/paper.pdf#page=3) · [Commands, times and checks](papers/hidden-actions/README.md) · [Lean 4 proof of Theorem 1](learning-manufacture/lean/HiddenActionMain.lean#L105) · [Scope](RESEARCH.md#proofs-on-main)

## Can we omit the only example that changed the weights?

Start at $w=(0,0)$. For each positive example $x$, add $x$ to $w$ if $w\cdot x<1$.

- Present $(1,1)$, then $(1,0)$, then $(0,1)$. Only the first example changes the weights.
- Omit $(1,1)$. Now both remaining examples change the weights.

Both runs end at $(1,1)$. The final weights alone cannot distinguish the two histories. For this perceptron in arbitrary dimension, deciding whether some order of the remaining examples reproduces the weights is [NP-complete](RESEARCH.md#training-histories).

**Which lesson can we safely drop?** A lesson that originally did nothing can become essential when another goes missing. In a [related training model](RESEARCH.md#time-and-space-for-branching-programs), even 51% success at finding a safe deletion can require superlinear time with sublinear memory.

<a id="from-training-histories-to-hidden-memory"></a>

<a id="from-training-histories-to-hidden-communication"></a>

## What can a network learn from timing?

**Can a network find its own timing reference?** In a [construction with irregular inputs](learning-manufacture/dichotomy/native-robustness/framed-interface/BURSTS.md), the cells collect a burst of pulses into a single reference event. The construction needs bounds on arrival times within each burst and enough space between bursts.

**Can memory shape geometry?** Keep the wires fixed. The learned state can change which contacts pass on a shift in firing time. In [one experiment](papers/learned-geometry/README.md), a global measurement of the resulting graph recovers a bit that small samples of the underlying records cannot reveal.

## What can a graph hide?

The [expanding fraction $\theta$](papers/expanding-fraction/article/paper.pdf#page=2) measures how much of a graph family can sustain expansion as we test larger and larger sets of vertices.

Join a path and an expander of the same size by one edge. Let both grow. The expander contributes half the vertices, so $\theta=1/2$. In the local noise model, this halves the best hidden one-step memory rate relative to an expander at the same noise level. The [canonical core](papers/canonical-core/README.md) locates the expanding part when local neighbourhoods converge in distribution.

- **Can a sensor tell memory from a reset?** Two [networks][memory-pair] can produce the same distribution of local observations for as long as the sensor watches. One forgets in a single step. The other preserves a message for a reader who sees the whole network at a prescribed time.
- **Can the sensor tell which way time runs?** Small groups of sites can look the same in either direction. The [full recording][capacity] can still reveal an arrow of time. In this model $\theta$ sets the fraction of the maximum asymmetry that can remain hidden.
- **What does $1-\theta$ measure?** Suppose two graphs have nearly identical frequencies of local neighbourhoods. In the [comparison model and limits of Theorem 1](papers/local-agreement/README.md#main-results), $1-\theta$ is the largest fraction guaranteed in a common induced subgraph with negligible boundary under one relabelling.
- **When does the memory formula fail?** Paths and isolated sites both have $\theta=0$. With enough [shared randomness](RESEARCH.md#shared-randomness-inside-the-network), both can reach the full one-step rate allowed by the noise.

## Can one network certify a memory law for all networks?

For a balanced edge sensor, the [34-page preprint](papers/geometry-and-memory/bridge.pdf) gives a test on a single connected graph. If the graph requires **at least four colours**, equality in an entropy bound certifies the prediction law for every bounded-degree family in the model. With three colours, a choice of edge directions can hide a failure even in an arbitrarily long recording.

How much does a small error matter? On a fixed family of chains of odd cycles, an arbitrarily weak perturbation can move the limiting prediction gain **from zero to one bit per site**. Even cycles give zero throughout this experiment. [Lean 4 coverage](papers/geometry-and-memory/README.md#lean-4-coverage) · [What finite samples can establish](papers/geometry-and-memory/README.md#using-the-experimental-test)

## Selected results

The [research guide](RESEARCH.md) separates manuscript arguments, finite checks and the precise statements verified in Lean 4. Independent review is welcome.

| Paper | Main result | Proof status |
| --- | --- | --- |
| **The expanding fraction**<br>[Article](papers/expanding-fraction/article/paper.pdf) · [Review](papers/expanding-fraction/review/paper.pdf) | The same cost of cutting a graph into bounded pieces can admit a whole interval of values of $\theta$. | [Manuscript and finite checks](papers/expanding-fraction/README.md) |
| **One network as a test**<br>[PDF](papers/geometry-and-memory/bridge.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.25780323) | A chromatic threshold for exact certification and a one-bit jump under perturbation. | [Lean 4, Theorem 1 (i) ⇔ (ii) and the jump in Theorem 4](papers/geometry-and-memory/README.md#lean-4-coverage) |
| **A hidden past and a future action**<br>[PDF](papers/hidden-actions/paper.pdf) | Timing can reveal an order that every replay of familiar lessons conceals. | [Manuscript, finite checks and cell runs](papers/hidden-actions/README.md) |
| **How much irreversibility can local observations miss?**<br>[PDF][capacity] · [Zenodo][capacity-zenodo] | A network can have a detectable arrow of time even when local sensors see independent fair bits. At 10% bit-flip noise, the maximum hidden time asymmetry tends to zero on paths and to about 1.268 bits per site per step on expanders. | [Lean 4, Theorem 1, eq. (7)][capacity-lean] · [Scope][capacity-guide] |
| **The cost of hidden memory on graphs**<br>[PDF, revised v2][bridge] · [Zenodo][bridge-zenodo] | On expanders with 10% flip noise, the optimal storage rate after ten steps is **0.00833** bits per site under uniform stationarity and **0.53100** when spatial correlations are allowed. In either case, consecutive local snapshots can look independent. | [Lean 4, both bounds under uniform stationarity and exact local privacy][bridge-lean] · [Both rates and scope][bridge-guide] |
| **What does the graph decide?**<br>[PDF, revised v2][replacement] · [Zenodo v1][replacement-zenodo] | For each of four observation rules, the best transmission rate matches the first-order cost of simulating any admissible channel. The graph fraction governing both also sets the threshold for locating one reversed step at a uniformly random time. | [Lean 4, panels under exact privacy][replacement-lean] · [Simultaneous tests and single-change bounds][replacement-scope] |
| **Randomized branching programs**<br>[PDF, v3][bp] · [Zenodo](https://zenodo.org/records/25227544) | For an explicit polynomial-time function on $N$ uniform bits, even **51% accuracy** requires $\Omega(N\log(N/S))$ expected steps with $1\le S=o(N)$ bits of memory. | [Lean 4, worst-case and expected time][bp-lean] |
| **Integer multiplication**<br>[PDF, v2][mul] · [Zenodo](https://zenodo.org/records/25301674) | The smallest ordered binary decision diagram for product bit $n-1$ of two unsigned $n$-bit integers has $\Theta(2^{6n/5})$ nodes. | [Lean 4, lower and upper bounds][mul-lean] |
| **Adaptive exposure**<br>[PDF, v2][exp] · [Zenodo](https://zenodo.org/records/25302526) | An observer sees the candidate before reading $n-k$ of $n$ uniform bits adaptively. At fixed error $0<\varepsilon<1$, the optimal output length is $k-\log_2\log_2 k+O_\varepsilon(1)$ as $k$ and $n-k$ grow. | [Lean 4, Theorem 13][exp-lean] |

[More on hidden communication](RESEARCH.md#hidden-communication-and-a-single-reversal) · [Training orders](RESEARCH.md#training-orders-and-direct-sampling) · [Pseudorandomness](RESEARCH.md#parity-and-quadratic-tests) · [All manuscripts](RESEARCH.md#manuscripts)

## Current research

**Did a training example help or hurt?** In the [small Transformer experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a01b1781cc746a4477a15ae530973d94900dfa15/papers/opposite-influence/paper.pdf#page=1), two histories agree at all 192 training updates. Remove the same example, preserve the order of the others and retrain. The original probability of the correct answer is **63.26%**. It rises to **64.89%** in one replay and falls to **60.32%** in the other.

In [the Transformer experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173), the observer knows which examples were in each batch but misses their order *within* the batch. [What can two gradient steps hide?](papers/influence-and-expansion/README.md) asks what happens when the assignment *to* batches is hidden. In a two-step regression model, the uncertainty about influence signs then depends on the expanding fraction $\theta$.

[Repeated recall](papers/repeated-recall/README.md) · [Two projections of the same memory test](papers/two-projections/README.md) · [Recursive timing](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/175) · [Open manuscripts](RESEARCH.md#preprints-in-pull-requests)

## Where do we go from here?

**What survives the past, what can be observed, and what can still change the future?**

These are research directions. The [open problems](RESEARCH.md#open-problems) give precise versions we can test.

- Can a system recover its own causal geometry from memory?
- Can it build a timing reference without a supplied clock or a prescribed pattern of arrivals?
- What makes a hidden past accessible again?
- Can repeated recall create a persistent identity?
- Is there a common principle governing memory, observation and action?

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.

## Independent review

Can you reproduce the [six-cell timing experiment](papers/hidden-actions/README.md#reproduce), check the [comparison class in the matching theorem](papers/local-agreement/README.md#main-results) or compare [the formal certificate](papers/geometry-and-memory/README.md#lean-4-coverage) with the [preprint](papers/geometry-and-memory/bridge.pdf#page=2)? The [verification guide](RESEARCH.md#verification) explains the scope of the formal results.

[Open an issue](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/issues/new) or comment on a [pull request](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls) to report a checked lemma, a possible gap or prior work. Include your name and affiliation if you’d like credit.

[Companion project](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code (MIT)](LICENSE) · [Documents, proofs and data (CC BY 4.0)](LICENSE-docs.md)

[mul]: papers/middle-bit-obdd-six-fifths/main.pdf
[mul-lean]: papers/middle-bit-obdd-six-fifths/README.md#lean-proofs
[bp]: papers/randomized-boolean-branching-programs/main.pdf
[bp-lean]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[exp]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exp-lean]: learning-manufacture/lean/ExposureOptimal.lean
[capacity]: papers/preprints/local-irreversibility.pdf
[capacity-zenodo]: https://zenodo.org/records/25321004
[capacity-lean]: learning-manufacture/lean/IrrevCapTheorem.lean#L289
[capacity-guide]: RESEARCH.md#local-observations-and-the-arrow-of-time
[bridge]: papers/preprints/hidden-memory-on-graphs.pdf
[memory-pair]: papers/preprints/hidden-memory-on-graphs.pdf#page=38
[bridge-zenodo]: https://zenodo.org/records/25330732
[bridge-lean]: learning-manufacture/lean/IrrevBridgeAchTheorem.lean
[bridge-guide]: RESEARCH.md#reliable-storage-and-time-reversal
[replacement]: papers/hidden-channel-replacement/paper.pdf
[replacement-zenodo]: https://zenodo.org/records/25416430
[replacement-lean]: learning-manufacture/lean/IrrevReplPanelsRow.lean
[replacement-scope]: papers/hidden-channel-replacement/README.md#lean-4-proofs
