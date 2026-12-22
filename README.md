# Kernel R — Unforgeable Learning

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**What can a final state reveal about its past?**

This research began with [*The Reset Operator*](https://zenodo.org/records/23176699). The paper asks how a system can keep crossing a threshold under sustained input. Its hypothesis is that after each crossing the system must briefly decouple from its input to recover.

The [Kernel R learning cell](https://github.com/HevisNico/kernel-R/blob/main/model/CELL.md#main-unit) implements this idea by closing its input gate when it fires. In the [network model](https://github.com/HevisNico/kernel-R), we can predict the final memory before training starts. Can we work backwards from the final weights to tell which examples the learner saw?

[Graph invariant and memory](#what-can-a-graph-hide) · [Selected results](#selected-results) · [Research guide](RESEARCH.md) · [Papers](RESEARCH.md#manuscripts) · [Open problems](RESEARCH.md#open-problems) · [Run Lean 4](RESEARCH.md#verification) · [AI use](#research-roles-and-ai-use) · [Independent review](#independent-review)

## Can we omit the only example that changed the weights?

Start at $w=(0,0)$. For each positive example $x$, add $x$ to $w$ if $w\cdot x<1$.

- Present $(1,1)$, then $(1,0)$, then $(0,1)$. Only the first example changes the weights.
- Omit $(1,1)$. Now both remaining examples change the weights.

Both runs end at $(1,1)$. The final weights alone cannot distinguish the two histories. For this perceptron in arbitrary dimension, deciding whether some order of the remaining examples reproduces the weights is [NP-complete](RESEARCH.md#training-histories).

<a id="from-training-histories-to-hidden-memory"></a>

## From training histories to hidden communication

**Which lesson can we safely drop?** When one lesson goes missing in a [related training model](RESEARCH.md#time-and-space-for-branching-programs), a lesson that originally did nothing can become essential. For [randomized branching programs][bp] with sublinear memory, finding a safe deletion with 51% success can require superlinear time.

**What if computation is free?** The [same lower bound][arithmetic] holds for predicting one bit of a finite-field inverse. Now give the observer unlimited time. It can choose each input bit to read based on the answers so far, but must leave $k$ unread. [How many bits of the same inverse still look random?][exp]

**What if the bits evolve over time?** Adapting an expander code from [pairwise closure][closure] gives [noisy networks][arrow-code] where a sensor reading a few sites per frame cannot tell which way time runs. [How much irreversibility can it miss?][capacity-guide]

**Can the sensor tell a memory from a reset?** [Two networks][memory-pair] can produce the same distribution of local observations for as long as the sensor watches. One forgets its input in a single step. The other can preserve a chosen message for a reader who sees the whole network at a prescribed time. [What if the delay grows while the interaction radius stays fixed?][memory-open]

**How many bits can replace one use of the network?** Alice chooses the input. Bob reads the output. If they share randomness, how many bits must Alice send for Bob to simulate what he would see? The [replacement theorem][replacement-guide] connects that cost to the best transmission rate.

## What can a graph hide?

Join a path and an expander of the same size by one edge. Let both grow. The [expanding fraction $\theta$](RESEARCH.md#local-observations-and-the-arrow-of-time) is $1/2$. In the local noise model, this halves the best hidden one-step memory rate relative to an expander at the same noise level.

- **Where is that half?** The [eight-page note](papers/canonical-core/article/paper.pdf) identifies a canonical core when local neighbourhoods converge in distribution. [What can a recording reveal](RESEARCH.md#the-expanding-fraction-and-its-location) if the graph itself is hidden?
- **When does $\theta$ stop predicting the rate?** Give every site the same fresh random signal. [Paths and isolated sites](RESEARCH.md#shared-randomness-inside-the-network) both have $\theta=0$, yet with enough shared bits both reach the maximum one-step memory rate allowed by the noise.
- **Can a machine keep a distinction that an observer never sees?** Start with the [four-state example](papers/one-frame-sampling/continuation/paper.pdf#page=7), then explore [memory, actions and hidden histories](RESEARCH.md#actions-and-hidden-histories).

## Selected results

Kernel R is a public research repository. The [research guide](RESEARCH.md#manuscripts) includes exploratory notes alongside these ten selections. **Lean 4** checks the linked formal statements under their hypotheses. **Finite checks** reproduce specific calculations. The remaining arguments are in the manuscripts and are open to independent review.

| Paper | Main result | Proof status |
| --- | --- | --- |
| **Randomized branching programs**<br>[PDF, v3][bp] · [Zenodo](https://zenodo.org/records/25227544) | For an explicit polynomial-time function on $N$ uniform bits, even **51% accuracy** requires $\Omega(N\log(N/S))$ expected steps with $1\le S=o(N)$ bits of memory. | [Lean 4, worst-case and expected time][bp-lean] |
| **Integer multiplication**<br>[PDF, v2][mul] · [Zenodo](https://zenodo.org/records/25301674) | The smallest ordered binary decision diagram for product bit $n-1$ of two unsigned $n$-bit integers has $\Theta(2^{6n/5})$ nodes. | [Lean 4, lower and upper bounds][mul-lean] |
| **Adaptive exposure**<br>[PDF, v2][exp] · [Zenodo](https://zenodo.org/records/25302526) | An observer sees the candidate before reading $n-k$ of $n$ uniform bits adaptively. At fixed error $0<\varepsilon<1$, the optimal output length is $k-\log_2\log_2 k+O_\varepsilon(1)$ as $k$ and $n-k$ grow. | [Lean 4, Theorem 13][exp-lean] |
| **Pseudorandomness**<br>[PDF][prg] | An explicit generator with $(1-\Omega(1))n$ seed bits fools circuits of up to $2.49n$ two-input Boolean gates with exponentially small error. | [Preprint and finite checks][prg-guide] |
| **Quantified derandomization**<br>[PDF][quantified] · [Zenodo][quantified-zenodo] | A polynomial-size list hits nonzero polynomial functions with few roots. A Hamming-ball majority recovers the common bit of [polynomial-size XOR–AND–XOR circuits with rare exceptions](RESEARCH.md#quantified-derandomization-and-shifted-tables). | [Lean 4, hitting sets and majority][quant-lean] · [Scope](RESEARCH.md#proofs-for-preprints) |
| **Andreev’s problem**<br>[PDF, v2][andreev] · [Zenodo](https://zenodo.org/records/25301664) | Does a marked grid over a prime field contain a polynomial graph of degree at most $d$? Even with equally many marks per row, decision is NP-complete and counting is #P-complete. | [Lean 4, Theorems 1 and 2][andreev-guide] |
| **Pairwise closure**<br>[PDF][closure] | Admit a ternary row if every pair of its entries occurs in the corresponding columns. Even when the table and its closure agree on all frequencies up to a fixed order, distinguishing unchanged rank over $\mathbb F_3$ from a linear increase to full rank is NP-hard. | [Preprint and finite checks][closure-guide] |
| **How much irreversibility can local observations miss?**<br>[PDF][capacity] · [Zenodo][capacity-zenodo] | A network can have a detectable arrow of time even when local sensors see independent fair bits. At 10% bit-flip noise, the maximum hidden time asymmetry tends to zero on paths and to about 1.268 bits per site per step on expanders. | [Lean 4, Theorem 1, eq. (7)][capacity-lean] · [Scope][capacity-guide] |
| **The cost of hidden memory on graphs**<br>[PDF, revised v2][bridge] · [Zenodo][bridge-zenodo] | On expanders with 10% flip noise, the optimal storage rate after ten steps is **0.00833** bits per site under uniform stationarity and **0.53100** when spatial correlations are allowed. In either case, consecutive local snapshots can look independent. | [Lean 4, both bounds under uniform stationarity and exact local privacy][bridge-lean] · [Both rates and scope][bridge-guide] |
| **What does the graph decide?**<br>[PDF, revised v2][replacement] · [Zenodo v1][replacement-zenodo] | For each of four observation rules, the best transmission rate matches the first-order cost of simulating any admissible channel. The graph fraction governing both also sets the threshold for locating one reversed step at a uniformly random time. | [Lean 4, panels under exact privacy][replacement-lean] · [Simultaneous tests and single-change bounds][replacement-scope] |

[Adaptive exposure and range avoidance](RESEARCH.md#adaptive-exposure-and-range-avoidance) · [Colorings and local counts](RESEARCH.md#the-span-of-proper-3-colorings) · [Training orders](RESEARCH.md#training-orders-and-direct-sampling) · [Hidden information, memory and communication](RESEARCH.md#hidden-information-memory-and-communication) · [Lean builds and axiom audits](RESEARCH.md#reproduce-a-build)

## The NP-completeness of Andreev’s problem

The [reduction from Circuit SAT][andreev] addresses [Potukuchi’s NP-hardness question](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). It writes the full $p^2$-bit matrix in polynomial time and pairs each satisfying assignment with exactly one admissible polynomial.

The [Lean proofs][andreev-guide] cover two cases. The first requires exactly $(p+3)/4$ marks per row. The second fixes $d+1=\lfloor\rho p\rfloor$ for any rational $0<\rho<1$ and allows row sizes to vary. [Python checks](papers/andreev/check_andreev.py) reproduce the examples in Section 11.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.

## Independent review

The [verification guide](RESEARCH.md#verification) links the formal statements and explains their scope. A passing build alone cannot establish that a formal statement matches its intended interpretation in a paper.

[Open an issue](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/issues/new) or comment on a [pull request](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls) to report a checked lemma, a possible gap or prior work. Include your name and affiliation if you’d like credit.

[Companion project](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code (MIT)](LICENSE) · [Documents, proofs and data (CC BY 4.0)](LICENSE-docs.md)

[andreev]: papers/andreev/Andreev.pdf
[andreev-guide]: papers/andreev/README.md#lean-proofs
[mul]: papers/middle-bit-obdd-six-fifths/main.pdf
[mul-lean]: papers/middle-bit-obdd-six-fifths/README.md#lean-proofs
[bp]: papers/randomized-boolean-branching-programs/main.pdf
[bp-lean]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[arithmetic]: papers/randomized-boolean-branching-programs/arithmetic/arithmetic.pdf
[exp]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exp-lean]: learning-manufacture/lean/ExposureOptimal.lean
[quantified]: papers/preprints/quantified-derandomization.pdf
[quantified-zenodo]: https://zenodo.org/records/25301705
[quant-lean]: learning-manufacture/lean/QuantTheorem.lean
[closure]: papers/pair-closure-rank/closure.pdf
[closure-guide]: papers/pair-closure-rank/README.md
[prg]: papers/randomized-boolean-branching-programs/parity-trees/main.pdf
[prg-guide]: papers/randomized-boolean-branching-programs/parity-trees/README.md
[arrow-code]: papers/local-arrow-of-time/arrow.pdf#page=26
[capacity]: papers/preprints/local-irreversibility.pdf
[capacity-zenodo]: https://zenodo.org/records/25321004
[capacity-lean]: learning-manufacture/lean/IrrevCapTheorem.lean#L289
[capacity-guide]: RESEARCH.md#local-observations-and-the-arrow-of-time
[bridge]: papers/preprints/hidden-memory-on-graphs.pdf
[memory-pair]: papers/preprints/hidden-memory-on-graphs.pdf#page=38
[memory-open]: papers/preprints/hidden-memory-on-graphs.pdf#page=41
[bridge-zenodo]: https://zenodo.org/records/25330732
[bridge-lean]: learning-manufacture/lean/IrrevBridgeAchTheorem.lean
[bridge-guide]: RESEARCH.md#reliable-storage-and-time-reversal
[replacement]: papers/hidden-channel-replacement/paper.pdf
[replacement-zenodo]: https://zenodo.org/records/25416430
[replacement-guide]: RESEARCH.md#hidden-communication-and-a-single-reversal
[replacement-lean]: learning-manufacture/lean/IrrevReplPanelsRow.lean
[replacement-scope]: papers/hidden-channel-replacement/README.md#lean-4-proofs
