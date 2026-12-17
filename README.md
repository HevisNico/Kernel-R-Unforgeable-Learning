# Kernel R — Unforgeable Learning

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**What can a final state reveal about its past?** Kernel R studies when different training histories lead to the same weights and what an observer with limited resources can infer. The question connects learning, pseudorandomness and computational complexity.

[Research guide](RESEARCH.md) · [Papers](RESEARCH.md#manuscripts) · [Open problems](RESEARCH.md#open-problems) · [Run Lean 4](RESEARCH.md#verification) · [AI use](#research-roles-and-ai-use) · [Independent review](#independent-review)

## Selected results

| Paper | Main result | Proof status |
| --- | --- | --- |
| **Andreev’s problem**<br>[PDF][andreev] · [Zenodo](https://zenodo.org/records/25278220) | Does a marked grid over a prime field contain a polynomial graph of degree at most $d$? Even with equally many marks per row, decision is NP-complete and counting is #P-complete. | [Lean 4, Theorems 1 and 2][andreev-guide] |
| **Integer multiplication**<br>[PDF][mul] · [Zenodo](https://zenodo.org/records/25278471) | The smallest ordered binary decision diagram for product bit $n-1$ of two unsigned $n$-bit integers has $\Theta(2^{6n/5})$ nodes. | [Lean 4, lower and upper bounds][mul-lean] |
| **Randomized branching programs**<br>[PDF][bp] · [Zenodo](https://zenodo.org/records/25227544) | For an explicit polynomial-time function on $N$ uniform bits, even **51% accuracy** requires $\Omega(N\log(N/S))$ expected steps with $1\le S=o(N)$ bits of memory. | [Lean 4, worst-case and expected time][bp-lean] |
| **Adaptive exposure**<br>[PDF][exp] · [Zenodo](https://zenodo.org/records/25225439) | An observer sees the candidate before reading $n-k$ of $n$ uniform bits adaptively. At fixed error $0<\varepsilon<1$, the optimal output length is $k-\log_2\log_2 k+O_\varepsilon(1)$ as $k$ and $n-k$ grow. | [Lean 4, Theorem 13][exp-lean] |
| **Quantified derandomization**<br>[PDF][quantified] · [Zenodo][quantified-zenodo] | A polynomial-size list hits nonzero polynomial functions with few roots. A Hamming-ball majority recovers the common bit of [polynomial-size XOR–AND–XOR circuits with rare exceptions](RESEARCH.md#quantified-derandomization-and-shifted-tables). | [Lean 4, hitting sets and majority][quant-lean] · [Scope](RESEARCH.md#proofs-for-preprints) |
| **Pairwise closure**<br>[PDF][closure] | Admit a ternary row if every pair of its entries occurs in the corresponding columns. Even when the table and its closure agree on all frequencies up to a fixed order, distinguishing unchanged rank over $\mathbb F_3$ from a linear increase to full rank is NP-hard. | [Preprint and finite checks][closure-guide] |
| **Pseudorandomness**<br>[PDF][prg] | An explicit generator with $(1-\Omega(1))n$ seed bits fools circuits of up to $2.49n$ two-input Boolean gates with exponentially small error. | [Preprint and finite checks][prg-guide] |
| **How much irreversibility can local observations miss?**<br>[PDF][capacity] · [Zenodo][capacity-zenodo] | A network can have a detectable arrow of time even when local sensors see independent fair bits. At 10% bit-flip noise, the maximum hidden time asymmetry tends to zero on paths and to about 1.268 bits per site per step on expanders. | [Lean 4, Theorem 1, eq. (7)][capacity-lean] · [Scope][capacity-guide] |
| **The cost of hidden memory on graphs**<br>[PDF, revised v2][bridge] · [PR #126][pr126] | On expanders with 10% flip noise, the optimal storage rate after ten steps is **0.00833** bits per site under uniform stationarity and **0.53100** when spatial correlations are allowed. In either case, consecutive local snapshots can look independent. | [Lean 4, storage upper bounds under uniform stationarity][bridge-lean] · [Both rates][bridge-guide] |

[Adaptive exposure and range avoidance](RESEARCH.md#adaptive-exposure-and-range-avoidance) · [Colorings and local counts](RESEARCH.md#the-span-of-proper-3-colorings) · [Training orders](RESEARCH.md#training-orders-and-direct-sampling) · [Lean builds and axiom audits](RESEARCH.md#reproduce-a-build)

## Can we omit the only example that changed the weights?

Start at $w=(0,0)$. For each positive example $x$, add $x$ to $w$ if $w\cdot x<1$. In the sequence $(1,1),(1,0),(0,1)$, only the first example triggers an update. Omit it and the other two updates still reach $(1,1)$.

For this perceptron in arbitrary dimension, deciding whether the remaining examples can reproduce the weights in some order is [NP-complete](RESEARCH.md#training-histories).

## The NP-completeness of Andreev’s problem

The [reduction from Circuit SAT][andreev] addresses [Potukuchi’s NP-hardness question](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). It writes the full $p^2$-bit matrix in polynomial time and pairs each satisfying assignment with exactly one admissible polynomial.

The [Lean proofs][andreev-guide] cover two cases. The first requires exactly $(p+3)/4$ marks per row. The second fixes $d+1=\lfloor\rho p\rfloor$ for any rational $0<\rho<1$ and allows row sizes to vary. [Python checks](papers/andreev/check_andreev.py) reproduce the examples in Section 11.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.

## Independent review

Lean checks the linked formal statements under their stated assumptions.

[Open an issue](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/issues/new) or comment on a [pull request](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls) to report a checked lemma, a possible gap or prior work. Include your name and affiliation if you’d like credit.

[Companion project](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code (MIT)](LICENSE) · [Documents, proofs and data (CC BY 4.0)](LICENSE-docs.md)

[andreev]: papers/andreev/Andreev.pdf
[andreev-guide]: papers/andreev/README.md#lean-proofs
[mul]: papers/middle-bit-obdd-six-fifths/main.pdf
[mul-lean]: papers/middle-bit-obdd-six-fifths/README.md#lean-proofs
[bp]: papers/randomized-boolean-branching-programs/main.pdf
[bp-lean]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[exp]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exp-lean]: learning-manufacture/lean/ExposureOptimal.lean
[quantified]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/91cb9e3ec0e3bd69e92664daef7f28f15232ef35/papers/randomized-boolean-branching-programs/shifted-tables/quantified.pdf
[quantified-zenodo]: https://zenodo.org/records/25300141
[quant-lean]: learning-manufacture/lean/QuantTheorem.lean
[closure]: papers/pair-closure-rank/closure.pdf
[closure-guide]: papers/pair-closure-rank/README.md
[prg]: papers/randomized-boolean-branching-programs/parity-trees/main.pdf
[prg-guide]: papers/randomized-boolean-branching-programs/parity-trees/README.md
[capacity]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e4804e7a1ba381b2ca8bfc0ea1a84aedd1496662/papers/local-arrow-of-time/capacity.pdf
[capacity-zenodo]: https://zenodo.org/records/25321004
[capacity-lean]: learning-manufacture/lean/IrrevCapTheorem.lean#L289
[capacity-guide]: RESEARCH.md#local-observations-and-the-arrow-of-time
[bridge]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/da574dad8b366540f6a5005c7d1179264b0200e6/papers/local-arrow-of-time/bridge.pdf
[pr126]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/126
[bridge-lean]: RESEARCH.md#lean-coverage-for-local-observations-and-storage
[bridge-guide]: RESEARCH.md#reliable-storage-and-time-reversal
