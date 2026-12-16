# Kernel R — Unforgeable Learning

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**What can a final state reveal about its past?** Kernel R studies when different training histories lead to the same weights and what an observer with limited resources can infer. The question connects learning, pseudorandomness and computational complexity.

[Research guide](RESEARCH.md) · [Papers](RESEARCH.md#manuscripts) · [Open problems](RESEARCH.md#open-problems) · [Run Lean 4](RESEARCH.md#verification) · [AI use](#research-roles-and-ai-use) · [Independent review](#independent-review)

## Selected results

| Paper | Main result | Proof status |
| --- | --- | --- |
| **Andreev’s problem**<br>[PDF][andreev] · [Zenodo](https://zenodo.org/records/25278220) | Does a marked grid contain the graph of a polynomial of degree at most $d$? With equally many marks per row over prime fields, decision is NP-complete and counting is #P-complete. | [Preprint and finite checks][andreev-guide] |
| **Integer multiplication**<br>[PDF][mul] · [Zenodo](https://zenodo.org/records/25278471) | The smallest ordered binary decision diagram for product bit $n-1$ of two unsigned $n$-bit integers has $\Theta(2^{6n/5})$ nodes. | [Preprint with a finite certificate][mul-checks]. [Lean 4 covers the earlier $\Omega(2^n)$ bound][mul-lean]. |
| **Randomized branching programs**<br>[PDF][bp] · [Zenodo](https://zenodo.org/records/25227544) | For an explicit polynomial-time function on $N$ uniform bits, even **51% accuracy** requires $\Omega(N\log(N/S))$ expected steps with $1\le S=o(N)$ bits of memory. | [Lean 4, worst-case and expected time][bp-lean] |
| **Adaptive exposure**<br>[PDF][exp] · [Zenodo](https://zenodo.org/records/25225439) | An observer sees the candidate before reading $n-k$ of $n$ uniform bits adaptively. At fixed error $0<\varepsilon<1$, the optimal output length is $k-\log_2\log_2 k+O_\varepsilon(1)$ as $k$ and $n-k$ grow. | [Lean 4, Theorem 13][exp-lean] |
| **Pseudorandomness**<br>[PDF][prg] | An explicit generator with $(1-\Omega(1))n$ seed bits fools circuits of up to $2.49n$ two-input Boolean gates with exponentially small error. | [Preprint and finite checks][prg-guide] |

## Can we omit the only example that changed the weights?

Start at $w=(0,0)$. For each positive example $x$, add $x$ to $w$ if $w\cdot x<1$. In the sequence $(1,1),(1,0),(0,1)$, only the first example triggers an update. Omit it and the other two updates still reach $(1,1)$.

For this perceptron in arbitrary dimension, deciding whether the remaining examples can reproduce the weights in some order is [NP-complete](RESEARCH.md#training-histories).

## The NP-completeness of Andreev’s problem

**[Read the preprint (PDF, 12 pages)](papers/andreev/Andreev.pdf)** · [Proof guide and checks](papers/andreev/README.md) · [LaTeX source](papers/andreev/Andreev.tex) · [Review in PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99)

Mark some points of the grid $\mathbb F_p^2$ and choose a degree bound $d$. **Can the entire graph of a polynomial of degree at most $d$ fit inside the marked set?** The input gives a bit for every point of the grid.

The preprint proves **NP-completeness** even when each $x$ has exactly $(p+3)/4$ marked values of $y$. It answers the NP-hardness question in [Potukuchi’s 2019 paper](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). The reduction keeps $p$ polynomial in the circuit size, so it can write all $p^2$ bits. Each satisfying input gives exactly one admissible polynomial and vice versa. Counting the polynomials is therefore **#P-complete**.

The proof is on paper and open for independent review. The [Python checks](papers/andreev/check_andreev.py) reproduce the examples in Section 11.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.

## Independent review

Lean checks the linked formal statements under their stated assumptions.

[Open an issue](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/issues/new) or comment on a [pull request](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls) to report a checked lemma, a possible gap or prior work. Include your name and affiliation if you’d like credit.

[Companion project](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code (MIT)](LICENSE) · [Documents, proofs and data (CC BY 4.0)](LICENSE-docs.md)

[andreev]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8b39967cb64b45be2b43f0f91142d7048cb79768/papers/andreev/Andreev.pdf
[andreev-guide]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8b39967cb64b45be2b43f0f91142d7048cb79768/papers/andreev/README.md
[mul]: papers/middle-bit-obdd-six-fifths/main.pdf
[mul-checks]: papers/middle-bit-obdd-six-fifths/README.md
[mul-lean]: papers/middle-bit-obdd/README.md#lean-proofs
[bp]: papers/randomized-boolean-branching-programs/main.pdf
[bp-lean]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[exp]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exp-lean]: learning-manufacture/lean/ExposureOptimal.lean
[prg]: papers/randomized-boolean-branching-programs/parity-trees/main.pdf
[prg-guide]: papers/randomized-boolean-branching-programs/parity-trees/README.md
