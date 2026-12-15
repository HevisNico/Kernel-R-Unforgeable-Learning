# Kernel R — Unforgeable Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**[Research guide](RESEARCH.md)** · [Manuscripts](RESEARCH.md#manuscripts) · [Open problems](RESEARCH.md#open-problems) · [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md) · [Run Lean](RESEARCH.md#verification) · [AI disclosure](#research-roles-and-ai-use)

**How many reads does it take to predict one bit?**

Give a program $\sqrt{N}$ bits of memory and a uniformly random $N$-bit input. It reads one bit at a time. It can use randomness, choose where to look next based on earlier answers and revisit any position.

For [an explicit Boolean function][function] computable in polynomial time, even **51% accuracy** requires $\Omega(N\log N)$ bit reads. Two blocks of the input specify a polynomial of degree at most four in the remaining bits. The bound holds even if the program gets both blocks for free.

More generally, let $S$ be the number of bits of working memory and $T$ the expected number of bit reads, including repeats. For any fixed $0<\epsilon<1/2$, a randomized branching program that succeeds with probability at least $1/2+\epsilon$ on uniform inputs must satisfy

$$
T=\Omega\!\left(N\log_2(N/S)\right),\qquad 1\le S=o(N).
$$

[Paper (PDF)][bp-paper] · [LaTeX and priority review][bp-sources] · [Proof notes][bound] · [Python evaluator][evaluate] · [Finite checks][checks]

**Lean verifies this lower bound** in the [worst case](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean#L90-L103) and [in expectation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean#L141-L153). The [proof guide](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) explains how the formal proof differs from the paper.

## Can we omit the only example that changed the weights?

Start a perceptron at `(0,0)`. For each positive example `x`, add `x` to the weights `w` if `w·x < 1`.

| Inputs in order | Inputs that changed the weights | Final weights |
| --- | --- | --- |
| `(1,1)`, `(1,0)`, `(0,1)` | `(1,1)` | `(1,1)` |
| `(1,0)`, `(0,1)` | `(1,0)`, `(0,1)` | `(1,1)` |

The second run is an **exact forgery**. It reaches the same weights without ever seeing `(1,1)`.

For the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean) models studied here, deciding whether the remaining examples can reproduce the weights in some order is NP-complete, even given the original run.

In [one construction](RESEARCH.md#proof-size), a zero counter proves that an example never contributed. Proving that another was indispensable can require exponentially many lines in resolution over parities.

In [M2][deletion], a lesson either writes to all its ports or is blocked. Remove the last writer. Which blocked lesson can we also discard and still fill all ports in some order? On [a family of records with a unique repair][repair], even 51% success requires $\Omega(L\log(L/S))$ reads for $L$ lessons and $1\le S=o(L)$. Each read reveals all the ports of one lesson.

## What can an observer detect?

Can a test tell the output of a generator from uniform bits? In both examples, each output reads an ordered list of distinct positions in a shared uniform $n$-bit seed. We sample the lists independently and uniformly. Both bounds hold with high probability over the lists, even if the test is chosen after seeing them.

- [Tests of growing degree](papers/local-generators-growing-degree/README.md) — Tri-Sum-And produces $2n$ outputs by applying $a+b+c+uv$ to five bits at a time. Over $\mathbb F_2$, every polynomial test of degree at most $n^\eta$ has an acceptance gap of at most $\exp(-n^\gamma)$ for some constants $\eta,\gamma>0$. The bound holds even after fixing any one seed bit.
- [Parity versus quadratic tests](RESEARCH.md#parity-and-quadratic-tests) — An eleven-bit rule produces $\lfloor n^2/3\rfloor$ outputs. The best parity test has vanishing advantage, yet Gaussian elimination finds a quadratic test with an acceptance gap approaching $1/2$.

For [group products](RESEARCH.md#group-products), we can translate “Could any seed produce this output?” into “Could any training run reach this state?” In [one explicit construction](RESEARCH.md#hidden-inputs) over $A_5$, the output determines a hidden bit exactly. Polynomial-size constant-depth circuits with parity gates predict it with probability at most $1/2+o(1)$.

## Research roles and AI use

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation.

Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

Companion to [kernel-R](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code under MIT](LICENSE) · [Documents, proofs and data under CC BY 4.0](LICENSE-docs.md)

[bp-paper]: papers/randomized-boolean-branching-programs/main.pdf
[bp-sources]: papers/randomized-boolean-branching-programs/README.md
[function]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/forms.md#3-an-explicit-boolean-problem
[bound]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md
[evaluate]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/boolean.py
[checks]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/check_quartic.py
[deletion]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/safe-deletion/README.md
[repair]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md#5-safe-deletion
