# Kernel R — The NP-completeness of Andreev’s problem

**[Read the preprint (PDF, 12 pages)](papers/andreev/Andreev.pdf)** · [Proof guide and checks](papers/andreev/README.md) · [LaTeX source](papers/andreev/Andreev.tex) · [Review in PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99)

Mark some points of the grid $\mathbb F_p^2$ and choose a degree bound $d$. **Can the entire graph of a polynomial of degree at most $d$ fit inside the marked set?** The input gives a bit for every point of the grid.

The preprint proves **NP-completeness** even when each $x$ has exactly $(p+3)/4$ marked values of $y$. It answers the NP-hardness question in [Potukuchi’s 2019 paper](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). The reduction keeps $p$ polynomial in the circuit size, so it can write all $p^2$ bits. Each satisfying input gives exactly one admissible polynomial and vice versa. Counting the polynomials is therefore **#P-complete**.

The proof is on paper and open for independent review. The [Python checks](papers/andreev/check_andreev.py) reproduce the examples in Section 11.

## Unforgeable Learning and other results

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml) · [Manuscripts](RESEARCH.md#manuscripts) · [AI disclosure](#research-roles-and-ai-use)

Kernel R studies [what a model’s weights reveal about its training](#can-we-omit-the-only-example-that-changed-the-weights), [how long a program needs to predict one bit][bp-paper] and [how much randomness survives adaptive reads](#does-it-matter-when-the-observer-sees-the-output).

**[Research guide](RESEARCH.md)** · [Open problems](RESEARCH.md#open-problems) · [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md) · [Run Lean](RESEARCH.md#verification)

**How much time does it take to predict one bit?**

Give a program $\sqrt{N}$ bits of memory and a uniformly random $N$-bit input. At each step it reads one bit or makes an idle transition. It can use randomness, choose where to look next based on earlier answers and revisit any position.

For [an explicit Boolean function][function] computable in polynomial time, even **51% accuracy** requires $\Omega(N\log N)$ time steps. Two blocks of the input specify a polynomial of degree at most four in the remaining bits. The bound holds even if the program gets both blocks for free.

More generally, let $S$ be the number of bits of working memory and $T$ the expected number of elapsed steps. The layer index is available without storage. Every step counts, including idle steps and repeated reads. For any fixed $0<\epsilon<1/2$, a randomized branching program that succeeds with probability at least $1/2+\epsilon$ on uniform inputs must satisfy

$$
T=\Omega\!\left(N\log_2(N/S)\right),\qquad 1\le S=o(N).
$$

[Paper (PDF)][bp-paper] · [Sources and prior work][bp-sources] · [Proof notes][bound] · [Python evaluator][evaluate] · [Finite checks][checks] · [Arithmetic supplement (PDF)][arithmetic]

**[Lean proofs in PR #92][pr92]** · [Build and axiom audit passed][lean-audit]

The [theorem map][lean-map] links the worst-case and expected time bounds to their Lean proofs. It also covers the leading coefficient for bounded time, the entropy bound, small correlation, the obstruction for cubics, linear-size circuits over $\mathbb F_2$ and $\mathbb F_3$, and [safe deletion in M2][lean-m2].

## Does it matter when the observer sees the output?

An observer gets a candidate string. Is it the output $f(X)$ of a public function on a uniform $n$-bit input $X$, or an independent uniform string of the same length? The observer may read all but $k$ bits of $X$, choosing each position after seeing the earlier answers.

**Seeing the candidate first costs $\log_2\log_2 k$ output bits**, up to an additive constant. The [preprint in PR #94][pr94] gives the following limits on output length as $k$ and $n-k$ grow, for any fixed bound $0<\varepsilon<1$ on distinguishing advantage.

| When the observer sees the candidate | Maximum output length |
| --- | --- |
| After all reads | $k+O_\varepsilon(1)$ |
| Before the first read | $k-\log_2\log_2 k+O_\varepsilon(1)$ |

For growing $k=o(n)$, the **same function** gives a particularly sharp example. Take the first $k-\lfloor(\log_2\log_2 k)/2\rfloor$ bits of $X^{-1}$ in $\mathbb F_{2^n}$, with $0^{-1}=0$. The best distinguishing advantage tends to **zero** if the candidate comes last and **one** if it comes first.

[Paper (PDF, 20 pages)][exposure] · [Proofs and finite checks][exposure-notes] · [Prior work][exposure-priority] · [Explicit range and Reshef–Vadhan questions](RESEARCH.md#adaptive-exposure)

## Can we omit the only example that changed the weights?

Start a perceptron at `(0,0)`. For each positive example `x`, add `x` to the weights `w` if `w·x < 1`.

| Inputs in order | Inputs that changed the weights | Final weights |
| --- | --- | --- |
| `(1,1)`, `(1,0)`, `(0,1)` | `(1,1)` | `(1,1)` |
| `(1,0)`, `(0,1)` | `(1,0)`, `(0,1)` | `(1,1)` |

The second run is an **exact forgery**. It reaches the same weights without ever seeing `(1,1)`.

For the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean) models studied here, deciding whether the remaining examples can reproduce the weights in some order is NP-complete, even given the original run.

[Training order and rounding](learning-manufacture/sgd-order/README.md) · [Privacy after repeated deletions](learning-manufacture/deletion-privacy/README.md)

In [one construction](RESEARCH.md#proof-size), a zero counter proves that an example never contributed. Proving that another was indispensable can require exponentially many lines in resolution over parities.

In [M2][deletion], a lesson either writes to all its ports or is blocked. Remove the last writer. Which blocked lesson can we also discard and still fill all ports in some order? On [a family of records with a unique repair][repair], even 51% success requires $\Omega(L\log(L/S))$ time steps for $L$ lessons and $1\le S=o(L)$. Each step reveals at most one lesson support. Idle steps count.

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

[exposure]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b1a6a93281e0e883503808100e9117f12e10b2d/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exposure-notes]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b1a6a93281e0e883503808100e9117f12e10b2d/papers/randomized-boolean-branching-programs/arithmetic/exposure/README.md
[exposure-priority]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b1a6a93281e0e883503808100e9117f12e10b2d/papers/randomized-boolean-branching-programs/arithmetic/exposure/priority.pdf
[arithmetic]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b1a6a93281e0e883503808100e9117f12e10b2d/papers/randomized-boolean-branching-programs/arithmetic/arithmetic.pdf
[pr94]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94
[pr92]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/92
[lean-map]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[lean-m2]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Theorem.lean#L56-L68
[lean-audit]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49485754019
