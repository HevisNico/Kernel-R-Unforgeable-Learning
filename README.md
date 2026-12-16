# Kernel R — Unforgeable Learning

[![Lean proofs on main](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml) · [Papers](RESEARCH.md#manuscripts) · [Verify the proofs](RESEARCH.md#verification) · [AI disclosure](#research-roles-and-ai-use) · [Independent review](#independent-review)

**Can a model reach the same weights without a particular training example?** In the [perceptron example](#can-we-omit-the-only-example-that-changed-the-weights) below, two updates reproduce the effect of one omitted example. Kernel R studies when such a history exists, how hard it is to find, and what an observer with limited memory or access can infer.

[Research guide](RESEARCH.md) · [Open problems](RESEARCH.md#open-problems) · [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md)

## Results and Lean proofs

| Paper | Result | Lean coverage |
| --- | --- | --- |
| [Predicting one bit][bp-paper] | Time–space lower bound for randomized branching programs | [Worst-case and expected time, M2 safe deletion][lean-map] |
| [Middle bit of multiplication](papers/middle-bit-obdd/main.pdf) | $\Omega(2^n)$ nodes for every fixed OBDD variable order | [Theorem 1 and consequences](papers/middle-bit-obdd/README.md#lean-proofs) |
| [Adaptive exposure][exposure] | Optimal output length when the observer sees the candidate first | [Theorem 13, existence and upper bound][exposure-lean] in [PR #101][pr101] |
| [Arithmetic prediction][arithmetic] | Time lower bounds for predicting a single bit | [$x^{31}$ unconditional, inversion and residuosity conditional][arithmetic-lean] in [PR #101][pr101] |
| [Local generators](papers/local-generators-growing-degree/main.pdf) | Polynomial tests of growing degree | [Theorems A–C](papers/local-generators-growing-degree/README.md#lean-proofs) |

The exposure and arithmetic proofs are in [draft PR #101][pr101]. Its [build and axiom audit][audit101] passed at `1c72ff5`. The other three rows link to proofs on `main`. The [full list of papers](RESEARCH.md#manuscripts) also covers partial formalizations and manuscript proofs.

## How much time does it take to predict one bit?

A randomized program reads one bit at a time from a uniform $N$-bit input. It can revisit any position and choose the next address from earlier answers. With $\sqrt N$ bits of memory, even **51% accuracy** on [one explicit polynomial-time function][function] requires $\Omega(N\log N)$ expected steps.

Two input blocks specify a polynomial of degree at most four in the remaining bits. The lower bound holds even if the program gets both blocks for free. For $S$ bits of memory and any fixed advantage over $1/2$, the expected number of steps satisfies

$$
T=\Omega\!\left(N\log_2(N/S)\right),\qquad 1\le S=o(N).
$$

Idle steps and repeated reads count. The layer index is available without storage.

[Sources and prior work][bp-sources] · [Proof notes][bound] · [Python evaluator][evaluate] · [Finite checks][checks] · [Lean audit][lean-audit]

## Does it matter when the observer sees the output?

An observer can read up to $n-k$ bits of a uniform $n$-bit input $X$, choosing each address adaptively. It must distinguish $f(X)$ from an independent uniform string of the same length. Seeing the candidate first lets the observer use it to choose each address. This costs $\log_2\log_2 k$ output bits up to an additive constant.

| Candidate available | Maximum output length for fixed advantage cap $0<\varepsilon<1$ |
| --- | --- |
| After all reads | $k+O_\varepsilon(1)$ |
| Before the first read | $k-\log_2\log_2 k+O_\varepsilon(1)$ |

Here $k$ and $n-k$ both grow. For the second row, Lean verifies [existence and the universal upper bound][optimal]. The theorem puts no limit on evaluation time. A uniform polynomial-time construction for [the full range of $k$](RESEARCH.md#adaptive-exposure) remains open in this work.

For growing $k=o(n)$, the best distinguishing advantage for the [same projected inverse](RESEARCH.md#adaptive-exposure) tends to **zero** when the candidate comes last and **one** when it comes first. The formal bounds behind this separation assume a character-sum estimate. The optimal length theorem requires no such estimate.

[Proofs and finite checks][exposure-notes] · [Prior work][exposure-priority] · [Reshef–Vadhan questions](RESEARCH.md#adaptive-exposure)

## Can we omit the only example that changed the weights?

Start a perceptron at `(0,0)`. For each positive example `x`, add `x` to the weights `w` if `w·x < 1`.

| Inputs in order | Inputs that changed the weights | Final weights |
| --- | --- | --- |
| `(1,1)`, `(1,0)`, `(0,1)` | `(1,1)` | `(1,1)` |
| `(1,0)`, `(0,1)` | `(1,0)`, `(0,1)` | `(1,1)` |

The second run is an **exact forgery**. It reaches the same weights without ever seeing `(1,1)`.

For the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean) models studied here, deciding whether the remaining examples can reproduce the weights in some order is NP-complete, even given the original run.

[Scope of the Lean reductions](RESEARCH.md#training-histories) · [Training order and rounding](learning-manufacture/sgd-order/README.md) · [Privacy after repeated deletions](learning-manufacture/deletion-privacy/README.md)

In [one construction](RESEARCH.md#proof-size), a zero counter proves that an example never contributed. Proving that another was indispensable can require exponentially many lines in resolution over parities.

In [M2][deletion], a lesson either writes to all its ports or is blocked. Remove the last writer. Which blocked lesson can we also discard and still fill all ports in some order? On [a family of records with a unique repair][repair], even 51% success requires $\Omega(L\log(L/S))$ time steps for $L$ lessons and $1\le S=o(L)$. Each step reveals at most one lesson support. Idle steps count. [Lean proof][lean-m2]

## What can an observer detect?

Can a test tell the output of a generator from uniform bits? In both examples, each output reads an ordered list of distinct positions in a shared uniform $n$-bit seed. We sample the lists independently and uniformly. Both bounds hold with high probability over the lists, even if the test is chosen after seeing them.

- [Tests of growing degree](papers/local-generators-growing-degree/README.md) — Tri-Sum-And produces $2n$ outputs by applying $a+b+c+uv$ to five bits at a time. Over $\mathbb F_2$, every polynomial test of degree at most $n^\eta$ has an acceptance gap of at most $\exp(-n^\gamma)$ for some constants $\eta,\gamma>0$. The bound holds even after fixing any one seed bit.
- [Parity versus quadratic tests](RESEARCH.md#parity-and-quadratic-tests) — An eleven-bit rule produces $\lfloor n^2/3\rfloor$ outputs. The best parity test has vanishing advantage, yet Gaussian elimination finds a quadratic test with an acceptance gap approaching $1/2$.

For [group products](RESEARCH.md#group-products), we can translate “Could any seed produce this output?” into “Could any training run reach this state?” In [one explicit construction](RESEARCH.md#hidden-inputs) over $A_5$, the output determines a hidden bit exactly. Polynomial-size constant-depth circuits with parity gates predict it with probability at most $1/2+o(1)$.

## The NP-completeness of Andreev’s problem

**[Read the preprint (PDF, 12 pages)](papers/andreev/Andreev.pdf)** · [Proof guide and checks](papers/andreev/README.md) · [LaTeX source](papers/andreev/Andreev.tex) · [Review in PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99)

Mark some points of the grid $\mathbb F_p^2$ and choose a degree bound $d$. **Can the entire graph of a polynomial of degree at most $d$ fit inside the marked set?** The input gives a bit for every point of the grid.

The preprint proves **NP-completeness** even when each $x$ has exactly $(p+3)/4$ marked values of $y$. It answers the NP-hardness question in [Potukuchi’s 2019 paper](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25). The reduction keeps $p$ polynomial in the circuit size, so it can write all $p^2$ bits. Each satisfying input gives exactly one admissible polynomial and vice versa. Counting the polynomials is therefore **#P-complete**.

The proof is on paper and open for independent review. The [Python checks](papers/andreev/check_andreev.py) reproduce the examples in Section 11.

## Research roles and AI use

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation.

Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

## Independent review

Independent mathematical review is warmly encouraged. Feedback on individual lemmas, proof correctness, and potential prior work is particularly valuable.

Please [open an issue](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/issues/new) or comment on the relevant [pull request](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls), specifying which result you have examined.

Reviewers wishing to be publicly acknowledged are welcome to include their name and institutional affiliation.

Companion to [kernel-R](https://github.com/HevisNico/kernel-R) · [Credits](RESEARCH.md#credits) · [Code under MIT](LICENSE) · [Documents, proofs and data under CC BY 4.0](LICENSE-docs.md)

[bp-paper]: papers/randomized-boolean-branching-programs/main.pdf
[bp-sources]: papers/randomized-boolean-branching-programs/README.md
[function]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/forms.md#3-an-explicit-boolean-problem
[bound]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md
[evaluate]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/boolean.py
[checks]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/check_quartic.py
[deletion]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/safe-deletion/README.md
[repair]: learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md#5-safe-deletion

[exposure]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[exposure-notes]: papers/randomized-boolean-branching-programs/arithmetic/exposure/README.md
[exposure-priority]: papers/randomized-boolean-branching-programs/arithmetic/exposure/priority.pdf
[arithmetic]: papers/randomized-boolean-branching-programs/arithmetic/arithmetic.pdf
[pr101]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/101
[audit101]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49617848472
[exposure-lean]: papers/randomized-boolean-branching-programs/arithmetic/exposure/README.md#lean-proofs
[arithmetic-lean]: papers/randomized-boolean-branching-programs/arithmetic/README.md#lean-proofs
[optimal]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ExposureOptimal.lean#L63
[lean-map]: papers/randomized-boolean-branching-programs/README.md#lean-formalisation
[lean-m2]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Theorem.lean#L56-L68
[lean-audit]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49485754019
