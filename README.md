# Kernel R — Unforgeable Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**[Research guide](RESEARCH.md)** · [Open problems](RESEARCH.md#open-problems) · [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md) · [Run Lean](RESEARCH.md#verification)

**Could a model reach the same weights without the only example that changed them?**

Start a perceptron at `(0,0)`. For each positive example `x`, add `x` to the weights `w` if `w·x < 1`.

| Inputs in order | Inputs that changed the weights | Final weights |
| --- | --- | --- |
| `(1,1)`, `(1,0)`, `(0,1)` | `(1,1)` | `(1,1)` |
| `(1,0)`, `(0,1)` | `(1,0)`, `(0,1)` | `(1,1)` |

The second run is an **exact forgery**. It reaches the same weights without ever seeing `(1,1)`.

For the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean) models studied here, deciding whether the remaining examples can reproduce the weights in some order is NP-complete, even given the original run.

In [one construction](RESEARCH.md#proof-size), a zero counter proves that an example never contributed. Proving that another was indispensable can require exponentially many lines in resolution over parities.

## What can an observer detect?

Can a test tell the output of a generator from uniform bits? In both examples, each output reads an ordered list of distinct positions in a shared uniform $n$-bit seed. We sample the lists independently and uniformly. Both bounds hold with high probability over the lists, even if the test is chosen after seeing them.

- [Tests of growing degree](papers/local-generators-growing-degree/README.md) — Tri-Sum-And produces $2n$ outputs by applying $a+b+c+uv$ to five bits at a time. Over $\mathbb F_2$, every polynomial test of degree at most $n^\eta$ has an acceptance gap of at most $\exp(-n^\gamma)$ for some constants $\eta,\gamma>0$. The bound holds even after fixing any one seed bit.
- [Parity versus quadratic tests](RESEARCH.md#parity-and-quadratic-tests) — An eleven-bit rule produces $\lfloor n^2/3\rfloor$ outputs. The best parity test has vanishing advantage, yet Gaussian elimination finds a quadratic test with an acceptance gap approaching $1/2$.

For [group products](RESEARCH.md#group-products), we can translate “Could any seed produce this output?” into “Could any training run reach this state?” In [one explicit construction](RESEARCH.md#hidden-inputs) over $A_5$, the output determines a hidden bit exactly. Polynomial-size constant-depth circuits with parity gates predict it with probability at most $1/2+o(1)$.

A companion to [kernel-R](https://github.com/HevisNico/kernel-R) by Nicolas Breuillaud. [AI assistance and credits](RESEARCH.md#credits) · [Code under MIT](LICENSE) · [Documents, proofs and data under CC BY 4.0](LICENSE-docs.md)
