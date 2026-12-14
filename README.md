# Kernel R — Unforgeable Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**[Research guide](RESEARCH.md)** · [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md) · [Run Lean](RESEARCH.md#verification)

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

For [group products](RESEARCH.md#group-products), we can translate “Could any seed produce this output?” into “Could any training run reach this state?”

- [Pseudorandomness](RESEARCH.md#parity-and-quadratic-tests) — One rule reads eleven seed bits per output. At $\lfloor n^2/3\rfloor$ outputs from $n$ bits, the best parity test has vanishing advantage in distinguishing them from uniform bits. A quadratic test achieves a gap approaching $1/2$.
- [Hidden inputs](RESEARCH.md#hidden-inputs) — In an explicit construction over $A_5$, the output determines a hidden bit exactly. Polynomial-size constant-depth circuits with parity gates predict it with probability at most $1/2+o(1)$.

A companion to [kernel-R](https://github.com/HevisNico/kernel-R) by Nicolas Breuillaud. [AI assistance and credits](RESEARCH.md#credits) · [Code under MIT](LICENSE) · [Documents, proofs and data under CC BY 4.0](LICENSE-docs.md)
