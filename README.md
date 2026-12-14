# Kernel R — Unforgeable Learning

[![Lean proofs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml/badge.svg)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/workflows/lean.yml)

**Could a model have reached the same weights without a particular training example?**

Different training runs can leave identical weights. In Kernel R, *forging a history* means finding any allowed order of lessons that reproduces the observed state exactly. The original order may be impossible to recover.

Training audits and pseudorandomness both ask what an output reveals about how it was produced. We study the size of proofs that rule out all compatible histories and the power of low-degree tests to distinguish generated bits from uniform random bits.

## Selected results

- **Training audits.** Even with the original run in hand, deciding whether an example can be omitted without changing the weights is NP-complete for the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean) models studied here. [Experiments on three datasets](learning-manufacture/sgd-forgery/sms/results.md)
- **Proof complexity.** On [certain bounded-degree expanders](learning-manufacture/lean/notes/ReslinUnconditional.md), resolution over parities needs exponentially many lines to prove that no compatible history exists.
- **Pseudorandomness.** The [Tri-Sum-And paper (PR #72)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/72) identifies when quadratic tests can distinguish $m$ output bits from uniform bits. For an $n$-bit seed and independently sampled public input tuples, the maximum distinguishing advantage tends to zero in probability exactly when $m=o(n^{3/2})$.

## Check the results

[Proof status and assumptions](learning-manufacture/OVERVIEW.md) · [Experiment protocols](learning-manufacture/RESULTS.md) · [Python repair experiment](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md#6-reproduction)

From the repository root, build the [Lean proofs](learning-manufacture/lean/) and [audit their axioms](learning-manufacture/lean/Audit.lean).

```sh
cd learning-manufacture/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

## Papers

| Paper | Topic |
|---|---|
| [Learning systems](archive/PAPER-learning-systems.md) | Order independence, circuit embeddings and history recovery |
| [Quadratic tests](papers/quadratic-tests/README.md) | When random group products fool degree-two tests |
| [Quadratic tests of random local functions](papers/boolean-quadratic-tests/README.md) | Sharp thresholds for polynomial output lengths, the Tri-Sum-And case and bounds for general predicates |
| [Image hardness](papers/image-hardness/README.md) | Modular circuit bounds, NC¹-hardness and an erased bit. This paper corrects the [earlier draft](PAPER.md). |

The [safe deletion problem](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/safe-deletion/README.md) connects history repair to P vs NP.

## Origin, AI assistance and license

This repository is a companion to [kernel-R](https://github.com/HevisNico/kernel-R), which studies when a network’s final memory can be computed before the run.

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [proof credits](learning-manufacture/OVERVIEW.md#related-work) include Braun’s vendored Lean code and Attia Ahmed’s formalisation of the case of Pang’s degree–size relation used here.

Source code is [MIT](LICENSE). Documents, proofs, data and other non-code material are CC BY 4.0 under [LICENSE-docs.md](LICENSE-docs.md).
