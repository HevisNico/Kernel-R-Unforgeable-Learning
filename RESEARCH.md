# Research guide

[Training histories](#training-histories) · [Proof size](#proof-size) · [Group products](#group-products) · [Random bits](#parity-and-quadratic-tests) · [Hidden inputs](#hidden-inputs) · [Open problems](#open-problems) · [Verification](#verification)

## Training histories

In the [opening example](README.md), two individual updates replace one joint update. This is the key to the reduction from **Exact Cover**. In the constructed instances, the examples that update must cover each active feature exactly once.

| Question | Result and source |
| --- | --- |
| Can an example be omitted? | NP-complete even given the original run. Lean checks the reductions for the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean). [Running time and NP membership](learning-manufacture/OVERVIEW.md#what-is-proved-what-is-checked-what-is-not-done) are argued on paper. |
| What did the experiments find? | With a 500-word vocabulary, the [SMS audit](learning-manufacture/sgd-forgery/sms/results.md#robustness-three-datasets-three-seeds) left 41 of 50 cases undecided. With all 8,745 words, it ruled out a [one-epoch forgery](learning-manufacture/sgd-forgery/sms/results.md#limits) in all 50 sampled cases. |
| Does the order of batches matter to a neural network? | A [proposed theorem and Digits experiment](learning-manufacture/sgd-order/README.md) separate exact class probabilities from rounded observations. For specified analytic networks and prescribed rates, a fixed exact probability distinguishes normalized SGD histories at almost every common initialization. [Sharp restart counts](learning-manufacture/sgd-order/restarts.md) address rates allowed to vary. |
| What can a history encode? | Under [local composition](learning-manufacture/lean/Universal.lean), copies of a deterministic system can encode every Boolean circuit exactly when some lesson changes a reachable state. The [manuscript](archive/PAPER-learning-systems.md) shows that recovering a history can be hard on average in this model if and only if one-way functions exist. |

[Privacy after repeated deletions](learning-manufacture/deletion-privacy/README.md) asks how much a sequence of releases can disclose about one record. The proposed bound separates the cost for a person who stays from the additional cost after a person leaves. The analysis covers fixed sums and [contributions that change during retraining](learning-manufacture/deletion-privacy/trainable/README.md), with separate experiments on frozen and trainable attention models. The proofs await independent review.

## Proof size

Suppose an update would raise a counter that never decreases. Reading zero rules out that update. The test can fail on [signed weights](learning-manufacture/lean/ZeroPort.lean), which can return to zero. For [certain guarded learners](learning-manufacture/lean/PresenceAbsence.lean), the same state also forces a different example to contribute. Proving its necessity can take exponentially many lines in resolution over parities, $\mathrm{Res}(\oplus)$.

- **Lean** — [Bounded-degree expanders](learning-manufacture/lean/Statement.lean) · [Random wirings](learning-manufacture/lean/PangBridge.lean) · [Individual lessons](learning-manufacture/lean/PresenceTypical.lean)
- **Research notes** — [Which lesson can safely be deleted?](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/safe-deletion/README.md) · [Which lessons can we rule out when only one repair exists?](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/residual/README.md)

## Group products

Each output is the ordered product of three hidden group elements. The public list of triples is the *host*. The Lean theorem [`nativeFn_imgSubst`](learning-manufacture/lean/ImageBridge.lean) encodes the output as a set of lessons. Some assignment produces that output exactly when some ordering of the lessons fills every port.

For the alternating group $A_5$ on random simple 4-regular hosts, the papers establish two results with high probability for each fixed prime $p$.

- [Image membership](papers/image-hardness/README.md) is $\mathrm{NC}^1$-hard under nonuniform projections and requires superpolynomial size in $\mathrm{AC}^0[p]$. This paper corrects the [earlier draft](PAPER.md).
- [Quadratic tests](papers/quadratic-tests/README.md) over $\mathbb F_p$ have exponentially small distinguishing advantage.

[Lean covers selected local arguments](learning-manufacture/OVERVIEW.md#circuits-and-group-products). The papers supply the probability estimates.

## Parity and quadratic tests

Each of $m$ outputs applies the same Boolean rule to an independent uniform list of distinct positions in one uniform $n$-bit seed. After seeing all lists, a test tries to distinguish the output from uniform bits. The *gap* is the absolute difference in acceptance probabilities. $D_1$ is the largest gap for a parity test. $D_2$ allows any polynomial of degree at most two over $\mathbb F_2$.

**One rule, three lengths.** Take $P=x_1+x_2+x_3+x_4+x_5+z_1z_2+z_3z_4+z_5z_6$. The table gives limits in probability at $m=\lfloor cn^2\rfloor$.

| $c$ | Parity gap $D_1$ | Quadratic gap $D_2$ | Where to read |
| --- | --- | --- | --- |
| $1/5$ | $0$ | $0$ | [Density bound, Theorem C](papers/quadratic-bias-and-joint-responses/README.md) |
| $1/3$ | $0$ | $1/2$ | [Separation, Theorem A](papers/parity-threshold-quadratic-relations/README.md) |
| $1/2$ | $1/2$ | $3/4$ | [Theorems B and C](papers/parity-threshold-quadratic-relations/README.md) |

At $c=1/3$, Gaussian elimination finds a quadratic that is constant on generated words and nearly balanced on uniform words. [Sharp parity bias](papers/sharp-parity-bias/README.md) changes the rule while keeping eleven inputs. The largest parity bias drops from $2^{-\Theta(n^{1/3})}$ to the optimal scale $2^{-\Theta(n^{2/3})}$ for quadratic rules. The quadratic gap still tends to $1/2$.

**Which rules fool quadratic tests?**

- [Tri-Sum-And](papers/boolean-quadratic-tests/README.md), $a+b+c+uv$, has $D_2\to0$ exactly when $m=o(n^{3/2})$. See also [two sharp thresholds](papers/quadratic-fooling-thresholds/README.md) and [positive density bounds](papers/quadratic-tests-at-positive-density/README.md).
- At $m=\lfloor n^s\rfloor$, [all fixed Boolean rules](papers/quadratic-fooling-three-halves/README.md) are classified for $0<s\le3/2$. The [nine-input parity selector](papers/quadratic-fooling-parity-selectors/README.md) gives a concrete case beyond this range at $s=8/5$.
- For [rules of degree exactly two](papers/quadratic-predicates-subquadratic-lengths/README.md) and any fixed $s>0$, both gaps vanish exactly when $s<\min\{2,(k+1)/2,\tau/2\}$. Here $k$ counts inputs appearing in products and $\tau$ is the smallest number of inputs one can fix to bias the output. The table shows why the constant $c$ matters at length $cn^2$.

## Hidden inputs

[Local generators for polynomials of growing degree](papers/local-generators-growing-degree/README.md) studies what changes when one seed coordinate is fixed.

- **Theorems A and B.** With high probability, tests over $\mathbb F_2$ of degree up to $n^\eta$ have gap at most $\exp(-n^\gamma)$ for some $\eta,\gamma>0$, uniformly over those fixings. This holds for Tri-Sum-And at $m=2n$ and $A_5$ products on random simple 4-regular hosts at $m=4n/3$ using one-hot indicators.
- **Theorem C and §8.** On an explicit family of $A_5$ hosts, a fair coin selects between two values of a seed element $z$ with different cubes. The output determines $z^3$, hence the coin. Polynomial-size constant-depth circuits with parity gates have vanishing advantage in predicting it.

[One-bit prediction in Tri-Sum-And](papers/one-bit-prediction/README.md) asks what changes when the observer chooses the target after seeing the public lists. Three jointly uniform outputs can predict one seed bit with probability $9/16$. The draft gives a parity argument for the $n^{4/3}$ threshold and proposes an extension to all quadratic tests.

## Open problems

1. **Which local rules fool quadratic tests?** [Applebaum’s Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks for all Boolean predicates and output lengths $m(n)$ for which $D_2$ tends to zero in probability. Even for quadratic predicates, the [classification at fixed powers](papers/quadratic-predicates-subquadratic-lengths/README.md#scope) leaves lengths such as $m=\lfloor n^2/\log n\rfloor$ open.

2. **What is the quadratic threshold for the eleven-bit rule?** For the [rule in the table](#parity-and-quadratic-tests) at $m=\lfloor cn^2\rfloor$, the [known bounds](papers/parity-threshold-quadratic-relations/README.md#scope-of-the-dichotomy) give $D_2\to0$ at $c=0.230371$ and $D_2\to1/2$ at $c=0.282630$. What happens between them, for instance at $c=1/4$?

3. **Can Tri-Sum-And fool tests of growing degree at superlinear lengths?** [Theorem A](papers/local-generators-growing-degree/README.md) gives the bound $\exp(-n^\gamma)$ at $m=2n$. Does the same bound hold with high probability at $m=\lfloor n^{1+\delta}\rfloor$ for some $\delta,\eta,\gamma>0$, uniformly over tests of degree at most $n^\eta$ and all fixings of one seed bit?

4. **How hard is image membership for unrestricted circuits?** Is there a family of $A_5$ hosts for which deciding whether a given output has a preimage requires Boolean circuits of superpolynomial size? The [reduction for designed hosts](learning-manufacture/OVERVIEW.md#why-the-unrestricted-question-stays-open) makes this question equivalent to asking whether $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

## Verification

Build the Lean proofs and run the [axiom audit](learning-manufacture/lean/Audit.lean) from the repository root.

~~~sh
cd learning-manufacture/lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Proof status and assumptions](learning-manufacture/OVERVIEW.md) · [Experiment log](learning-manufacture/RESULTS.md) · [Python repair experiment](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md#6-reproduction)

The Boolean papers include Python checks of finite cases. Their asymptotic proofs are in the manuscripts. [Draft PR #76](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/76) includes a Lean proof for tests on a fixed number of outputs. The superlinear Tri-Sum-And upper bound for tests using all outputs remains to be formalized.

## Credits

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [proof credits](learning-manufacture/OVERVIEW.md#related-work) include Braun’s Lean code and Attia Ahmed’s formalization of the relevant case of Pang’s degree–size relation.
