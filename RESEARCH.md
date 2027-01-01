# Research guide

**[Manuscripts and proof status](#manuscripts)** · [Open problems](#open-problems) · [Current research](#preprints-in-pull-requests) · [Lean coverage](#verification) · [Reproduce a build](#reproduce-a-build)

## Where to start

| Question | A first example | What to check next |
| --- | --- | --- |
| What can a learner remember without showing it? | [Six cells choose opposite actions](#actions-and-hidden-histories) | [Which training histories fit the record?](#training-histories) |
| What does the graph decide? | [The expanding fraction and its location](#the-expanding-fraction-and-its-location) | [Storage](#reliable-storage-and-time-reversal) and [time reversal](#local-observations-and-the-arrow-of-time) under local noise, then [shared randomness](#shared-randomness-inside-the-network) |
| How can we test a memory law? | [The four-colour threshold](#certifying-a-memory-law) | [The one-bit jump and the scope of the Lean proofs](#lean-coverage-for-memory-probes) |
| Where does a time reference come from? | [An event triggered by the inputs](#timing-and-learned-geometry) | [What a recording can reveal](#the-expanding-fraction-and-its-location) when the connections are hidden |
| Did an example help or hurt? | [Two ways to hide the training order](#data-influence-after-deletion) | [How much can an auditor infer about training order?](#training-orders-and-direct-sampling) |

[Time and space](#time-and-space-for-branching-programs) · [Multiplication](#middle-bit-of-multiplication) · [Adaptive exposure](#adaptive-exposure) · [Training histories](#training-histories) · [Proof complexity](#proof-size) · [Group products](#group-products) · [Pseudorandomness](#parity-and-quadratic-tests) · [Hidden inputs](#hidden-inputs) · [Local decoding](#local-decoding-with-shared-advice)

**Reading the graph papers.** [The three observers](#hidden-information-memory-and-communication) ask different questions about the same family of graphs. Follow the links from each experiment to its assumptions before comparing the rates. For a finite example of a hidden distinction, start with the [four-state machine](papers/one-frame-sampling/continuation/paper.pdf#page=7).

## Time and space for branching programs

**How much time does it take to predict one bit?** A randomized branching program has $S$ bits of memory and a uniform $N$-bit input. It can choose each address adaptively and revisit any position. Each layer costs one step, even if it reads no bit. The layer index costs no memory. For [one explicit Boolean function](papers/randomized-boolean-branching-programs/main.pdf), success at least $1/2+\epsilon$ for any fixed $0<\epsilon<1/2$ requires

$$
T=\Omega\!\left(N\log_2(N/S)\right),\qquad 1\le S=o(N).
$$

Theorem 1 bounds the worst-case time. Truncating long runs gives the same order for expected time under a width cap. [Lean verifies both statements](#verification). With $\sqrt N$ bits of memory, even 51% accuracy costs $\Omega(N\log N)$ time steps. The function itself is computable in polynomial time.

**How the proof works.** Two input blocks specify a polynomial of degree at most four in the remaining bits. The [construction](papers/randomized-boolean-branching-programs/quartics.tex) controls its correlation with a product of two adaptive decision trees. The [time–space reduction](papers/randomized-boolean-branching-programs/programs.tex) turns a short computation with little memory into pairs of such trees. The proof still works if the program receives the two coefficient blocks for free.

**Arithmetic problems.** The [supplement in PR #94][arithPDF] obtains the same order of lower bound for predicting a nonzero binary linear functional of $x^{-1}$ or $x^{31}$ for uniform $x\in\mathbb F_{2^n}$, and for deciding quadratic residuosity modulo a public prime. See the [proofs and checks][arithNotes] for the input models. The [Lean proofs](#verification) include the character-sum estimates for inversion and residuosity.

**How often can a bit change a computation?** The [two notes on field inversion](papers/randomized-boolean-branching-programs/disjoint-segments/README.md) study short time segments. A bit can change the exit state of many segments, with a different witness input for each segment. Counting those witnesses alone does not give an unrestricted $\Omega(n\log^2 n)$ time bound.

**Application to training.** In [M2 safe deletion](papers/randomized-boolean-branching-programs/application.tex), one writer has been removed. Which blocked lesson can also be dropped while keeping a repair possible? In the ternary construction of Corollary 12 the repair is unique. At least one of two fixed overlapping lessons is safe, so choosing uniformly between them succeeds with probability at least $1/2$. A solver may return **any** safe blocked lesson. Beating $1/2$ by a fixed positive amount requires $\Omega(L\log_2(L/S))$ steps for $L$ lessons and $1\le S=o(L)$. One step can reveal a whole lesson's set of ports. [Lean proof][deletionLean]

[Zenodo](https://zenodo.org/records/25227544) · [Proof notes and finite checks](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md) · [Lean formalisation](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) · [Comparison with earlier work](papers/randomized-boolean-branching-programs/priority.pdf)

## Middle bit of multiplication

[Optimal size paper](papers/middle-bit-obdd-six-fifths/main.pdf) · [Zenodo](https://zenodo.org/records/25301674) · [Lean proofs](papers/middle-bit-obdd-six-fifths/README.md#lean-proofs) · [Integer certificate](papers/middle-bit-obdd-six-fifths/cut.json)

Multiply two unsigned $n$-bit numbers and return bit $n-1$, counting from zero. An ordered binary decision diagram (OBDD) can skip variables, but every path respects one common order. **The minimum size over all orders is $\Theta(2^{6n/5})$.**

For every order, some prefix leaves $\Omega(2^{6n/5})$ different functions of the remaining bits. These residual functions must reach different nodes. The matching construction reads the two factors in alternating order from the low bits upwards. [Theorem 1 in Lean](learning-manufacture/lean/SixFifthsTheorem.lean) covers both bounds, including the lower bound for internal nodes.

The [earlier paper](papers/middle-bit-obdd/main.pdf) ([Zenodo](https://zenodo.org/records/25302572)) proves a lower bound of $2^{n-6638}$ residuals. Its [Lean proofs](papers/middle-bit-obdd/README.md#lean-proofs), [finite checks](papers/middle-bit-obdd/README.md#finite-checks) and [priority review](papers/middle-bit-obdd/priority.pdf) remain available.

## Adaptive exposure

[Paper, pp. 1–20][expPDF] · [Zenodo](https://zenodo.org/records/25302526) · [Lean proofs](#verification) · [Proofs and finite checks][expNotes] · [Priority review][expPrior] · [PR #94][pr94]

A public function maps a uniform $n$-bit word $X$ to $r$ bits. An observer can read $n-k$ coordinates adaptively and has unlimited computation. It must distinguish $f(X)$ from an independent uniform $r$-bit string. The order of events determines which information the observer can use to choose its next address.

**Read first.** The observer keeps the entire transcript and then sees the candidate. For a fixed advantage cap $0<\varepsilon<1$, the maximum output length is $k+O_\varepsilon(1)$ as $k$ grows. Lemma 4 with $K=n$ gives existence at $r=k-O_\varepsilon(1)$. Conversely, after $n-k$ distinct reads at most $2^k$ outputs remain possible. Testing membership in that set gives advantage at least $1-2^{k-r}$.

Theorem 1 gives two polynomial-time constructions for growing $k\le\lfloor(\log_2 n)/2\rfloor$. One evaluates a polynomial. The other projects the inverse in $\mathbb F_{2^n}$ onto $r$ independent linear coordinates, with $0^{-1}=0$. Taking $k=\lfloor(\log_2\log_2 n)/2\rfloor$ meets the adaptive requirement of [Question 2 of Reshef and Vadhan][rv]. Static reading is a special case, which gives the explicit construction in Question 3. The guarantee averages over exposed values. Section 5 shows how a particular fixing can fail.

**See the candidate first.** The observer can now use the candidate to choose every address. For fixed $0<\varepsilon<1$ and $k,n-k\to\infty$, [Theorem 13, pp. 10–12][expLength] gives the optimum

$$
R_\varepsilon(n,k)=k-\log_2\log_2 k+O_\varepsilon(1).
$$

The upper bound on length applies to every function. After reading a fixed prefix, the observer lists completions consistent with the candidate and looks for identical columns. Random tables give the matching existence bound. The projected inverse attains it up to an additive constant in the range $k\le\frac1{16}\sqrt{n/\lceil\log_2 n\rceil}$.

**Existence and efficient evaluation.** The [Lean proof of Theorem 13](learning-manufacture/lean/ExposureOptimal.lean) establishes the optimal length and its attainment without a bound on evaluation time. The [proof for projected inversion](learning-manufacture/lean/ExposureWeilOptimal.lean) uses the [formalized simple-pole estimate](learning-manufacture/lean/ArithWeilSimplePole.lean).

**Explicit constructions.** [Theorem U][condense] attains the optimal length up to an additive constant in uniform polynomial time when $k$ and $n-k$ grow and $k/n$ stays a fixed positive distance from $1/2$. Near the midpoint, [Theorems BZ and CA][offsets] isolate the remaining public choices in a table of offsets. For $0.49n\le k\le 0.51n$, Theorem BZ uses $O_\varepsilon(n)$ public bits. Choosing the offsets uniformly in polynomial time for unrestricted adaptive observers remains open. See [permutations and range avoidance](#adaptive-exposure-and-range-avoidance).

**The same function in both experiments.** For growing $k=o(n)$ and $r=k-\lfloor(\log_2\log_2 k)/2\rfloor$, Theorem 15 gives limiting advantages of zero and one for the same projected inverse. This separation holds beyond the explicit range of Theorem 13. Section 8.4 discusses the earlier separations of Dodis, Sahai and Smith and of Reshef.

After an observer has finished reading, it may choose a new circuit or branching program based on its transcript. Theorems 17 and 19 bound the size and time needed to predict a prescribed bit of the inverse in this second stage.

## Training histories

In the [perceptron example](README.md#can-we-omit-the-only-example-that-changed-the-weights), two individual updates replace one joint update. This is the key to the reduction from **Exact Cover**. In the constructed instances, the examples that update must cover each active feature exactly once.

| Question | Result and source |
| --- | --- |
| Can an example be omitted? | NP-complete even given the original run. Lean checks the reductions for the [perceptron](learning-manufacture/lean/Perceptron.lean) and [hinge-loss SGD](learning-manufacture/lean/HingeSGD.lean). [Running time and NP membership](learning-manufacture/OVERVIEW.md#what-is-proved-what-is-checked-what-is-not-done) are argued on paper. |
| What did the experiments find? | With a 500-word vocabulary, the [SMS audit](learning-manufacture/sgd-forgery/sms/results.md#robustness-three-datasets-three-seeds) left 41 of 50 cases undecided. With all 8,745 words, it ruled out a [one-epoch forgery](learning-manufacture/sgd-forgery/sms/results.md#limits) in all 50 sampled cases. |
| Does the order of batches matter to a neural network? | A [proposed theorem and Digits experiment](learning-manufacture/sgd-order/README.md) separate exact class probabilities from rounded observations. For specified analytic networks and prescribed rates, a fixed exact probability distinguishes normalized SGD histories at almost every common initialization. [Sharp restart counts](learning-manufacture/sgd-order/restarts.md) address rates allowed to vary. |
| What can a history encode? | Under [local composition](learning-manufacture/lean/Universal.lean), copies of a deterministic system can encode every Boolean circuit exactly when some lesson changes a reachable state. The [archived manuscript](archive/PAPER-learning-systems.md) shows that recovering a history can be hard on average in this model if and only if one-way functions exist. |

[Privacy after repeated deletions](learning-manufacture/deletion-privacy/README.md) asks how much a sequence of releases can disclose about one record. The proposed bound separates the cost for a person who stays from the additional cost after a person leaves. The analysis covers fixed sums and [contributions that change during retraining](learning-manufacture/deletion-privacy/trainable/README.md), with separate experiments on frozen and trainable attention models. The proofs await independent review.

See also the [proposal on history authentication](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/85).

## Proof size

Suppose an update would raise a counter that never decreases. Reading zero rules out that update. The test can fail on [signed weights](learning-manufacture/lean/ZeroPort.lean), which can return to zero. For [certain guarded learners](learning-manufacture/lean/PresenceAbsence.lean), the same state also forces a different example to contribute. Proving its necessity can take exponentially many lines in resolution over parities, $\mathrm{Res}(\oplus)$.

- **Lean** — [Bounded-degree expanders](learning-manufacture/lean/Statement.lean) · [Random wirings](learning-manufacture/lean/PangBridge.lean) · [Individual lessons](learning-manufacture/lean/PresenceTypical.lean) · [Braun’s Lean code and Attia Ahmed’s formalisation of the relevant case of Pang’s degree–size relation](learning-manufacture/OVERVIEW.md#related-work)
- **Research notes** — [Which lesson can safely be deleted?](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/safe-deletion/README.md) · [Which lessons can we rule out when only one repair exists?](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/residual/README.md)

## Group products

Each output is the ordered product of three hidden group elements. The public list of triples is the *host*. The Lean theorem [`nativeFn_imgSubst`](learning-manufacture/lean/ImageBridge.lean) encodes the output as a set of lessons. Some assignment produces that output exactly when some ordering of the lessons fills every port.

For the alternating group $A_5$ on random simple 4-regular hosts, the papers establish two results with high probability for each fixed prime $p$.

- [Image membership](papers/image-hardness/README.md) is $\mathrm{NC}^1$-hard under nonuniform projections. By Theorem A, exact membership requires superpolynomial size in $\mathrm{AC}^0[p]$, and polynomial-size circuits in this class invert a random output $F_H(Z)$ with probability at most $\exp(-n^{\Omega(1)})$ for a uniform seed $Z$. The [version notes](papers/image-hardness/README.md#version-notes) distinguish the erased-bit bound and explain the corrections to the [earlier draft](archive/PAPER-erased-bit.md).
- [Quadratic tests](papers/quadratic-tests/README.md) over $\mathbb F_p$ have exponentially small distinguishing advantage.

[Lean covers selected local arguments](learning-manufacture/OVERVIEW.md#circuits-and-group-products). The papers supply the probability estimates. The [unrestricted circuit question](#open-problems) remains open.

### Separators on designed hosts

[One cut in a regular host](papers/one-cut/README.md) represents disjoint projections of two Boolean verifiers on one fixed cut of a simple 4-regular $A_5$ system with linear overhead. The incidence graph can be an expander. Changing one target on the same host can make a bounded number of ports suffice for separation. [Corollary 5](papers/one-cut/paper.pdf#page=11) gives one family with linear threshold degree, near-cubic De Morgan formula lower bounds and linear binary circuit size. The existence question in [Spine.lean](learning-manufacture/lean/Spine.lean) remains open.

**[Two projections of the same memory test](papers/two-projections/paper.pdf)** · [Guide and finite checks](papers/two-projections/README.md) · [#170](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/170)

Moving the fixed zeros leaves the projected Boolean function unchanged. On the same regular host, the minimum number of products needed to certify a rejection grows linearly on one projection and exponentially on the other in the paper’s tensor model. [The follow-up on the entire cube](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/171) asks what changes when the circuit must answer on every word.

### Common batches for circuit lower bounds

The [common batch series](papers/common-batches/README.md) in [#142][pr142] starts with a forced bit on **designed hosts** built from sparse formulas with unique solutions. The [first preprint](papers/common-batches/bit.pdf) gives a memorization threshold and an exact circuit if every batch at the indicated size is easy. The [second](papers/common-batches/witnesses.pdf) reduces the common batch in the parity characterization of hard search to $s$ formulas for a budget of $s$ gates. Existence for every polynomial budget at infinitely many sizes remains open for unrestricted circuits.

[Theorem 7](papers/common-batches/witnesses.pdf#page=9) allows a different circuit for every parity on the same batch. [Corollary 12](papers/common-batches/witnesses.pdf#page=17) shows that if every proposed batch for the erased bit is easy at $N^k$ gates, then a single circuit of size $O_k(n^{k+1}\log n)$ recovers the entire solution on all sparse unique formulas at a corresponding length $n=\Theta_k(N)$, for fixed $k\ge4$.

The [third preprint](papers/common-batches/majorities.pdf) constructs batches for every sufficiently large size under either a probabilistic degree bound or a bound on adaptive affine queries. In the latter model the full parity test needs $\Theta(s\log s/N)$ rows. An unrestricted circuit with $O(N)$ gates answers all three tests on this construction.

For **unrestricted binary circuits**, [A change in batch size for the erased bit](papers/common-batches/slots.pdf) studies $s=\lfloor\lambda M\rfloor$ gates, where $M=8\binom N3$ counts signed triples. For fixed $0<\lambda<1$ the minimum number of examples forcing accuracy below $75\%$ is $\Theta(s)$. For fixed $1<\lambda<8/7$ it is $\Theta(s\log s)$. These budgets are cubic in the number of formula variables. The [finite checks](papers/common-batches/README.md#reproduce-the-checks) cover small instances. The [transition at $s/M\to1$](papers/common-batches/README.md#a-change-in-batch-size-for-the-erased-bit) remains open.

[Four choices and three replies](papers/four-choices/README.md) extends the second range to $1<\lambda<2$ for every fixed error below $1/2$. On the original population, the hardest batches of $\lceil B M\log M\rceil$ examples for sufficiently large fixed $B$ require $2M-\Theta(M/\log\log N)$ gates at fixed positive error below $1/2$. [Theorem 2](papers/four-choices/paper.pdf#page=9) uses the existing upper bound for that population. The result is linear in the indicator length. The exact endpoint on the full promise remains open.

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

### Fixing a coordinate or choosing a target

[Local generators for polynomials of growing degree](papers/local-generators-growing-degree/README.md) studies what changes when one seed coordinate is fixed.

- **Theorems A and B.** With high probability, tests over $\mathbb F_2$ of degree up to $n^\eta$ have gap at most $\exp(-n^\gamma)$ for some $\eta,\gamma>0$, uniformly over those fixings. This holds for Tri-Sum-And at $m=2n$ and $A_5$ products on random simple 4-regular hosts at $m=4n/3$ using one-hot indicators.
- **Theorem C.** On an explicit family of $A_5$ hosts, the output determines the cube of a designated seed element $z$. Two choices of $z$ give disjoint images exactly when their cubes differ.
- **Circuit application (§8).** A fair coin selects between two such values with distinct cubes. Polynomial-size constant-depth circuits with parity gates have vanishing advantage in predicting the coin. This step uses polynomial approximation in addition to the [Lean proofs of A, B and C](learning-manufacture/lean/notes/GrowingDegree.md).

[One-bit prediction in Tri-Sum-And](papers/one-bit-prediction/README.md) lets the observer choose a target after seeing the public lists but before reading the output values. Three jointly uniform outputs can predict a seed bit with probability $9/16$. The draft gives the $n^{4/3}$ parity threshold when every position is eligible. If the target is fixed before sampling the lists, every parity predictor has vanishing advantage throughout $m=o(n^{3/2})$. The proposed extension to [unrestricted quadratic tests](papers/one-bit-prediction/README.md#scope-and-dependencies) awaits independent review.

### Local decoding with shared advice

[Research note for review (PR #93)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/93) · [Model and statements](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e305654272d6a85307f87a5f955e7ee7decb32ce/learning-manufacture/last-gate/research-notes/2026-12-14-a5-relative-rank/README.md)

The note asks what a decoder gains from extra information on a random simple 4-regular host. A formal identity must hold in the free group. A predictor can exploit the actual distribution of products over $A_5$.

- **Formal identities (A and B).** Adjoin a set $S$ of seed letters to the $m$ triple products in a free group. Let $d(S)$ be $m+|S|$ minus the rank of the subgroup they generate. The note proposes a proof of $P_{\mathrm{rel}}$ with a sharp error term. With high probability, $\max_{|S|\le s}(d(S)-|S|/2)$ has order $s/\log(n/s)$ for $C\log n\le s\le\varepsilon n$, with $C$ large and $\varepsilon$ small. For small enough $k/n$, if $k$ auxiliary words recover $k$ erased products, they cannot also recover a seed letter by a formal identity, regardless of word length.
- **Prediction over $A_5$ (C and D).** Each predictor reads up to $q$ outputs and tries to recover one coordinate of the original random seed. The note bounds the probability of beating the $1/60$ baseline by a fixed amount across the coordinates. It allows a small linear number of revealed seed values. With $q=\lfloor n^\alpha\rfloor$ and fixed $0<\alpha<1$, the bound also allows a small multiple of $n^{1-\alpha}\log n$ arbitrary shared bits. For shared answers to majority tests of fixed degree, the budget reaches a small multiple of $n/\log\log n$.

Under the query budget in D, an exact OR of computations recognising the image requires exponentially many terms. Each computation can see the input only through the specified tests and receives no arbitrary advice. The [general advice problem](#open-problems) is still open.

## Open problems

The questions below are open in the cited work. Each link gives the model and the scope of the partial results. For questions about memory and observation, start with problems 7–10 and 13–15.

1. **Which local rules fool quadratic tests?** [Applebaum’s Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks for all Boolean predicates and output lengths $m(n)$ for which $D_2$ tends to zero in probability. The [finite counting criterion](papers/quadratic-fooling-thresholds/README.md#a-criterion-for-all-predicates) still requires asymptotic estimates. At $m=\lfloor n^2/\log n\rfloor$, [some families are settled](papers/quadratic-fooling-thresholds/README.md#sharp-thresholds), while the [general degree-two classification](papers/quadratic-predicates-subquadratic-lengths/README.md#scope) covers fixed powers.

2. **What is the quadratic threshold for the eleven-bit rule?** For the [rule in the table](#parity-and-quadratic-tests) at $m=\lfloor cn^2\rfloor$, the [known bounds](papers/parity-threshold-quadratic-relations/README.md#scope-of-the-dichotomy) give $D_2\to0$ at $c=0.230371$ and $D_2\to1/2$ at $c=0.282630$. What happens between them, for instance at $c=1/4$?

3. **Can Tri-Sum-And fool tests of growing degree at superlinear lengths?** [Theorem A](papers/local-generators-growing-degree/README.md) gives the bound $\exp(-n^\gamma)$ at $m=2n$. Does the same bound hold with high probability at $m=\lfloor n^{1+\delta}\rfloor$ for some $\delta,\eta,\gamma>0$, uniformly over tests of degree at most $n^\eta$ and all fixings of one seed bit?

4. **Can shared advice recover almost the whole seed?** [Lemma C in HOST-MAP, §8](learning-manufacture/last-gate/HOST-MAP.md#8-open) asks whether, for some fixed $\alpha>0$ and sufficiently large $C$, one can rule out reliable recovery of almost all seed coordinates from $n^\alpha$ local output reads per coordinate and $n/(C\log\log n)$ shared bits. The bits may be arbitrary functions of the full output. The [structured tests above](#local-decoding-with-shared-advice) cover only some such functions.

5. **How hard is image membership for unrestricted circuits?** Is there a family of $A_5$ hosts for which deciding whether a given output has a preimage requires Boolean circuits of superpolynomial size? The [reduction for designed hosts](learning-manufacture/OVERVIEW.md#why-the-unrestricted-question-stays-open) makes this question equivalent to asking whether $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

6. **How sharp is the time–space bound?** For the explicit Boolean function with parameter $c\ge4$, [Theorem 1](papers/randomized-boolean-branching-programs/main.pdf) gives a worst-case lower bound of $((1-2/c)/8-o(1))N\log_2(N/S)$. Can the [leading constant](papers/randomized-boolean-branching-programs/verification.tex) be improved?

7. **How long can hidden memory last?** With fixed positive final noise and fixed interaction radius, can the [storage rate][bridgeOpen] stay positive as the delay grows with the graph? [Theorem C](papers/continuity-of-experience/continuity.pdf#page=7) rules this out in the binary final-noise model when the stationary law admits an exact reset of bounded radius. A [sampling lower bound](papers/one-frame-sampling/paper.pdf#page=4) applies to the actual intermediate laws of any putative positive-rate memory. Repeated access to a single bit in the [six-cell example](#actions-and-hidden-histories) leaves the rate question open.

8. **How much time asymmetry survives sparse sampling?** What is the largest hidden time asymmetry per site and sampled transition at each fixed odd lag $j\ge 3$? The [one-step result](papers/seeing-times-arrow/half-rate/paper.pdf#page=1) gives the benchmark. The [longer-lags supplement](papers/seeing-times-arrow/half-rate/extensions.pdf) improves on the original sampling profile for every sufficiently large fixed odd lag.

9. **Which pairs of rates can one movie hide?** When $h(p)<1/2$, what is the full boundary of achievable hidden time asymmetry and mutual information for a single transition rule passing both distributed tests? The [joint bound](papers/seeing-times-arrow/half-rate/paper.pdf#page=11) and [improved constructions](papers/seeing-times-arrow/half-rate/extensions.pdf#page=4) constrain this boundary.

10. **Can we locate a reversal at the critical rate?** For one reversed transition at a uniform position among $\lceil 2^{rn}\rceil$ steps, what is the optimal success probability at $r=\theta\Gamma_p>0$? See the [movie model](#splitting-a-movie-between-two-laboratories) for the two factors. [Corollary 8](papers/hidden-channel-replacement/paper.pdf#page=20) gives the supremum of reliable rates and leaves equality open.

11. **How many examples are needed at the cubic threshold?** In the [erased-bit problem](#common-batches-for-circuit-lower-bounds), how large a batch forces accuracy below $75\%$ as the ratio of gates to signed triples tends to one? At fixed ratios strictly between zero and one the order is $s$ for $s$ gates. At fixed ratios strictly between one and two [it is $s\log s$](papers/four-choices/README.md).

12. **What can one spare bit buy?** For [addressed lists](#the-cost-of-forgetting-an-order) of writes to $m$ cells, can a linear-size circuit encode every list in $m+1$ bits and preserve every future test? The [correction bounds](papers/forbidden-answers/survival/collective/state-cost/README.md#how-closely-can-a-circuit-undo-the-order) charge extra computation that a general encoder may avoid.

13. **How much geometry can a recording certify?** In the [edge-lamp experiment](papers/cycle-observations/README.md#what-can-the-movie-certify-if-the-graph-is-hidden), what is the sharp lower endpoint for $\theta$ given arbitrary feasible labelled cycle ranks? The [interval construction in Theorem 24](papers/cycle-observations/paper.pdf#page=46) and its [numerical example](papers/cycle-observations/paper.pdf#page=48) give sharp answers for particular data. The [reconstruction from consecutive frames](papers/geometry-and-memory/movie.md) assumes a different refresh model.

14. **How many common signals preserve prediction?** With observation width $k$ and prediction order $\alpha>1$, does the graph formula still hold for [at most $k$ signal values of arbitrary weights](papers/shared-randomness/paper.pdf#page=23)? [Proposition 13](papers/shared-randomness/paper.pdf#page=22) covers $o(k)$ values. The [coordination experiment](#shared-randomness-inside-the-network) asks how to produce a prescribed distribution under a message budget. Here the constraint counts the possible values of a fresh common signal.

15. **When do local state counts suffice?** Fix the number of possible pasts and forbid a return to the same full state within $h$ steps. When short directed cycles intersect, [which visible graphs attain the local lower bound](papers/one-frame-sampling/continuation/paper.pdf#page=17)? Theorem C treats vertex-disjoint short cycles.

## Manuscripts

[Designed hosts](#separators-on-designed-hosts) · [Common batches](#common-batches-for-circuit-lower-bounds) · [Colorings and local counts](#the-span-of-proper-3-colorings) · [Residues and moments](#residue-profiles-and-moment-tables) · [Nodal sections](#nodal-sections-and-primitive-classes) · [Adaptive exposure](#adaptive-exposure-and-range-avoidance) · [Shifted tables](#quantified-derandomization-and-shifted-tables) · [State costs](#the-cost-of-forgetting-an-order) · [Hidden information](#hidden-information-memory-and-communication) · [Memory probes](#certifying-a-memory-law) · [Timing and geometry](#timing-and-learned-geometry) · [Actions and hidden histories](#actions-and-hidden-histories) · [Training and sampling](#training-orders-and-direct-sampling) · [Data influence](#data-influence-after-deletion) · [Work in pull requests](#preprints-in-pull-requests)

**Paper** and **preprint** identify manuscript arguments. **Exploratory notes** may ask a question or test a construction without resolving the general problem. **Finite checks** cover the listed examples or steps. [Lean proofs](#verification) apply to the linked statements and hypotheses. Each series below has its own guide to the evidence.

| Manuscript | Main result | Verification |
| --- | --- | --- |
| [The NP-completeness of Andreev’s problem](papers/andreev/README.md) · [PDF](papers/andreev/Andreev.pdf) | Decision is NP-complete and counting is #P-complete both for equal list sizes and for any fixed rational rate in $(0,1)$ | [Lean, Theorems 1 and 2](papers/andreev/README.md#lean-proofs) · [Examples](papers/andreev/check_andreev.py) |
| [Randomized Boolean branching programs](papers/randomized-boolean-branching-programs/README.md) · [PDF](papers/randomized-boolean-branching-programs/main.pdf) | $\Omega(N\log(N/S))$ time for one explicit Boolean function | [Lean, including the ternary M2 application](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) |
| [Middle bit of multiplication](papers/middle-bit-obdd/README.md) · [PDF](papers/middle-bit-obdd/main.pdf) | $\Omega(2^n)$ nodes for every OBDD order on two $n$-bit factors | [Lean, Theorem 1 and Corollary 7](papers/middle-bit-obdd/README.md#lean-proofs) |
| [Optimal OBDD size](papers/middle-bit-obdd-six-fifths/README.md) · [PDF](papers/middle-bit-obdd-six-fifths/main.pdf) | $\Theta(2^{6n/5})$ nodes for the best variable order | [Lean, both bounds](papers/middle-bit-obdd-six-fifths/README.md#lean-proofs) · [Cut certificate](papers/middle-bit-obdd-six-fifths/cut.json) |
| [Adaptive read-once multiplication](papers/middle-bit-fbdd/README.md) · [PDF](papers/middle-bit-fbdd/delayed.pdf) · [#123][pr123] | Free diagrams can choose each next bit adaptively. The proposed lower bound for exact computation is $\Omega(2^{28n/37})$. The optimal exponent remains open. | Paper · [Finite checks](papers/middle-bit-fbdd/check_delayed.py) |
| [Adaptive exposure][expNotes] · [PDF][expPDF] | Optimal output length when the candidate comes first | [Lean, Theorem 13 (existence and converse)](learning-manufacture/lean/ExposureOptimal.lean) |
| [Arithmetic supplement][arithNotes] · [PDF][arithPDF] | Prediction of inverse bits, powers and quadratic residuosity | [Lean, including both character-sum estimates](#verification) |
| [Disjoint segments and bit prediction][segNotes] · [PDF][segPDF] · [Two reference runs][runsPDF] | Necessary conditions for fast prediction of a bit of field inversion | **Paper** and finite checks in [PR #97][pr97] |
| [Parity decision trees](papers/randomized-boolean-branching-programs/parity-trees/README.md) · [PDF](papers/randomized-boolean-branching-programs/parity-trees/main.pdf) | One generator for parity decision trees and circuits with up to $2.49n$ two-input Boolean gates | **Paper** and finite checks |
| [Local generators of growing degree](papers/local-generators-growing-degree/README.md) · [PDF](papers/local-generators-growing-degree/main.pdf) | Polynomial tests after fixing one seed coordinate | [Lean, Theorems A–C](learning-manufacture/lean/notes/GrowingDegree.md) |
| [One-bit prediction](papers/one-bit-prediction/README.md) · [PDF](papers/one-bit-prediction/main.pdf) | Proposed $n^{4/3}$ transition for a freely chosen target in Tri-Sum-And | [Draft for review](papers/one-bit-prediction/README.md#scope-and-dependencies) |
| [Image membership](papers/image-hardness/README.md) · [PDF](papers/image-hardness/main.pdf) | Modular circuit lower bounds and $\mathrm{NC}^1$-hardness on regular hosts | Lean for local lemmas and gadgets |
| [Common batches](papers/common-batches/README.md) · [Cubic budgets](papers/common-batches/slots.pdf) · [Erased bit](papers/common-batches/bit.pdf) · [Witnesses](papers/common-batches/witnesses.pdf) · [Three tests](papers/common-batches/majorities.pdf) | Memorization, unique solutions and the change in batch size for unrestricted binary circuits | Preprints for review with finite checks |
| [Quadratic tests of group products](papers/quadratic-tests/README.md) · [PDF](papers/quadratic-tests/main.pdf) | Quadratic indistinguishability or a linear distinguisher, depending on the prime | Lean for local lemmas |
| [Quadratic tests of random local functions](papers/boolean-quadratic-tests/README.md) · [PDF](papers/boolean-quadratic-tests/main.pdf) | Sharp $n^{3/2}$ threshold for Tri-Sum-And | [Partial Lean proofs](learning-manufacture/lean/notes/BooleanQuadratic.md) |
| [Two sharp thresholds](papers/quadratic-fooling-thresholds/README.md) · [PDF](papers/quadratic-fooling-thresholds/main.pdf) | Exact criteria for a majority rule and a family of disjoint products | Paper |
| [Quadratic tests at the degree bound](papers/quadratic-tests-at-positive-density/README.md) · [PDF](papers/quadratic-tests-at-positive-density/main.pdf) | Density bounds for three and four disjoint products | Paper |
| [Quadratic bias without exact relations](papers/quadratic-bias-and-joint-responses/README.md) · [PDF](papers/quadratic-bias-and-joint-responses/main.pdf) | An optimal six-output test and improved density bounds | Paper |
| [The three-halves exponent](papers/quadratic-fooling-three-halves/README.md) · [PDF](papers/quadratic-fooling-three-halves/main.pdf) | Classification of all fixed Boolean predicates up to $s=3/2$ | Paper |
| [Parity selectors](papers/quadratic-fooling-parity-selectors/README.md) · [PDF](papers/quadratic-fooling-parity-selectors/main.pdf) | A direct proof beyond $s=3/2$ for selectors | Paper |
| [Quadratic predicates](papers/quadratic-predicates-subquadratic-lengths/README.md) · [PDF](papers/quadratic-predicates-subquadratic-lengths/main.pdf) | Classification at every fixed power for predicates of degree two | Paper |
| [When parity tests miss quadratic relations](papers/parity-threshold-quadratic-relations/README.md) · [PDF](papers/parity-threshold-quadratic-relations/main.pdf) | Vanishing parity gap with quadratic gap approaching $1/2$ | Paper |
| [Sharp parity bias](papers/sharp-parity-bias/README.md) · [PDF](papers/sharp-parity-bias/main.pdf) | Optimal leading constant for quadratic rules on eleven slots at $m=\lfloor n^2/3\rfloor$ | Paper |

The [learning systems manuscript](archive/PAPER-learning-systems.md) contains the original circuit embedding and history recovery arguments. See the [proof overview](learning-manufacture/OVERVIEW.md) for the individual reductions and assumptions.

### The span of proper 3-colorings

Given $N-1$ independent proper 3-colorings of an $N$-vertex graph over $\mathbb F_3$, can one more coloring increase the rank? The first three papers show that this decision remains NP-hard on triangle-free graphs even with the additional information below.

| Paper | Information supplied with the colorings |
| --- | --- |
| [The last dimension of the 3-coloring span][span] · [Guide](papers/three-coloring-span/README.md) · [#111][pr111] | A full coloring extending each legal prescription on each pair of vertices. |
| [Local observations and the 3-coloring span][profiles] · [Guide](papers/local-coloring-profiles/README.md) · [#112][pr112] | For any fixed $t\ge 2$, all tuples that occur on each set of at most $t$ vertices, with witnesses. |
| [Uniform marginals of proper 3-colorings][marginals] · [Guide](papers/uniform-coloring-marginals/README.md) · [#113][pr113] | The exact probabilities of those tuples under the uniform law on proper colorings, with a witness for every positive entry. |

**[The rank of the pairwise closure](papers/pair-closure-rank/closure.pdf)** · [Guide and checks](papers/pair-closure-rank/README.md) · [#115][pr115]. Start with a table of distinct ternary rows on $N$ columns. Its closure consists of the rows whose pairs occur in the corresponding columns of the table. For any fixed $t\ge 2$, suppose the table and its closure agree on every frequency through order $t$. Even under this promise it is NP-hard to distinguish preservation of rank $N-d$ from full rank $N$, with $d=\Omega_t(N)$. In the full-rank case, at most a $2^{-\Omega_t(N)}$ fraction of the closure lies in the original span.

**[One missing pair in a 3-coloring](papers/one-missing-pair/pair.pdf)** · [Guide and checks](papers/one-missing-pair/README.md) · [#119][pr119]. Two nonadjacent vertices have the same $k$ neighbors and agree in every supplied coloring. Can they ever differ? For fixed $t\ge 2$ and $k\ge 1$, suppose all observations on up to $t$ vertices are exact except those containing both endpoints. With exact frequencies the decision is polynomial-time for $k\le 2\lfloor t/2\rfloor+1$ and NP-hard above that threshold. Knowing only which tuples occur gives the threshold $k=t$.

**[When local counts determine a population](papers/collective-counts/counts.pdf)** · [Guide and checks](papers/collective-counts/README.md) · [#120][pr120]. Consistent nonnegative integer counts through order $2d$ determine a unique multiset of complete rows if the degree-$d$ moment matrix is positive semidefinite and the total is below $2^{d+1}$. In particular, counts on up to four positions suffice for at most seven rows under these hypotheses.

### Residue profiles and moment tables

**[How far can five residues move?](papers/five-residues/paper.pdf)** · [Guide and checks](papers/five-residues/README.md). Preserve all unit sums of a zero-sum list. Can some power of a new representative split into more blocks than copies? A linear score bounds every possible denominator. Of 2,638 orbits of index two and length five at moduli 6–37 and 41, three fail this test at every denominator. The other 2,635 have witnesses at the given modulus or twice that modulus.

**[When can two moment tables cancel?](papers/paired-moments/paper.pdf)** · [Guide and checks](papers/paired-moments/README.md). Two Hankel tables followed by fixed maps with nonzero kernels sum to zero. If both maps are active, the two projection codimensions sum to at least $n+m-2$ for tables of size $n$ by $m$. Every feasible common positive rank admits equality. Separate results treat one projection and the joint rank for several tables.

### Nodal sections and primitive classes

**[Which cycles do the nodes detect?](papers/nodal-cycles/paper.pdf)** · [Guide and checks](papers/nodal-cycles/README.md). Lift the vanishing spheres of a nodal section to a circle bundle and form their integral relations. On a smooth projective fourfold the maximum of the reduced Gram ranks gives the primitive algebraic rank. For sums of binary forms, a condition on the Jacobians gives a count by partial matchings. A degree-seven example has 490 planes spanning 324 primitive directions. A section with 215 nodes detects a direction outside the span of the root planes.

**[When does the last moment raise the rank?](papers/nodal-moments/paper.pdf)** · [Guide and checks](papers/nodal-moments/README.md). At each node of a section of a smooth hypersurface, record the ratio $t$ of the two gradients. On a fourfold the gain from adding evaluations weighted by $t^2$ to those weighted by $1,t$ counts the primitive directions carried by the section. Two sections of degree seven on one cubic have 52 and 108 nodes. Each has one relation among the earlier evaluations. Only the first gives a primitive direction. On the degree-seven fourfold above, hyperplanes together recover the 324 directions.

**[What can the nodes reconstruct?](papers/nodal-detours/paper.pdf)** · [Guide and checks](papers/nodal-detours/README.md). Two terminal vertices recover the gradient ratio for the 52 points up to scale and polynomial evaluation. Four detours of two steps give a total of eight. For sections through an arithmetically Cohen–Macaulay surface, subtracting a correction from the ambient resolution gives the discriminant. Starting from a primitive class, two tests find planes in a larger space when the first candidate leaves the hypersurface.

**[When does reality force triple contact?](papers/cubic-contact/paper.pdf)** · [Guide and checks](papers/cubic-contact/README.md). In a family of smooth cubics the first eleven sums of powers of 27 intersection numbers stay fixed. The twelfth changes by $405c^6/512$. A real class on the candidate line forces triple contact. Three roots decide rationality and give the coefficients of three planes. The example on page 25 of the preceding note fails the reality test.

**[What does low rank imply?](papers/split-ranks/paper.pdf)** · [Guide and checks](papers/split-ranks/README.md). Take a sum of two cubics in six variables each or two quartics in four variables each. For a primitive rational class of middle diagonal type, a central product rank at most 25 suffices for algebraicity. If the functional vanishes on the top of the first Jacobian ring, any rank works. Two pairs of planes give rank 26 where the graph argument stops. A separate descent test finds a support for a real candidate of contact two on the split cubic tenfold when its line is rational.

**[When does one rotation suffice?](papers/one-rotation/paper.pdf)** · [Guide and checks](papers/one-rotation/README.md). On a smooth cubic tenfold $x_0^3+f(x_1,\ldots,x_5)+h(y_1,\ldots,y_6)=0$, one rotation gives algebraic cycles for every rational class of type $(5,5)$. A rational action on one transcendental space suffices in both equal splits above. A separate argument attains central ranks 202 and 248 after transport. For multiplier seven, a common degree bound on an infinite subsequence of a specified sequence would suffice. The bound remains open.

**[Can two elliptic curves give seven?](papers/two-curves/paper.pdf)** · [Guide and checks](papers/two-curves/README.md). On the variety of lines of a general cyclic cubic fourfold, two elliptic curves give a single irreducible Lagrangian correspondence of projection degrees 60 and 2,940. Its scalar on the two-form has norm seven. Forty-five branches share a tangent space along a surface. Elsewhere the normalisation has a transverse quotient singularity of order seven. The full class stays of type $(4,4)$ on a twenty-dimensional graph. Effectivity there remains open.

**[How long do the periods agree?](papers/three-nodes/paper.pdf)** · [Guide and checks](papers/three-nodes/README.md). Deforming the two elliptic curves through sections with three nodes gives a test on genus-two Jacobians. The marked periods agree through order three. They must disagree at some finite order over the full local family, even after changing the hyperplane parameters. The first failing order and the deformation of the cycle by other means remain open.

**[Can the reduced correspondence move?](papers/singular-lines/paper.pdf)** · [Guide and checks](papers/singular-lines/README.md). For the correspondence of multiplier seven on a very general cyclic cubic fourfold, the relative Hilbert germ at the reduced image reaches exactly the ten-dimensional cyclic diagonal inside the twenty-dimensional graph of periods. A flat limit with the same central cycle and integral general fibre leaving that diagonal must have extra structure along a surface of pairs of cusps. If the defect is confined to this surface near its general point, its generic length is at most five, the number of independent functions missing at the vertex of the transverse cone.

**[Can a defect stay on the surface?](papers/punctured-cone/paper.pdf)** · [Guide and checks](papers/punctured-cone/README.md). In the preceding problem, a flat limit with the specified fundamental cycle coming from outside the cyclic diagonal must carry extra structure on a singular divisor of dimension three. On the punctured cone three equations of weights five, six and eight exclude all combinations of the three negative directions. The extra length on the central fibre is one at a general point of that divisor. Local examples realise every total quotient length from two onward. These examples are local.

**[Can the branch curve split?](papers/seven-sheets/paper.pdf)** · [Guide and checks](papers/seven-sheets/README.md). For flat families with integral general fibre and the specified central four-cycle of multiplicity one, we give an argument that the pair stays on the ten-dimensional cyclic diagonal even with extra structure on the central fibre. Near the mark the second projection has seven sheets. Separation along a compact cubic and two vanishing cycles force the branch curve to remain cuspidal. Corollary 8 identifies the image of the relative Chow germ at the given cycle with the cyclic diagonal. The existence of other representatives of the class remains open.

**[Can the trace recover the core?](papers/trace-core/paper.pdf)** · [Guide and checks](papers/trace-core/README.md). For the correspondence of multiplier seven, one intersection form of rank 24 recovers the primitive identification and the full class. On a resolution of an integral representative the two pullback rings have a common algebra of dimension 299. At Picard number one on both sides this holds on every dominant component of any effective representative. For very general periods two incidences of lines give a numerical test on surfaces for rational algebraicity. Finding a surface that passes the test remains open.

**[Can five lines force a map?](papers/five-lines/paper.pdf)** · [Guide and checks](papers/five-lines/README.md). Mark one line on each of two very general cubic fourfolds, choosing the marks independently and very generally. On the two surfaces of lines meeting the marks, an integral correspondence with nonzero primitive action has both degrees at least five. At first degree five we give an argument recovering a dominant rational map between the varieties of lines, with a converse using five common transversals. On the period graph of multiplier seven a corrected self-intersection tests for a nonzero primitive component in all degrees. If the first degree is five the other is at least 83. Existence at a very general point of this graph remains open.

**[Can the second degree be 83?](papers/second-degree/paper.pdf)** · [Guide and checks](papers/second-degree/README.md). In the preceding problem we give an argument raising the second degree from at least 83 to at least 131 when the first is five. The second Chern class counts local contributions from the differential on an exceptional tree. For a dominant rational map between the varieties of lines of two very general cubic fourfolds, the Plücker coefficient and primitive multiplier satisfy $u^2\ge16m-15$. At seven a count on three types of quadric gives $u\ge19$. Equality in the bound on the second degree would force a divisor covered by rational curves of degree nine with four conditions on their linear series. Existence remains open.

**[Can seven act on the whole space?](papers/full-seven/paper.pdf)** · [Guide and checks](papers/full-seven/README.md). A moduli space of dimension sixteen allows the primitive similarity to extend to all of second cohomology. On a cyclic cubic we construct six rational maps to this space from the variety of lines. Away from the eigenperiods a single signed direction among their graphs keeps the required type, with primitive action $54S^\dagger$ for the integral generator. A semistable sheaf with specified Chern classes on the initial product would give algebraicity throughout the period graph. Existence remains open. The count of curves of degree nine excludes equality in the preceding note and raises the second degree to at least 143 when the first is five. A separate test uses one sequence of Hilbert polynomials without the degree assumption.

**[Can the relation survive alone?](papers/formal-relation/paper.pdf)** · [Guide and checks](papers/formal-relation/README.md). The primitive relation of multiplier seven lifts uniquely along each formal disc on the period graph. The product with its transpose is seven times the primitive projector at every order. On the two marked surfaces any prescribed finite order admits smooth families with primitive coefficient one. Several coefficients congruent modulo three can share both degrees and the Hilbert polynomial. Boundedness of the least successful polynomial index along one general disc is equivalent to algebraicity at a very general point of the graph and remains open. An equivalent criterion counts sections of twisted endomorphisms on one fixed central curve. Three steps of regularity give an explicit index from that count. Four restrictions on the support explain why the individual graphs are difficult to deform together.

**[Can four graphs carry seven?](papers/fermat-test/paper.pdf)** · [Guide and checks](papers/fermat-test/README.md). Two intersection numbers on the Fermat product detect the desired primitive line. A component of the relative Chow space dominating the first slice would suffice. Six sums of at most four projective automorphism graphs pass the numerical test. The proposed local calculation confines all six to the ten-dimensional cyclic diagonal. Projection from a moving point accounts for the other five parameters of the reduced Chow germ. A fixed Hilbert polynomial gives an order bound for embedded thickenings along a disc leaving that diagonal. Existence of a successful component in any degree remains open.

**[Can the rank stay at five?](papers/fixed-rank/paper.pdf)** · [Guide and checks](papers/fixed-rank/README.md). Successive quotients and equal power sums give rank five for the primitive class at every finite order. On a fixed curve a square restriction matrix has nullity at least 1701. A mixed curvature estimate forces two rank-one ends of the slope filtration below 1890. A bound for the minimum nullity gives an explicit order at which one test suffices for all similarities of multiplier seven in the cubic problem. Growth slower than the sixteenth root of the logarithm along a subsequence would suffice. Such an estimate remains open.

**[Can six sections carry the trace?](papers/six-sections/paper.pdf)** · [Guide and checks](papers/six-sections/README.md). Six sections on a product of marked surfaces satisfy one quadratic equation. A four-form reads the primitive pairing off a pole with smooth support. For the six determinants a tangent section recovers the absolute primitive coefficient from its number of nodes at fixed twist. A binomial formula gives linear degree growth on jets, sharp with fixed numerator direction and first-order defect. On one ordinary pair per large prime, any nonzero primitive action outside the prescribed line costs at least a constant times the prime. Growth slower than the fourth root of the logarithm along a subsequence in either test would suffice for all similarities of multiplier seven in the cubic problem. Such an estimate remains open.

**[How many nodes force the rest?](papers/all-nodes/paper.pdf)** · [Guide and checks](papers/all-nodes/README.md). For a general determinant of sufficiently large twist on the marked product, keeping any half of the nodes on a truncated disc forces all to persist and recovers a bundle lift. The exact threshold is an evaluation rank plus the dimension of an obstruction cone. It drops by twenty on the graph of periods. The 5544 excess in the preceding count is read from one integral relation on all nodes. A cyclic average on the central product has an effective representative of degree 5544. Producing the required deformations for one fixed bundle remains open.

**[Can twenty dimensions suffice?](papers/fifty-two/paper.pdf)** · [Guide and checks](papers/fifty-two/README.md). The primitive tensor recovers the marked graph of periods inside the 80 deformations of the two surfaces. Its 52 independent equations exclude two sufficient tests in the preceding paper. In the same integral class of rank five the first obstruction map attains both ranks 52 and 62. One representative is confined to the cyclic diagonal at every order. The other construction passes any prescribed finite order on the graph with a choice depending on the order. A sufficient dimension test allowing obstructions on the fixed product remains open.

**[Can one jet keep the same bundle?](papers/one-jet/paper.pdf)** · [Guide and checks](papers/one-jet/README.md). Two rank increments on half of a jet can certify a lift to every order with one fixed central bundle. A finite list of differentiated systems per presentation detects all full arcs at variable depth. A second test uses maximal linear spaces in a cone. Algebraicity at a very general pair would give a single rank-five bundle over the whole marked graph with a prescribed integral class up to a multiple. Every candidate is unstable on every fibre of either projection. No successful test on a general transverse disc is known here.

**[Can one bundle move on both branches?](papers/two-branches/paper.pdf)** · [Guide and checks](papers/two-branches/README.md). At the Fermat cubic one rank-five bundle extends over a union of two ten-dimensional branches with complementary tangents in the graph of periods. Any finite number of the pairwise transverse translates can be used. On adjoining the full neighbourhood of order $m$, the integral virtual classes can be chosen compatibly with one multiple for all $m$. The actual bundle can change with $m$. The first missing mixed terms for two branches are the 100 products of opposite coordinates.

**[How many periods detect a correspondence?](papers/period-thresholds/paper.pdf)** · [Expanded paper and checks](papers/period-thresholds/README.md). On a sextic surface covering a K3 surface, any 42 of 84 suitably chosen cycles detect the Hodge locus of the covering projector. A relative algebraic projector persists in six directions where the cyclic generator is lost. For polarised K3 isometries, any twenty of 21 comparisons suffice globally. For double covers of curves the threshold can jump from $p+3$ to $2p$ in the same family. This version includes the original surface calculation below.

**[When do twenty periods force the rest?](papers/twenty-periods/paper.pdf)** · [Guide and checks](papers/twenty-periods/README.md). For a general cubic fourfold with a marked line, consider the surface of lines meeting that line. In a suitable integral basis of the 37 invariant cycles, a common nonzero holomorphic two-form has zero periods on any twenty exactly where the residual involution extends locally. Each choice of nineteen allows a transverse deformation. The test also recovers the Hodge locus of the graph. The last estimate measures the cost of the basis change when the periods are small.

**[Can five branches force the mixed terms?](papers/five-branches/paper.pdf)** · [Guide and checks](papers/five-branches/README.md). Add four-dimensional families outside the common quadric at the Fermat cubic. Five branches detect all quadrics and twelve detect all cubics, with one rank-five bundle over the reduced union. Both counts are sharp for the two kinds of branches used here. On a fixed central representative, changing the choice on five branches while keeping the original two restrictions can realise every obstruction rank from zero to 640 at the next order. Repetition on an infinite sequence remains open.

**[Can one multiple work on every finite union?](papers/one-multiple/paper.pdf)** · [Guide and checks](papers/one-multiple/README.md). At the Fermat cubic choose infinitely many three-planes, each contained in two four-planes. Every infinite sublist detects all degrees. One positive integer works for compatible integral classes on every finite union and every added full jet. Each base carries a rank-five bundle. Repetition of the same central bundle remains open. Nine generating sections at one fixed twist on infinitely many individual branches would suffice. The ordered reduction from rank eight to five has sharp generating twist $21k$ for powers of $\mathcal O(kH)$ under the rank and class conditions of Theorem 8.

**[How small can the discriminant be?](papers/small-discriminant/paper.pdf)** · [Guide and checks](papers/small-discriminant/README.md). On a simply connected smooth complex projective variety of dimension $n\ge2$ the proposed sharp exponent for the discriminant degree of a slope-stable sheaf of rank $r\ge2$ is $1+1/(n-1)$. A splitting estimate also applies to unstable reflexive sheaves and to bundles over a disc. On the marked product it reduces the return question to a bound on a fixed curve with the rank free. That bound remains open.

**[Can two graphs move together?](papers/two-graphs/paper.pdf)** · [Guide and checks](papers/two-graphs/README.md). On a cyclic cubic fourfold take a sheaf filtered by the diagonal and deck graph sheaves with unequal positive multiplicities $a,b$. If the first departure from the common cyclic family occurs at order $n$, the proposed obstruction excludes a lift through order $\lfloor(a+b+1)n/2\rfloor$. For a split sum with first departure at order two, the test at order four is sharp in consecutive dimensions. A separate trace calculation treats three graphs with split special fibre at order two and, under a condition on the leading quadrics, at order three. Arbitrary ramification remains open for that test.

**[Does the second trace survive?](papers/second-trace/paper.pdf)** · [Guide and checks](papers/second-trace/README.md). For three graph sheaves with pairwise distinct multiplicities the proposed square test survives arbitrary ramification. At the first departure of order $n$, lifting through $2n$ forces $d^2\in J$ and lifting through $3n$ forces $d^3\in J^2$ for the leading quadric $d$ and branch Jacobian ideal $J$. A calculation modulo 101 excludes all nonzero directions for a general branch cubic. Some directions remain at the Fermat point.

**[Which directions remain at Fermat?](papers/last-four/paper.pdf)** · [Guide and checks](papers/last-four/README.md). For three deck graphs with pairwise distinct multiplicities the fivefold comparison at order $4n$ excludes all four-cycles. At Fermat the possible nonzero leading quadrics form the union of ten three-dimensional spaces with the origin removed. Each direction occurs on a convergent arc with relative rational Chow lifts on the fourfolds and the fivefolds over the completed disc. For a split initial sheaf with multiplicities $(4,2,1)$ and first departure at order two, a lift through order three can exist but order four is impossible.

**[Can the three graphs move effectively?](papers/positive-graphs/paper.pdf)** · [Guide and checks](papers/positive-graphs/README.md). Every nonzero direction on three indices at Fermat admits effective rational cycles on both products specialising in Chow to the graph sum with multiplicities $(14,12,11)$. For a single mixed monomial $(6,4,3)$ suffices. The primitive action is unchanged. For $(4,2,1)$ a degree-seven construction on an auxiliary cubic sixfold fails on the specified arcs for a nonempty open set of directions, even after ramification. The smaller class on the original products remains open.

**[Must seven sheets share a coordinate?](papers/common-coordinate/paper.pdf)** · [Guide and checks](papers/common-coordinate/README.md). Suppose a geometrically integral correspondence between cubic fourfolds specialises as a cycle to the three deck graphs with weights $(4,2,1)$. The hyperplane bundles agree on the normalisation. The two systems of six sections have between one and four independent common sections. On the specified nonconstant three-index arcs at Fermat, the correspondence contains an irreducible threefold over each pair of corresponding cones, of degree at least three over either cone even after finite ramification.

**[Can the exterior pencil move?](papers/exterior-pencil/paper.pdf)** · [Guide and checks](papers/exterior-pencil/README.md). On the specified three-index arcs through Fermat, for a nonempty open set of directions, the proposed argument excludes an effective cycle with integral coefficients specialising exactly to the three deck graphs with weights $(4,2,1)$, even after finite ramification. The proof uses a degree bound on covers of cubic surfaces to force the exterior pencils to agree. Blowing up the line of paired vertices then recovers the sixfold obstruction. A different representative of the Chow class remains possible.

**[Can another cycle carry the same trace?](papers/other-sums/paper.pdf)** · [Guide and checks](papers/other-sums/README.md). On the split cubic sixfold, for a nonempty open set of three-index directions, the proposed proof gives degree at least ten for effective cycles with integral coefficients and the prescribed primitive class, allowing arbitrary special support. On both original products and the sixfold, for every nonzero direction, effective cycles with rational coefficients specialise in rational Chow to the required primitive action with ambient coefficient $c\ge31/6$. Taking $c=6$ gives graph weights $(9,7,6)$ on the products. The proof uses prescribed multiplicities at pairs of lines.

**[Can seven sheets carry the class?](papers/one-representative/paper.pdf)** · [Guide and checks](papers/one-representative/README.md). On the specified three-index arcs through Fermat, for a nonempty open set of directions, the proposed proof excludes a geometrically integral representative on the product of cubic fourfolds specialising to the cohomology class with weights $(4,2,1)$ or $(3,1,0)$. The limiting support is arbitrary. A separate result on marked cubic surfaces excludes two triple covers with numerically equal hyperplane pulls and transfer $2I+\tau$ for a rotation in nine tritangent triples.

**[When does the trace give a cycle?](papers/persistent-trace/paper.pdf)** · [Guide and checks](papers/persistent-trace/README.md). On the paired three-index arcs through Fermat, order seven decides persistence for every rational class of diagonal type on every mixed power. The order is sharp already on one pair. All the surviving classes have relative rational Chow representatives generated on single factors and pairs. The moving parts carry exactly two independent rational relations. On the full period graph of multiplier seven an algebraic tensor with odd numbers of primitive entries on both sides and fewer than 22 in total would suffice. Its existence remains open.

**[Can the two kernels move together?](papers/two-kernels/paper.pdf)** · [Guide and checks](papers/two-kernels/README.md). Two relative extension sheaves of ranks five and four give the full similarity of multiplier seven at rank fourteen. The third sheaf Ext carries a separate trace. For any positive multiplicities a flat deformation of a sheaf filtered at zero by both terms forces the cyclic diagonal, even over local Artin rings. At the ratio two to one the singularities also exclude slope semistability for every product polarisation.

**[What does one square at the nodes detect?](papers/one-square/paper.pdf)** · [Guide and checks](papers/one-square/README.md). Vary one cubic and append a single column of squared critical velocities weighted by a top form. On the very general pair of multiplier seven a rank increase gives the correspondence. Varying both cubics then recovers the tangent to the period graph. At the cyclic centre nine top forms give a common radical of codimension 52 and a test for continuing all nodes. No divisor meeting the continuation test is known.

**[Which quadrics come from the determinant?](papers/two-matrices/paper.pdf)** · [Guide and checks](papers/two-matrices/README.md). The quadrics at the nodes are the difference of two trace pairings. A change of source and rank removes 1630 dimensions from the evaluation gap, including an 815-dimensional common space of zeros. The leading obstruction classes are unchanged. Ordering the nodes gives a factorial saving in a finite-order test for a rank increase. No example reaching the required order is known.

**[Can one curve recover the bundle?](papers/one-curve/paper.pdf)** · [Guide and checks](papers/one-curve/README.md). A smooth curve cut out by three sections recovers the deformation of a fixed presentation on a fourfold. Two rationally equivalent curves have tangent images of dimensions 28 and 18 on the graph. The least degree of a polynomial correction in six given entries is computed up to an explicit bound. The first curve may change with the prescribed order.

### Adaptive exposure and range avoidance

The [candidate-first notes][candidate] ([PR #100][pr100]) study how efficiently one can attain the [optimal output length](#adaptive-exposure). For fixed error and sufficiently large $k\le n$, [Theorem CB][shear] gives a polynomial-time permutation with a polynomial-time inverse. Its prefix loses $O_\varepsilon(\sqrt{\log k})$ bits across the full range. The loss is $\log\log k+O_{\varepsilon,\lambda}(1)$ for $k<n$ and $\lvert k/n-1/2\rvert\ge\lambda>0$.

[Finding any missing word of the walk decoder][missing] ([PR #103][pr103]) reduces the parameter search for [Theorem K][linear] to structured range avoidance. The [Lean proof][walkLean] covers walk estimates under analytic hypotheses. A uniform polynomial-time selector attaining the optimum near the midpoint remains open. See the [decoder notes and checks][walkNotes].

### Quantified derandomization and shifted tables

[PR #109][pr109] collects three preprints and supporting notes with a shared [guide and reproduction instructions][shifted]. The [preprint folder](papers/preprints/) contains the Kernel R editions of quantified derandomization, local irreversibility and hidden memory on graphs. See [Lean coverage for quantified derandomization and one-bit leakage](#proofs-for-preprints).

- **[Quantified derandomization for polynomials and depth-three circuits][quantified]** · [Zenodo][qzen]. The paper addresses [Open Problems 6 and 7 in Roei Tell’s survey][tell]. For fixed $C\ge 1$, a list indexed by $O_C(\log(n+1))$ bits hits every nonzero polynomial function of degree at most $d$ over $\mathbb F_q$ whose fraction of zeros is at most $Cq^{-d}$. The seed length is $o(d\log n)$ when $d$ grows. For XOR–AND–XOR circuits with at most $n^c$ middle gates and at most $2^{n^\alpha}$ exceptions to a common bit, a majority over a Hamming ball recovers that bit for all sufficiently large $n$. Any fixed integer radius $k>c/(1-\alpha)$ suffices for fixed $c>0$ and $0<\alpha<1$.
- **[One-bit leakage from shifted tables and adaptive derandomization][consensus].** Each table reveals one bit about an address obtained by shifting a hidden index. The paper bounds leakage about projections of the seventh power of the index and studies when a collection of reads can agree on a word. The [companion note][voters] compares a single randomized voter with a list of voters.
- **[Low-weight Reed–Muller words over every finite field](papers/randomized-boolean-branching-programs/shifted-tables/reed-muller.pdf)** · [Zenodo](https://zenodo.org/records/25377405) · [Finite checks](papers/randomized-boolean-branching-programs/shifted-tables/check_reed_muller.py). The paper decomposes each low-weight word into a bounded number of words supported on affine spaces. The bounds depend on the weight relative to minimum distance and are uniform over finite fields.
- **[What a table of failed runs can tell us][records].** A table of rejecting runs can match the exact frequencies of all runs on every set of at most $t$ recorded bits, for any fixed $t\ge 3$, even when almost every random tape leads to acceptance.
- **[Affine leaves for rejecting prefixes](papers/randomized-boolean-branching-programs/shifted-tables/affine-leaves.pdf)** · [Guide and checks](papers/randomized-boolean-branching-programs/shifted-tables/README.md#affine-leaves-for-rejecting-prefixes) · [#152](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/152). In the constructed family a leaf may check $k$ of $t$ marked products together. The minimum number of leaves is polynomial exactly when $t-k=O(\log m)$, where the circuit has $m+o(m)$ gates.

#### Comparing phase states

[At what order can two phase states differ?](papers/first-difference/paper.pdf) constructs Boolean functions whose translated samples and local unitary invariants first distinguish them from a common reference at the same prescribed order. Every bipartition spectrum agrees. [Corollary 4](papers/first-difference/paper.pdf#page=13) gives a limit to combining these tests with input expansion for Boolean circuit lower bounds. The hard examples use counting. [Reading guide and checks](papers/first-difference/README.md) · [Earlier work](papers/first-difference/priority.md).

#### Circuit cuts and counting

The [ten research notes](papers/randomized-boolean-branching-programs/shifted-tables/README.md#rank-tests-and-heavy-prefixes) in [#144][pr144] study what can be inferred from different descriptions of a circuit or a sampler. The guide links a finite check and recorded output for each note. The [Lean results for the earlier leakage paper](#proofs-for-preprints) cover a separate set of statements.

| What information is available? | Notes |
| --- | --- |
| A list of linear maps | [Rank tests and heavy prefixes](papers/randomized-boolean-branching-programs/shifted-tables/rank-prefixes.pdf) · [Rank-one changes](papers/randomized-boolean-branching-programs/shifted-tables/rank-one.pdf) |
| Gate operands, the final bit or a partition of the circuit | [Gate operands](papers/randomized-boolean-branching-programs/shifted-tables/gate-boxes.pdf) · [Output alone](papers/randomized-boolean-branching-programs/shifted-tables/output-cuts.pdf) · [Circuit cuts](papers/randomized-boolean-branching-programs/shifted-tables/input-cuts.pdf) · [Private inputs](papers/randomized-boolean-branching-programs/shifted-tables/functional-cuts.pdf) |
| Batches of replies or a schedule of reads | [Parallel queries](papers/randomized-boolean-branching-programs/shifted-tables/parallel-avoid.pdf) · [Last reads](papers/randomized-boolean-branching-programs/shifted-tables/last-reads.pdf) · [Repeated scans](papers/randomized-boolean-branching-programs/shifted-tables/block-reads.pdf) |
| An integer polynomial on independent bits | [Score differences and interval probabilities](papers/randomized-boolean-branching-programs/shifted-tables/score-intervals.pdf) |

For example, the [circuit-cut result in Theorem 9](papers/randomized-boolean-branching-programs/shifted-tables/input-cuts.pdf#page=14) assumes an identically zero circuit or at most $2^h$ zeros on $n$ inputs. Its polynomial search uses $\theta_X+\limsup h/n<1$, where $\theta_X$ measures expansion relative to **inputs**. The ordinary [graph fraction](#the-expanding-fraction-and-its-location) can be zero even at the boundary of this condition.

### The cost of forgetting an order

**[How much does one forbidden answer reveal?](papers/forbidden-answers/main.pdf)** · [#132][pr132] · [Guide and finite checks](papers/forbidden-answers/README.md). In each column an adversary rules out one label. How many columns force a short list of surviving messages? The paper bounds this number and applies the construction to parallel witness search.

The [continuation tests](papers/forbidden-answers/survival/collective/README.md) ask which histories can share a state. In the [four-row example](papers/forbidden-answers/survival/collective/state-cost/README.md#an-example-with-four-rows), two different lists write exactly the same cells. Every later test then gives the same answer. For any two different final tables, testing a cell on which they differ distinguishes them.

The [sixteen papers and checks](papers/forbidden-answers/survival/collective/state-cost/README.md) in [#143][pr143] separate the length of a state from the cost of computing it. In the addressed model, $2m$ input bits describe writes to $m$ cells. Exactly $m$ bits suffice to preserve all future answers, yet computing an exact message that short requires superlinear circuit size even with an unrestricted decoder. See the [proof dependencies](papers/forbidden-answers/survival/collective/state-cost/README.md#proof-dependencies) for the external lower bounds used in the manuscript arguments.

| Question | Papers |
| --- | --- |
| What must a state retain? | [Minimum state](papers/forbidden-answers/survival/collective/state-cost/main.pdf) · [Later writes](papers/forbidden-answers/survival/collective/state-cost/updates.pdf) · [Recovery](papers/forbidden-answers/survival/collective/state-cost/recover.pdf) |
| Can one circuit handle different orders? | [Exchanges](papers/forbidden-answers/survival/collective/state-cost/switches.pdf) · [Averages over orders](papers/forbidden-answers/survival/collective/state-cost/traces.pdf) · [Three messages](papers/forbidden-answers/survival/collective/state-cost/align.pdf) · [Message comparisons](papers/forbidden-answers/survival/collective/state-cost/probes.pdf) |
| What can a short message hide? | [Reset values](papers/forbidden-answers/survival/collective/state-cost/critical.pdf) · [Inside the encoder](papers/forbidden-answers/survival/collective/state-cost/wires.pdf) · [Correcting the order](papers/forbidden-answers/survival/collective/state-cost/repair.pdf) |
| Who chooses the test? | [Covers](papers/forbidden-answers/survival/collective/state-cost/cover.pdf) · [Known order](papers/forbidden-answers/survival/collective/state-cost/choose.pdf) · [Test families](papers/forbidden-answers/survival/collective/state-cost/design.pdf) · [Disagreement frequencies](papers/forbidden-answers/survival/collective/state-cost/frequency.pdf) |
| What changes with the graph or the source of randomness? | [Implicit identities](papers/forbidden-answers/survival/collective/state-cost/adjacency.pdf) · [Shared reset bits](papers/forbidden-answers/survival/collective/state-cost/coupling.pdf) |

### Hidden information, memory and communication

[Local observations](#local-observations-and-the-arrow-of-time) · [Core and cycles](#the-expanding-fraction-and-its-location) · [Memory probes](#certifying-a-memory-law) · [Shared randomness](#shared-randomness-inside-the-network) · [Storage](#reliable-storage-and-time-reversal) · [Split movies](#splitting-a-movie-between-two-laboratories) · [Channel simulation](#hidden-communication-and-a-single-reversal) · [Memory lifetime](#memory-lifetime-and-missing-dates) · [Timing and geometry](#timing-and-learned-geometry) · [Hidden histories](#actions-and-hidden-histories)

The graph papers ask what three different observers can do on a noisy network. A sensor tries to detect the direction of time. A reader tries to recover a stored message. A sender uses the network once to communicate. In the original models the expanding fraction $\theta$ of the graph family multiplies a rate that depends on the noise and on what the observer may see.

#### Local observations and the arrow of time

**[How much irreversibility can local observations miss?][capacity]** · [PR #126][pr126] · [Zenodo][capacity-zenodo] · [Theorem 1, p. 5][capacityTheorem] · [LaTeX draft][capacitySource]

Take two consecutive snapshots of a stationary binary network on a bounded-degree graph. Suppose that on every set of at most $k$ sites the two snapshots have the same joint distribution in either order. How different can the forward and reversed distributions be on the full network?

Each update uses fresh local randomness and ends with independent bit flips of probability $0<p<1/2$. The sharp limiting Kullback–Leibler divergence between the two distributions, in bits per site per step, is

$$
\theta(\mathcal G)\left(\frac{1}{2}-p\right)\log_2\frac{1-p}{p}.
$$

The graph factor $\theta(\mathcal G)$ measures the largest fraction of vertices that can sustain expansion on growing scales within the family $\mathcal G$. At each fixed interaction radius, take the worst case over the family before letting $k$ grow without bound. Then take the supremum over finite radii.

[Join an expander to a path][capacityExample] by a single edge. If the expander occupies half the sites in the limit, $\theta=1/2$. At $p=0.1$ the limit is about $0.634$ bits per site per step. The same graph factor governs hidden one-step memory, entropy-rate ambiguity, minimax prediction and the rate of codes with local checks and growing minimum distance.

In the construction approaching the bound, an observer who reads up to $k$ sites per frame sees independent fair bits, even when choosing sites adaptively over arbitrarily long recordings.

[Lean 4 on `main`](#lean-coverage-for-local-observations-and-storage) · [Finite checks][capacityChecks] · [Expected output][capacityOutput] · [Literature review][capacityReview]

#### The expanding fraction and its location

**[The expanding fraction](papers/expanding-fraction/article/paper.pdf)** · [Companion review](papers/expanding-fraction/review/paper.pdf) · [Guide and finite checks](papers/expanding-fraction/README.md)

How much of a graph can sustain expansion if we know exactly what it costs to cut the graph into bounded pieces? [Theorem 1](papers/expanding-fraction/article/paper.pdf#page=4) gives the sharp interval $[2c/(D-2),1]$ at maximum degree $D\ge3$ and common positive limiting cost $c$. Even with the same degree counts at each index and the same three cost curves $c+1/K$, every value in this interval occurs. [Pages 7–9](papers/expanding-fraction/article/paper.pdf#page=7) trace the consequences for hidden information and local codes. The review compares [Tserunyan’s vertex-price](papers/expanding-fraction/review/paper.pdf#page=3) and [metric sparsification](papers/expanding-fraction/review/paper.pdf#page=14) with the expanding fraction. Independent review is pending.

**[A canonical core for local expansion](papers/canonical-core/article/paper.pdf)** · [Zenodo v1](https://doi.org/10.5281/zenodo.25456852) · [Annotated literature review](papers/canonical-core/review/paper.pdf) · [Guide and finite checks](papers/canonical-core/README.md) · [#146][pr146]

Choose a vertex uniformly in each graph of a bounded-degree sequence. If every fixed-radius neighbourhood converges in distribution, [Theorem 1](papers/canonical-core/article/paper.pdf#page=2) identifies $\theta$ with the probability that the root lies in a canonical region of the limit. Outside it, cuts of arbitrarily small average cost break the graph into uniformly bounded pieces. For a family with several local limits, take the supremum of their core masses. On the same [five-vertex graph](papers/canonical-core/article/paper.pdf#page=1), two legal removal orders leave four vertices or none. Uniqueness applies in the limit.

**[Separating graphs and graphings](papers/separation/article/paper.pdf)** · [Guide and finite checks](papers/separation/README.md) · [Prior work](papers/separation/search-notes.md)

[Theorems 3 and 4](papers/separation/article/paper.pdf#page=4) recover the expanding fraction and the core from neighbourhoods of cut edges in stable partitions. How much does that tell us about the cost of separation? The [two graphings](papers/separation/article/paper.pdf#page=6) have identical rooted neighbourhoods at every radius and limiting fractional cost 4. Their limiting integral costs are 4 and at least $4+1/30$. The [finite sequences](papers/separation/article/paper.pdf#page=10) both have $\theta=1$. The manuscript addresses [three questions of Lovász](https://arxiv.org/pdf/1709.03179v2#page=21) and awaits independent review.

**[When the sign matters](papers/when-the-sign-matters/article/paper.pdf)** · [Annotated review](papers/when-the-sign-matters/review/paper.pdf) · [Guide and finite checks](papers/when-the-sign-matters/README.md)

[Theorems 1 and 2](papers/when-the-sign-matters/article/paper.pdf#page=2) give connected cubic families and atomless cubic graphings where exact fractional coverage costs almost twice as much as allowing excess, even as the piece bound grows. In [two magnetic experiments](papers/when-the-sign-matters/article/paper.pdf#page=9) these costs determine the scores at full field strength. Both scores have right derivative $\theta$ at zero. The [comparison with Theorem 16 of Lovász](papers/when-the-sign-matters/review/paper.pdf#page=2) concerns arXiv v2. The proofs await independent review.

**[Local stabilizer codes on graphs and their Cartesian products](papers/stabilizer-products/paper.pdf)** · [Guide and finite checks](papers/stabilizer-products/README.md) · [Prior work](papers/stabilizer-products/PRIORITY.md) · [Proof review](papers/stabilizer-products/REVIEW.md)

With one qubit per vertex and generators in fixed-radius balls, a regular high-girth sequence of degree at least three has expanding fraction one and stabilizer rate zero at growing distance. [Theorem 1](papers/stabilizer-products/paper.pdf#page=1) shows that taking its Cartesian product with any bounded-degree sequence gives exactly the expanding fraction of the other sequence as the optimal CSS and stabilizer rates. [Theorem 3](papers/stabilizer-products/paper.pdf#page=3) gives the full range on powers. The radius is chosen for each target rate.

[Section 9](papers/stabilizer-products/paper.pdf#page=14) gives an exact cut test on one prescribed host, with an exponential search and a closed rule for five sites. [Theorem 17](papers/stabilizer-products/paper.pdf#page=20) proves $kd=O(N)$ for cycle fibers with arbitrary rotations or reflections over a bounded-degree high-girth base at fixed radius.

[Pages 23–29](papers/stabilizer-products/paper.pdf#page=23) give an exact radius-one obstruction for subcubic hosts without triangles or squares and an exact algorithm for bounded-width decompositions. [Pages 30–37](papers/stabilizer-products/paper.pdf#page=30) characterize pure matching presentations on subdivisions at radius two, give sharp rates in that class for every degree bound of at least three, and derive a covering bound for arbitrary stabilizers. On the archived 127-site Brisbane graph, [Theorem 24](papers/stabilizer-products/paper.pdf#page=38) proves $51 \le k_G(2,3) \le 59$. The optimum is 51 for pure presentations with 52 specified primary centers and no repeats. The unrestricted optimum is open. [Pages 45–50](papers/stabilizer-products/paper.pdf#page=45) give local logical coordinates and a growing-distance rate of $(k_0/n_0)\theta(\mathcal G)$ with prescribed inner checks on specified product-based networks. This gives a factor $51/127$ for linked Brisbane cells when optimizing over fixed radii. A separate [one-qubit memory circuit](papers/stabilizer-products/paper.pdf#page=29) illustrates the routing cost under a specified Pauli noise model with perfect final syndrome. The proofs await independent review.

**[When do short cycles predict the next frame?](papers/cycle-observations/paper.pdf)** · [Guide and finite checks](papers/cycle-observations/README.md) · [#146][pr146]

- **Known graph.** In the edge-lamp parity model, [Theorem 2](papers/cycle-observations/paper.pdf#page=4) gives the sensor width $k_m$ needed for vanishing worst-case excess log loss on $m$ lamps. For degree bound $d\ge3$ and flip rate $0<p<1/2$, the condition is $k_m\to\infty$ when $(d-1)(1-2p)^2\le1$ and $k_m/\log m\to\infty$ otherwise. The [six-lamp example](papers/cycle-observations/paper.pdf#page=58) shows why the cycles matter.
- **Hidden graph.** The same complete movie laws can be compatible with every $\theta$ in $[0.60,1]$ in the [constructed example](papers/cycle-observations/paper.pdf#page=48). Even a complete recording law can therefore leave the core mass undetermined.
- **Hidden memory.** [Theorem 25](papers/cycle-observations/paper.pdf#page=49) identifies the core. [Theorem 28](papers/cycle-observations/paper.pdf#page=55) gives the contribution of each rooted neighbourhood type to optimal one-step memory. These geometric arguments and the cycle experiment await independent review. The [earlier Lean theorem](#lean-coverage-for-local-observations-and-storage) covers the scalar rate.

**[Can one bijection match the local views?](papers/local-agreement/paper.pdf)** · [Guide and finite checks](papers/local-agreement/README.md) · [Prior work](papers/local-agreement/priority.md)

Two graphs can have the same local views yet disagree under every renumbering. [Theorem 1](papers/local-agreement/paper.pdf#page=2) identifies the worst fraction of unmatched neighbourhoods with $\theta$ when local statistics become arbitrarily accurate first and the agreement radius grows last. The second graph can be any graph of the same order and degree bound $D$. At most $(D-2)\theta n+o(n)$ edge edits suffice. [Subdividing edges](papers/local-agreement/paper.pdf#page=7) shows why the edit error can be much smaller. [Corollary 3](papers/local-agreement/paper.pdf#page=8) gives the testing interpretation. These arguments await independent review.

**[Few edits, many unmatched neighbourhoods](papers/percolation-matching/paper.pdf)** · [Guide, checks and simulation](papers/percolation-matching/README.md)

- **Independent samples.** Retain each edge of two independent uniform simple cubic graphs with probability $10/19$. [Theorem 1](papers/percolation-matching/paper.pdf#page=2) gives limiting rates of one optimal edge edit and 271 unsuccessful roots per thousand vertices at any diverging radius. Under every near-optimal edit matching, the failures coincide with the giant component up to a vanishing fraction.
- **Observation radius.** Near the percolation threshold, the limiting edit rate is asymptotic to $\theta^3/27$. [Theorem 3](papers/percolation-matching/paper.pdf#page=10) gives order $1/\theta$ for the least fixed radius forcing even the best bijection to fail at half the expanding fraction, taking the graph limit first. These results await independent review.

**[How many cycles can look like one?](papers/numbered-tours/paper.pdf)** · [Guide and checks](papers/numbered-tours/README.md) · [#150](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/150)

One graph has a tour. In the other, every cycle cover has linearly many cycles. Under uniform random numbering, an observer who reads both neighbour lists at each chosen vertex sees identically distributed transcripts through $cN/\log N$ adaptive queries in both constructions of Theorem 1. Both families have expanding fraction zero.

#### Certifying a memory law

**[When can one network certify a memory law for all networks?](papers/geometry-and-memory/bridge.pdf)** · [Zenodo v1](https://doi.org/10.5281/zenodo.25780323) · [Reading guide](papers/geometry-and-memory/README.md) · [Lean coverage](#lean-coverage-for-memory-probes) · [#165](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/165)

A sensor on each edge reports on a pair of independent states. Its report alone tells us nothing about either endpoint in isolation. Can one graph tell us how well this sensor supports prediction on other graphs?

- **Exact laws.** On a connected probe requiring at least four colours, [Theorem 1](papers/geometry-and-memory/bridge.pdf#page=2) equates saturation of a total correlation bound, a group representation of the sensor and a robust logarithmic gain of $\theta\log_2\kappa$ on every bounded-degree family. Here $\kappa$ measures the information scale of the sensor. On a three-colourable probe, a choice of directions can make different answers indistinguishable after recoding.
- **Perturbations.** On chains of odd cycles, [Theorem 4](papers/geometry-and-memory/bridge.pdf#page=16) gives a fixed family with $\theta=0$ on which the limiting gain jumps from zero to one bit per site. This is a different experiment from storing a message under local noise.
- **Measurements.** The [finite-sample procedure](papers/geometry-and-memory/README.md#using-the-experimental-test) uses independent recordings. A confidence interval containing zero leaves exact equality undecided. The [companion studies](papers/geometry-and-memory/README.md#three-companion-papers) examine time order, wiring and the information carried around cycles.

#### Shared randomness inside the network

**[When does shared randomness change what a graph can hide?](papers/shared-randomness/paper.pdf)** · [Guide and checks](papers/shared-randomness/README.md) · [#145][pr145] · [Lean coverage](#lean-coverage-for-shared-randomness)

Every site now receives the same fresh, hidden signal at each update. This changes the device itself. In [channel simulation](#hidden-communication-and-a-single-reversal), Alice and Bob instead use shared randomness to reproduce a device's output.

With $k$ observed sites, [Theorem 1](papers/shared-randomness/paper.pdf#page=4) distinguishes a strict cap on fair bits from a bound on signal entropy. With $o(k)$ fair bits the original one-step memory formula survives. With $k^2$ fair bits, [Theorem 10](papers/shared-randomness/paper.pdf#page=17) gives $1-h(p)$ bits of one-step memory per site on both paths and isolated sites, although both have $\theta=0$. Here $h$ is binary entropy and $p$ is the flip rate. The maximum hidden time asymmetry on paths is twice that on isolated sites. These are separate optima.

**[When must a common signal depend on local randomness?](papers/causal-coordination/paper.pdf)** · [Example, assumptions and checks](papers/causal-coordination/README.md) · [#164](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/164)

In a separate simulation problem the target distribution stays fixed. For the noisy code example, a budget of 0.20 bits per site suffices if the sender sees the local randomness and noise is optional. It fails when the message must be independent of those draws. It also fails when the sender sees them but the sites must undergo fresh 4% flips afterwards.

#### Reliable storage and time reversal

**[The cost of hidden memory on graphs][bridge]** · Revised version 2, 43 pages · [Zenodo v2](https://zenodo.org/records/25330732) · [PR #126][pr126] · [LaTeX draft][bridgeSource]

Write a message once and read the entire network $T$ steps later. Each local update ends with independent bit flips of probability $p$. At stationarity, two consecutive snapshots of any fixed neighborhood must approach independence in total variation, averaged over sites. How much can a global decoder recover when the sites within one snapshot are allowed to be correlated?

The paper gives two optimal rates at vanishing error with unrestricted preparation and a fixed positive delay $T$. Let $h$ denote binary entropy, $p_T=(1-(1-2p)^T)/2$ and $\theta$ the [expanding fraction of the graph family][capacityTheorem].

| Stationary law | Reliable bits per site at fixed $T\ge 1$ | [Example][bridgeExample] with $\theta=1$, $p=0.1$, $T=10$ |
| --- | --- | ---: |
| Uniform ([Theorem 1][bridgeTheorem] and [Theorem 7][bridgeRobust]) | $\theta[1-h(p_T)]$ | 0.00833 |
| Optimized over all stationary laws ([Theorem 8][bridgeRefresh]) | $\theta[1-h(p)]$ | 0.53100 |

Under uniform stationarity, the effective noise $p_T$ grows with the delay. When the stationary law can vary, local error correction can preserve the one-step rate up to any fixed deadline. The interaction radius stays fixed as the network grows but may depend on the target accuracy and deadline. The formulas take the supremum over finite radii. They give no guarantee for delays growing with network size.

**Can local observations distinguish a memory from a reset?** [Corollary 10, p. 38][bridgePair] constructs two reversible updates on the same graphs with the same noise and the same stationary distribution of a full snapshot. Every adaptive observer limited to $k$ sites per frame sees identical record distributions for any number of frames, even as $k$ grows along the construction. One update forgets the input in a single step. For $\theta>0$, the other can store a message at any prescribed rate below $\theta[1-h(p)]$ for readout at the chosen deadline.

**Time reversal.** In both cases the optimal storage rate is compatible with every stationary time asymmetry between zero and $\theta(1/2-p)\log_2((1-p)/p)$ bits per site per step. For example, on the [graph split equally between an expander and a path][capacityExample] with $p=0.1$ and $T=3$, the uniform case gives **0.0992 bits per site** across that range. With the same mask law, the [copy and rotation rules][bridgeCycles] have identical three-step transitions because three rotations restore the original labels.

[Theorem 2][bridgeDeadlines] and [the inverse cost curve][bridgeCost] cover preparation budgets in the uniform case. [Pages 37–40][bridgePrior] compare Tanabe’s coded memory with the discrete model and give local tests for continuous-time dynamics.

[Lean 4 coverage and limits](#lean-coverage-for-local-observations-and-storage) · [Finite checks][bridgeChecks] · [Expected output][bridgeOutput] · [Literature review][bridgeReview]

#### Splitting a movie between two laboratories

**[The communication cost of seeing time's arrow](papers/seeing-times-arrow/paper.pdf)** · [#138][pr138] · [Graph supplement](papers/seeing-times-arrow/graphs.pdf) · [Guide and checks](papers/seeing-times-arrow/README.md)

Alice sees the even frames and Bob the odd frames. For the dynamics constructed on expanders in the letter, an observer with two adjacent frames can infer the direction of time with exponentially small error. For any fixed advantage over guessing, Alice and Bob must exchange a number of bits linear in the frame size, however long they watch.

**[Time's arrow at half the frame rate](papers/seeing-times-arrow/half-rate/paper.pdf#page=2)** · [Longer lags and the low-noise trade-off](papers/seeing-times-arrow/half-rate/extensions.pdf) · [Guide and checks](papers/seeing-times-arrow/half-rate/README.md)

The companion paper gives separate optima for two tests on one stationary path. Against reversal the hidden time asymmetry reaches $\theta\Gamma_p$, where $\Gamma_p=(1/2-p)\log_2((1-p)/p)$. Against independent frames the hidden one-step mutual information reaches $\theta\min\{1-h(p),1/2\}$. At $p=0.1$ on expanders, splitting one film reduces the information limit from about $0.531$ bits per site for independent pairs to $0.5$. The [joint problem](papers/seeing-times-arrow/half-rate/paper.pdf#page=11) requires one update rule to pass both tests.

#### Hidden communication and a single reversal

**[What does the graph decide?](papers/hidden-channel-replacement/paper.pdf)** · Revised manuscript v2 · [Zenodo v1](https://zenodo.org/records/25416430) · [#139][pr139] · [Lean scope](papers/hidden-channel-replacement/README.md#lean-4-proofs)

How many forward bits can take the place of one use of a hidden channel? [Theorem 1](papers/hidden-channel-replacement/paper.pdf#page=3) gives a common first-order rate of $\theta c$ bits per site. Any admissible device can be simulated at rates above it. On suitable graph subsequences, devices chosen independently of the task transmit reliably at rates below it. The substitutions preserve bounded external scores in fixed finite networks of calls.

| Observation rule | Factor $c$ | Inputs and shared resources |
| --- | --- | --- |
| Local panels | $1-h(p)$ | Arbitrary inputs, shared randomness |
| Distributed independent pairs | $1-h(p)$ | Arbitrary inputs, shared randomness |
| Alternating frames of one movie | $\min\{1-h(p),1/2\}$ | Shared randomness and input law $\mu$ with $D(\mu\Vert\pi)=o(n)$ relative to stationarity |
| Local Choi tests | Entanglement-assisted classical capacity of the noise channel | Inputs may include references, with prior entanglement |

**One reversed step.** A single observer sees the whole path and searches for one reversed transition. [Theorem 7](papers/hidden-channel-replacement/paper.pdf#page=19) gives finite bounds for any prior on its position. For a uniform position in $\lceil 2^{rn}\rceil$ steps, [Corollary 8](papers/hidden-channel-replacement/paper.pdf#page=20) gives $\theta\Gamma_p$ as the supremum of reliable search rates. Only the device design is subject to the two laboratories’ observation limits.

#### Memory lifetime and missing dates

These papers change how memory is measured. Their hypotheses differ from the fixed-delay storage problem above.

- **[What does it cost to recreate a system that remembers?](papers/memory-and-sampling/memory.pdf)** · [#125][pr125] · [Guide and checks](papers/memory-and-sampling/README.md). Sum the entropy of the reachable component over all move radii from zero to $n-1$. This lower bound on expected random-bit reads for exact sampling is tight precisely for uniform binary affine laws when each output tree pays for its own reads.
- **[The continuity of lived experience](papers/continuity-of-experience/continuity.pdf)** · [#136][pr136] · [Guide and checks](papers/continuity-of-experience/README.md). Under the transition-overlap assumption, retaining linear information at exponential delay forces a quadratic lower bound on expected random-bit reads for a fresh sample. Theorem C gives a separate obstruction to storage at growing delays.
- **[Drawing one frame of a long memory](papers/one-frame-sampling/paper.pdf)** · [#148][pr148] · [Guide and checks](papers/one-frame-sampling/README.md). With bounded propagation and independent final flips, retaining linear information to any diverging delay $T$ requires $\Omega(n\sqrt{\log T})$ expected adaptive tape reads to sample a frame at almost every intermediate date. With bounded update fan-in and sampler depth at most $T^{1-\epsilon}$ for fixed $\epsilon>0$, the cost rises to $\Omega(n\log T)$. Proposed proofs for review.
- **[Memory without a clock](papers/memory-without-a-clock/memory.pdf)** · [Zenodo](https://zenodo.org/records/25404716) · [#137][pr137] · [Guide and checks](papers/memory-without-a-clock/README.md). For stationary finite-state dynamics in continuous time, let $d$ and $u$ denote the best entropy rates with and without the date. At exponential lifetimes, taking right limits in the lifetime exponent, the region is $0\le u\le d$ and $2d-u\le1$. A dated rate of $0.8$ thus guarantees at least $0.6$ without the date.

#### Timing and learned geometry

**[Deriving the lesson reference from the incoming pulses](learning-manufacture/dichotomy/native-robustness/framed-interface/BURSTS.md)** · [Clocked construction and checks](learning-manufacture/dichotomy/native-robustness/framed-interface/README.md) · [#151](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/151)

A collector tree turns an irregular burst into an event that the cells use to align their inputs. Arrivals within a burst span at most 0.29 time units. The first arrivals of consecutive bursts must be at least 24 units apart. The construction supplies its own marker under those conditions.

**[What geometry can a network hide in its memory?](papers/learned-geometry/paper.pdf)** · [Guide and checks](papers/learned-geometry/README.md) · [#166](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/166)

Take a fixed cycle and a typical perfect matching. A learned record determines which contacts can carry a change in firing time. Two history laws can agree on small samples of the raw records, while [minimum bisection](papers/learned-geometry/paper.pdf#page=28) of the unlabelled timing graph recovers the choice between them with vanishing error. The timing construction assumes the wiring, delays, local clocks, common launch and correlated preparation.

#### Actions and hidden histories

**[When can a hidden past still choose an action?](papers/hidden-actions/paper.pdf)** · [Commands, cell runs and checks](papers/hidden-actions/README.md) · [#167](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/167)

Two orders of the same nine lessons leave six cells with identical firing times on every replay of the five familiar inputs in the nominal model. One new command reverses which output fires first between the two histories and preserves the learned parameters. [Lean verifies this timing result](#proofs-on-main). The paper also studies a reader with only firing bits and a fresh start on each call. That reader can guarantee exactly two identifications of the history.

**[When does repeated recall reveal a hidden past?](papers/repeated-recall/paper.pdf)** · [Guide and finite checks](papers/repeated-recall/README.md) · [#169](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/169)

With an imprecise clock, the reader can lose the ability to tell which output fired first. In the six-cell example, one silent probe increases a gain enough to restore repeatable decisions. The change also lets a precise observer identify the training order from a familiar lesson.

The [companions to the sampling paper](papers/one-frame-sampling/README.md#actions-and-hidden-histories), begun in [#148][pr148], study what a system can do with a trace and what an observer can infer. The [exploratory note on actions](papers/one-frame-sampling/actions.md) compares two machines with identical visible laws that respond differently to the same commands after a change of initial state.

| Question | Manuscript and finite checks |
| --- | --- |
| Can a fading trace affect the next action without an external prompt? | [Can a fading trace call itself back?](papers/one-frame-sampling/return.pdf) · [Guide](papers/one-frame-sampling/return.md) |
| What must a record already encode if one later clue can settle every attribution? | [One clue for an entire history](papers/one-frame-sampling/history.pdf) · [Guide](papers/one-frame-sampling/history.md) |
| Which pasts can share a state while the next change stays possible? | [Keeping the next change possible](papers/one-frame-sampling/change.pdf) · [Guide](papers/one-frame-sampling/change.md) |
| Can every destination remain reachable even if the decision must come earlier? | [Remembering enough to choose later](papers/one-frame-sampling/choice.pdf) · [Guide](papers/one-frame-sampling/choice.md) |
| How many internal states keep a prescribed number of pasts possible? | [What survives every continuation?](papers/one-frame-sampling/continuation/paper.pdf) · [Guide](papers/one-frame-sampling/continuation/README.md) |
| Can using a reader change its next reading when the delivered signal stays the same? | [When reading changes the reader](papers/one-frame-sampling/reading.pdf) · [Guide](papers/one-frame-sampling/reading.md) |
| When can a device change convention while serving the effects of earlier acts? | [When can a system start over?](papers/one-frame-sampling/restart.pdf) · [Guide](papers/one-frame-sampling/restart.md) |

In the [four-state example](papers/one-frame-sampling/continuation/paper.pdf#page=7), every continuation preserves a bit. Fair choices hide it from the entire visible record. A small fixed bias makes the bit estimable without changing the transition maps. [Theorem D](papers/one-frame-sampling/continuation/paper.pdf#page=12) studies a different constraint. On five visible positions with every move to a different position allowed and no return to the same full state within three steps, **exactly two** hidden histories cost 16 states and **exactly three** cost 15. The number of possible histories is conditional on the visible trajectory. The general claims are manuscript arguments for review.

### Training orders and direct sampling

[PR #117][pr117] studies two ways to generate compatible training orders. See the [proof guide and finite checks][training].

- **[When audits miss slow mixing in training orders][orders].** An auditor sees all training scores in order and can request a linear number of example identities adaptively. On an explicit family, the transcript is nearly stationary after polynomially many adjacent swaps from every compatible start. From almost every start, the full distribution remains far from stationarity for exponentially many steps.
- **[Sampling separated distributions with trees and shallow circuits][sampling].** Each output symbol can read a shared random tape, with no sharing of intermediate computations. For $M$ examples and fixed total variation error below one, the optimal probe depth per symbol of the full permutation is $\Theta(M)$.

**[Can traces reveal the cost of sampling?](papers/trace-complexity/main.pdf)** · [#124][pr124] · [Conditional sampling](papers/trace-complexity/disclosures.pdf) · [Guide and checks](papers/trace-complexity/README.md). Two training-order laws can have equal entropy and very different sampling costs. Given the public log and the allowed adaptive probes, even an auditor who knows both laws succeeds with probability only $1/2$ under a fair prior.

### Data influence after deletion

**[What can two gradient steps hide?](papers/influence-and-expansion/paper.pdf)** · [Guide and finite checks](papers/influence-and-expansion/README.md) · [#174](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/174)

Remove one example, keep the others in order and form batches again. Which scores go up after retraining? When the original batch assignment is hidden, the same fitted weights can allow opposite answers. For a range of step sizes in the two-step regression model, the optimal average uncertainty in [Theorem 3](papers/influence-and-expansion/paper.pdf#page=7) is the [expanding fraction](#the-expanding-fraction-and-its-location) $\theta$ bits per site. The [companion study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173) gives the observer the original batch members and hides only their order within each batch.

### A hidden anchor across resets

[What survives a reset with a hidden anchor?][reset] ([PR #121][pr121]) considers triples of proper colorings linked by a hidden vertex. Every two entire draws are independent. The probabilities of three single-vertex readings determine whether two vertices agree in every coloring. With one shared anchor, even adaptive experiments cannot distinguish two populations with identical pair tables. See the [experiment and proof guide][resetGuide].

### Preprints in pull requests

These four manuscripts were open on 1 January 2027. The last column links to the versions available on that date. Follow the [pull requests](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pulls) for subsequent changes.

| Manuscript | Question | Revision |
| --- | --- | --- |
| [#173](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173) · When is data influence identifiable? | Did one example help or hurt? The batch members and original updates are known. Only the order within each batch is missing. | [Paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a01b1781cc746a4477a15ae530973d94900dfa15/papers/opposite-influence/paper.pdf) |
| [#175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/175) · Recursive timing | Can a rhythm reproduce a grouping first supplied to a parser? The abstract model assumes exact interval labels. | [Paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d6d84a36443cdc82f43de6f3eadabac8c880a272/papers/recursive-timing/paper.pdf) |
| [#171](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/171) · Small circuits and costly rejections | Does circuit size bound the cost of certifying rejections when the circuit must answer on every word? | [Paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01f426011a8c2c29cc8be5395879012ae11d2359/papers/all-words/paper.pdf) |
| [#85][pr85] · Authenticating a history | Which parts of a learning history can a verifier check? | [Paper][auth] · [Guide][authGuide] |

[pr85]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/85
[pr97]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/97
[pr100]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/100
[pr103]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/103
[pr107]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/107
[pr109]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/109
[pr110]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/110
[pr111]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/111
[pr112]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/112
[pr113]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/113
[pr115]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/115
[pr116]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/116
[pr117]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/117
[pr118]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/118
[pr119]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/119
[pr120]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/120
[pr121]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/121
[pr123]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/123
[pr124]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/124
[pr125]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/125
[pr126]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/126
[pr127]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/127
[pr129]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/129
[pr130]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/130
[pr132]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/132
[pr133]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/133
[pr136]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/136
[pr137]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/137
[pr138]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/138
[pr139]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/139
[pr140]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/140
[pr142]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/142
[pr143]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/143
[pr144]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/144
[pr145]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/145
[pr146]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/146
[pr147]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/147
[pr148]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/148
[segNotes]: papers/randomized-boolean-branching-programs/disjoint-segments/README.md
[segPDF]: papers/randomized-boolean-branching-programs/disjoint-segments/main.pdf
[runsPDF]: papers/randomized-boolean-branching-programs/disjoint-segments/two-reference-runs.pdf
[candidate]: papers/randomized-boolean-branching-programs/candidate-first/README.md
[condense]: papers/randomized-boolean-branching-programs/candidate-first/condense.pdf
[offsets]: papers/randomized-boolean-branching-programs/candidate-first/offsets.pdf
[missing]: papers/randomized-boolean-branching-programs/first-missing-word/any-word.pdf
[walkNotes]: papers/randomized-boolean-branching-programs/first-missing-word/README.md
[walkLean]: learning-manufacture/lean/ExposureWalk.lean
[qzen]: https://zenodo.org/records/25301705
[tell]: https://eccc.weizmann.ac.il/report/2021/120/download/#page=52
[span]: papers/three-coloring-span/span.pdf
[profiles]: papers/local-coloring-profiles/profiles.pdf
[marginals]: papers/uniform-coloring-marginals/marginals.pdf
[shear]: papers/randomized-boolean-branching-programs/candidate-first/shear.pdf
[linear]: papers/randomized-boolean-branching-programs/candidate-first/linear.pdf
[quantLean]: learning-manufacture/lean/QuantTheorem.lean
[leakLean]: learning-manufacture/lean/LeakTheorem.lean
[voteLean]: learning-manufacture/lean/LeakVotersDesign.lean
[shifted]: papers/randomized-boolean-branching-programs/shifted-tables/README.md
[quantified]: papers/preprints/quantified-derandomization.pdf
[consensus]: papers/randomized-boolean-branching-programs/shifted-tables/consensus.pdf
[voters]: papers/randomized-boolean-branching-programs/shifted-tables/voters.pdf
[records]: papers/randomized-boolean-branching-programs/shifted-tables/records.pdf
[capacity]: papers/preprints/local-irreversibility.pdf
[capacity-zenodo]: https://zenodo.org/records/25321004
[capacityTheorem]: papers/preprints/local-irreversibility.pdf#page=5
[capacitySource]: papers/local-arrow-of-time/capacity.tex
[capacityExample]: papers/preprints/local-irreversibility.pdf#page=17
[capacityChecks]: papers/local-arrow-of-time/check_capacity.py
[capacityOutput]: papers/local-arrow-of-time/capacity.txt
[capacityReview]: papers/local-arrow-of-time/priority.md
[bridge]: papers/preprints/hidden-memory-on-graphs.pdf
[bridgeTheorem]: papers/preprints/hidden-memory-on-graphs.pdf#page=5
[bridgeRobust]: papers/preprints/hidden-memory-on-graphs.pdf#page=24
[bridgeRefresh]: papers/preprints/hidden-memory-on-graphs.pdf#page=26
[bridgeExample]: papers/preprints/hidden-memory-on-graphs.pdf#page=27
[bridgePrior]: papers/preprints/hidden-memory-on-graphs.pdf#page=37
[bridgePair]: papers/preprints/hidden-memory-on-graphs.pdf#page=38
[bridgeOpen]: papers/preprints/hidden-memory-on-graphs.pdf#page=41
[bridgeSource]: papers/local-arrow-of-time/bridge.tex
[bridgeCycles]: papers/preprints/hidden-memory-on-graphs.pdf#page=18
[bridgeDeadlines]: papers/preprints/hidden-memory-on-graphs.pdf#page=6
[bridgeCost]: papers/preprints/hidden-memory-on-graphs.pdf#page=20
[bridgeChecks]: papers/local-arrow-of-time/check_bridge.py
[bridgeOutput]: papers/local-arrow-of-time/bridge.txt
[bridgeReview]: papers/local-arrow-of-time/bridge-literature.md
[training]: papers/training-order-mixing/README.md
[orders]: papers/training-order-mixing/training-orders.pdf
[sampling]: papers/training-order-mixing/sampling.pdf
[reset]: papers/hidden-anchor/reset.pdf
[resetGuide]: papers/hidden-anchor/README.md
[auth]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/5ee6132d6976979fe43ba08f56b4896beefa5cd9/papers/authenticating-history/main.pdf
[authGuide]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/5ee6132d6976979fe43ba08f56b4896beefa5cd9/papers/authenticating-history/README.md

[expPDF]: papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.pdf
[expNotes]: papers/randomized-boolean-branching-programs/arithmetic/exposure/README.md
[expPrior]: papers/randomized-boolean-branching-programs/arithmetic/exposure/priority.pdf
[expLength]: papers/randomized-boolean-branching-programs/arithmetic/exposure/output-length.md
[arithPDF]: papers/randomized-boolean-branching-programs/arithmetic/arithmetic.pdf
[arithNotes]: papers/randomized-boolean-branching-programs/arithmetic/README.md
[pr94]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94
[pr101]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/101
[expLean]: papers/randomized-boolean-branching-programs/arithmetic/exposure/README.md#lean-proofs
[arithLean]: papers/randomized-boolean-branching-programs/arithmetic/README.md#lean-proofs
[pr92]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/92
[deletionLean]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Theorem.lean#L56-L68
[rv]: https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf#page=13

## Verification

[Proofs on main](#proofs-on-main) · [Local observations and storage](#lean-coverage-for-local-observations-and-storage) · [Memory probes](#lean-coverage-for-memory-probes) · [Shared randomness](#lean-coverage-for-shared-randomness) · [Communication](#lean-coverage-for-hidden-communication) · [Build and audit](#reproduce-a-build)

A successful run checks the formal statements in the selected revision against their definitions and assumptions. A hypothesis in a theorem statement is distinct from an axiom. Check the theorem’s parameters as well as the axiom audit.

### Proofs on main

- **Six cells and hidden actions.** [#172](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/172) formalizes [Theorem 1](papers/hidden-actions/paper.pdf#page=5) for the nominal six-cell network. [`HiddenAction.theorem1`](learning-manufacture/lean/HiddenActionMain.lean#L105) gives a unique record for each finite continuation after training, unchanged parameters, equal replay times and opposite command winners with a gap greater than $0.12$. [Infinite continuations and adaptive replay](learning-manufacture/lean/HiddenActionStream.lean) extend the result. The firing-bit reader in Theorem 2 and the [imprecise-clock study](papers/repeated-recall/README.md) are outside this proof.
- **Andreev’s problem.** [PR #107][pr107] formalizes [Theorems 1 and 2](papers/andreev/README.md#lean-proofs) of the [Andreev preprint](https://zenodo.org/records/25301664). The proofs cover NP-completeness and parsimonious #P-completeness in the five-stack machine model. They include the prime and character-sum estimates. The separate ETH consequence lies outside these statements.
- **Walk estimates.** [PR #103][pr103] proves [moment and tail bounds][walkLean] under stated analytic hypotheses. The graph estimates, counting and decoding arguments remain in the [research notes][walkNotes].
- **Branching programs and M2.** [PR #92][pr92] formalises the full-input worst-case and expected time bounds, the leading coefficient for bounded time, the average conditional entropy version, the small-correlation estimate and safe deletion for the ternary M2 family. The [theorem map](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) links each statement to its Lean source and lists the assumptions. It also covers [linear-size circuits over both fields](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Existence.lean#L34-L40), [rank at each admissible integer size](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/notes/TwoTreeBound.md#rank-at-every-integer-size) and the [degree-three obstruction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/CubicObstruction.lean).
- **Multiplication.** [PR #110][pr110] proves the matching $\Theta(2^{6n/5})$ bounds on OBDD size. The [theorem map](papers/middle-bit-obdd-six-fifths/README.md#lean-proofs) distinguishes residual counts, total nodes and internal nodes. [PR #98](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/98) covers the [earlier lower bound](papers/middle-bit-obdd/README.md#lean-proofs), level width and one-way communication.
- **Growing degree.** [PR #88](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/88) proves [A](learning-manufacture/lean/GrowingTheoremA.lean), [B](learning-manufacture/lean/GrowingTheoremB.lean) and [C](learning-manufacture/lean/GrowingTheoremC.lean). Some proof steps differ from the manuscript. The [theorem map](learning-manufacture/lean/notes/GrowingDegree.md) records the differences.
- **Boolean quadratic tests.** [PR #76](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/76) proves the Tri-Sum-And threshold for all linear tests and for quadratic tests of arbitrary support with polar rank at most $R(n)$ when $R(n)^{960}\le n$ eventually. [TriSum.high_suffices](learning-manufacture/lean/RankThreshold.lean) isolates the high-rank estimate still needed for unrestricted quadratic tests.
- **Adaptive exposure.** [PR #101][pr101] formalizes [Theorem 13](learning-manufacture/lean/ExposureOptimal.lean), the [projected inverse](learning-manufacture/lean/ExposureWeilOptimal.lean), the [separation between the two observation orders](learning-manufacture/lean/ExposureWeilRates.lean) and [residual bounds](learning-manufacture/lean/ExposureWeilResidual.lean).
- **Arithmetic.** The [inversion](learning-manufacture/lean/ArithWeilInverse.lean) and [quadratic residuosity](learning-manufacture/lean/ArithWeilResidue.lean) results use Lean proofs of the [simple-pole](learning-manufacture/lean/ArithWeilSimplePole.lean) and [mixed](learning-manufacture/lean/ArithWeilMixedBound.lean) estimates. The [exposure][expLean] and [arithmetic][arithLean] guides describe the earlier revision `1c72ff5`, where both estimates were hypotheses.

<a name="proofs-in-pull-requests"></a>

#### Proofs for preprints

- **Quantified derandomization.** [PR #118][pr118] proves the [rare-zero hitting set and Hamming-ball majority bounds][quantLean] from [the paper][quantified]. The Lean statements establish existence and size bounds. Explicit construction and running time remain outside their scope. The negative result uses finite parameters, and the converse for the complexity-class equivalence is formalized through its finite steps.
- **Shifted tables.** [PR #116][pr116] proves [Theorems 1 and 2][leakLean] of [the leakage paper][consensus] for the stated parameter ranges. For Theorem 3, Lean covers the forward direction and the finite converse under named construction hypotheses. The polynomial-time equivalence is outside the formalization. Lean also covers the [set design for voters][voteLean].

#### Lean coverage for local observations and storage

The [local observation papers](papers/local-arrow-of-time/README.md#lean-4-proofs-on-main) and their formal proofs are on `main`. See also [Lean coverage for hidden communication](#lean-coverage-for-hidden-communication).

- **Local inference.** [PR #127][pr127] proves [Theorems 1–3](learning-manufacture/lean/IrrevTheorem.lean) of the [original paper](papers/local-arrow-of-time/arrow.pdf), including the characterization by hyperfiniteness, the indistinguishable systems and the maximum-entropy bound.
- **Hidden irreversibility.** [PR #129][pr129] proves all five equalities in [Theorem 1, equation (7)][capacityTheorem] as [`Irrev.Cap.theorem7`](learning-manufacture/lean/IrrevCapTheorem.lean#L289). These cover time asymmetry, one-step memory, entropy-rate ambiguity, minimax prediction and local codes. The formal proof of the prediction limit covers panel data. The paper also treats a learner with access to all movable-sensor laws.
- **Hidden storage.** [PR #130][pr130] proves the upper bounds for [one deadline](learning-manufacture/lean/IrrevBridgeTheorem.lean#L56) and [several deadlines](learning-manufacture/lean/IrrevBridgeDeadlines.lean#L495). It also gives weaker bounds at fixed error and the [exact maximum time asymmetry](learning-manufacture/lean/IrrevBridgeTheorem.lean#L74). [PR #133][pr133] adds matching constructions at vanishing error. Under uniform stationarity and exact local privacy, Lean gives [Theorem 1](learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L284) and [Theorem 2](learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L190) at vanishing error, plus the [identity with time asymmetry](learning-manufacture/lean/IrrevBridgeAchTheorem.lean#L291). Exact privacy requires independent fair output bits on every set of at most $k$ sites for each input. The relaxation in Theorem 7 and the results on pp. 26–40 of the revised paper, including Theorem 8 and Corollary 10, remain outside these proofs.

#### Lean coverage for memory probes

[PR #168](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/168) adds 38 `MemoryProbe` modules for the [34-page preprint](papers/geometry-and-memory/bridge.pdf). The [proof map](papers/geometry-and-memory/README.md#lean-4-coverage) links the statements and their inputs.

- **Certification.** [Theorem 1 (i) ⇔ (ii)](learning-manufacture/lean/MemoryProbeMain.lean#L48) covers the entropy test and group structure. The [three-colour construction](learning-manufacture/lean/MemoryProbeTwist.lean#L268) shows why the colour threshold matters. The general equivalence with the operational law in (iii) remains a manuscript argument.
- **Stability and the jump.** [Theorem 3](learning-manufacture/lean/MemoryProbeStabilityError.lean#L186-L225) takes operational estimates as hypotheses. [Theorem 4](learning-manufacture/lean/MemoryProbeParityLimit.lean#L117) includes the one-bit jump for odd cycles and the zero result for even cycles in the formal game.

#### Lean coverage for shared randomness

[PR #147][pr147] adds 38 `IrrevShare` modules for the [shared-signal model](learning-manufacture/lean/IrrevShareModel.lean#L72). The [proof map](papers/shared-randomness/README.md#lean-4-coverage) links the statements by budget and prediction order.

- **Theorem 1.** Lean covers sufficient conditions for memory, ambiguity and prediction from panels, plus a necessity result for memory on paths. The time-asymmetry entries, the middle row for entropy order above one, the other necessity claims and the extension to prediction from all movable records remain outside this coverage.
- **Theorem 10 and Proposition 13.** Lean covers the [comparison of paths and isolated sites](learning-manufacture/lean/IrrevShareThm10Main.lean#L169), the [prediction limit for sublinear signal support](learning-manufacture/lean/IrrevShareMomentLimit.lean#L110) and the [three-site example](learning-manufacture/lean/IrrevShareMomentExample.lean#L280). The phase formula in Theorem 2 remains a manuscript result, as does Proposition 12.

#### Lean coverage for hidden communication

[PR #140][pr140] formalizes part of the classical argument in [*What does the graph decide?*](papers/hidden-channel-replacement/README.md#lean-4-proofs).

- **Local panels.** [`panels_row`](learning-manufacture/lean/IrrevReplPanelsRow.lean) gives both one-use transmission and simulation under exact local privacy. The paper allows asymptotic independence in total variation at each fixed panel width.
- **Simultaneous tests.** [Theorem 4](learning-manufacture/lean/IrrevReplTestAsym.lean) uses concentration. [Lemma 2](learning-manufacture/lean/IrrevReplConcSpatial.lean) supplies it when the two-step kernel resets to stationarity. The [block construction](learning-manufacture/lean/IrrevReplBlockTests.lean) instantiates the result.
- **Single reversal.** [Theorem 7](learning-manufacture/lean/IrrevReplSingleTheorem.lean) gives finite detection and localization bounds. Lean proves a [conditional threshold](learning-manufacture/lean/IrrevReplSingleLaw.lean) for Corollary 8 and verifies the hypotheses for [one block family](learning-manufacture/lean/IrrevReplBlockSearch.lean).

The optimization over graph families in Corollary 8, the distributed-pair, movie and quantum rows of Theorem 1 and the general task cost formula (2) remain outside this formalization.

### Additional results

[PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99) also contains restricted lower bounds for FischPoly. A superpolynomial size bound with $m-1$ NOT gates in the unrestricted model remains open.

### Reproduce a build

| Revision | Scope of the build | Project declarations checked |
| --- | --- | ---: |
| [`2bcdfad`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/2bcdfadc0a0458cd126c868fd3e153476f5c053b) | Snapshot of `main` including the quartic and OBDD proofs | [26,221](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49597748911) |
| [`1c72ff5`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1c72ff570cce75a335773c9f4d805744cc4ac485) | Early PR #101 snapshot with character-sum hypotheses | [27,655](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49617848472) |
| [`5ce821b`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/5ce821b25b2d2fb49b1580cba076022b9a311b2e) | PR #101 with both character-sum proofs | [28,792](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49755399533) |
| [`c0f7ffc`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/c0f7ffc686ead1122556d8cdf06cf989f18199e5) | `main` after PR #110, including both six-fifths bounds | [32,585](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49843237405) |
| [`e1cc101`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/e1cc101af9acc60cb2018c808a5c4c6202eab25a) | `main` after #118, including quantified derandomization | [34,233](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49873583797) |
| [`9f10284`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/9f10284976515bb25e824ef97d29b0a2ab9b3f73) | PR #103 test merge with walk estimates | [34,273](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49880195143) |
| [`2c76014`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/2c76014cf2447957d5f2364a876cf09861a198a2) | PR #107 test merge with both Andreev completeness theorems | [39,305](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49880165779) |
| [`381f8a8`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/381f8a8657e4ddbd7cd0d52c4084a17e8355554c) | PR #116 test merge with shifted tables and voters | [36,391](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49880187245) |
| [`41dbf88`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/41dbf88b2a5bd16748cd88b2b595bcf82309ea81) | `main` after #127, including Theorems 1–3 on local inference | [43,135](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50045463063) |
| [`5a317e7`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/5a317e76b7de7598bff96f0c43adc4cea9cd74da) | `main` after #129, including the five limits in equation (7) | [44,470](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50056012525) |
| [`1d6bf4d`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1d6bf4d3c91ff3a4591cd4c060924844150df907) | PR #130 test merge with the uniform storage converses | [45,197](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50058000498) |
| [`1538ac4`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1538ac4ba22dbdfa9cbe15d75313e88f8a2cbed8) | PR #133 test merge with matching storage constructions | [45,795](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50132169975) |
| [`31d6165`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/31d61650396b0317eed6abf6fc4d2b371206b40b) | PR #140 test merge with local panels, simultaneous tests and single-change bounds | [46,964](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50485134704) |
| [`0280ed5`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/0280ed58c2a7b4a2c251b462d21e82508fa1e861) | `main` after #147, including the shared-signal results above | [48,173](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/50666715768) |
| [`6562e70`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/6562e70cb35a038d0a7692d040db133fb84b21ba) | `main` after #168, including the memory probe results above | [49,355](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/52927716696/job/163862734314) |
| [`3051b26`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/3051b263896155dd8526dee52e690980b91a0ac2) | PR #172 test merge with the six-cell proof of Theorem 1 | [50,068](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/52934676545/job/163885757039) |

Each audit reported only `propext`, `Classical.choice` and `Quot.sound`. Counts cover all audited project modules and overlap across builds. The rows for PRs #103, #107, #116, #130, #133, #140 and #172 link to branch commits. The linked runs checked their respective test merges. Earlier audits include [PR #76](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49308151615), [PR #88](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49359067217), [PR #92](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49485754019) and [PR #98](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49560357867).

To check the current checkout, run these commands from the repository root. For a pull request build, the checkout step in the linked run identifies the exact merge commit.

~~~sh
cd learning-manufacture/lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Proof status and assumptions](learning-manufacture/OVERVIEW.md) · [Experiment log](learning-manufacture/RESULTS.md) · [Python repair experiment](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md#6-reproduction)

The [Lean workflow](.github/workflows/lean.yml) copies the package to a short path before building. Lake repeats the absolute source directory for each library in `LEAN_SRC_PATH`. If Linux reports an argument or environment string that is too long, use the following alternative from the repository root. It builds a separate copy of the same package in a fresh temporary directory.

~~~sh
(
  set -e
  build_dir=$(mktemp -d /tmp/kr.XXXXXXXX)
  cp -a learning-manufacture/lean "$build_dir/lean"
  cd "$build_dir/lean"
  lake exe cache get
  lake build
  lake env lean Audit.lean
)
~~~

The [axiom audit](learning-manufacture/lean/Audit.lean) covers the modules listed in the revision being built. Counts in the table are declarations across those modules. A single theorem may use many declarations.

The [proof credits](learning-manufacture/OVERVIEW.md#related-work) include Braun’s Lean code and Attia Ahmed’s formalization of the relevant case of Pang’s degree–size relation.

## Credits

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
