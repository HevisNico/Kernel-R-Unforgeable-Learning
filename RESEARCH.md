# Research guide

**[Manuscripts and proof status](#manuscripts)** · [Open problems](#open-problems) · [Run Lean](#verification)

[Time and space](#time-and-space-for-branching-programs) · [Multiplication](#middle-bit-of-multiplication) · [Adaptive exposure](#adaptive-exposure) · [Training histories](#training-histories) · [Proof complexity](#proof-size) · [Group products](#group-products) · [Pseudorandomness](#parity-and-quadratic-tests) · [Hidden inputs](#hidden-inputs) · [Local decoding](#local-decoding-with-shared-advice)

## Time and space for branching programs

**How much time does it take to predict one bit?** A randomized branching program has $S$ bits of memory and a uniform $N$-bit input. It can choose each address adaptively and revisit any position. Each layer costs one step, even if it reads no bit. The layer index costs no memory. For [one explicit Boolean function](papers/randomized-boolean-branching-programs/main.pdf), success at least $1/2+\epsilon$ for any fixed $0<\epsilon<1/2$ requires

$$
T=\Omega\!\left(N\log_2(N/S)\right),\qquad 1\le S=o(N).
$$

Theorem 1 bounds the worst-case time. Truncating long runs gives the same order for expected time under a width cap. [Lean verifies both statements](#verification). With $\sqrt N$ bits of memory, even 51% accuracy costs $\Omega(N\log N)$ time steps. The function itself is computable in polynomial time.

**How the proof works.** Two input blocks specify a polynomial of degree at most four in the remaining bits. The [construction](papers/randomized-boolean-branching-programs/quartics.tex) controls its correlation with a product of two adaptive decision trees. The [time–space reduction](papers/randomized-boolean-branching-programs/programs.tex) turns a short computation with little memory into pairs of such trees. The proof still works if the program receives the two coefficient blocks for free.

**Arithmetic problems.** The [supplement in PR #94][arithPDF] obtains the same order of lower bound for predicting a nonzero binary linear functional of $x^{-1}$ or $x^{31}$ for uniform $x\in\mathbb F_{2^n}$, and for deciding quadratic residuosity modulo a public prime. See the [proofs and checks][arithNotes] for the input models. The [Lean proofs](#verification) include the character-sum estimates for inversion and residuosity.

**Application to training.** In [M2 safe deletion](papers/randomized-boolean-branching-programs/application.tex), one writer has been removed. Which blocked lesson can also be dropped while keeping a repair possible? In the ternary construction of Corollary 12 the repair is unique. At least one of two fixed overlapping lessons is safe, so choosing uniformly between them succeeds with probability at least $1/2$. A solver may return **any** safe blocked lesson. Beating $1/2$ by a fixed positive amount requires $\Omega(L\log_2(L/S))$ steps for $L$ lessons and $1\le S=o(L)$. One step can reveal a whole lesson's set of ports. [Lean proof][deletionLean]

[Proof notes and finite checks](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic/README.md) · [Lean formalisation](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) · [Comparison with earlier work](papers/randomized-boolean-branching-programs/priority.pdf)

## Middle bit of multiplication

[Earlier paper](papers/middle-bit-obdd/main.pdf) · [Zenodo](https://zenodo.org/records/25235802) · [Lean proofs](papers/middle-bit-obdd/README.md#lean-proofs) · [Finite checks](papers/middle-bit-obdd/README.md#finite-checks) · [Priority review](papers/middle-bit-obdd/priority.pdf)

Multiply two unsigned $n$-bit numbers and return bit $n-1$, numbering from zero. An ordered binary decision diagram (OBDD) can skip variables, but every path respects one common order. For **every** order, some prefix leaves at least $2^{n-6638}$ different functions of the remaining bits. Distinct functions must reach distinct nodes, so the diagram has size $\Omega(2^n)$.

The [formal proof of Theorem 1](papers/middle-bit-obdd/README.md#lean-proofs) counts residual functions first and then transfers the bound to nodes. For a fully levelled diagram the same estimate holds at a single level.

The new [preprint](papers/middle-bit-obdd-six-fifths/main.pdf) ([Zenodo](https://zenodo.org/records/25278471)) proposes an $\Omega(2^{6n/5})$ lower bound for every order. Together with the upper bound of Amano and Maruoka, this would give minimum size $\Theta(2^{6n/5})$. The [integer certificate](papers/middle-bit-obdd-six-fifths/cut.json) covers the finite geometric lemma. The [reduction and analytic estimates](papers/middle-bit-obdd-six-fifths/README.md) remain open for independent review. The Lean proof covers the earlier bound.

## Adaptive exposure

[Paper, pp. 1–20][expPDF] · [Lean proofs](#verification) · [Proofs and finite checks][expNotes] · [Priority review][expPrior] · [PR #94][pr94]

A public function maps a uniform $n$-bit word $X$ to $r$ bits. An observer can read $n-k$ coordinates adaptively and has unlimited computation. It must distinguish $f(X)$ from an independent uniform $r$-bit string. The order of events determines which information the observer can use to choose its next address.

**Read first.** The observer keeps the entire transcript and then sees the candidate. For a fixed advantage cap $0<\varepsilon<1$, the maximum output length is $k+O_\varepsilon(1)$ as $k$ grows. Lemma 4 with $K=n$ gives existence at $r=k-O_\varepsilon(1)$. Conversely, after $n-k$ distinct reads at most $2^k$ outputs remain possible. Testing membership in that set gives advantage at least $1-2^{k-r}$.

Theorem 1 gives two polynomial-time constructions for growing $k\le\lfloor(\log_2 n)/2\rfloor$. One evaluates a polynomial. The other projects the inverse in $\mathbb F_{2^n}$ onto $r$ independent linear coordinates, with $0^{-1}=0$. Taking $k=\lfloor(\log_2\log_2 n)/2\rfloor$ meets the adaptive requirement of [Question 2 of Reshef and Vadhan][rv]. Static reading is a special case, which gives the explicit construction in Question 3. The guarantee averages over exposed values. Section 5 shows how a particular fixing can fail.

**See the candidate first.** The observer can now use the candidate to choose every address. For fixed $0<\varepsilon<1$ and $k,n-k\to\infty$, [Theorem 13, pp. 10–12][expLength] gives the optimum

$$
R_\varepsilon(n,k)=k-\log_2\log_2 k+O_\varepsilon(1).
$$

The upper bound on length applies to every function. After reading a fixed prefix, the observer lists completions consistent with the candidate and looks for identical columns. Random tables give the matching existence bound. The projected inverse attains it up to an additive constant in the range $k\le\frac1{16}\sqrt{n/\lceil\log_2 n\rceil}$.

**Existence and efficient evaluation.** The [Lean proof of Theorem 13](learning-manufacture/lean/ExposureOptimal.lean) establishes the optimal length and its attainment without a bound on evaluation time. The [proof for projected inversion](learning-manufacture/lean/ExposureWeilOptimal.lean) uses the [formalized simple-pole estimate](learning-manufacture/lean/ArithWeilSimplePole.lean).

**Follow-up work.** [Theorem U](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/b4bb459e0f453d6107f441a89bfc5fe16273d111/papers/randomized-boolean-branching-programs/candidate-first/condense.pdf) in [PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/100) gives a uniform polynomial-time construction without advice when $k/n$ stays a fixed positive distance from $1/2$. For fixed error and growing $k$ and $n-k$, the output length is optimal up to an additive constant. Achieving this without advice at $k=\lfloor n/2\rfloor$ against unrestricted observers remains open in that work.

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

1. **Which local rules fool quadratic tests?** [Applebaum’s Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks for all Boolean predicates and output lengths $m(n)$ for which $D_2$ tends to zero in probability. The [finite counting criterion](papers/quadratic-fooling-thresholds/README.md#a-criterion-for-all-predicates) still requires asymptotic estimates. At $m=\lfloor n^2/\log n\rfloor$, [some families are settled](papers/quadratic-fooling-thresholds/README.md#sharp-thresholds), while the [general degree-two classification](papers/quadratic-predicates-subquadratic-lengths/README.md#scope) covers fixed powers.

2. **What is the quadratic threshold for the eleven-bit rule?** For the [rule in the table](#parity-and-quadratic-tests) at $m=\lfloor cn^2\rfloor$, the [known bounds](papers/parity-threshold-quadratic-relations/README.md#scope-of-the-dichotomy) give $D_2\to0$ at $c=0.230371$ and $D_2\to1/2$ at $c=0.282630$. What happens between them, for instance at $c=1/4$?

3. **Can Tri-Sum-And fool tests of growing degree at superlinear lengths?** [Theorem A](papers/local-generators-growing-degree/README.md) gives the bound $\exp(-n^\gamma)$ at $m=2n$. Does the same bound hold with high probability at $m=\lfloor n^{1+\delta}\rfloor$ for some $\delta,\eta,\gamma>0$, uniformly over tests of degree at most $n^\eta$ and all fixings of one seed bit?

4. **Can shared advice recover almost the whole seed?** [Lemma C in HOST-MAP, §8](learning-manufacture/last-gate/HOST-MAP.md#8-open) asks whether, for some fixed $\alpha>0$ and sufficiently large $C$, one can rule out reliable recovery of almost all seed coordinates from $n^\alpha$ local output reads per coordinate and $n/(C\log\log n)$ shared bits. The bits may be arbitrary functions of the full output. The [structured tests above](#local-decoding-with-shared-advice) cover only some such functions.

5. **How hard is image membership for unrestricted circuits?** Is there a family of $A_5$ hosts for which deciding whether a given output has a preimage requires Boolean circuits of superpolynomial size? The [reduction for designed hosts](learning-manufacture/OVERVIEW.md#why-the-unrestricted-question-stays-open) makes this question equivalent to asking whether $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.

6. **How sharp is the time–space bound?** For the explicit Boolean function with parameter $c\ge4$, [Theorem 1](papers/randomized-boolean-branching-programs/main.pdf) gives a worst-case lower bound of $((1-2/c)/8-o(1))N\log_2(N/S)$. Can the [leading constant](papers/randomized-boolean-branching-programs/verification.tex) be improved?

## Manuscripts

Each title links to the manuscript’s overview and reproduction instructions. The last column identifies the scope of each [Lean proof](#verification). **Paper** means the argument is in the manuscript. Finite checks cover examples or specific steps.

| Manuscript | Main result | Verification |
| --- | --- | --- |
| [The NP-completeness of Andreev’s problem](papers/andreev/README.md) · [PDF](papers/andreev/Andreev.pdf) | NP-complete with exactly $(p+3)/4$ allowed values per row over prime fields. Counting is #P-complete. | **Paper** · [Finite checks](papers/andreev/check_andreev.py) · [PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99) |
| [Randomized Boolean branching programs](papers/randomized-boolean-branching-programs/README.md) · [PDF](papers/randomized-boolean-branching-programs/main.pdf) | $\Omega(N\log(N/S))$ time for one explicit Boolean function | [Lean, including the ternary M2 application](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) |
| [Middle bit of multiplication](papers/middle-bit-obdd/README.md) · [PDF](papers/middle-bit-obdd/main.pdf) | $\Omega(2^n)$ nodes for every OBDD order on two $n$-bit factors | [Lean, Theorem 1 and Corollary 7](papers/middle-bit-obdd/README.md#lean-proofs) |
| [Optimal OBDD size](papers/middle-bit-obdd-six-fifths/README.md) · [PDF](papers/middle-bit-obdd-six-fifths/main.pdf) | $\Theta(2^{6n/5})$ nodes for the best variable order | **Paper** with an [integer certificate for the cut lemma](papers/middle-bit-obdd-six-fifths/cut.json) |
| [Adaptive exposure][expNotes] · [PDF][expPDF] | Optimal output length when the candidate comes first | [Lean, Theorem 13 (existence and converse)](learning-manufacture/lean/ExposureOptimal.lean) |
| [Arithmetic supplement][arithNotes] · [PDF][arithPDF] | Prediction of inverse bits, powers and quadratic residuosity | [Lean, including both character-sum estimates](#verification) |
| [Parity decision trees](papers/randomized-boolean-branching-programs/parity-trees/README.md) · [PDF](papers/randomized-boolean-branching-programs/parity-trees/main.pdf) | One generator for parity decision trees and circuits with up to $2.49n$ two-input Boolean gates | **Paper** and finite checks |
| [Local generators of growing degree](papers/local-generators-growing-degree/README.md) · [PDF](papers/local-generators-growing-degree/main.pdf) | Polynomial tests after fixing one seed coordinate | [Lean, Theorems A–C](learning-manufacture/lean/notes/GrowingDegree.md) |
| [One-bit prediction](papers/one-bit-prediction/README.md) · [PDF](papers/one-bit-prediction/main.pdf) | Proposed $n^{4/3}$ transition for a freely chosen target in Tri-Sum-And | [Draft for review](papers/one-bit-prediction/README.md#scope-and-dependencies) |
| [Image membership](papers/image-hardness/README.md) · [PDF](papers/image-hardness/main.pdf) | Modular circuit lower bounds and $\mathrm{NC}^1$-hardness on regular hosts | Lean for local lemmas and gadgets |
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

A successful run checks the formal statements in the selected revision against their definitions and assumptions. A hypothesis in a theorem statement is distinct from an axiom. Check the theorem’s parameters as well as the axiom audit.

### Proofs on main

- **Branching programs and M2.** [PR #92][pr92] formalises the full-input worst-case and expected time bounds, the leading coefficient for bounded time, the average conditional entropy version, the small-correlation estimate and safe deletion for the ternary M2 family. The [theorem map](papers/randomized-boolean-branching-programs/README.md#lean-formalisation) links each statement to its Lean source and lists the assumptions. It also covers [linear-size circuits over both fields](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Existence.lean#L34-L40), [rank at each admissible integer size](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/notes/TwoTreeBound.md#rank-at-every-integer-size) and the [degree-three obstruction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/CubicObstruction.lean).
- **Multiplication.** [PR #98](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/98) proves the earlier $\Omega(2^n)$ middle-bit lower bound for every fixed order. The [theorem map](papers/middle-bit-obdd/README.md#lean-proofs) covers the order, the product bit, residual functions, total size, level width and one-way communication.
- **Growing degree.** [PR #88](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/88) proves [A](learning-manufacture/lean/GrowingTheoremA.lean), [B](learning-manufacture/lean/GrowingTheoremB.lean) and [C](learning-manufacture/lean/GrowingTheoremC.lean). Some proof steps differ from the manuscript. The [theorem map](learning-manufacture/lean/notes/GrowingDegree.md) records the differences.
- **Boolean quadratic tests.** [PR #76](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/76) proves the Tri-Sum-And threshold for all linear tests and for quadratic tests of arbitrary support with polar rank at most $R(n)$ when $R(n)^{960}\le n$ eventually. [TriSum.high_suffices](learning-manufacture/lean/RankThreshold.lean) isolates the high-rank estimate still needed for unrestricted quadratic tests.
- **Adaptive exposure.** [PR #101][pr101] formalizes [Theorem 13](learning-manufacture/lean/ExposureOptimal.lean), the [projected inverse](learning-manufacture/lean/ExposureWeilOptimal.lean), the [separation between the two observation orders](learning-manufacture/lean/ExposureWeilRates.lean) and [residual bounds](learning-manufacture/lean/ExposureWeilResidual.lean).
- **Arithmetic.** The [inversion](learning-manufacture/lean/ArithWeilInverse.lean) and [quadratic residuosity](learning-manufacture/lean/ArithWeilResidue.lean) results use Lean proofs of the [simple-pole](learning-manufacture/lean/ArithWeilSimplePole.lean) and [mixed](learning-manufacture/lean/ArithWeilMixedBound.lean) estimates. The [exposure][expLean] and [arithmetic][arithLean] guides describe the earlier revision `1c72ff5`, where both estimates were hypotheses.

### Additional results

[PR #99](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/99) contains the [Andreev preprint](https://zenodo.org/records/25278220) and restricted lower bounds for FischPoly. A superpolynomial size bound with $m-1$ NOT gates in the unrestricted model remains open. [PR #103](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/103) formalizes the moment and probability estimates for the walk argument under explicit hypotheses. The walk construction, counting and decoding arguments remain in the manuscript.

### Reproduce a build

| Revision | Scope of this checkout | Project declarations checked |
| --- | --- | ---: |
| [`2bcdfad`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/2bcdfadc0a0458cd126c868fd3e153476f5c053b) | Snapshot of `main` including the quartic and OBDD proofs | [26,221](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49597748911) |
| [`1c72ff5`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/1c72ff570cce75a335773c9f4d805744cc4ac485) | Early PR #101 snapshot with character-sum hypotheses | [27,655](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49617848472) |
| [`5ce821b`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/5ce821b25b2d2fb49b1580cba076022b9a311b2e) | PR #101 with both character-sum proofs | [28,792](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49755399533) |

All three runs reported only `propext`, `Classical.choice` and `Quot.sound`. Counts cover the whole Lean project at each revision. Earlier audits include [PR #76](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49308151615), [PR #88](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49359067217), [PR #92](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49485754019) and [PR #98](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49560357867).

From the root of the repository, run

~~~sh
cd learning-manufacture/lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Proof status and assumptions](learning-manufacture/OVERVIEW.md) · [Experiment log](learning-manufacture/RESULTS.md) · [Python repair experiment](learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md#6-reproduction)

The [Lean workflow](.github/workflows/lean.yml) runs the [axiom audit](learning-manufacture/lean/Audit.lean) on the list of modules in the revision being built.

The [proof credits](learning-manufacture/OVERVIEW.md#related-work) include Braun’s Lean code and Attia Ahmed’s formalization of the relevant case of Pang’s degree–size relation.

## Credits

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
