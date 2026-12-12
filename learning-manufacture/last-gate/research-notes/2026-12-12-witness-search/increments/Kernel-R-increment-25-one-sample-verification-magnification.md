# Kernel-R — increment 25: one-sample witness magnification and exact high-stretch membership

> [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results in [HOST-MAP](../../../HOST-MAP.md) and Lean. The treatment below preserves the supporting derivations and finite experiments. See the [scope table](../README.md) for what carries over.

11 December 2026. **Research note for arbitration. No circuit lower bound for P/poly, and no resolution of NP ⊄ P/poly.** This note changes direction from the increasingly conditional public-inversion constructions of increments 13–24. It revisits the *general-circuit* magnification theorem M1 in [HOST-MAP, merged PR #56, §1.12](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md). A single sample, chosen to separate distant **pairs of image words**, followed by witness search and full verification, gives an additive conditional upper bound instead of the earlier multiplicative bound. This reduces the sufficient general-circuit lower-bound target to superlinear size for arbitrarily high stretch. A further exact-membership version holds for a particular random high-arity host ensemble. Neither theorem proves the required lower bound. No claim of external originality is made.

## 0. Conventions and objective

Fix a finite group G of order q≥2 (in Kernel-R, G=A5 and q=60). A host H has n hidden group letters, m ordered output scopes, and each scope is a word of length at most κ in the n variables. In the main statements these are positive products, as in HOST-MAP; repetitions are allowed unless otherwise indicated. Put

    F_H(z)_j = product of the letters in scope j, in order,
    F_H : G^n → G^m.

The input to a circuit for a fixed H is y∈G^m, encoded by a fixed binary or one-hot representation. Circuit size means number of gates in a fixed complete Boolean basis of fan-in at most two, with free fan-out and constants. The factor q between symbol and bit input lengths is fixed. A size statement about the promise is required on valid encodings; invalid encodings can be rejected at O_G(m) additional cost if a total Boolean predicate is desired. The Hamming distance below counts output symbols.

For fixed 0<ε<1, Gap_ε(H) accepts every y∈Im F_H and rejects every y with d(y,Im F_H)≥εm. Its behavior on intermediate inputs is unrestricted. In particular we are not proving a tolerant gap theorem with a positive YES distance.

The original M1 samples t=O(n) outputs, then ANDs approximately m/n independent sample membership circuits. Under IMG∈SIZE(ℓ^c) it obtains O((m/n+1)ℓ^c), ℓ=O(t(κ log(κt)+q)), and a sufficient lower bound m^(1+γ) at n=m^δ for arbitrarily small δ. We use a different direction: extract a witness from the sample, and *verify* it on all outputs. The assumed circuit exponent below is that of one universal NP language for extension of partial group assignments. This language includes H, its arity and its pins in the input, so its exponent under NP⊆P/poly is independent of the chosen high-stretch family.

## 1. One sample separates all distant image pairs

**Lemma 1 (pair-hitting sample).** For every H and 0<η≤1 there exists an ordered multiset T of at most

    t = ceil((2 n ln q + 1)/η)

output positions, chosen as a function of H alone, such that for all z,w∈G^n,

    F_H(z)|_T = F_H(w)|_T  ⇒  d(F_H(z),F_H(w)) < ηm.          (1)

Proof. Draw t positions independently and uniformly from [m]. For any fixed pair with d≥ηm, the probability of agreement at all selected positions is at most (1−η)^t≤exp(−ηt). There are at most q^(2n) ordered pairs. The union bound is at most e^(-1)<1. Fix any successful sample. If t exceeds m, one may instead use every position. ∎

Unlike the earlier M1 union over NO inputs, this union involves only the q^(2n) pairs of witnesses. It does not involve all q^m public words. No efficient uniform construction of T is needed for a non-uniform circuit statement. The conclusion does not assert that every y whose sampled restrictions are satisfiable is near the image; that is why full verification is essential.

## 2. Additive conditional circuit upper bound

**Theorem 2 (one-sample magnification).** Assume NP⊆P/poly. There is a fixed exponent c≥1 such that, for every H and fixed η=ε/2, Gap_ε(H) has circuits of size

    O_G(n ℓ^c) + O_G(m(κ+1)),
    ℓ = O_G(t κ log(n+1) + n + t),  t=O_(G,ε)(n).         (2)

One may replace the product-evaluation cost in (2) by the size of any known circuit computing the whole F_H from n group letters, plus O_G(m) for comparison and counting. The sample and H are wired into the circuit. The constant and exponent for the universal extension language are fixed before the choice of κ and δ below.

Proof. Fix a sample satisfying (1). Given y, ask for a group assignment satisfying its sampled equations. The universal language

    EXT = {(n, sampled ordered scopes, sampled targets, pins):
             some assignment to n letters satisfies all equations and pins}

is in NP. Encode n in unary (or include n explicit pin slots), scope indices in binary, and each pin by a flag and group value. Verification is polynomial in the encoded instance size; all partial assignments have the same size format. Thus the hypothesis supplies polynomial-size decision circuits for EXT, with one common exponent c. The sample input length is ℓ as in (2). First test consistency. If consistent, successively choose each of the n letters by at most q queries to EXT with the preceding choices pinned. This is the ordinary deterministic search-to-decision reduction and costs O_G(n ℓ^c) gates after unrolling, with the appropriate same-length circuits replicated and with the host and sample wired as constants. The selected values and consistency flag use only O_G(n) additional gates, which can be absorbed in this bound. Set the unused outputs arbitrarily if the sample is inconsistent and reject in that case.

Let w denote the returned assignment. Evaluate F_H(w) and count its mismatches with y. Accept exactly if the sample was consistent and d(F_H(w),y)<ηm. Products over the fixed group cost O_G(κm) gates. Each symbol comparison costs O_G(1). Summing m mismatch bits requires O(m) Boolean gates: pad to a power of two and use a binary tree of ripple adders; at level i there are O(m/2^i) additions on O(i) bits, and the sum of these costs is O(m). Compare the sum with the fixed integer threshold.

If y=F_H(z), every returned sample witness w satisfies (1), so the verifier accepts. If d(y,Im F_H)≥εm, every w fails verification since η<ε. This proves correctness on the promise and (2). There is no assumption of unique witnesses, no planted rigidity, and no extra oracle whose complexity has been omitted. ∎

**Corollary 3 (superlinear target).** Suppose NP⊆P/poly. For every fixed 0<δ<1/(c+1), every family with n≤m^δ and fixed κ (which may depend on δ) has Gap_ε(H) circuits of size O_(G,κ,ε)(m). Indeed

    n ℓ^c = O_(G,κ,ε)(m^(δ(c+1)) (log(m+1))^c) = o(m).

Consequently the following is a sufficient lower-bound target for NP⊄P/poly:

> For some fixed ε>0 and arbitrarily small fixed δ>0, find a family of fixed-arity hosts with n≤m^δ for which Gap_ε(H) has no O(m)-size circuits in the above unrestricted basis.

More explicitly, on each such family, for every constant C there must be infinitely many sizes at which every correct circuit has more than Cm gates. A bound Ω(m log log m), for instance, would suffice. The circuit exponent c of EXT is fixed *before* selecting δ. The argument does not assert the converse. It improves the sufficient exponent requirement of M1 from m^(1+γ) to superlinear size; it does not supply even that weaker lower bound.

## 3. Uniform linear verification constant for arity O(1/δ)

There is a refinement useful when the arity grows as a constant times 1/δ, as envisaged in M1. Fix A>0 and suppose 0<δ≤1/4, n≤m^δ and κ≤A/δ. Set

    r=floor(1/(2δ)).

Precompute, from w, the group product for every ordered tuple of hidden variable indices of length at most r, including the empty word. Use prefix recurrence: the product of a word is its prefix product multiplied by its last letter. For n≥2 the number of such products is at most 2n^r+1=O(sqrt(m)), so the total circuit size for this table is O_G(sqrt(m)). For n=1 directly compute the finitely many powers. Each scope of length at most κ can be split into at most ceil(4A) consecutive chunks of length at most r, because r≥1/(4δ). Its product is obtained from the precomputed entries by a bounded number of fixed group operations. The selection of those entries is wiring determined by H, not a computed lookup on public variables.

Thus there is a constant C_(G,A) in the chosen encoding/basis, independent of δ, such that the verifier, including mismatch counting, has size at most C_(G,A)m+o(m). For example, take any fixed Boolean implementations of a group multiplication, a symbol comparison and ripple addition, and sum their costs using the bound ceil(4A) on chunks. The constant need not be small. For fixed ε, under NP⊆P/poly and sufficiently small fixed δ the full circuit consequently has size

    C_(G,A)m + o(m).                                      (3)

In this arity regime a lower bound (C_(G,A)+γ)m for some γ>0 along families at arbitrarily small δ would already suffice. This is a quantitatively sharper *conditional upper bound*, not an actual linear lower bound of that coefficient. We do not claim that existing gate-elimination arguments achieve the necessary constant.

## 4. An exact-image variant at high stretch

The gap promise can be removed when distinct image words have sufficiently large distance. Here is a deterministic algebraic distance estimate on the complete family of positive ordered scopes, and its probabilistic consequence for a specific high-stretch random ensemble. This ensemble is not the 3-uniform 4-regular host family.

### 4.1. A single-replacement identity in G×G

Let z,w be two assignments. Form pair letters (z_i,w_i)∈G×G and let Δ={(g,g):g∈G} be its diagonal subgroup. Let a be any pair-letter type that occurs, and let B be the set of all occurring types. If

    a^κ∈Δ, and a^p b a^(κ-1-p)∈Δ for every b∈B and 0≤p<κ,

then every product of κ elements of B belongs to Δ.

Proof. Multiplying each one-replacement condition on the right by a^(-κ) shows a^p b a^(-p-1)∈Δ. For arbitrary b_0,...,b_(κ-1)∈B their corresponding products telescope:

    product_(p=0 to κ-1) (a^p b_p a^(-p-1))
       = b_0 b_1 ... b_(κ-1) a^(-κ) ∈ Δ.

Multiply by a^κ∈Δ. ∎

If two assignments give different products on any ordered κ-word, then either the all-a word or one of these single-replacement patterns differs. This is a subgroup argument, not a commutativity assumption.

### 4.2. Minimum distance for random ordered distinct-variable scopes

Fix κ, let n≥2κq², and choose a to be a most frequent pair-letter type, occurring on at least n/q² vertices. Draw a uniformly random ordered κ-tuple of **distinct** indices. If the two assignments differ on some ordered distinct-index scope, the preceding lemma supplies a differing all-a pattern or a differing pattern with one occurrence of another type b and κ−1 occurrences of a. Each such pattern is possible with distinct indices: there are sufficiently many a vertices, and b≠a occurs at least once in the second case.

The all-a event has probability at least (1/(2q²))^κ. The one-replacement event at a specified position has probability at least (1/n)(1/(2q²))^(κ−1), by first drawing the b index and then sampling the other indices without replacement. Thus, for

    σ=(2q²)^(-κ),

the mismatch probability is at least σ/n whenever any ordered distinct-index scope distinguishes z,w.

Draw m scopes independently in this way. For each distinguishable pair the number of mismatches has a binomial law of mean at least σm/n. A multiplicative Chernoff bound gives failure probability at most exp(−σm/(8n)) for having fewer than σm/(2n) mismatches. Union bound over all q^(2n) pairs. If m/n²→∞ (κ and q fixed), the failure probability tends to zero. Therefore with high probability all distinct image words satisfy

    d(F_H(z),F_H(w)) ≥ σ m/(2n).                       (4)

Pairs agreeing on every possible ordered distinct-index scope agree on every sampled scope and are irrelevant to this statement. The result is a distance bound on distinct *image words*, not injectivity on witnesses.

In particular take m of order n^(1/δ) with fixed δ<1/2 and fixed κ>2/δ. The probability of a repeated unordered support among the m samples is at most binom(m,2)/binom(n,κ)=o(1). Hence (4) also holds with high probability in the model conditioned on no repeated unordered support. No small stopping-set assumption or earlier random-regular entropy theorem is used. The constants depend strongly on κ; δ and κ are fixed before n tends to infinity.

### 4.3. Exact membership magnification

For any host with the distance property (4), apply Lemma 1 with η=σ/(2n). There exists a fixed sample of O_(G,κ)(n²) positions such that matching image words on the sample implies that they agree everywhere. Given arbitrary y, extract any sample witness w using EXT as before. Accept exactly when F_H(w)=y, rejecting also when the sample is inconsistent.

If y is an image word, its sample has a witness and all sample witnesses have precisely the same full image as y. If y is not an image word, the final exact comparison rejects every candidate. Thus the procedure decides **exact** image membership, including inputs at distance one from the image. No tolerant gap issue arises. Under NP⊆P/poly its size is

    O_G(n (O_(G,κ)(n² log(n+1)))^c) + O_G(m(κ+1)).        (5)

For sufficiently small fixed δ<1/(2c+1), n≤m^δ makes the first term o(m). The same chunk precomputation of §3 bounds the verification constant uniformly when κ≤A/δ. For instance κ=ceil(3/δ) obeys the required κ>2/δ and κ≤4/δ for small δ. This supplies a second sufficient target:

> For arbitrarily small fixed δ, prove a superlinear unrestricted circuit lower bound for exact image membership on the corresponding high-stretch random ordered simple hosts (on a family of hosts satisfying (4)).

It would suffice to establish such a bound with high probability, since (4) holds with high probability. No such lower bound is established here. Nor is the reverse implication from NP⊄P/poly to hardness of those random hosts established. The exact membership route is a different target from the original constant-stretch regular ternary host. In that original regime n=Θ(m), the exponent saving of (2) or (5) does not follow.

## 5. Executed finite check

[`Kernel-R-increment-25-one-sample-magnification-check.py`](../checks/Kernel-R-increment-25-one-sample-magnification-check.py) uses NumPy and exact A5 permutations. It enumerates all q²=3600 assignments of two group letters on the complete family of 2^12=4096 ordered scopes of length twelve (repetitions allowed). This tiny complete host is not a random high-arity hardness instance; it is only a check of the sample/verification and algebraic identities. The sample witness is found by exhaustive enumeration at this fixed tiny size, **not** by an implemented polynomial-time NP search circuit.

For ε=0.1 and η=0.05, with seed 251225:

| Check | Result |
|---|---:|
| Sample draws (distinct positions) | 348 (339) |
| Sample signature classes | 3254 |
| All pairs within a common signature class checked | 1260 |
| Maximum full-image distance within such a class | 0 |
| YES words accepted | 12/12 |
| Independently verified far-NO words rejected | 12/12 |
| Far-NO words with a satisfiable sample | 12/12 |
| Minimum distance to the image among those far-NO words | 1365 |
| Block product factorization | all evaluations agree |
| All-a plus single-replacement probes | same 3254 classes |

Each far-NO word is constructed by changing floor(m/3) positions outside the sampled positions of a YES word, and its distance to the full image is computed exhaustively. All 12 sample witnesses pass the sampled equations, so the final verification is essential in these controls. The exact data are in [`Kernel-R-increment-25-one-sample-magnification-results.json`](../checks/expected/Kernel-R-increment-25-one-sample-magnification-results.json). This is a reproducible finite illustration of Lemma 1, the necessity of the verifier, and the algebraic identity. The random-host and circuit-size results are paper proofs, not extrapolations from this experiment.

## 6. What this changes — and what it does not

- This result is directed at the original general-circuit target. It replaces the multiplicative upper bound of M1 with an additive search-plus-verification upper bound. Under NP⊆P/poly, sufficiently high stretch forces linear-size circuits for gap membership, and for exact membership on the ensemble in §4. A genuinely superlinear lower bound now suffices, even if it is far weaker than m^(1+γ). With controlled arity, the verification constant can be made independent of δ.
- It does not produce such a lower bound. In particular it would be incorrect to infer one from query complexity, AC⁰[p] bounds, local moment gluing, the paired counting obstruction, or any of the failed iterative solvers. Those results do not constrain all Boolean circuits of linear size, much less every polynomial circuit. The trivial input-dependence lower bound is linear and does not contradict (2), (3) or (5).
- The verifier construction is unconditional if its small sampled search is treated as an unrestricted oracle. Any proposed lower-bound method that ignores the size of that oracle cannot contradict the architecture: even an exponential sample solver still gives the same correct decomposition. This is a precise remaining locality barrier, not a proof of general hardness. The new upper bound uses only finite alphabets and verification, not the non-solvability of A5; a successful lower bound must distinguish the hard families by an additional property.
- This is not a proof that we are quantitatively close to solving NP⊄P/poly. A valid implication from a weaker open lower-bound statement is not proof of the statement. Neither P=NP, P≠NP, nor NP⊄P/poly is established. The proposed lower bounds must be proved for unrestricted circuits with the stated quantifiers. We have not proved them here.

**Status.** Self-contained paper deductions and one completed finite check. The original M1 is used as the point of comparison, not as a hidden hypothesis. No external novelty claim, no new literature search, no independent re-audit of the earlier host estimates, no Lean compilation.
