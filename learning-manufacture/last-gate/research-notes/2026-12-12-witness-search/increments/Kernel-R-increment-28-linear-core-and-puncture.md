# Kernel-R — increment 28: a bounded-degree linear separating core and punctured search-to-decision

11 December 2026. **Research note for arbitration. No circuit separation.** This records the completed improvement to M2 before changing direction at the reviewer's request. A random high-stretch host contains a bounded-degree subhost with O(n) lines that determines its entire image, even after a constant number of vertex stars are omitted. For suitable arities it determines the actual letters outside the omitted vertices. This improves the size of the sampled search problem, not its demonstrated hardness. The next increment addresses the requested degree-four annihilator problem directly.

## 0. Setting

Let G be a fixed finite group, q=|G|, κ≥2 a fixed arity, and b a fixed nonnegative integer (puncture budget). The high-stretch host H consists initially of m=floor(n^a) independent uniform ordered distinct-index κ-tuples, where a>1 and κ>2a. Conditioning on no repeated unordered support costs 1+o(1), as in increments 25–26. Write F_H(z)_j for the ordered product on line j, and N_H(S) for all lines meeting S. Let U_κ be the set of all ordered distinct-index κ-tuples. Constants in this note may depend on q,κ,b; all are fixed before n grows. The statement concerns the high-stretch ensemble, not the original 4-regular ternary law.

## 1. A universal separating sample with punctures

**Theorem 1.** With high probability H has a subhost T with at most C n lines and maximum vertex degree at most D, for constants C,D, such that simultaneously for every S⊆[n] with |S|≤b and every z,w∈G^n,

    F_(T\N_T(S))(z) = F_(T\N_T(S))(w)
       => f_s(z)=f_s(w) for every s∈U_κ avoiding S.       (1)

In particular, for S=∅, the sample T separates all distinct image words of H. If κ is relatively prime to the exponent of G, equality in (1)'s hypothesis implies z_v=w_v for every v outside S. The sample can be chosen by a polynomial-time randomized selection from H; the proof does not give a feasible-size numerical constant or a direct certificate of the universal property for a given finite sample.

### 1.1. Frequent pair types and the safe coset

Use pair letters in G² and the diagonal subgroup Δ={(g,g):g∈G}. Fix a pair z,w. For a threshold τ>0 call a pair type frequent if it occurs at least τ n times. Suppose every ordered κ-word of frequent types has product in Δ. Choose a frequent type A=(g,h) (τ<1/q² ensures existence). Then A^κ∈Δ. Define

    K_A = {B∈G² : A^p B A^(-p-1)∈Δ for all 0≤p<κ}.

Every frequent type belongs to K_A, by taking a word with all A's except a single B at position p and multiplying by A^(-κ). The safe set has a coset description: B belongs to K_A exactly when B=(v g,v h) with

    v ∈ intersection_(0≤p<κ) C_G(h^(-p) g^p).

Indeed the p=0 condition gives B=(v g,v h), and the other conditions become g^p v g^(-p)=h^p v h^(-p). The intersection is a subgroup. For arbitrary B_0,...,B_(κ-1), the transformed factors telescope:

    product_p (A^p B_p A^(-p-1)) = (product_p B_p) A^(-κ).

Thus any scope containing only safe types has product in Δ. More strongly, if all but the p-th type are safe and the p-th type fails its p-th safe condition, the scope product is not in Δ: all the other transformed factors and A^κ belong to the subgroup Δ. This is the key single-exception detection fact. If gcd(κ,exp(G))=1, A^κ∈Δ implies g=h by the inverse power map; then K_A=Δ.

### 1.2. Two sparse layers: frequent-pattern detection and rooted isolation

We construct T as the union of a dense-enough linear sample and a bounded number of rooted probes per vertex and per slot. The selection from independent host pools is detailed below. Throughout selection maintain a load counter: count every occurrence in the first layer and every *nonroot* occurrence in the second layer. Reject candidate scopes whose counted occurrences would use a vertex of load already equal to L. The total load is at most (κ A_0+κ(κ−1)d)n if the first layer has A_0 n lines and the second d lines at each of κn root/position pairs. By choosing the fixed integer L sufficiently large after A_0,d, the fraction of vertices at load L is always at most min(τ/4,1/(8κ)). The full degree, including root occurrences, is at most L+κd.

First prove the desired rooted property for the second layer. For each vertex v and slot p, choose d scopes with v at p and their other κ−1 indices uniform distinct among the eligible nonsaturated indices different from v. For every disjoint R,S with 1≤|R|≤δ n and |S|≤b, we want some v∈R such that, for *every* p, at least one of its d probes at p avoids (R\{v})∪S. Conditional on the entire previous history, the probability a probe hits any prescribed W not containing its root is at most 2κ |W|/n for all sufficiently large n, by the load bound and the union bound on its slots. A failure for R,S requires a choice p_v for every v∈R for which all d|R| specified probes hit (R\{v})∪S. Conditional probabilities multiply as upper bounds, even though the load is adaptive. If r=|R|, the union bound is at most

    sum_(1≤r≤δn) (b+1)n^b binom(n,r) κ^r (2κ(r+b)/n)^(dr)
    ≤ (b+1)n^b sum_(1≤r≤δn) [ C_0 (r/n)^(d−1) ]^r,

where C_0=e κ[2κ(1+b)]^d. Choose d>2b+3 and then choose a fixed δ>0 sufficiently small that C_0 δ^(d−1)≤1/4. For r≤sqrt(n), the sum is O(n^{-(d−1)/2}); for r>sqrt(n) the geometric tail is exp(−Ω(sqrt(n))). After multiplication by n^b both vanish. This proof works conditionally on any first-layer history satisfying the cap, and is simultaneous over all masks, including masks chosen with knowledge of the hidden letters.

Choose τ=δ/(2q²). Now choose A_0 large enough for the first layer. Sample A_0 n accepted scopes, uniform on ordered distinct tuples of currently nonsaturated vertices. For any fixed pair z,w with a distinguishing κ-word of frequent types, each accepted scope realizes that particular ordered type pattern with conditional probability at least θ=(τ/2)^κ for sufficiently large n: at most τn/4 indices of any type have become saturated, and at most κ−1 more are unavailable due to distinctness. This holds regardless of prior draws. The number of distinguishing scopes stochastically dominates Bin(A_0 n,θ), using sequential conditional lower bounds. For fixed b,L the probability of at most bL hits is at most exp(−θ A_0 n/8) for sufficiently large n. Choose A_0 with θ A_0/8>2 ln q+1, and then choose L to meet the load bound above. Union over q^(2n) ordered pairs. With high probability every such distinguishing pair has more than bL mismatches on the first layer, so at least one mismatch survives deletion of all lines incident to any |S|≤b (the first layer alone has maximum degree ≤L). No union over S is needed at this step. Thus agreement on the punctured first layer forces the hypothesis of §1.1 for all frequent types.

### 1.3. Selection from the original random host

For clarity, the conditional distributions in the preceding proof can be implemented with disjoint pools of iid host scopes. For the first layer, expose an iid list and reject saturated scopes; given the past, the accepted draw has exactly the uniform distribution on eligible ordered tuples. Acceptance probability stays ≥1/2, by the bound on saturated vertices and the fixed number κ of slots. A pool of O(n log n) independent scopes therefore suffices with probability 1−o(1). For the second layer, give each fresh iid scope an independent uniform slot p, and bucket it by (v,p) where v is its index at p. All κn buckets have probability 1/(κn). With a sufficiently large constant in an O(n log n) pool, every bucket has Ω(log n) entries with probability 1−o(1) by binomial tails and a union bound. Conditional on bucket labels, the tuples in each bucket are independent uniform with the specified root slot, and independent across buckets. Process the buckets in fixed order, rejecting any candidate whose nonroot indices are saturated; the conditional acceptance probability is again at least 1/2. The probability of failing to find d acceptable candidates in any bucket is o(1), by choosing the pool constant large enough and union bounding. Equivalently analyze infinite independent bucket lists and bound the probability their required initial finite segments are unavailable. This justifies the conditional draws used in §1.2. Both pools fit inside m=n^a, a>1, for large n; unused host scopes are irrelevant. Selection is polynomial time in n+m. Conditioning the whole H on simplicity preserves the high-probability event since κ>2a. The selected degree cap and size are deterministic properties of any completed selection.

### 1.4. Finish the proof of Theorem 1

Assume agreement on the punctured T. By the first layer, §1.1 applies. Let R be the vertices outside S whose pair type is unsafe. Since every frequent type is safe, |R|≤q²τ n≤δn/2. If R is nonempty, use the rooted property to choose v∈R with isolating probes at every position. Select a position p for which v's type fails its safe condition. Its isolating probe avoids S, has all other types safe, and has unequal two products by the telescoping subgroup argument. This contradicts agreement. Thus every pair type outside S is safe, proving (1). In the coprime-arity case safe means diagonal, proving equality of the letters off S. ∎

## 2. Exact star reading on the sample

**Corollary 2.** For G=A5, gcd(κ,30)=1 and b≥1, the subhost T of Theorem 1 has a deterministic exact search-to-decision reduction using O(n) queries to its *own image-membership* predicate, with a constant depending on its bounded maximum degree. This holds on every image word, not just a typical planted witness.

First check membership and reject an inconsistent word. For a vertex v, choose h of order 3, then order 5. There are sampled lines with v in both the first and last slots because of the rooted layer. Modify the targets at its star as follows: multiply by h on the left when v is first; multiply on the right by a guessed k when v is last; multiply on the left by an independently guessed g_j for each internal occurrence. Enumerate all such guesses and test image membership of the modified word. The honest mutation z_v↦h z_v gives an accepted query. Any accepted query has a witness w agreeing with z outside v, by the puncture property for S={v}. A first-slot line forces w_v=h z_v, and a last-slot line then forces k=z_v^(-1) h z_v. Hence all accepted guesses give the correct conjugate. The two chosen h have centralizers of coprime orders 3 and 5, so their two conjugates identify z_v uniquely by finite enumeration. The bounded degree ensures a constant number of candidate queries per v. Read all letters, verify the original word, and return the witness. The proof does not assume the hidden word is supplied to the algorithm. ∎

## 3. M2 consequences and scope

Theorem 1 replaces the O(n²) separating sample in the exact high-stretch variant of increment 25 by a bounded-degree O(n) sample. Under NP⊆P/poly, the universal EXT language of increment 25 supplies a witness-search circuit of size O_G(n S_EXT(ℓ)) with ℓ=O_(G,κ,b)(n log(n+1)), by the same n-step search-to-decision reduction. For any fixed κ this is o(m) for sufficiently large fixed a, with the exponent of EXT fixed before a. Full verification gives exact membership on H for all targets, because matching T on a YES word forces the same full image. If κ≤3(a−1), the three-chunk precomputation of increment 26 keeps the native verification cost 4m+o(m). For κ=3(a−1) the coprimality condition fails, but Theorem 1 still gives image separation, which is enough for M2.

For arbitrarily large fixed integers a one may instead choose an integer κ coprime to 30 with 2a<κ≤3(a−1) (the maximum gap between integers coprime to 30 is bounded). Corollary 2 then gives the same kind of search core using the universal image-membership language IMG rather than extension queries with pins, at query length O(n log n). This is an exact transfer from a sparse subhost to the full high-stretch image. A lower bound above 4m+o(m) in that family would force decision circuits on the sample-query length to have size Ω(n^(a−1)) = ℓ^(a−1−o(1)) along the corresponding lengths. The upper bound and its contrapositive do not establish this lower bound. The general-group theorem also works for abelian groups; it is not itself a nonsolvability-specific obstruction. The constants for degree, sample length and asymptotic thresholds are enormous. The reviewer correctly redirects attention away from further calibration of this upper-bound route.

## 4. Executed finite controls and caveats

[`Kernel-R-increment-28-linear-core-check.py`](../checks/Kernel-R-increment-28-linear-core-check.py) (Python 3, NumPy) and its actual JSON output check:

- Twelve complete-word controls on two letters, for A5 and C60, arities 3,4,5,6,7,11, enumerating all 3600 assignments in each case. The all-anchor/single-replacement probes distinguish exactly the same classes as the full word list. For A5 at arities 7 and 11 all 3600 assignments are distinguished.
- 10,368,000 pair-type membership comparisons verifying the safe-coset formula for every admissible anchor and all six arities; every computed centralizer intersection is checked to be a subgroup. For the coprime arities the safe set is precisely the diagonal.
- The two conjugates identify all 60 A5 letters; 216,000 prefix/suffix cases are checked for the star-reading identities.
- Three constructed sparse samples, n=40,80,160, κ=7, with 8n first-layer and 42n rooted lines, maximum degree 367. The sample-generation parameters are illustrative, not the theoretical constants. The samples are generated from independent pools directly, not extracted from a finite simple H with a certified universal property. At n=40 and 80 all 288,060 choices with a defect set of size one or two and a disjoint puncture of size zero or one pass the rooted isolation condition. Each sample has 192 one-defect comparisons (allowing a changed punctured vertex), and 24 comparisons of two independent random words after puncturing one vertex; all pairs differing outside the puncture are distinguished.

These checks do not certify injectivity on every assignment on the large tested samples; Theorem 1 is an asymptotic paper proof. No Lean compilation, independent arbitration, literature novelty claim. The work here is recorded as an improvement of the conditional reduction, not a proof of NP⊄P/poly. We proceed instead to the requested AI_p(4) problem.
