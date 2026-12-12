# 08 — Choosing the prefix after circuit inspection: a rounded-sum obstruction

**Source:** `Kernel-R-choix-du-prefixe(1).md`, §§1–7. Proposed asymptotic theorem; the [finite program](../checks/check_rounded_prefix_observations.py) is included separately. The conclusion is conditional at the M2 size ceiling. It is not an unconditional counterexample to every possible circuit-extraction theorem.

## 1. Quantifiers and result

For G=A5, let m=n^a, k=3(a−1), 100≤a≤C0 log n. Fix t≤m^(1/100) before the iid host draw. A reader sees the full circuit and H, then chooses **any** C⊆[m], |C|≤t, before the witness is drawn. An observation evaluates a chosen wire at the actual prefix x=F_C(z), with a fixed constant completion on the other positions, or reads a raw x-coordinate. Different observations may use different constant completions. For a given target the reader chooses at most 2floor(n^(1/8))+2 observations together in advance, then applies arbitrary processing to their values. The reader has no other access to x. The result is not a guarantee against arbitrary adaptive or computed completions.

With high probability the source constructs one exact membership circuit D for the unchanged H with

$$
 |D|\le4m+O_G(m/n+n^9t^4)+(n+1)S_{\mathrm{arr}},
$$

where S_arr is the maximum search cost of inverting the rounded-sum map for one of n+1 offsets (defined below). For this D, regardless of S_arr, every such reader, for every j outside C and nonconstant bit f of its product, has success at most max_b |f^(−1)(b)|/q+o(1); for each hidden ratio z_i z_u^(−1), i≠u, at most 1/q+o(1). The errors are uniform in all choices, not merely for a reader fixed before H.

## 2. Host events

Reserve n disjoint blocks of L=n⁴t² public lines; their union U has n⁵t² positions. Distinct attainable full product maps disagree on ≥1/(4n) of possible scopes by the phase argument (Note 01). Independent sampling plus a union over q^{2n} witness pairs makes each block have pairwise image distance ≥L/(8n)>t. Thus at fixed complement of any ≤t free positions, there is at most one valid U-word.

Let T=floor(n^0.9), J0=floor(n^0.2). The host also has the property that any ≤T public lines of which ≤J0 lie outside U are jointly uniform even after fixing two hidden letters. A sufficient condition is that every nonempty such subfamily has ≥3 private indices. Then peel a line using a private index not among the two fixed letters. If an s-subfamily has ≤2 private indices, its union has u≤floor(ks/2)+1 variables, giving

$$
 {n\choose u}(u/n)^{ks}\le e^2n(eks/(2n))^{ks/2}.
$$

For s≤n^(1/4) union over at most m^s sets; for larger s≤T use 2^s|U|^s m^{J0}. The respective exponents per line in base n (ignoring the leading n factor) are a−3k/8+o(k) and 5+a/50−k/20+aJ0/s+o(k), both negative with margin for a≥100. This is the simultaneous host event needed for observation comparison.

## 3. A separated rounded-sum encoding stable on slices

Choose independent random balanced bit tables χ_ℓ:G→{0,1} on U and sums s_b(y)=Σ_{ℓ∈U_b}χ_ℓ(y_ℓ). One can fix these tables so every distinguishable pair of witnesses differs in at least one block sum by ≥W=4t(n+1). On a differing coordinate the bit difference is nonzero with probability q/[2(q−1)] and then has fair sign. There are ≥L/(8n) such coordinates per block. The maximal atom of a sum of r fair signs is O(1/sqrt r). Consequently the probability of a block-sum difference smaller than W is O(W sqrt(n/L))+exp(−Ω(L/n))=O(n^(−1/2)). Independence of the n blocks and a union over q^{2n} pairs works.

For r=0,…,n define c_r(s)=floor((s+4tr)/W) and residual d_r(s)=(s+4tr) mod W. A block is safe if t≤d_r(s)<W−t. Let g_r be the conjunction of all n safe flags.

- Each fixed offset's vector of rounded quotients determines every public product on the image (a ≥W sum separation prevents coincident quotients).
- Every sum forbids at most one offset, since residues are spaced by 4t and the forbidden zone has length 2t. Hence some offset is active on every input.
- On a slice with ≤t free positions, any block sum varies by at most t. For a fixed offset, all active assignments in that slice give the same quotient in that block. Each block safety flag on the slice is constant or a threshold.

Thus multiplying **every input bit** of the offset's inverse by g_r makes its entire input vector take at most two constant values on every slice: a fixed active code and the zero inactive code. Every internal inverse wire is therefore a function of the single flag g_r on that slice, no matter how complicated its actual calculation.

## 4. Construct the exact circuit without exposing its inversion

Compute all partial unary sum thresholds A_{i,j}=[sum of first i bits≥j] by

$$
 A_{i,j}=A_{i-1,j}\lor(b_i\land A_{i-1,j-1}).
$$

This costs O(nL²)=O(n⁹t⁴) and avoids exposing arbitrary binary carry wires. Build quotient bits and safe intervals as unions of elementary intervals using threshold tests. On an interval of length t each partial union is constant or a threshold. Build safety conjunctions separately for each offset; each internal flag is a conjunction of at most n thresholds on disjoint blocks.

For each offset feed the masked rounded input to its inverse, yielding w_r. Compare F_U(w_r) to y_U and set e_r=g_r AND [F_U(w_r)=y_U]. On a slice the distance property implies at most one possible valid U-word, with missing-position equality event A (or A=0 if none). Each e_r is either zero or A. Mask each candidate by e_r before selecting a passing witness. All these masked wires and the subsequent shared prediction wires are functions of A on the slice. Verify the remaining lines, include the passing-branch flag, and accept iff all checks pass. On valid input an active branch gives a correct U-word and U determines all other products. On invalid input any acceptance would produce a full witness, impossible.

The inner branch comparisons have values determined by g_r and at most two equality tests to fixed public motifs. Every observable wire is consequently a function of a bounded number of raw coordinates, fixed-motif equality tests, single thresholds of sums in U (possibly partial sums), and conjunctions of ≤n thresholds on disjoint blocks. Different observations may have arbitrarily overlapping supports. Verification cost on U is O(n|U|k), absorbed by O(n⁹t⁴). Outside U use the usual three-chunk M2 verifier at cost 4m+O(m/n). This proves the claimed total size expression.

## 5. The main analytic comparison lemma

Suppose a law ν on fair bits is T/2-wise uniform with T=floor(n^0.9), and π is the independent product law. Consider p=O(n^0.125) fixed tests, each a conjunction of at most n threshold conditions on mutually disjoint sets of bits within that test (different tests may overlap freely). The source proposes that the joint response distribution has total variation o(1) between ν and π, uniformly over thresholds and the number of underlying bits.

The proof is more than an individual-threshold approximation: it needs control of an arbitrary function of the p observations without a factor 2^p.

### Step A: relative threshold approximation

For a condition's failure written as S>τ, with τ a half-integer and ℓ fair bits, let X=(S−ℓ/2)/sqrt ℓ, θ=(τ−ℓ/2)/sqrt ℓ, α=Pr_π[X>θ]. Put η=n^(−0.14), M=n^0.45, d1=ceil(n^0.60). The binomial point-mass comparison in §5.1 gives

$$
 \Pr_\pi[|X-\theta|\le2\eta]\le O(\eta\sqrt{\log n})\alpha+n^{-50}.
$$

If the band is smaller than the lattice gap it has no point; in the central regime successive binomial masses are comparable on a sqrt(ℓ/log n) window; outside it Hoeffding controls the tail. The relative factor α matters for many rare failures.

Construct a degree≤d1 polynomial P approximating the failure indicator to n^(−60) away from the band, bounded between 0 and 1 on [−M,M] and globally nonnegative. Use the Fejér convolution of a step function at X=M cos v, with degree O(M/η) and constant error outside the band, then polynomial majority amplification of O(log n) degree and square to ensure nonnegativity. Construct a similar band majorant. Chebyshev growth outside [−M,M] plus the subgaussian tail gives E_π[|P|^r 1_{|X|>M}]≤exp(−cM²) for r=O(n^0.275), since rd1=o(M²). Under ν, matching a large even moment controls escape probability and the matching expectation of the band majorant bounds its band probability by the same relative term plus O(n^(−50)). No independence within ν beyond moment matching is assumed.

### Step B: compress each conjunction

Keep conditions until total failure probabilities reach 20 log n, or keep all if smaller. A truncated conjunction that dropped any conditions has π-success ≤n^(−20), since its kept failure tests concern disjoint bit sets. Let S_* be the sum of the kept nonnegative failure polynomials. By independence within each test under π, exponential moment estimates for the bounded terms, and the outside-interval tail, ||S_*||_r=O(log n+r). Even moments up to rd1≤T/2 transfer to ν.

Put K=n^0.29, d2=ceil(n^0.15), and

$$
 Q(x)=\frac{\mathcal T_{d_2}((K+1/2-2x)/(K-1/2))}{\mathcal T_{d_2}((K+1/2)/(K-1/2))}.
$$

On [0,K], −ξ≤Q≤1 with ξ=O(exp(−c d2/sqrt K)); on [1/2,K], |Q|≤ξ. Near zero Q≈1; outside K it grows at most (8x/K)^d2. Thus Y_i=Q(S_{*,i}) approximates its shortened conjunction on the good event.

### Step C: compare arbitrary joint processing

For any F:{0,1}^p→[0,1], let F̃ be its multilinear interpolation. Then deg F̃(Y)≤p d1 d2=O(n^0.875)<T/2, so the two expectations coincide. The union of uncertainty bands and tails has probability O(pη sqrt(log n)(1+log n))+o(1)=o(1). With r=2p d2=O(n^0.275), the moment bound also makes max S_{*,i}>K negligible. On the good event telescope replacements of Y_i by the true bits: the error is bounded using ∏(|Y_i|+|1−Y_i|)≤(1+2ξ)^p, not 2^p. On the bad event Hölder bounds the second moment of F̃(Y) by O(1), from the same r-th moment, and Cauchy–Schwarz gives o(1) expectation. The truncated-test false positives remain negligible under ν by this comparison. This yields total variation for the original joint responses.

Critical exponent margins: 0.125+0.60+0.15=0.875<0.90; 0.125+0.15=0.275<0.29; 0.15−0.29/2=0.005>0; 0.125<0.14. These checks are arithmetic consistency, not a replacement for the analytic proof. The [proof details](proof-details.md) expand the tail and interpolation estimates from §5 of the original paper.

## 6. Apply comparison to target recovery

Condition on a target product outside C, or on two hidden letters for a target ratio. Long motif equalities on >ceil(5 log_q n) distinct free public names have probability ≤n^(−5); replace them by false with total o(1) error. Reveal the raw coordinates and all remaining small motifs, at most O(n^0.125 log n)=o(n^0.2) positions. Their law is uniform and independent of the target. Even after fixing these reveals, the remaining U∩C bits are T/2-wise uniform by the simultaneous host event of section 2. Balanced tables χ preserve this property, and fixed contributions merely shift thresholds. All required joint tests are covered by section 5. Their independent-reference law is common to all target values, so no reader can beat the appropriate prior by more than o(1).

The proof does not union over inverse-circuit descriptions. The inverse input takes only two values per slice, which controls every one of its wires directly. A short adaptive observation sequence can also be handled by expanding its q-ary decision tree: depth floor((log_q n)/8) uses O(n^0.125) fixed observations. This extension follows from the model's fixed-list bound and does not cover polynomial adaptive depth.

## 7. Conditional size and the remaining barrier

The universal rounded-sum EXT language describes U, the bit tables and rounding parameters, target quotients and pinned letters. Verification is polynomial in the encoded instance length O_G(n⁵t² k log n+n log(L+2)). Under NP⊆P/poly, ordinary search has polynomial-size circuits, uniformly in the chosen arity (one fixed exponent for the language). There exists D0 independent of a with (n+1)S_arr≤n^{D0} t^{D0}. Choose δ<min(1/100,1/(4D0)), t=floor(m^δ), then a>4D0, a≥100. This makes n⁹t⁴=o(m) and the inversion term o(m). The same holds for a=ceil(log₂ n). Thus under the assumption, a single 4m+o(m) ordinary circuit evades **all** the specified local readers, even with prefixes of any fixed polynomial size in n in the growing-a regime.

An unconditional forced-local-reading theorem for all circuits of size≤(4+γ)m would therefore imply NP⊄P/poly by contradiction. Equivalently, if forced reading were proved at t=100n², the construction would require S_arr≥(γm−o(m))/(n+1). That inequality is not established. Allowing an extension-oracle gate gives the hidden-inversion construction unconditionally at the threshold, so a successful proof must exploit how ordinary binary gates realize the inverse, not merely which values are visible in local completions.

The construction also works for C60; it is not a group-specific hardness separation. Nor does local observation indistinguishability bound an unrestricted algorithm that is given the entire prefix and computes its own search. Do not treat this conditional obstruction as an unconditional refutation of extraction.
