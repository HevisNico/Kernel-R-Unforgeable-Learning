# 04 — Simultaneous completion and the four-gate threshold

**Source:** `Kernel-R-seuil-4-et-completion(1).md`, §§1–7. Proposed paper proofs; this note gives the key counting lemmas and their exact scope, not a formal certification.

## 1. Local surjectivity is sufficient for a sharp leading coefficient

Let C⊆G^m have all projections onto ≤T coordinates surjective (a measure is not needed for the exact result). A binary native circuit reads some public coordinates and must restitute L other coordinates correctly on all valid words. Outputs are wires, not arbitrary output functions. Then the proposed bound is

$$
 S_{\mathrm{completion}}\ge 2L-1-O(L\log(2L)/T).
$$

It permits arbitrary sharing, and even permits earlier correctly restituted symbols to be used subsequently as free public symbols. A separate exact comparator of two arbitrary lists of L symbols needs ≥2L−1 gates: all 2L inputs are essential and a connected binary cone has at most twice as many edges as gates. With L=m−o(m), T/log m→∞, the combined size is (4−o(1))m, closing the leading 3m/a gap of the earlier separated-architecture counting. The comparator must be correct on arbitrary pairs of lists for the separate comparator argument.

## 2. Small-excess graph lemma

If every set of at most R edges in a multigraph touches at least as many vertices as edges, then, writing d=floor((R−2)/4)≥2,

$$
 V\ge E-E\log_2(3E)/(d-1).
$$

Loops and parallel edges are allowed. Strip degree-zero and degree-one vertices; the excess e−v does not decrease. In the remaining minimum-degree-two graph, every radius-d ball has at most one independent cycle, since two extra BFS edges and their paths to the centre would yield ≤4d+2 edges with positive excess. A nonbacktracking walk of d steps starting at a uniform oriented edge has stationary edge law, and conditional entropy at least (d−1)(e−v)/e bits. Given endpoints and length, at most three such walks occur in the unicyclic ball, so the same entropy is at most log₂(3v). Rearrange. If the stripped graph is empty the result is immediate.

## 3. The shared-restitution lemma

An intermediate model has s′ paid gates. Each may read at most two preceding paid gates and at most H already available public symbols. A free restitution event returns its correct target, with at most H such public arguments and either one or two paid gate values. Let L1 and L2 count the respective targets; public symbols can include previously restituted targets. Put E=L1+L2, R=floor(T/[4(H+1)]), d=floor((R−2)/4). Then

$$
 s'\ge 2L_1+L_2-1-E\log_2(3E)/(d-1).
$$

For each type-1 target designate its one feeding gate. No two type-1 targets can share this gate: fix their other public arguments, and reconstruct both targets in event order from a single q-valued symbol, contradicting local surjectivity. The remaining paid gates are auxiliary. Associate each target with the auxiliary neighbours of its designated gate (type 1) or of its restitution itself (type 2), ignoring designated gates. Each list has length ≤2.

The key step handles arbitrary sharing. For a set S of u≤R targets, let A be its auxiliary neighbours. Let P be the type-1 targets outside S whose designated gates are needed by S; |P|≤2u. Fix the external public arguments of the restitution events for S∪P and the internal designated computations for S. The number of involved public symbols is at most (4H+3)u≤T. Hence there are q^(u+|P|) possible target tuples. Supplying values of A and the designated gates of P permits reconstruction in original topological order (use given values for the external designated gates rather than simulating their entire history). There are at most q^(|A|+|P|) such tables. Therefore |A|≥u. External predictions are counted on **both** sides; they must not be assumed to be functions only of their own target.

Build a multigraph on the s′−L1 auxiliaries plus a dummy vertex: each target is an edge between its two neighbours, or to the dummy if it has one. No list is empty. The small-excess lemma gives the claimed inequality. Set H=2, L1=L for an ordinary predictor (each output is a paid gate, since local surjectivity excludes primary-input copies and constants).

### Robust form

If public projections are genuinely uniform up to rank T and size≤(2−σ)L for fixed σ>0, the source §3.5 gives, when min(T,L)/log L→∞,

$$
 \Pr[\text{all predictions correct}]\le q^{-\Omega_\sigma(\min(T,L)/\log L)}.
$$

Remove outputs that copy inputs/constants or other outputs; each discarded distinct equality costs a factor q^(−1) in a suitably small set. Otherwise the auxiliary graph has linear excess. Extract disjoint deficient target sets of size Oσ(log L) successively, keeping the original designated-gate system. The union of p such sets has at least p fewer neighbours than targets even if neighbourhoods overlap. The reconstruction count bounds the probability of simultaneous success on those targets and the needed external targets by q^(−p). No independence between errors is assumed. The source also obtains average symbol error Ωσ(1/log L), by discarding high-error targets and using a union bound on a deficient small set. These are different conclusions from an exact lower bound with arbitrary approximation requirements.

## 4. Interleaved private verification regions

The source's theorem B allows verification and prediction to be entangled, with L selected disjoint regions D_j satisfying all of:

1. All direct uses of Y_j are internal. Other distinct external inputs are P_j, count d_j.
2. All gates inside feed one exit U_j; no other internal values leave.
3. On the image, Y_j=Φ_j(P_j) and U_j=h_j(Y_j).

Assume every public symbol is used. Then

$$
 s\ge m+3L-O(m\sqrt{\log(2m)/T}).
$$

The source replaces each region by a restitution event and its unary output on the image. Follow one actual outgoing edge per marked origin (the m−L other public sources and L region exits), starting with weight one. Two marks merge; stop at weight B or at a one-mark gate or region port. Let N2 count two-mark gates, N1 one-mark gates, p_j marked ports. Conservation of marks gives

$$
 N_1+N_2+\sum_j p_j\ge m-m/B-1.
$$

The two-mark gates can be substituted by functions of ≤2B public symbols. Along one-mark chains, keep only gates whose cumulative weight interval crosses a common residue mod B; averaging keeps ≤m/B gates, while each omitted chain has weight <B. These substitutions handle every use of a shared value without a new charge. Let s′ be remaining paid gates. Then

$$
 s\ge s'+m+\sum_j(d_j-p_j)-2m/B-1.
$$

Marked-port public weights sum to ≤m. At most m/B regions have weight>B. Other regions with a_j=d_j−p_j≥3 already pay three units. The remaining regions have one or two nonmarked ports, each expressible with at most one paid gate and a bounded number of public arguments; a_j=0 would violate local surjectivity for T≥7B+1. Apply the shared-restitution lemma with H=6B to get s′≥2L1+L2−1−O(mB log m/T). Combining gives m+3L−O(m/B+mB log m/T), optimized by B≈sqrt(T/log m).

The proof is specifically for disjoint private regions. It does not imply that every correct circuit has L≈m such regions.

## 5. Why correctness alone does not force the region hypothesis

For a single-use coordinate and an exact decision code of distance at least two, a region with external ports P has a singleton fibre in Y_j at the valid exit value: changing Y_j without changing that exit would accept an invalid neighbour. This means Y_j is determined by the pair (P,U_j); it does NOT mean P alone determines Y_j. A permutation gate has q singleton fibres. If the exit is constant on valid words, then P alone does determine Y_j, and the region condition holds. The proof can also allow terminal regions whose exits are never used by another selected region's restitution, or quotient wires by downstream indistinguishability.

The masked control on M2 is explicit. Write expected Y_j=A_j B_j C_j. Instead of producing the whole prediction, form

$$
 V_j=B_jC_j,\quad R_j=Y_j V_j^{-1},\quad W_j=([R_j=A_j],\chi(R_j)),
$$

with a balanced bit χ. Pair lines with identical ordered first chunk; aggregate flags by AND and mask bits by XOR, requiring final flag one and parity zero. On the image, paired masks cancel, but R_j and W_j are not functions of Y_j alone. The total verification cost is unchanged (4m+o(m) after the conditional search). Under the strict definition disjoint private regions can cover at most m/2+o(m) lines in this graph. The terminal relaxation can handle this particular example. Do not equate the existence of this implementation with a lower bound on the minimum possible circuit.

## 6. The smaller sufficient target (completion only)

For fixed a≥5, k=3(a−1), L=m−O(n²), precompute the length-(a−1) chunk products by joining two shorter products, precomputed up to b=ceil((a−1)/2). Under EXT size O(ℓ^c),

$$
 P(H)\le2L+(n)_{a-1}+O_a(n^b)+O_{G,a,c}(n^{2c+1}\log^c n).
$$

For a>2c+3 the last two terms are o(n^{a−2}), and

$$
 (n)_{a-1}=n^{a-1}-{a-1\choose2}n^{a-2}+O_a(n^{a-3}).
$$

Therefore a lower bound P(H)≥2L+n^{a−1} for arbitrarily large fixed a along infinitely many n on good hosts already suffices for NP ⊄ P/poly. The negative error in the known bound 2L−O(L log L/T) may be much bigger than n^{a−1}; it cannot be discarded. Achieving the leading coefficient 2 does not determine the sign of the next term.

The alternative gap P−P⁺ satisfies 0≤P−P⁺≤S_search. For a=ceil(log₂ n), k=3(a−1), the prefix description is polynomial in n, even though m is superpolynomial. A superpolynomial gap would contradict NP ⊆ P/poly. Note 05 isolates the gap on carefully structured suffixes; no superpolynomial lower bound is supplied.
