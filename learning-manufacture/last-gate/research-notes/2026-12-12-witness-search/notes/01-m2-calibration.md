# 01 — M2 calibration and separating cores

**Sources:** increments 25–28; `Kernel-R-ecart-de-recherche(1).md`, §§10–11; `Kernel-R-eliminer-le-decideur(1).md`, §6. Paper deductions and source-proposed results. No general-circuit separation is claimed.

## 1. One sample, then search and verify

For any host H on n hidden letters over a fixed group G, and 0 < η ≤ 1, there exists a multiset of at most

$$
 t=\lceil(2n\ln q+1)/\eta\rceil
$$

public positions such that agreement on the sample forces two image words to differ in fewer than ηm positions. Draw the sample independently and uniformly: a pair at distance at least ηm survives with probability at most exp(−ηt), and there are at most q^{2n} witness pairs. This only separates image pairs; an arbitrary word with a satisfiable sample need not be near the image.

Under NP ⊆ P/poly, one universal NP language EXT, whose input contains the scopes, targets and pinned hidden letters, has circuits of size O(ℓ^c) for a fixed c. Unrolling at most qn extension queries returns a compatible witness, if one exists, in O_G(nℓ^c) gates. The exponent is chosen before the stretch/arity parameters. Full evaluation and verification then cost O_G(m(k+1)); for the gap problem an O(m) Boolean population count suffices. Accept valid words and reject all words at distance ≥ εm by using η < ε. Do not confuse this promise with tolerant membership.

## 2. Exact M2

Let m = n^a, k = 3(a−1), a an integer at least 4. Random scopes are independent uniform ordered k-tuples without repeated indices. For two witnesses whose products differ anywhere, the proportion of disagreeing scopes is at least 1/(4n) for k = O(log n), as shown in the later shift note, §6. A convenient proof uses pairs of lists differing in one specified position, with a common ordered remainder. If the total disagreement fraction is smaller than 1/(4n), a pair of such lists can be found on which both witnesses agree, for every index and phase. The quotients recursively determine all conjugated ratios, and one shared product determines the remaining anchor power. Thus all products agree, contradiction. A prefix of t = ceil(12 n² log q) independent lines separates every product by a union over q^{2n} pairs.

For fixed k one may instead use the pair-type argument in increment 25. On the high-probability separating event, finding any prefix witness and verifying every public coordinate decides the full image exactly. Verification includes the prefix, so the search circuit may behave arbitrarily on invalid prefixes.

Precompute all ordered products of lengths up to a−1; extending a shorter product costs one gate. The cost is at most

$$
 \sum_{u=2}^{a-1}(n)_u=O(n^{a-1}),\qquad (n)_u=n(n-1)\cdots(n-u+1).
$$

Split each host line into three chunks. Two multiplication gates and one comparison per line, followed by m−1 binary conjunctions, give

$$
 D_H\le 4m+O(m/n)+O_G(n\ell^c).
$$

For ℓ = O_{G,a}(n² log n), this is 4m+o(m) if a > 2c+1. The arity is included in EXT, so c does not increase when choosing a. Consequently an ordinary native binary circuit lower bound (4+γ)m, γ>0, for arbitrarily large fixed a along infinitely many n on good hosts, would imply NP ⊄ P/poly. A superlinear lower bound in this regime would also suffice. Neither is known from these notes.

## 3. Linear separating core (fixed arity)

There are two related but distinct constructions in the supplied materials. Do not confuse their distributions.

**Degree-capped core (increment 28, Theorem 1).** Fix a constant puncture budget b. With high probability the dense iid host contains a subhost T with at most Cn lines and maximum hidden vertex degree at most D, for constants C,D, such that for every |S|≤b, agreement on T\N_T(S) implies agreement on every ordered k-product avoiding S. The construction uses a linear first-layer sample for frequent pair patterns and d rooted probes per vertex/position, with a saturation cap on the first-layer and nonroot occurrences. Conditional acceptance probabilities stay bounded below. Rooted probes isolate small defect sets even after puncturing S; the frequent-pattern sample has enough distinguishing occurrences to survive any bounded puncture. Both pools can be selected from O(n log n) iid candidates. The proof and exact load-cap bookkeeping are preserved in increment 28 §§1.1–1.4.

When gcd(k,exp G)=1, the punctured sample determines every hidden letter outside S. For A5 and b≥1, increment 28 §2 gives O(n) same-core decision queries for exact search: mutate one hidden letter by left multiplication by elements of orders 3 and 5, enumerate the constantly many possible changed star targets, and test membership. A first-slot line fixes the mutation; a last-slot line reads its conjugate. Punctured rigidity fixes the remaining letters, and the two centralizers have trivial intersection. This is a sparse, bounded-degree, coprime-arity reduction, not a reduction to the unchanged dense host of Note 07.

**Independent anchored core (transport and block manuscripts).** Split the dense host into k pools, one per position. For each variable and each position choose L0 lines anchored there. The other positions are independent uniform samples without replacement, conditional on the anchors. All buckets are filled with high probability. The resulting core has m0=kL0 n lines. In this simpler model the anchor load is bounded but the total maximum hidden degree need not be constant. The following separation argument is used in the later transport, block and gap notes, along with their small-excess events.

Compare two assignments in G×G, and let Δ be the diagonal subgroup. Choose a frequent pair type h of frequency at least 1/q². If h^k is outside Δ, constant-type probes separate. Otherwise, a pair type x is compatible at phase p exactly when h^p x h^(−p−1) ∈ Δ. The product of these phased factors followed by h^k equals the pair of products. Many incompatible positions are separated by a union bound over all pairs. A small incompatible set S is isolated by an anchored line at an incompatible phase; the failure union is bounded by

$$
 \sum_{1\le s<\varepsilon n}{n\choose s}k^s(2ks/n)^{L_0s}=o(1)
$$

for ε=1/(8k) and sufficiently large fixed L0. No incompatibility means all products coincide.

Both core constructions determine every reserved product (outside the puncture when applicable), even with ambiguous witnesses. For k coprime to exp G they determine the unpunctured witness: the phased ratios agree and the anchor k-th powers agree, and the power map is bijective. For fixed k the EXT input length drops to O(n log n), so the conditional search term drops to O(n^{c+1} log^c n).

## 4. Local uniformity and general circuit counting

If every nonempty subfamily of ≤ T scopes has a private hidden variable, peeling yields exact joint uniformity on all ≤ T public coordinates. In the dense iid ensemble, a nonpeelable s-family uses ≤ ks/2 hidden indices, giving the failure bound

$$
 {m\choose s}{n\choose \lfloor ks/2\rfloor}(ks/(2n))^{ks}
 \le [C n^{a-k/2}s^{k/2-1}]^s.
$$

For fixed k>2a, take T=floor(n^β) with 0<β<(k−2a)/(k−2). The bound is uniform over subsets; it does not rely on a circuit fixed before H.

Increment 26 counts distinct image languages using a fixed separating prefix, distinct ordered products and labelled circuit descriptions modulo internal gate labels. Native binary size is at least (k/a−o(1))m = (3−3/a−o(1))m for the stated typical-host regime. The corresponding counting lower bound for separate completion is (2−3/a−o(1))m. Counting the 2L−1 gates of a separate comparator yields (4−3/a−o(1))m. Note 04 improves this restricted-architecture result to (4−o(1))m. The arbitrary-circuit lower bound remains below 4.

## 5. Essential controls

- **Two chunks are easy:** if k=2r, with r<a<2r in the dense regime of increment 26, the graph of ordered r-chunk products is a dense connected bipartite graph. Each public edge is A_u B_v. Fix a gauge and propagate unknown chunk values along a spanning tree; check all edges and recover hidden letters/compatible products by common-tail identities. The source supplies the connectivity and witness verification steps. This is an unconditional easy regime, not a hard instance.
- **Abelian twin:** for C60 the equations are linear modulo 60. For a fixed host, matrix transformations can be precomputed (e.g. module normal forms over Z/60Z); generic matrix-vector work can be accelerated by logarithmic-size input blocks. Such a solver remains polynomial independent of local independence.
- **Non-solvability-specific verification:** increment 27 constructs a derived-word control where ordering matters in A5 but not in solvable twins, even with the witness supplied freely. Therefore a separation between groups, or a large verification lower bound, need not measure search difficulty.
- **Planted easy core:** increment 30 supplies an easy reconstruction core that preserves several growing-wise uniformity, rigidity, puncture and modular-immunity properties. A proposed general lower-bound criterion must distinguish this example from the sparse random core.

All original hypotheses and finite reports are in the included English increments. Exact gate coefficients must not be transported from the native alphabet to a Boolean basis without paying the simulation constants.
