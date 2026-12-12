# 07 — Eliminating compressed oracle calls to the unchanged M2 host

**Source:** `Kernel-R-eliminer-le-decideur(1).md`, §§1–7. Proposed theorem and proof; the [embedded checks](../checks/check_compressed_oracle_calls.py) are included separately. This is an upper bound on the complexity of answering compressed queries, and a barrier to a particular class of black-box reductions, not a lower bound for all circuits.

## 1. Model and exact claims

Take G fixed, m=n^a, k=3(a−1), 4≤a≤C0 log n, H iid ordered injective scopes. A width-r query uses r wires x_1,…,x_r and a surjection ρ:[m]→[r]:

$$
 Q_\rho(x)=D_H((x_{\rho(j)})_{j\le m}).
$$

The wiring may be chosen after observing H; adaptive queries use previous answers via their upstream circuits. Constants count among wires. Free portwise unary maps can be materialized at a group-dependent constant factor. The claim is that one high-probability event on H covers **all** such wirings:

- If r≤c_G m/n², exact decision for Q_ρ on every input, and a witness on YES, cost O_G(k²n²r).
- If r≤c′_G m/n³, witness search on the YES promise costs O_G(n), reading only O_G(n) of the r wires.
- For every r, with L=a−2, the number of accepted query assignments is ≤q^{L(2r)^{1/L}}.

These are nonuniform circuits; constructing their tables/wiring may require arbitrary offline work on H,ρ. The proof works in any fixed finite group, not just A5.

## 2. Coverage without union over all wirings

Let X be the set of hidden words whose H-products agree whenever their positions have the same query wire. On X the host products form a family W of ≤r distinct functions, represented by real host lines. Every such function is readable from the appropriate query wire on a YES input. A family of v distinct functions can be separated on ≤v−1 probes (successively split an unresolved equivalence class).

Given d probes T and r representative lists, call an arbitrary k-scope covered if its product profile on T equals that of a representative. For d=2r or 2nr, the coverage lemma of §3 states that simultaneously for all descriptions covering every host line, the uncovered fraction β≤A nd/m. Moreover, at most O_G(knd) host occurrences are bad, where U is bad if a uniformly chosen disjoint list V has probability >1/4 of encountering an uncovered k-window on the path through UV.

Proof: there are ≤q^{nd}n^{kr}=exp(O_G(nd)) descriptions, avoiding r^m wirings. For a fixed description, probability every host line is covered is ≤exp(−mβ). The first union bound follows. For random disjoint U,V, each of the k+1 windows is uniform; Markov gives bad-U probability ≤4(k+1)β. A binomial exponential-moment bound for its occurrence count, followed by the same description union, proves the second claim. The independence is used before choosing the wiring, not after conditioning on X.

## 3. Ratios and q candidate witnesses at linear cost

For each i≠1 choose ≤2r probes in X that separate the distinct functions Z_i^(−1)h and Z_1^(−1)h for h∈W, where Z_i(z)=z_i. All host lines are covered. If r≤c_Gm/n², then β≤2Anr/m is sufficiently small to choose a common ordered tail J avoiding i,1 with both (i,J),(1,J) covered: conditional probabilities of failure are ≤2nβ each. If their labels are h,h′, probe equality of Z_i^(−1)h and Z_1^(−1)h′ extends to all X, giving

$$
 Z_i Z_1^{-1}=h(h')^{-1}.
$$

Read those representative wires to compute ratios v_i, then try the q constant anchors c with candidate w_i=v_i c. On YES one is a compatible witness. This step alone cannot reject NO or choose an arbitrary anchor safely.

## 4. Full exact decision by virtual shift identities

Choose ≤2nr probes separating the functions hZ_j and Z_i h for all h∈W and all indices i,j. They also separate W. Every covered list U has a unique label ℓ(U) by its profile. A synthetic covered list need **not** equal its label as a function on all X. Nevertheless consecutive covered windows U=(i,J), V=(J,j) satisfy

$$
 \ell(U) Z_j=Z_i\ell(V)\quad\text{on }X,
$$

because the identity holds on the separating probes and both sides belong to the separated family. For a candidate witness w and arbitrary query input, check equality of wires representing the same function and the shifted identities y_{ℓ(U)}w_j=w_i y_{ℓ(V)}. There may be an enormous number of synthetic windows, but only 2nr distinct expressions of the displayed form. A spanning forest of their equality graph suffices, so cost O_G(nr).

Take the graph of all covered lists joined by shifts. On the preceding tests, correctness P_U(w)=y_{ℓ(U)} is equivalent to correctness at an adjacent V. Check directly one **real host line** in each component meeting H. Every nonbad host line reaches >1/2 of all lists by a covered path (disjointness probability ≥1−k²/n), so all nonbad host lines lie in one component. The exceptional occurrences number O_G(kn²r), using d=2nr in coverage. Computing the representatives costs O_G(k²n²r). Trying all q candidates and accepting iff one passes now decides exactly, including invalid query assignments. This uses propagation of equalities, not a claim that every synthetic profile is a genuine product function on X.

## 5. Linear witness extraction with a compatible anchor

Under r≤c′_Gm/n³, use the same probes (β≤2An²r/m). Let b=z_1, v_i=z_i b^(−1), U_{p,i}=b^p v_i b^(−p). For p<min(e,k), choose two words A_0 i B_0 D and A_0 1 B_0 D, with lengths p,k−p−1,p+1 for A_0,B_0,D and all other indices distinct and avoiding i,1. A union over 2(p+2) windows, each with conditional failure probability ≤2nβ, ensures all are covered. After p+1 shifts the paths reach the same window B_0D. The labelled shift identities give

$$
 hP_D=P_{A_0} Z_i\ell(B_0D),\quad
 h'P_D=P_{A_0} Z_1\ell(B_0D).
$$

Take the quotient; the unknown common terminal label and tail cancel. If B_p=∏_{s<p}U_{s,j_s} for the ordered indices of A_0, the induction computes

$$
 U_{p,i}=B_p^{-1}h(h')^{-1}B_p.
$$

The group exponent is fixed, so all phases cost O_G(n). Read one real host product to recover b^k using the telescoping phase formula. Choose one of q anchors c satisfying c^k=b^k and c^p U_{0,i}c^(−p)=U_{p,i} for every phase and i. The true b passes. Any passing candidate U_{0,i}c reproduces **every** ordered k-product. No uniqueness is required and the long host need not be checked on the YES promise. This strengthens the direct shift graph construction: the synthetic paths exist under coverage even if actual random host shifts are absent.

## 6. Bound on the number of YES query assignments

Suppose X admits ≥2r distinct functions given by injective products of length L=a−2. Choose 2r lists and separating probes. Append a uniform length-(k−L) tail. In expectation ≥2r(1−k²/n) of the chosen prefixes are disjoint from it; their profiles remain distinct. At most r are covered, so β≥r/(2n^L)>2Anr/m for large n, contradicting coverage. Hence fewer than 2r such distinct products exist on X.

Choose f coordinates successively, each distinguishing a pair of words of X that agree on all previous coordinates, until X is separated; then |X|≤q^f. Every increasing L-subsequence of this chosen coordinate order gives a different product function on X: compare two such products at their last differing coordinate, cancel the common tail, and use the witness pair for that coordinate, which agrees on all earlier ones. Thus if f≥L, (f/L)^L≤binom(f,L)<2r, with the bound automatic for f<L. Since ρ is surjective, each z∈X gives at most one accepted wire assignment. This proves q^{L(2r)^{1/L}}. At a=ceil(log₂n), r≤n^b for fixed b, the number of YES assignments is polynomial. This is stronger than an entropy bound on the number of possible configurations, but still does not constrain arbitrary algorithms.

## 7. Consequences and quantifiers

Let C be a separating prefix of t=O(n²) lines. Suppose a search circuit uses b ordinary gates and u calls to D_H with widths r_1,…,r_u. Replacing calls topologically by the exact simulation, when all widths are in range, gives

$$
 S(C)\le b+O_G(k^2n^2\sum_j r_j),\qquad
 |D_H|\le4m+O(m/n)+b+O_G(k^2n^2\sum_j r_j).
$$

If a lower bound |D_H|≥(4+γ)m were already established, it would force b+k²n²Σ_jr_j=Ω_{G,γ}(m); an out-of-range width satisfies this automatically. Counting an oracle as one gate, s=b+u and each width≤t+s+q, for a≥7 this implies s=Ω(sqrt(m)/(kn)). This implication is **not** a proof of its premise.

For a=ceil(log₂n), polynomial-in-n search with these same-host calls exists iff polynomial ordinary search exists, on the good event. All fixed polynomial exponents eventually fall within the width range. This covers oracle calls to the unchanged host with every public position filled, not EXT, a host with extra lines, erasures, or inspection of internal gates. An unconditional efficient auto-reduction of this restricted kind would produce the conditional verification ceiling unconditionally, not refute NP⊆P/poly. A structural implication that assumes a small ordinary circuit is a distinct, unresolved problem. The next note demonstrates an obstruction to local internal-wire extraction.
