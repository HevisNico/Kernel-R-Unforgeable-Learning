# 06 — Order-sensitive counting, robust decision and the A5/C60 control

**Primary source:** `Kernel-R-ecart-de-recherche(1).md`, §§8–12 and 15. The source proposes the following finite counting estimates and asymptotic consequences. It reports extensive finite checks of algebraic identities, not an exhaustive audit of circuits. All probabilities over hosts refer to the specific ensemble in the corresponding statement.

## 1. Exact ordered-product Gram matrix

Let I be an ordered injective list of d indices, R=(n)_d, and f_I(z)=e_{F_I(z)}−q^(−1)1, where e_x is the standard vector in R^q. Use the inner product E_z[f·g] under independent uniform hidden letters. Then

$$
 \langle f_I,f_J\rangle=\Pr[F_I=F_J]-1/q,\quad \|f_I\|^2=1-1/q.
$$

Different unordered supports give zero by integrating an index unique to one support. For equal supports, rename I=(1,…,d), J=(π_1,…,π_d), and define

$$
 \sigma=(0\ 1\ \cdots\ d)^{-1}(0\ \pi_1\ \cdots\ \pi_d),\qquad c=\#\text{cycles}(\sigma).
$$

For complex irreducible unitary representations τ of dimensions D_τ,

$$
 \Pr[F_I=F_J]=q^{-1}\sum_\tau D_\tau^{1+c-d}.
$$

Proof mechanism: expand the identity indicator in regular characters, then the trace of the two ordered matrix products, with common endpoints. Schur orthogonality integrates one independent hidden letter at a time, imposing equalities on matrix indices and a factor 1/D_τ per letter. The free matrix indices are exactly the c cycles of σ. The regular-character coefficient gives the extra D_τ/q. The source §8.1 supplies the indexing convention.

In a perfect group only the trivial representation has dimension one. If b_π points are moved by σ, then d+1−c≥b_π/2, giving 0≤⟨f_I,f_J⟩≤2^(−b_π/2). Since σ is even and is nonidentity for different orders, d+1−c≥2. For A5, two different orders on the same support therefore coincide with probability at most 5/60=1/12. This is the robust distinct-output threshold used in Note 05.

## 2. Conditioning on an arbitrary constant-density success set

Put v=log R, ρ>0 fixed. For any fixed I, the number of I′ with |⟨f_I,f_I′⟩|>v^(−6) is ≤B=exp(O((log v)^2)): equal support is necessary and at most 12 log₂v points can be moved. Counting such permutations proves the bound, using d=O(v). For fixed d, the coarser B=d! works from different-support orthogonality even without perfection.

For **every** A⊆G^n of measure ≥ρ and every J, there are at most exp(Oρ((log v)^2)) exceptional I for which

$$
 |\Pr[F_I=F_J\mid A]-1/q|>v^{-2}.
$$

Proof: set g=1_A f_J, norm at most one. Every exceptional I has |⟨f_I,g⟩|>ρv^(−2). Greedily choose h pairwise almost-orthogonal exceptions, deleting at most B per choice. Choose signs aligning their inner products with g. Cauchy–Schwarz gives h²ρ²v^(−4)≤h+h(h−1)v^(−6), hence h≤2ρ^(−2)v^4 for large v. The number of all exceptions is ≤Bh. This is uniform in A, including A selected after the full host and circuit. The argument can also use g=1_A(e_W−q^(−1)1) for an arbitrary G-valued function W; it is an information/coincidence bound, not a simultaneous-computation lower bound.

Take

$$
 T=\lfloor(v-\sqrt v)/\log q\rfloor.
$$

For T probe words Z, let ν_Z be the law of the column (F_I(z^(t)))_{t≤T} when I is uniform. Set B_Z=q^T Σ_y ν_Z(y)^2≥1. For independent probes uniform on A,

$$
 \mathbb E_{A^T} B_Z
 =\mathbb E_{I,J}(q\Pr[F_I=F_J\mid A])^T
 \le(1+qv^{-2})^T+(q^T/R)\exp(O_\rho((\log v)^2))=1+o(1).
$$

The square-root margin dominates log²v. Thus B_Z≤2 with probability 1−o(1) conditional on any such A. For a circuit with success density ≥ρ, probes drawn independently from the full cube land in its own success set AND satisfy B_Z≤2 with probability ≥ρ^T/2. Subtracting an unconditional o(1) from ρ^T would be invalid.

## 3. Count circuit descriptions before comparing measures

For M=Dn iid public lines, compare the true experiment (conditional on Z, M independent columns of law ν_Z) to a reference experiment with uniform independent columns, independent of Z. The likelihood ratio is W=∏_j q^T ν_Z(U_j), with conditional second moment B_Z^M. For a native circuit with ≤s gates, M inputs and one supplied anchor, returning n−1 letters up to fixed alphabet permutations, a counting upper bound is

$$
 \mathcal N_s=(q!)^n\sum_{r=0}^s q^{q^2r}(M+1+q+r)^{2r+n}/r!.
$$

Delete unused gates. The ordered parent positions and named outputs force every automorphism of a used, labelled DAG fixing the inputs and outputs to be trivial. Thus each valid used description has r! distinct internal labellings, allowing division by r! in the count of an overcounting universe of labelled descriptions. Fixed tables, copies, constants and output permutations are included.

In the reference experiment, once fictitious columns and anchors are fixed, the n−1 target letters for every probe are independently uniform. A fixed circuit description succeeds everywhere with probability q^{−(n−1)T}. Let E_s be the existence of a size≤s circuit of planted simultaneous success ≥ρ. Taking the union over descriptions **before** Cauchy–Schwarz yields

$$
 \Pr_H(E_s)\le2\rho^{-T}2^{M/2}(\mathcal N_s q^{-(n-1)T})^{1/2}.
$$

The circuit is allowed to depend on H. On separating cores the same argument works for any compatible witness, since its relative ratios must agree with the planted ones. Do not condition the reference columns on the separation event.

For n≤s=O(nd), D fixed, log N_s≤(s+n)log s+O(s+n). Hence, for fixed positive success density, typical lower bounds are

| Arity d | Reconstruction cost with anchor and fixed output codings |
|---|---:|
| 9 | (8−o(1))n |
| ceil(log₂ n) | (1−o(1))nd |
| floor(n/10) | (1/2−o(1))nd |

The fixed-d failure probability exp(−Ω(n log n)) absorbs the exp(−O(n)) cost of conditioning on anchors. Combined with Note 05, the padded suffix gives an exact search gap ≥(7−o(1))n at d=9; the growing-arity variants yield gaps (1−o(1))n ceil(log₂ n) and (1/20−o(1))n² respectively, with simultaneous success ρ>1/12 in the robust formulation. These conclusions require the source's prefix separation and embedding conditions, not just the counting estimate.

The source §10 supplies a separate separating-core lemma for log₂n≤d≤n/10 with M=Dn, D independent of n,d. The proof splits the incompatible pair-type set S at d|S|/n=1/8: sparse sets are caught by a unique bad phase, and for large sets expose a tail and find a constant chance of either an all-compatible first window or a single incompatible index in its appropriate phase. Both violate any fixed class constraint with a constant probability in at least one case. A union bound over the pair words then works. This lemma is not the fixed-arity argument with an exponentially small per-line probability reused at growing arity.

## 4. Decision and robust rejection on iid hosts

For a fixed one-output circuit B, write α_H(B)=Pr_z[B(F_H(z))=1] and β(B)=Pr_{y uniform}[B(y)=1]. Let D_s=Σ_{r≤s}q^{q²r}(m+q+r)^(2r+1)/r!, with a constant factor for an optional final bit decoding. The same proof gives

$$
 \Pr_H[\exists B,\ |B|\le s,\ \alpha_H(B)\ge\rho,\ \beta(B)\le\beta_0]
 \le 2\rho^{-T}2^{m/2}(\mathcal D_s\beta_0^T)^{1/2}.
$$

If B rejects every word at distance ≥εm from the image, its accepting set is contained in at most q^n Hamming balls. For 0<ε<1−1/q use the q-ary entropy

$$
 h_q(\varepsilon)=[-\varepsilon\log\varepsilon-(1-\varepsilon)\log(1-\varepsilon)+\varepsilon\log(q-1)]/\log q.
$$

Then β_0=q^{n−m(1−h_q(ε))} when this is <1. Set ε=0 by convention for exact rejection outside the image. For m=n^a, k=3(a−1), fixed a≥2, this yields

$$
 |B|\ge [(3-3/a)(1-h_q(\varepsilon))-o(1)]m.
$$

Completeness is only a fixed positive planted acceptance fraction, which is a gain over exact language counting. It does not give the same coefficient for a constant false-positive density on the full cube.

At k=ceil(log₂ n), a fixed, the exact leading lower bound is (1−o(1))mk/a. Under NP⊆P/poly the O(n)-line separating prefix and EXT give upper bound m(ceil(k/a)+2)+O_a(n^{a−1})+O(n^{c+1}log^{2c}n); the leading terms match for a>c+1. A finer calibration in §11.3 sets m=ceil(n^a log n), b=ceil(sqrt(log n)), k=ab. Precompute up to length a at cost o(m); a prefix of O(n log n/k) iid lines suffices. For arbitrary circuits the lower bound is (b−o(1))m, and the conditional upper bound is (b+1+o(1))m. One whole gate per line still separates the two. The proof must beat the upper bound, not simply achieve the leading term.

## 5. The same supports separate A5 from C60

This control fixes all unordered supports before choosing orders. With d=floor(n/10), D≥2 fixed, for i in Z/nZ and 0≤t<D take

$$
 S_{i,t}=\{i,i+1,\ldots,i+d-2\}\cup\{i+d-1+t\}.
$$

They are distinct for large n, and each index occurs in Dd supports. Independently permute each support uniformly. On C60 in additive notation, y_{i,1}−y_{i,0}=z_{i+d}−z_{i+d−1}. Recover adjacent differences and all r_i=z_i−z_0 in O(n). Solve d c=y_{0,0}−Σ_{j<d}r_j by a fixed unary table, then w_i=r_i+c. Sliding-window sums verify all lines in O_D(n); different valid choices of c are indistinguishable on every line. This is exact even when d is not coprime to 60.

On A5, repeat the Gram and conditioned-probe argument separately for each support, R=d!, v=log(d!). For the M columns, only the mean of B_{Z,j}−1 needs to be o(1); AM–GM implies ∏_j B_{Z,j}≤2^M on a high-probability event. The counting yields decision lower bound ((D−1)/20−o(1))n² and original-word reconstruction lower bound (1/20−o(1))n², allowing a supplied anchor. The proof for *any compatible witness* requires almost-everywhere uniqueness and a sufficiently large constant D.

The uniqueness lemma (§12.4) uses richness of a planted word on each support (every group value occurs ≥d/(2q) times, high probability by concentration). For any disagreeing w, let u be the first disagreeing index of a random order. With constant probability it is early and the following two planted letters x,y have commutator not centralized by z_u^(−1)w_u. Such x,y exist because A5 is perfect and centreless. If all internal permutations of this three-letter block gave equal full products, comparing two swaps with a common tail first gives [w_x,w_y]=[x,y], then conjugation by w_u and z_u would force the forbidden centralization. A bounded-to-one map of initial orders to failing rearrangements gives failure probability c_*>0 independent of d. Every disagreeing index appears in Dd independently ordered supports, so a union over q^n possible w works for sufficiently large D. By averaging, a typical host has singleton fibres for 1−o(1) of planted words. Now any witness of fixed success density also reconstructs the original with fixed success density.

The control is genuinely order-sensitive and covers arbitrary sharing. It has Θ(n² log n) random description bits. A quadratic lower bound is therefore not a superpolynomial search lower bound. Combining with the query construction of Note 05 gives U−U⁺≥(1/20−o(1))n² on A5 and O_D(n) on C60, and (U−U⁺)/S=1−O(1/n) on A5. The long base products are already paid for.

## 6. One-bit indexed decision without replicating the circuit in the count

On the above host, take two disjoint public bases A,B as in Note 05. Give the circuit valid y, a query index j≠u and proposed value x. It must accept if every witness yields x, reject if none does, and may do either when witnesses disagree. With a witness this costs O(n), including the multiplexer. On singleton fibres the correct set E_j(y)={x:B(y,j,x)=1} is a singleton. Test the **same description** on all 60 possible x and all j; this does not charge a separate physical circuit for every evaluation.

In the reference experiment with y fixed, use the mixed targets p_j(y,z)=y_A z_u^(−1)z_j for j outside A, and y_B z_v^(−1)z_j for the other j. The map z↦(z_u,(p_j)_{j≠u}) is bijective, so these n−1 symbols are independent uniform even for invalid fictitious y. The test has probability at most q^{−(n−1)T}. Union over the d² possibilities of u,v, then over circuit descriptions before Cauchy–Schwarz. This gives V−V⁺≥(1/20−o(1))n² on A5 and V=O_D(n) on C60. No factor n or q multiplies the gate size in this counting argument. It is not a size-preserving conversion of a decision circuit into a vector predictor.

For a fixed balanced bit of the indexed target, correctness on at least 1−δ of the indices for a fixed positive fraction of planted words gives

$$
 |B|\ge\left(\frac{(1-h_2(\delta))\log2}{20\log60}-o(1)\right)n^2,
$$

by the volume of a binary Hamming ball in the reference experiment. A fixed average advantage gives such a constant-density set. This statement concerns an **indexed** query on a promised-valid prefix. It does not give the quadratic bound for one fixed erased bit or isolate the cost of the original unindexed membership circuit.

## 7. Absolute limitation of this counting method

Every probe-column law is supported on at most R different columns. Cauchy–Schwarz implies B_Z≥q^T/R. Thus B_Z≤2 forces T≤log_q(2R). For constant arity this is O(log n), for linear arity O(n log n). The method cannot make the number of independent probes arbitrarily large to prove a superpolynomial lower bound. It counts descriptive richness; it does not yet constrain the computational exploitation of a single fixed host beyond that budget.
