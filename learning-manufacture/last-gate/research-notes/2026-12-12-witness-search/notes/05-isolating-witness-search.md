# 05 — Isolating the intrinsic cost of witness search

**Primary source:** `Kernel-R-ecart-de-recherche(1).md`, §§1–7, 13–14. The constructions in this note are on explicitly structured hosts or additional queries. The distinctions between functional prediction, relational completion and decision are essential.

## 1. The cleanest identity: O(n) queries that encode a complete witness

Let H be any fixed-arity host on G^n with two disjoint lines A,B of length d≥e=exp G and an index h outside both. Let S be the minimum cost of returning any compatible witness from the valid public word y. A relational completion is correct when all its new product answers are simultaneously realised by **one** witness compatible with the full prefix. Let U and U⁺ be the minimum costs of the same completion without and with a free compatible witness (with-witness circuits must work for every compatible pair).

**Theorem (source equation 35):** there is a family of O_G(n) additional same-arity, distinct-index product queries such that

$$
 \boxed{S-O_G(n)\le U-U^+\le S.}
$$

No injectivity, coprimality or recomputation of the full prefix is required. The additive overhead is independent of the number of old public lines.

### Construction and proof

For a base word X=(x_1,…,x_d), write V=X_1⋯X_d. Let b=w_h. Request its d single-position replacements by b. For each other index j choose a base not containing j and request its substitution into each of the first e positions. Existing identical public lines can be reused. With the witness, prefix and suffix products of both bases give all requested values in O_G(n) gates.

For a replacement at position i define D_i(v)=V(X[i←v])V(X)^(−1). Then

$$
 D_i(v)=(x_1\cdots x_{i-1})v x_i^{-1}(x_1\cdots x_{i-1})^{-1}.
$$

The product D_1(v_1)⋯D_d(v_d)V equals v_1⋯v_d (by cancellation in increasing order). In particular define Q_i=D_1(b)⋯D_i(b), Q_0=1. The two base values and replacement answers yield

$$
 b^d=Q_d V,\qquad t_{j,r}=Q_{r-1}D_r(w_j)Q_r^{-1}=b^{r-1}w_jb^{-r},\quad 1\le r\le e.
$$

For j=h the transformed letters are all identity. These phases are periodic with period e. Try the q constant anchor candidates c and select one satisfying

$$
 c^d=b^d,\qquad c^{r-1}t_{j,1}c^{-(r-1)}=t_{j,r}\quad\text{for all }j,r.
$$

The true b passes. Set ŵ_j=t_{j,1}c. For every ordered length-d line I, including all old public lines,

$$
 F_I(\widehat w)=\left(\prod_{\ell=1}^{d}t_{i_\ell,1+((\ell-1)\bmod e)}\right)c^d=F_I(w).
$$

Thus any accepted anchor gives a full compatible witness. The decoder only uses the two base products and the new answers. Computing the phases, checking candidates, selecting and outputting letters costs O_G(n). Simultaneous compatibility of the answers is what guarantees the existence of the witness w used in the proof. Therefore S≤U+O_G(n), U⁺=O_G(n), U≤S+U⁺. These inequalities prove the theorem. The same constructions preserve simultaneous success for the relational problem, with a linear overhead, not necessarily every separate marginal accuracy guarantee.

### A smaller set of n−1 questions

Write A=(A′,u), B=(B′,v). For j outside A ask (A′,j); for j in A\{u} ask (B′,j). The answers are p_j=y_A(w_u^(−1)w_j) or y_B(w_v^(−1)w_j). With r_u=1 obtain r_j=w_u^(−1)w_j by first computing all outside A, including r_v, then the remaining letters. Inverse conversion also costs O(n). If one also gives w_u, this reconstructs a full witness directly. Consequently the n−1 queries measure relative search cost up to O(n); adding the anchor measures full search up to O(n). The longer phase-based construction above removes the need to request an anchor, including ambiguous fibres. If the prefix already separates all d-products, completion is functional; otherwise a relational formulation is needed.

## 2. Exact deletion of redundant output gates

A separate principle produces a large structured suffix that consumes one gate per output with a witness but can be charged away without a witness.

Let a circuit have L distinct output functions on the original promise, none of them an input or a constant. Then they are carried by L distinct gates. Restrict its inputs by free substitutions (constants or copies of a new task's input wires). If the L outputs reduce to b distinct functions and selecting these solves a task of cost S, then the original circuit has at least L−b+S gates. Proof: in each equivalence class keep the first output gate in topological order; redirect every later output gate in that class to the first, in all its uses. Correctness follows inductively on the restricted promise. This pays for each removed gate exactly once, even if it is also an ancestor of other outputs. The remaining circuit solves the new task.

A robust version permits known alphabet permutations of the outputs after restriction. Absorb the relative permutations into consumer truth tables. The induction preserves the original **simultaneous** success set; it does not follow from independent per-output success claims.

## 3. A padded suffix whose dominant cost cancels

The source §§1–6 starts with a fixed-arity-nine anchored core C, with S1 the cost of reconstructing z_2,…,z_n from (F_C(z),z_1). If the core separates all products, equality on the core fixes z_i z_1^(−1) by comparing two words with common tail. Thus S1≤S+O(n), S≤qS1+O(n) (try q anchors and verify fixed-arity core). On the typical anchored core, S1≥n−2+floor(αn): its first output must read >αn public names even with z_1 known, by local uniformity after fixing two hidden letters; subsequent distinct outputs need new gates.

Add p=floor(sqrt n) auxiliary hidden letters, N=n+p, k=3(a−1), m=N^a, 91≤a≤C0 log n. Let e=30, K=9e=270. The prefix uses O(n) physical lines of arity k, with auxiliary background. From a pair of disjoint auxiliary bases and single replacements, compute anchor phases and the anchor k-th power. Embed each core line at nine positions separated by e, and include replacement variants of the remaining auxiliary positions among the first K. Using the substitution identity above produces the virtual background of repeated anchors, which need not itself be a valid physical line. A shared auxiliary tail cancels. The resulting data determine phasewise core products and anchors, hence all k-products. One call to S1 for phase one suffices: for other phases the data must be conjugates, which can be tested on the core products before selecting one of q anchors. Overhead O(n). Fixing every auxiliary letter to identity reduces each actual prefix line to identity, z_1 or a core product, with no paid gates.

The suffix has groups indexed by i=2,…,n. Every line contains z_i once and k−1 auxiliary indices. Split the auxiliary indices into k−1 disjoint reservoirs, size h=floor(p/(k−1)). The canonical lines choose one from each reservoir; there are (n−1)h^(k−1)>m for the stated range. Also include cyclic rotations. From a reference line, rotate auxiliary letters to move a changed position to the end, replace it using a precomputed ratio, then undo the rotations. A cyclic rotation uses one binary table (u,W)↦uWu^(−1) or u^(−1)Wu. Each newly generated state is an actual requested output, so its gate is charged only once; previously generated states are reused. After reference/ratio preparation costing at most p+k, stop exactly at L=m−|prefix| distinct outputs. Thus

$$
 L\le P^+\le L+p+k,\qquad
 L-(n-1)+S_1\le P\le L+S_1+O(n).
$$

The lower bound holds for every DAG: distinct ordered products over a nonabelian group are distinct functions (different supports: vary a private index; same support: put noncommuting values in a reversed pair). They differ from prefix inputs and witness letters. On the restriction setting auxiliaries to identity, outputs of group i all become z_i, so the deletion lemma removes L−(n−1) gates. Therefore

$$
 S_1-(n-1)-p-k\le P-P^+\le S_1+O(n).
$$

For the anchored core this is Ω(n) and Θ(S1)=Θ(S). If S1/n→∞ the ratio to S1 tends to one. The construction does NOT assume that the optimal two circuits share gates. Rotations do destroy local pair-surjectivity, and the suffix is structured rather than iid. The small fraction of repeated supports in §5.3 does not restore iid behavior.

## 4. Robust restriction variant

Instead of spaced core positions, use contiguous core letters in the auxiliary prefix. The source requires the stronger separating property: if two core product vectors agree up to fixed left/right translations, the same relation holds on every ordered length-d scope. The pair-type proof works with a right coset of a conjugated diagonal subgroup, rather than a normal subgroup. Contiguous embedding means **every actual prefix input** becomes a unary transformation of a core product or z_1 when auxiliary values are fixed arbitrarily. This is important: simplification only of a virtual expression would not suffice.

Two outputs with different supports coincide with probability 1/q; rotations of one support have equality probability at most 5/60=1/12 on A5 (see Note 06 for the full ordered-product bound). For simultaneous success ρ>1/12, output wires are still distinct. Fix auxiliaries at an assignment preserving success ≥ρ by averaging; each group becomes a known permutation of its single hidden letter. The robust deletion lemma then yields

$$
 P_\rho-P_\rho^+\ge \widetilde S_{1,\rho}-(n-1)-p-k,
$$

where the tilde allows fixed output alphabet permutations. For growing arity, the source extends this construction by an injective-tuple graph and a spare auxiliary index, with overhead 2p+k instead of p+k. Exact and robust polynomial lower bounds on the gap follow from order-sensitive counting (Note 06). None is superpolynomial.
