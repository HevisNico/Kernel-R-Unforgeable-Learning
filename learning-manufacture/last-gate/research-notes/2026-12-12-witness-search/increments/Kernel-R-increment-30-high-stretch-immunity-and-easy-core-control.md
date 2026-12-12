# Kernel-R — increment 30: high-stretch immunity, product-fibre immunity and a planted easy-core control

11 December 2026. **Research note for arbitration. No sufficient unrestricted circuit lower bound, no general size-to-degree transfer, and no resolution of NP ⊄ P/poly.** This pass follows the reviewer's request to move the exact/robust immunity question to the M2 high-stretch ensemble. It proves exact AI at any fixed degree d for a subregime of that ensemble, κ>(d+1)a, with a quantitative small-error consequence. In particular it proves modular AI(4) for κ>5a, **not** for all κ>2a or for the three-chunk family κ=3(a−1). It also attacks the proposed short route through a size-to-degree transfer. The product-fibre control raised in the review has no annihilator up to one third of its length even in modular characteristic for a perfect group, despite a linear circuit. A stronger control within the high-stretch framework publishes no witness, has a deterministic easy decoding core, and retains perfectness, growing-wise uniformity and absolute punctured rigidity. With greater arity it has modular AI(d) as well. These controls distinguish the immunity statements from the missing general-circuit lower bound; they do not refute a theorem specific to the fully iid host ensemble.

## 0. Setting

Let G be a fixed finite nontrivial group, q=|G|, e its identity, and K a field with Hom(G,(K,+))=0 unless otherwise stated. For A5 this holds in every characteristic. H consists of ordered scopes of fixed arity κ with distinct indices in [n], and F_H(z) is the corresponding ordered product word. The high-stretch parameters are fixed a>2, m=floor(n^a), κ>2a. All constants, including a, κ and the degree d, are fixed before n tends to infinity. The fully iid ensemble samples m uniform ordered distinct-index scopes independently. Since κ>2a, no unordered-support repeat occurs with probability 1−o(1); statements proved with probability 1−o(1) in the iid model therefore transfer to the simple model. We use the block-degree, anchored-decomposition and R-AI definitions of [HOST-MAP, merged PR #56, §3.1–3.2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md). M2, the general-circuit target, the alphabet-gate model and the twin/verification controls are those of increments 25–27. The earlier linear core and puncture result is increment 28; the augmentation-ideal and claw arguments are increment 29. The reviewer's reports about the repository and Lean work are not independently re-audited here.

Every K-valued function Q on G^m of block degree ≤d has the unique anchored expansion

    Q(y) = Σ_(S⊆[m], |S|≤d) h_S(y_S),

with h_S zero when any argument is e. The group algebra A=K[G] decomposes as Ke⊕I, where I is the augmentation ideal. As in increment 29, I/I² is spanned by g−e mod I² and g↦g−e mod I² is an additive group homomorphism. The Hom hypothesis gives I²=I and hence I^r=I for r≥1. In particular, if some hidden letters in an ordered product are free and the remaining letters are arbitrary fixed constants, taking alternating reset differences in all r≥1 free letters maps the anchored functions of the product injectively. Indeed the resulting rows span I by multiplication of r copies of I interleaved with invertible group constants. Tensor products of these maps are injective on functions anchored in every output block. This holds even when char K divides q.

## 1. Exact AI in a high-stretch subregime, by excess rather than by cycles

For a line set L put

    ex(L)=κ|L|−|U(L)|,

where U(L) is the union of its hidden indices. Each index of multiplicity h≥1 contributes h−1 to this excess. In contrast to the bounded-degree ternary regime, there are many short incidence cycles in the high-stretch ensemble. We will not ask for acyclic unions of small supports.

**Lemma 1 (small-set excess).** For every fixed positive integer d, the iid high-stretch host has, with probability 1−o(1),

    ex(L) ≤ a|L| for every |L|≤2d.                     (E_d)

Proof. For l≤2d and an integer r>al, the event of l scopes with union size at most u=κl−r is bounded by

    binom(m,l) binom(n,u) (u/n)^(κl) = O_(a,κ,d)(n^(al−r)).

The bound on the probability that a scope lies in a fixed u-set is valid for sampling without replacement inside that scope. There are finitely many relevant l,r; each exponent is strictly negative. Union bound. ∎

This controls total multiplicities, not the number of short cycles. For example even many two-line intersections are allowed. The following deterministic argument uses exactly (E_d).

**Theorem 2 (private-probe extraction).** Suppose κ>a(d+1) and (E_d) holds. Then every nonzero function Q of block degree at most d has nonzero pullback to G^n. More quantitatively, for d≥1,

    Pr_z[Q(F_H(z))≠0] ≥ q^(−d(floor(a(d+1))+1)).         (1)

Thus on typical high-stretch hosts, AI_p(d) holds for all p with Hom(G,F_p)=0 in this arity regime; R-AI_p(d,ε) holds for ε strictly smaller than the right side of (1). For d=4 the sufficient condition is κ>5a. The error bound is independent of κ in this regime, though it becomes extremely small for large a or d. It is not the useful constant-error robust target, nor a FOOL statement.

Proof. Choose a nonzero anchored component h_T of Q with maximum support cardinality s=|T|≤d. The constant case is immediate, so s≥1. Write E=ex(T). A variable private to a line of T means it lies in no other line of T. Each line j∈T has at least κ−E private indices: every nonprivate index of j contributes at least one to the excess. Since E≤as and κ>a(d+1)≥a(s+1), choose

    R = floor(a(s+1)−E)+1

private indices P_j on each j∈T. In particular R>a, and these s sets are disjoint. They may be chosen arbitrarily among the private indices. Let P be their union.

Consider any other support T' of a nonzero component of Q. Put k=|T\T'|≥1 and l=|T'\T|≤k by maximality of s. If U(T') covered P, then the Rk selected indices private to the omitted lines would each occur at least once in a new line in T'\T. These are distinct indices. Thus ex(T∪T')≥E+Rk. But

    E+Rk > E+k(a(s+1)−E)
           = a(s+k)+(k−1)(as−E)
           ≥ a(s+l).

This contradicts (E_d), since |T∪T'|=s+l≤2d. Therefore U(T') misses some index of P. The full alternating reset difference in the selected variables P kills every term except h_T. Unlike the forest proof of increment 29, it needs no case analysis of the possible short cycles or claws. It also does not require the selected T to maximize its hidden union.

Fix arbitrarily all hidden letters outside P, including all shared letters of T. For each j∈T the selected variables occur only in its own line among T, interleaved with fixed constants. The surviving derivative of h_T is nonzero as a function of the selected variables, by the augmentation-ideal tensor injection in §0. Consequently the restriction of Q∘F_H to those variables is not the zero function for **every** assignment of the exterior letters. At least one of the q^(sR) settings is nonzero. Averaging proves a lower bound q^(−sR), and sR≤d(floor(a(d+1))+1) gives (1). ∎

The proof is valid simultaneously for all fields satisfying the Hom hypothesis. It uses no random choice depending on Q in the host event. One must not replace κ>5a by κ>2a for d=4: the probe count may then exceed the private-variable count, and the proof stops. The fixed-degree excess lemma does not imply the needed stronger cover condition at the lower arity. Increasing κ here also increases the M2 verification coefficient; it does not prove a bound above that coefficient.

## 2. A direct obstruction to size-to-degree from a single long product fibre

The reviewer noted the linear circuit deciding the product-one fibre. Here is a modular immunity theorem for that very example. It shows quantitatively why perfectness and growing exact degree alone do not imply a size-to-degree bridge. This theorem concerns a subset of G^L, not the full high-stretch host image.

**Theorem 3 (product-fibre immunity).** Under Hom(G,K)=0, let

    B_h={x∈G^L: x_1⋯x_L=h}.

If L≥3d, no nonzero function of block degree ≤d on G^L vanishes on B_h. More generally, for a nonzero degree-≤d function with d≥1 and uniform x on B_h,

    Pr[Q(x)≠0] ≥ q^(−(3d−1)).                           (2)

The statement also holds for a product with arbitrary fixed group constants interleaved among the L variables. Such constants, and the target h, can be absorbed by coordinatewise bijections, which preserve the block-degree spaces and the uniform conditional law.

### 2.1. A local degree-one tensor certificate

Consider the group-algebra tensor corresponding to the signed combination of product-one triples

    [x,y,(xy)^−1] − [x,e,x^−1] − [e,y,y^−1] + [e,e,e].

Here brackets mean basis tensors in A⊗A⊗A. Its constant component in the decomposition A=Ke⊕I is zero. Its degree-one components at positions one and two are zero, and at position three the component is

    (xy)^−1 − x^−1 − y^−1 + e = (y^−1−e)(x^−1−e).

These elements span I²=I. Thus for any prescribed u∈I there is a tensor in the span of product-one triples with constant part zero and degree-one part equal to u at the third position only. By cyclic permutation, which preserves the product-one condition, the same statement holds at either of the other positions. All higher components are unconstrained.

### 2.2. Noncrossing triples around an arbitrary support

It suffices first to handle h=e. For a target set S of s positions, choose 3s positions including S. Temporarily call the s target positions T and the 2s others H. There is a partition of this ordered list into triples with one T and two H in each, such that every triple is consecutive in the list after the preceding triples have been deleted. Indeed for s≥2, if no two H are consecutive there are at most s+1 H, contrary to 2s>s+1. A consecutive H-run of length at least two adjacent to a T supplies a triple. Delete it and repeat. For s=1 the remaining three positions form the required triple. This is a deletion-order/noncrossing property, not merely a partition into arbitrary interlaced triples.

For each triple, take the certificate of §2.1 with the degree-one component at its target position equal to an arbitrary chosen u_i∈I. Form the tensor product of these certificates, placing each factor in its original positions, and put e at all unused positions. Every pure basis tensor in this combination has product e: remove the product-one triples in the indicated order, so a deleted block contributes identity when its entries become consecutive. Noncommutative product order is respected. The resulting signed tensor is therefore supported on B_e. Each triple certificate has zero constant part, and its degree-one part is at its target alone. Consequently the full tensor has no component below degree s, and its component of degree s is exactly the prescribed tensor of the u_i on S (and e elsewhere). All other components have degree >s.

Let h_S be a nonzero anchored component of Q of maximum degree s. Some choice of the u_i on S pairs nontrivially with it, since the pairing between I and the anchored functions is nondegenerate. A degree-≤s function annihilates all components above degree s in the tensor decomposition. Pairing Q with the constructed product-one tensor therefore gives a nonzero value. In particular Q does not vanish throughout B_e. This proves the exact statement, including noncontiguous S.

For (2), keep 3s positions including S and fix the other letters arbitrarily. The resulting function is nonzero: its top anchored component on S is unchanged, as no higher nonzero component contains S. Absorb the fixed interleaved letters into the 3s remaining variables by coordinatewise bijections. The exact statement just proved supplies a nonzero value on the required fibre of those variables. There are exactly q^(3s−1) such assignments for each fixed exterior. Under the uniform fibre law, each exterior assignment has that same number of extensions, and the conditional law is uniform. Thus the nonzero fraction is at least q^(−(3s−1))≥q^(−(3d−1)). ∎

For any nontrivial G a nonzero annihilator of B_h exists at degree ceil(L/2): compare a nonconstant function of the product of the first floor(L/2) letters with that same function of h times the inverse product of the other letters. On the full alphabet the two halves vary independently. Hence under the Hom hypothesis the minimum degree lies between floor(L/3)+1 and ceil(L/2) (for L≥2). We do not settle the gap. The lower bound holds for every prime p for A5. The product fibre itself has a native linear circuit: successively multiply the letters, and test the final product. The example therefore has strong, growing exact immunity and the robustness (2) without any circuit lower bound above linear. This does not refute a bridge requiring the specific high-stretch host structure, but it does refute a generic perfectness-plus-AI size-to-degree implication for unrestricted circuits that would yield a nonzero annihilator of degree ≤L/3, or a near-annihilator at error smaller than (2).

### 2.3. A useful coefficient version

For a block of L hidden variables x, let p(x) be their product with interleaved fixed constants. Let V_r be the space of functions f(g,x) anchored in g (f(e,x)=0) and of block degree ≤r in x for each fixed g. Let W_<R be the space of functions of x of degree <R. If r≤R−1 and L≥3(R−1), the linear map

    V_r → Fun(G^L,K)/W_<R,
    f ↦ [x ↦ f(p(x),x)]

is injective. For if the pullback equals some P of degree ≤R−1, then for every g the function f(g,x)−P(x) vanishes on p(x)=g, and has degree ≤R−1. By Theorem 3 it is identically zero. Taking g=e shows P=0, then f=0. Tensor products of these quotient maps are also injective. This is a local, exact way of eliminating coefficients depending on a few hidden letters; it is not the proposed elimination of arbitrary circuit gates.

## 3. A stronger high-stretch control: an easy planted decoding core

We now construct high-stretch hosts over the actual nonsolvable group A5, not a solvable twin. They contain an O(n)-line core which makes search unconditionally cheap. Yet they retain several of the very structural properties proposed to distinguish hard images from the product-fibre example. The family is deliberately **not fully iid**. Its purpose is to test the hypotheses of any proposed general size-to-degree theorem, not to assert an upper bound on the fully iid ensemble of increments 25–28.

Take fixed integer a≥4 and κ>2a. Include the consecutive ordered windows

    C_i=(i,i+1,...,i+κ−1),  i=1,...,n−κ+1,

as the first O(n) lines C. Fill the remaining m−|C| lines R with iid uniform ordered distinct-index κ-scopes. This law has distinct unordered supports with probability 1−o(1): random suffix repeats have expectation O(n^(2a−κ)), and coincidences with one of the fixed window supports have expectation O(n^(a+1−κ)). The windows themselves are distinct. All subsequent high-probability statements refer to this mixed law, with optional simplicity conditioning.

### 3.1. Unconditional search and the M2 verification ceiling

For any public values on the windows, every assignment of the first κ−1 letters has a unique extension to all n letters satisfying the windows: scan i in order, solving the new last letter from the prescribed product and the previous κ−1 letters. In particular the window projection is surjective, and there are exactly q^(κ−1) window witnesses for every window word. This is a constant for fixed κ.

Use a separating prefix of O_(G,κ)(n²) random suffix scopes for all complete κ-scope products, as in increment 25 or increment 26, §1.1. This property holds with probability 1−o(1) since the suffix has length n^a−O(n), a>2; the proof uses the single-replacement identity and union over q^(2n) pairs. The prefix is advice for a fixed host. Generate the constant number of window candidates and test each on this prefix. If none agrees, reject. Otherwise choose any agreeing candidate. On a YES word all matching candidates predict the same full image: their suffix prefix agrees, hence their products agree on all possible scopes, including the actual suffix and windows. On a NO word verification of any candidate rejects. Thus exact membership is decided and a witness found on YES words. No actual hidden letter or hint is an input. On a fixed good host the native search core costs O_(G,κ)(n²), by unrolling the recurrences, the prefix tests and constant-size selection among q^(κ−1) candidates. The constants are not practical for large κ.

Precompute all ordered group products of at most a−1 hidden letters in O_G(n^(a−1))=o(m) gates. With b_κ=ceil(κ/(a−1)) chunks per scope, verification takes b_κ−1 product gates, one comparison and one conjunction gate per output amortized. The complete exact predicate has unconditional native circuit size

    (b_κ+1)m + o(m).                                    (3)

This is exactly the available M2 verification coefficient for that arity. If 2a<κ≤3(a−1), it is 4m+o(m). The extra window core has removed the search cost, not changed the verifier basis. The finite-alphabet gates can perform arbitrary binary functions, as in increment 26.

### 3.2. Growing-wise uniformity survives the easy core

**Proposition 4.** For every fixed

    0<β<(κ/2−a)/(3κ/2),                                (4)

the mixed host has, with probability 1−o(1), a private variable in every nonempty set of at most floor(n^β) lines. Consequently F_H(U_G) is floor(n^β)-wise uniform for every finite group G.

Proof. Set k=floor(n^β). No nonempty set consisting only of windows is stuck: the earliest start index belongs to just one of the selected windows. Suppose a stuck set consists of s≥1 random suffix lines and r≥0 windows, s+r≤k. Form the interval components of the selected windows, joining windows that overlap. The leftmost index and the rightmost index of each component are distinct and private among the selected windows. Since the full set is stuck, both indices must occur in selected random lines. Each interval component spans at most κ r indices. Now consider the κs random slots (occurrences, not distinct indices). Each slot must have a different random slot within index distance κk: if its index is outside the window union, it must appear in another selected random line; if inside a component, at least one of the two distinct extremes supplies another random occurrence at distance at most κr. This is a necessary clustering event on the random slots alone, independent of how the selected windows were chosen. For r=0 it requires exact repetitions of indices, which also implies the stated event.

Fix the s random lines, L=κs slots. In the graph joining slots at distance ≤κk in their sampled indices, there can be no singleton component. Thus there is a spanning forest with at most L/2 components and at least L/2 edges. There are at most (L+1)^L rooted forest descriptions, choosing a parent slot or a root mark for each vertex (this overcounts). Expose the slots along the forest from its roots. Sampling each scope without replacement implies that each not-yet-exposed slot, conditional on all earlier exposed slots, is uniform on at least n−κ+1 indices. Each required forest edge therefore has conditional probability at most (2κk+1)/(n−κ+1)≤C_κ k/n. This bound can be multiplied along the forest. Union over choices of s lines and forest descriptions bounds the probability of any stuck set by

    Σ_(s=1)^k m^s (κs+1)^(κs) (C_κ k/n)^(κs/2)
      ≤ Σ_(s=1)^k [C'_κ n^(a−κ/2) k^(3κ/2)]^s = o(1),

by (4). In particular there is no extra union over n^r choices of windows: the clustering event was a necessary condition regardless of the window set. Repeated private-variable elimination gives the exact output uniformity, as in HOST-MAP §2.1. ∎

This is compatible with many short cycles and very large overlaps in the core. It proves that even growing-wise uniformity does not exclude easy search cores in high stretch. For char K not dividing q it also gives exact AI_K(d) up to 2d≤k: decompose each coordinate function space orthogonally into constants and mean-zero functions under the nondegenerate normalized uniform pairing. Its tensor decomposition is nondegenerate on the degree-≤d space. For any nonzero Q choose R of degree ≤d with E_U QR≠0 over K. The k-wise uniformity implies E_F QR=E_U QR, so Q∘F cannot vanish. For A5 this covers every prime p≥7 and every such d, even in the three-chunk coefficient-4 family. It does not by itself cover p=2,3,5.

### 3.3. Absolute rigidity and punctures also survive

For κ coprime to exp(A5)=30, the mixed host has a stronger all-pairs metric statement than merely typical planted rigidity. Fix a constant puncture budget b. With probability 1−o(1), there exists a constant c=c_(G,κ,b)>0 such that, simultaneously for every S⊆[n] with |S|≤b and every z,w∈G^n,

    d(F_(H\N_H(S))(z),F_(H\N_H(S))(w))
          ≥ c (m/n) |{v∉S:z_v≠w_v}|.                 (5)

Here the distance counts mismatched surviving lines and N_H(S) denotes all lines incident to S. In particular deleting any constant number of vertex stars preserves exact injectivity on the remaining letters. This also supplies a linear relation between fractional output violations and hidden Hamming distance, uniformly over adversarial pairs, not just nonexceptional planted words.

Proof. Fix S,z,w and put D={v∉S:z_v≠w_v}, u=|D|>0, N=n−|S|. If u≤N/2, a uniform suffix scope avoiding S and meeting D exactly once gives different products by the Latin property. Its probability is bounded below by c_1 u/n for a positive constant c_1, for all sufficiently large n: avoidance of S has probability at least 1/2, the one marked slot has probability u/N, and the other κ−1 distinct slots can avoid D with conditional probability at least 1/3 at each step. If u>N/2, some nondiagonal pair-letter type (g,h) occurs on at least N/(2q²) of the surviving vertices. A scope entirely from that type has unequal products, since g^κ≠h^κ by invertibility of the power map when gcd(κ,exp(G))=1. The probability of that event is bounded below by a positive constant, hence by c_2 u/n. Choose the smaller bound. Independent suffix scopes thus give a binomial mismatch count of mean Ω(m u/n) (including the avoidance requirement). Chernoff failure for falling below half that mean is at most exp(−c_3 m/n). Union over q^(2n) pairs and at most (b+1)n^b masks costs o(1) since a>2. The fixed window lines can only increase the surviving mismatch count. This proves (5). ∎

The bounded-degree O(n) separating-sample property of increment 28, if used with its hypotheses, can also be taken from the iid suffix alone; appending the fixed windows does not interfere with its construction. That prior theorem is not needed for the decoder above, which uses the older O(n²) prefix. For all sufficiently large a there are κ coprime to 30 with 2a<κ≤3(a−1). Thus the perfect group A5 has easy high-stretch hosts with the original 4m+o(m) verification ceiling, growing-wise uniformity, absolute all-pairs distance and puncture guarantees, and exact nonmodular immunity at growing degree. This does not refute a theorem for the fully iid ensemble or one using stronger modular robustness at this same arity.

## 4. Modular AI also survives the easy core at greater arity

There is a useful exact all-characteristic strengthening of the control. It uses the product-fibre coefficient lemma, rather than assuming that the private-probe argument of §1 applies to the densely overlapping windows.

**Theorem 5.** Let b_0=2a, d≥1 fixed, and κ≥a+(4d−1)b_0. With high probability the mixed host has AI_K(d) simultaneously for every K with Hom(G,K)=0. For A5 this includes all primes. It also has the elementary R-AI_K(d,ε) for ε<q^(−κd). The unconditional verification bound (3), growing-wise uniformity and (for coprime κ) absolute rigidity still hold. At d=4 the sufficient arity condition is κ≥31a. This is a deliberately conservative parameter, not the original κ=3(a−1) family.

Proof, structural event. With probability 1−o(1) every pair of distinct random suffix scopes shares at most b_0=2a indices: the probability of a shared set of size b_0+1 is O_κ(n^(−b_0−1)) per pair, and there are O(n^(2a)) pairs. Also every random scope has a subset of at least κ−a indices separated from each other by distance >κ in the index order. Indeed join its κ slots at distance ≤κ; if the number of vertices minus the number of connected components is ≥a+1, there is a forest of a+1 such proximity edges. For a given forest, the probability of those edges is O_κ(n^(−a−1)), by the conditional slot exposure argument of Proposition 4. There are only constantly many forests for fixed κ, so union over the O(n^a) suffix scopes gives o(1). On the good event choose one index per component; all chosen indices are mutually at distance >κ. A window of length κ meets at most one of them.

Suppose a nonzero anchored degree-≤d Q vanishes on the image. Let s be the largest number of suffix lines in any nonzero anchored support. If s=0, Q is a function only of window outputs and their projection is surjective by §3.1, a contradiction. Otherwise choose a suffix set T of cardinality s occurring in a nonzero term. Group all terms with suffix part exactly T into

    K_T(y_T,y_C).

This is anchored in each y_j, j∈T, has degree at most d−s in the window outputs, and is nonzero by uniqueness of the anchored decomposition. For each j∈T choose the separated indices just constructed and remove all indices in the other T lines. Call the remainder P_j. Then

    |P_j|≥κ−a−(s−1)b_0,

and the P_j are pairwise disjoint. A window meets each individual P_j at most once, even though it can meet more than one of the different blocks. Freeze all hidden letters outside P=∪_(j∈T) P_j arbitrarily. The chosen suffix output y_j now has product form p_j(x_j) on its private block x_j∈G^{P_j}, with interleaved fixed constants; the window outputs are functions of the x blocks. As a function K(g_T,x) with g_T independent, the substituted K_T is anchored in every g_j and has degree ≤r=d−s in each block x_j separately. This follows because each window coordinate depends on at most one variable in a given block and each term uses at most r window coordinates. It does not require the window functions to be independent of one another.

Set R_s=s b_0+d−s+1. For every j∈T select an arbitrary R_s-element subset D_j⊆P_j. Apply the reset difference on the union of the D_j to Q∘F_H. Any term whose suffix part is not T omits some j∈T by maximality of s. If that term uses t≤s suffix lines, it touches at most t b_0+(d−t)≤s b_0+d−s=R_s−1 of the indices in P_j: each of its suffix lines shares at most b_0 indices with j and each of its window lines touches at most one. It therefore misses at least one selected variable in D_j and is killed. Thus all the indicated derivatives of K(p_1(x_1),...,p_s(x_s),x) vanish, for **every** choice of the D_j. In the unique anchored expansion on the x variables, this means there is no nonzero component of degree at least R_s in every block simultaneously. Equivalently, the image of that pullback in the tensor product of the block function spaces modulo their degree-<R_s subspaces is zero. This equivalence follows directly from the anchored basis and does not require any probabilistic independence of the output functions.

The arity assumption gives |P_j|≥3(R_s−1): the needed inequality is κ≥a+(4s−1)b_0+3(d−s), whose right-hand side is largest at s=d since b_0≥1. Also r≤R_s−1. For each block, the coefficient quotient map of §2.3 is injective. The function K belongs to the tensor product of those domains by its anchoring in each g_j and its separate block-degree bounds. Hence the tensor product of the injective maps proves K(g_T,x)=0 identically. This holds for every frozen exterior assignment. Therefore K_T(g_T,F_C(z))=0 for all independent g_T and all hidden z. Surjectivity of the window projection implies K_T≡0 on its full alphabet, contradiction. ∎

The small-error consequence follows because Q∘F_H is nonzero and has hidden block degree at most κd. A nonzero degree-D function is nonzero on at least q^(−D) of its full alphabet: fix the exterior of a maximal nonzero anchored component, which leaves that component unchanged, so there is at least one nonzero choice in each resulting subcube. This is the same elementary support argument as in increment 29. We do not obtain dense-polynomial FOOL or a useful constant-error version of R-AI. Theorem 5 concerns a different, higher-arity easy control; its modular conclusion is not established for κ≤3(a−1).

## 5. What these controls say about the proposed bridge

The positive target on the actual iid ensemble is Theorem 2, at κ>5a for d=4. Its proof uses a host property absent from the easy window construction: small-set **excess**, not merely the existence of a private variable. In a set of l consecutive windows the excess is (κ−1)(l−1). This can exceed al even for l fixed, whereas (E_d) holds on the fully iid ensemble. More generally, for fixed b>a with b<κ, the same iid union bound gives ex(L)<b|L| simultaneously for all nonempty |L|≤n^β when β>0 is sufficiently small, e.g. β<(b−a)/(b−1). Indeed for l≤n^β and u=floor((κ−b)l), the probability bound for an excessively small union is at most [C_κ n^(a−b) l^(b−1)]^l, using the elementary binomial estimates and κl−u≥bl. Summation gives o(1). Take b<κ−1, possible for a>2 and κ>2a. A decoder which knows k_0 initial hidden letters and then makes l new one-unknown Latin discoveries uses l distinct lines with union contained in the k_0+l known indices; their excess is at least (κ−1)l−k_0. Hence for l≤n^β it needs k_0>(κ−1−b)l on the good iid hosts. This excludes constant- or logarithmic-seed peeling across that window; it is not a bound for unrestricted circuits or even all nonlinear decoding cores. The mixed host escapes by its deliberately large local overlaps.

The product-fibre theorem is a direct negative control for a generic size-to-degree implication even for perfect G and arbitrarily high exact immunity. The mixed high-stretch control gives an additional warning in the appropriate search/verification framework: many of the proposed structural hypotheses (perfectness, growing-wise uniformity, absolute punctured rigidity, even modular immunity at higher arity) can hold while the public search core is easy and the entire predicate stays at the unconditional verification ceiling. Merely strengthening the degree statement does not by itself charge the search core. A size-to-degree theorem meant for the original M2 family must use something not shared by the easy control, for example the genuine iid small-set excess condition together with a new argument about arbitrary functional reuse. This note proves no such argument. It does not say that the listed properties are sufficient or necessary for a general lower bound, nor that an iid-host bridge is false. At the original coefficient-4 arities we only establish growing exact AI for the nonmodular primes in the easy control; the modular d=4 theorem for the pure iid ensemble is also still open here for those arities.

In particular, none of the following substitutions is legitimate: replacing a circuit by a formula without a justified size bound; treating internal gate variables as independent or as free oracle gates; using degree in the extended variables as degree in the public word; deriving a constant-error robust statement from (1) or (2); adding the cost of the verifier to a lower bound that already charges its host-dependent wiring. The sought general size-to-degree transfer would have to survive arbitrary depth and reuse and fail precisely when the true search oracle is supplied. We have not proved that transfer, or found a shorter complete route to NP⊄P/poly.

## 6. Executed finite checks and reproduction

The standalone [`Kernel-R-increment-30-immunity-and-easy-core-check.py`](../checks/Kernel-R-increment-30-immunity-and-easy-core-check.py) uses Python 3 and NumPy, exact finite-group multiplication and exact modular elimination. Its actual output is [`Kernel-R-increment-30-immunity-and-easy-core-results.json`](../checks/expected/Kernel-R-increment-30-immunity-and-easy-core-results.json). The checks are deliberately finite checks of the proof ingredients, not experiments claiming an asymptotic circuit lower bound.

- On A5 product-one triples, the degree-one evaluation matrix has all 178 columns independent over each of F2,F3,F5,F7 (512 actual fibre rows used as a rank certificate in each case). On the six-letter product-one fibre, degree-two ranks are 73/73 for C3/F2 and 406/406 for S3/F3. Negative modular controls C3/F3, S3/F2 and A4/F3 at length three and degree one each have rank deficiency one, as predicted by an additive homomorphism. Full rank on a sampled row subset is an exact certificate for the full matrix; the deficient cases use all rows. No dense A5 quartic rank computation is claimed.
- The noncrossing triple partition is tested on every target subset of size s in 3s positions, s=1,...,6, in 22,164 cases. For each case an actual A5 product-one assignment is assembled on the deletion-order triples and checked in the original order. The proof of the tensor-span theorem is separate from these finite checks.
- The coefficient quotient map of §2.3 at L=3, r=1, R=2 has rank 14/14 for C3/F2 and 80/80 for S3/F3. The C3/F3 control has rank 11/14. These matrices are computed from exact reset differences.
- The private-probe lemma is checked on a constructed 12-line arity-eight host whose shared-index graph is cubic, including cycles. At a=3/2 and d=4 it satisfies (E_d). All 3,796 line subsets of size at most eight and all 462,594 ordered competing-support cases in the checker pass. This is not a random M2 host; the check audits the deterministic lemma, not the random excess estimate.
- The interval-clustering necessity of Proposition 4 is checked on all line sets of size at most four in four small mixed hosts (36,432 sets total). These include 13 deliberately possible stuck sets, all satisfying the necessary clustering property. The asymptotic claim follows from the separate forest-count proof. The six tested power maps x↦x^κ for κ=7,11,17,31,37,43 are all bijections on A5.
- Six public-only window decodes on A5, arity three or four, n=32,40,48 at each arity, with 400 random suffix lines and a 64-line prefix: the solver enumerates respectively 3,600 or 216,000 seeds, generates every window-compatible word, and filters on the prefix. Exactly one candidate remains in every case; it is the planted word and passes full verification. Corrupting the last suffix output without changing the prefix gives a rigorously NO word on each host, since the prefix candidate is unique. All six NO words are rejected. The decoder does not receive W. These small arities and sizes are **not** in the asymptotic high-stretch hard regime; they verify the window mechanism and the exact YES/NO distinction, not the universal random-prefix or metric estimates.

Run from the same directory:

    python3 Kernel-R-increment-30-immunity-and-easy-core-check.py

All stated finite checks were executed. The paper proofs, in particular the all-characteristic mixed-host theorem and the random small-set estimates, require independent review. No external novelty claim, no new literature search, no Lean compilation. The previous review's proposed shorter general-circuit bridge remains open.
