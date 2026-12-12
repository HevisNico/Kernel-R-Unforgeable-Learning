# 02 — Sharp fibre immunity, extensions and transport

**Sources:** increments 29–31; `Kernel-R-transport-et-bit-efface.md`, §§1–6; the later conversation's exact fibre and extension lemmas. The sharp single-fibre proof below is self-contained. The host-wide transport and approximate accounting remain paper results under the stated hypotheses.

## 1. Exact single-product fibre threshold

Let G be a nontrivial finite group, K a field with Hom(G,K⁺)=0, and L≥1. Block degree means the least d such that a function on G^L is a sum of functions depending on at most d different coordinates. Define AI(B_h) as the least degree of a nonzero K-valued function on the full cube that vanishes on B_h={x:x_1⋯x_L=h}.

**Theorem.** AI(B_h)=ceil(L/2). In particular this holds for A5 in every characteristic.

Proof of the lower bound. Induct on L (L=1,2 are immediate since only constants have degree below one). If f has degree d with 2d<L and vanishes on B_h, replace adjacent letters (a,b) by (a′,b′) with ab=a′b′. The difference is a function of the remaining L−2 letters of degree ≤d−1: terms independent of both replaced positions cancel, and every other term loses at least one coordinate. It vanishes on a fibre of length L−2, with a fixed factor intercalated; absorb that factor by translation. For d≥1 the induction hypothesis makes the difference identically zero. Thus f is invariant under every product-preserving adjacent substitution. Such substitutions connect any two words of the same product (successively move each letter's contribution into the next letter). Hence f=φ(x_1⋯x_L).

Let I be the augmentation ideal of K[G]. The class of g−1 in I/I² is additive in g and spans I/I². Hom(G,K⁺)=0 forces I/I²=0 (a nonzero finite-dimensional vector space has a nonzero linear functional), so I^L=I. Since deg f<L, its L-fold mixed reset differences vanish, equivalently the linear extension of φ annihilates all products (g_1−1)⋯(g_L−1), which span I^L. Thus φ is constant. Vanishing on the fibre makes f zero, contradiction. The case d=0 is immediate.

For the upper bound split the word into A of length floor(L/2) and B of length ceil(L/2). The function ψ(A)−ψ(h B^(−1)) vanishes on the fibre and is not identically zero for any nonconstant ψ:G→K (for L=1 interpret the empty product as 1). Its degree is at most ceil(L/2). No division by q occurs.

If Hom(G,K⁺)≠0, χ(x_1)+⋯+χ(x_L)−χ(h) is a nonzero degree-one annihilator. Examples: C60 in characteristics 2,3,5; S3 in characteristic 2. S3 in characteristic 3, C60 in characteristic 0 or 7, and A5 in any characteristic meet the zero-homomorphism hypothesis.

## 2. Robust single-fibre support

If f is nonzero of degree ≤d, 2d<L, then

$$
 \Pr_{x\text{ uniform on }B_h}[f(x)\ne0]\ge q^{-2d}.
$$

Induct using the same adjacent substitutions. If all differences vanish, the augmentation-ideal argument makes f a nonzero constant. Otherwise one nonzero difference has degree ≤d−1; on the remaining product fibre the induction hypothesis bounds its support. Each of the two fixed adjacent pairs has conditional mass q^{-2} in B_h, and a nonzero difference implies one of the corresponding f-values is nonzero. The induction stops at d=0. This is a support-frequency bound, not a bound on the magnitude of f. It does not by itself prove a robust theorem on intersections of many product constraints.

## 3. Acyclic functional extensions

Allow s auxiliary symbols computed by arbitrary binary gates on original letters and preceding symbols, with free fan-out. Measure degree in original and auxiliary symbols; require nonzero **after substituting their actual functions**, not merely as a formal expression in independent symbols. Minimizing over all such extensions with at most s gates, the fibre threshold is

$$
 \min\operatorname{AI}_{s}(B_h)=\max(1,\lceil(L-s)/2\rceil).
$$

Proof. Initially L singleton components contain the original letters. Merge the dependency components of the two parents of each gate; every parent belongs to a single component by induction. Constants merge nothing. There are c≥L−s components at the end. Take a full-cube assignment where the substituted function is nonzero. Leave one original letter free in each component and fix every other letter to that assignment. Every auxiliary symbol becomes at most unary in a free letter, hence extended degree d gives ordinary degree ≤d after restriction. The restricted function is nonzero and vanishes on a c-letter product fibre with constants interspersed. Translations absorb these constants. Apply section 1. Degree zero never gives a nonzero annihilator. To attain the bound, use min(s,L−1) adjacent product contractions, then the split-word construction; unused gates are irrelevant. The equality is a minimum over extensions, not the assertion that every prescribed set of s gates attains it.

For 2d+s<L the same restriction fixes p=L−c≤s letters. Its mass on the original fibre is q^(−p) (at least one free letter remains). Conditional on this event use section 2. Detection ≥ q^(−p−2d) ≥ q^(−s−2d).

There is a general real-field analogue: if a planted public distribution has exact T-wise uniformity and s binary functional extensions are allowed, no nonzero extended-degree d annihilator can exist when s+2d≤T. Contract, fix p≤s coordinates at a nonzero point, and compare the expectation of the square of the remaining degree-d function under the conditional planted and uniform laws. The square has degree ≤2d and the conditional law is (T−p)-wise uniform. Positivity supplies the contradiction. This argument uses real squares; it does not establish a modular version on arbitrary hosts. The resource saturates when the dependency components have merged.

## 4. Local transport on a sparse augmented core

For a fixed-arity host, write E(L')=k|L'|−|U(L')|, where U is the union of hidden indices. The transport manuscript assumes

$$
 E(L')\le c|L'|\quad(0<|L'|\le r),\quad
 1<c<b<k,\quad v_*=\lceil2b\rceil-1,\quad
 k\ge4v_*,\ k>2c,\quad D=\lfloor(b-c)r/2\rfloor\ge k.
$$

It proposes for every public assignment y, including invalid ones, a linear constant-preserving, degree-nonincreasing reduction R_y on hidden functions of degree ≤D, with

$$
 R_y([F_i=g])=[y_i=g],\qquad
 R_y(fh)=R_y(R_y(f)R_y(h))\quad(\deg f+\deg h\le D).
$$

The construction is local: maximize W_T(L')=(k−b)|L'|−|U(L')\T| among ≤r lines for a hidden support T of size ≤D. The inclusion-maximal maximizing closure has ≤|T|/(b−c)≤r/2 lines. Monotonicity and a peeling argument bound the number of shared variables of an eliminable line by v_*. On its private product fibre choose signed weights agreeing with evaluation at the identity on low-degree functions, using injectivity of the restriction map and finite-dimensional duality. Eliminating a line preserves monomials ignoring its private variables, kills terms involving a small number of private variables, and strictly lowers the degree of the others. Anchored monomial normal forms then agree on nested local systems. See the [consistency and multiplication proof](proof-details.md) from §§2–3 of the source. The sharper single-fibre result may improve constants in this local lemma, but the original stated host conditions are retained here rather than silently changing them.

For the anchored core augmented by a reserved line, the proposed small-excess event holds with r=ρn for suitable small fixed ρ, c=5/4, b=3/2, k≥8. Then D=Θ(n). A reserved bit B(F_j) is determined globally by the core but not locally by the reduction with j omitted: the closure of its hidden support can be satisfied together with either value of the bit, by peeling the small augmented subsystem.

A native wire w has hidden degree d(w)=max_a deg_z[w(F_C(z))=a]. If every gate's parents have total degree ≤D, reduction through the truth table is an induction showing every computed indicator reduces to a scalar. The nonlocal output contradicts this. Thus some wire has degree >D/2. For the first low-degree nonlocal wire at any threshold k≤d≤D/2, cut its ancestor paths at the previous low-degree wires P. Those wires are local. Expanding the subcircuit's table as a sum of products of distinct boundary indicators gives

$$
 \sum_{u\in P}d(u)>D,\qquad |P|>D/d.
$$

Its high-degree internal gates number at least |P|−2 by connectivity. This treats fan-out but is a single-return bound; it cannot be summed over thresholds or outputs without proving disjoint charges.

## 5. Robust exactification (increment 31)

A nonzero hidden function of block degree ≤d has support probability ≥q^(−d) on the full hidden cube: use a maximal anchored support and reset differences. For indicator-vector approximants P_{w,a} of degree ≤d and joint per-wire error ε, gate defects

$$
 P_{w,t}-\sum_{a,b:g(a,b)=t}P_{u,a}P_{v,b}
$$

have degree ≤2d and error support at most 3ε (or 2ε+η at the final target, where η is prediction error). If max(3ε,2ε+η)<q^(−2d) and 2d≤D, all defects vanish identically; induction forces actual gate identities and scalar reduction, a contradiction. Approximants need not be one-hot initially. The proof does not union over gates. The error threshold is exponentially small, not a constant-error lower bound.

Conditional retained-wire accounting also gives max d(w)≤(2s_d+1)d, with s_d the number of wires that lack degree-d representations on the realised fibres of earlier retained values. For approximate versions use the global error convention of increment 31, not a per-fibre assumption after arbitrary conditioning. This only yields a linear charge at fixed d.

## 6. Limits and a masking control

A nonconstant function of a long group product has maximal block degree L under Hom(G,K⁺)=0, by the augmentation-ideal proof, yet is computable with O(L) gates. High degree is not high size. Moreover, on an augmented input with an independently computed high-degree Boolean mask M, represent a Boolean wire w by (1−M)w and Mw. AND/OR can be evaluated separately in the two rails; NOT is implemented as M−Mw or (1−M)−(1−M)w within its rail. A constant-factor simulation keeps nonzero masked values at high degree until the final OR. A single low-degree return can therefore contain arbitrarily many shared computations. This is an illustrative control, not a theorem about the original unaugmented iid host.

A5's arbitrary native tables can be implemented by fixed group words with products, inverses and constants (functional completeness; the transport note §6.1 supplies the finite-group argument). This preserves polynomial versus superpolynomial size, not exact gate coefficients. It does not imply that word length after expanding a shared circuit is a lower bound on circuit size.
