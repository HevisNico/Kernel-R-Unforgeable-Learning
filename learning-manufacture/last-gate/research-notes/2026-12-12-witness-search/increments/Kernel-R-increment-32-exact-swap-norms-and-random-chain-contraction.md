# Kernel-R — increment 32: exact swap norms and a shorter random-colour chain contraction

> This calculation uses the hypotheses in [Note 03](../notes/03-restricted-circuit-lower-bounds.md). See the [source map](../SOURCES.md) for proof dependencies.

11 December 2026. **Research note for arbitration. No superpolynomial circuit lower bound.** This note reviews and strengthens the local operator argument in the supplied French note `Kernel-R-RO-et-partage.md`, especially §§5.2–5.4. The new result replaces the finite-subgroup pigeonhole argument in the unary-side-leaf chains by a uniform one-step mean-square contraction. The global RO/forest/DAG conclusions still rely on the combinatorial and conditioning arguments in the supplied note. No independent Lean formalization or complete verification of every asymptotic host claim is asserted.

## 1. Exact norm of the two-leaf mixed-colour compression

Let G be a finite nontrivial group of order q. Let V=L²_0(G) with the uniform measure, h=q−1, and let d_* be the least dimension of a nontrivial complex irreducible representation of G. We can complexify the real regular representation without changing any of the operator norms below. Use the same regular translations R_g as in the supplied note, choosing a consistent representation convention. For the two-leaf product with opposite colours, its compressed swap is, up to unitary equivalence,

    M = (1/q) sum_g R_g ⊗ R_(g^-1).

Decompose V_C as a direct sum of nontrivial irreducible representations with multiplicities. On the representation factors U_lambda ⊗ U_mu, orthogonality of matrix coefficients gives

    (1/q) sum_g rho_lambda(g)_(i,j) rho_mu(g^-1)_(k,l)
      = 0                                    if lambda != mu,
      = delta_(i,l) delta_(j,k) / d_lambda     if lambda = mu,

in fixed equivalent unitary bases. The operator on equal representation factors is therefore the swap divided by d_lambda; the multiplicity factors are untouched. This proves the exact norm

    ||M||_op = 1/d_*.

In particular d_*=3 for A5. One way to see the lower bound on d_* is that A5 is perfect and simple: any nontrivial two-dimensional representation would be faithful and determinant one, so each nonidentity involution would map to −I, contradicting its noncentrality. Existence of a three-dimensional irreducible also follows from the five conjugacy classes of A5 and the identity that the sum of squares of the four nontrivial irreducible dimensions is 59 (if every such dimension were at least four, this sum would be at least 64). Hence the exact maximum is 1/3. For a nontrivial finite abelian group d_*=1. The supplied note's particular-vector experiment is consistent with, but is not the proof of, this full operator-norm statement.

## 2. Exact angle between the two pairing projections

Use the vectorization from §5.3 of the supplied note. For one fixed regular subgroup acting on V, let P_Y and P_X be the orthogonal projections on V_C^(⊗4) obtained by independent group averages on the pairs

    Y: (1,3),(2,4),       X: (1,4),(2,3).

**Lemma.** ||P_X P_Y||_op=1/d_* and ||(P_X+P_Y)/2||_op=(1+1/d_*)/2. These are operator norms on the Hilbert space of four tensors, equivalently induced Hilbert–Schmidt norms for maps on matrices on V⊗V.

Proof. In the irreducible decomposition of all four factors, pairwise invariants can occur only for dual representations on the two paired indices. For both pairings to have nonzero projections in the same sector, the first two representations must be the same U_lambda, and the third and fourth must both be its dual. On the representation factors, each pairing projects onto a one-dimensional unit singlet tensor product. Write the unit invariant vector in U_lambda⊗U_lambda* as d_lambda^(-1/2) sum_i e_i⊗e_i*. The inner product of the (13)(24) unit tensor with the (14)(23) unit tensor is 1/d_lambda, by direct summation. The multiplicity factors are not acted on. The other irreducible sectors contribute zero to P_X P_Y. The maximum over lambda is exactly 1/d_*. This argument holds after complexification and hence for the original real operators. For two orthogonal projections with cross norm alpha, the norm of their sum is 1+alpha: for the upper bound apply the block operator for x ↦ (P_X x,P_Y x), whose off-diagonal blocks on the two ranges have norm alpha; equality follows on a pair of principal vectors attaining the cross norm. Divide by two. ∎

Thus for A5 the pairing projections have exact cross norm 1/3 and their mean has norm 2/3. This assertion compares the two colours for the SAME regular subgroup. It does not assert that any two projections attached to different conjugate subgroups have that cross norm.

## 3. Random colours: no repetition of a subgroup is needed

In the notation of §5.3, the two chain maps at one step, after vectorization, have the form

    L_Y = U P_Y V_0,       L_X = U P_X V_0,

where U and V_0 are unitary (orthogonal in the real realization), independent of the colour, and the pair P_X,P_Y is attached to that step's regular subgroup. This follows by extracting the two fixed permutations P,Q from U_b=P R_(g(b)) Q in both of the supplied recurrences. The regular subgroup and the isometries may change arbitrarily between steps, but they must be fixed before the independent colour choices. No common subgroup across steps is assumed.

For any vector x in this Hilbert space, a fair independent colour sigma gives

    E_sigma ||L_sigma x||²
       = <V_0 x, ((P_X+P_Y)/2) V_0 x>
       <= eta ||x||²,            eta=(1+1/d_*)/2.

Successive conditioning therefore gives, for any fixed x and any chain of L such steps with independent fair colours,

    E ||A_L x||² <= eta^L ||x||²,
    A_L = L_(sigma_L) ... L_(sigma_1).

Summing over an orthonormal basis of the four-tensor space of dimension h^4 bounds the squared Frobenius norm of the linear map A_L, and hence its squared operator norm on that Hilbert space:

    E ||A_L||_(HS→HS)² <= h^4 eta^L.

Markov's inequality yields

    Pr[||A_L||_(HS→HS) > 1/(2h)] <= 4 h^6 eta^L.

On the complement, simultaneously for every input operator M on V⊗V,

    ||M_top||_op <= ||M_top||_HS
                 <= (1/(2h)) ||M_bottom||_HS
                 <= (1/2) ||M_bottom||_op.

The last inequality uses dim(V⊗V)=h². The favourable event is uniform in M_bottom, not an expectation depending on a particular starting vector.

For A5, h=59 and eta=2/3. The length

    L = ceil( ln(8*59^6) / ln(3/2) ) = 66

is sufficient for probability at least 1/2 of the factor-two contraction. At L=66 the explicit failure bound is approximately 0.402855190423. The arithmetic was evaluated separately; the local operator identities are paper deductions, not numerical spectral estimates. For a general nontrivial perfect finite group, eta<1 and the analogous constant length is ceil(ln(8h^6)/(-ln eta)).

This replaces the subgroup repetition argument involving N<=q! and u in the supplied §5.3. For the nontrivial abelian control, eta=1 and this argument supplies no contraction.

## 4. Insertion into the forest argument

The new chain test may be used in §§5.4 and 6 of the supplied note without changing the combinatorial selection. For A5, both a cherry with opposite colours and a chain of 66 side leaves have a contraction of at least 1/2 with probability at least 1/2 under independent fair colours. The chain event is defined using its own linear map, so its successful contraction is uniform in the operator entering the segment. The proof in the supplied note selects at least (t−1)/(4L+4) disjoint tests in a pruned tree of t leaves. Their expected successful number is now at least (t−1)/536. Independence across different red pieces is not required for this expectation. A chain test depends only on the fixed permutations and colours in its own segment, so the existing rule for discarding tests affected by cut placeholders still applies, subject to the supplied note's pruning and locality argument. This is a replacement of the local test in the proof, not a fresh independent proof of the complete forest theorem. The bound also remains conditional on the independent fair colours within each red piece after retention, as established in the supplied selection argument.

## 5. The remaining limitation for general DAGs

The supplied §7 cuts at distinct shared values and exceptional binary gates. The resulting fresh-leaf forest protocol has at most s+2e+1 responses, where s counts sources or wires with repeated use and e counts arbitrary exceptional gates. With the reserved target, the claimed correlation result excludes successful predictions with s+2e+2<=delta n. This simulation counts each shared value only once and imposes no bound on its subsequent reuse. It is precisely why the conclusion is a linear lower bound on a resource, not a superpolynomial lower bound on the number of general gates. Even after improving the local contraction constant, a polynomial-size circuit can have more than delta n shared or exceptional gates. The chain contraction is valid for independent colours on fresh leaves, not for a DAG with arbitrary correlated reused values. A proof must charge the reuse or control the conditional contractions after that reuse without a factor exponential in the number of all shared values. No such general result is proved here.

The paper review found no immediate issue in the disjoint-word argument or the stated restricted DAG simulation; this is not a certification of every constant, high-probability statement, or the dispersed-reread extension. In particular the dispersion condition in §9 cannot simply be dropped, and the result on a sparse M2 core cannot be transferred to circuits reading the whole dense host. The proof does not establish NP⊄P/poly or even a superlinear general-circuit lower bound. No external novelty claim, no new GitHub commit, no Lean compilation, and no new exhaustive group or tree experiments.
