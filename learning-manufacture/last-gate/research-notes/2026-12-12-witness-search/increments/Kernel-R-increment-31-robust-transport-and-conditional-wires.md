# Kernel-R — increment 31: robust transport through approximate functional extensions

> This calculation uses the hypotheses in [Note 02](../notes/02-algebraic-immunity-and-transport.md). See the [source map](../SOURCES.md) for proof dependencies.

11 December 2026. **Paper deductions for arbitration; no unrestricted superlinear circuit lower bound and no proof of NP not contained in P/poly.** This note responds to `Kernel-R-transport-et-bit-efface.md`, supplied by the researcher. It takes the transport map of that note as a hypothesis. The local closure, fibre interpolation and normal-form stability argument were read on paper, not independently formalised or exhaustively audited. The new deductions are independent of the construction of the map: they show how to transport approximate wire relations, including a conditional representation that permits free dependence on previously retained wires. The error thresholds are exponentially small in the degree budget. They do not prove constant-error robust immunity or a general size-to-degree transfer.

## 0. Framework

Let G be the hidden-letter alphabet, q=|G| (q=60 in the intended application), K a field, z uniform in G^n, and C a fixed public core. All polynomial degrees below are degrees of functions on the hidden block alphabet G^n. Use the block convention of the supplied transport note. For each public word y on C, assume a linear, constant-preserving, degree-nonincreasing map R_y on the space of hidden functions of degree at most D, with

    R_y([F_i(z)=g]) = [y_i=g]                 for i in C,
    R_y(PQ) = R_y(R_y(P) R_y(Q))             if deg P + deg Q <= D.

The supplied note proves such a map under its condition (H). Assume an erased bit f(z)=B(F_j(z)) of degree at most kappa <= D which is determined by the full public core on valid inputs, but for at least one valid y has R_y(f) nonconstant. Section 4.3 of the supplied note gives this last property for every valid y on its augmented-core event. That event is not proved anew here. These are hypotheses of every circuit consequence below. For a Boolean wire use its value and the complement as its two indicators. More generally, for a finite-alphabet wire u, use all functions [u(F_C(z))=a]. A polynomial approximation to a wire is a vector P_{u,a} of K-valued functions; the approximation error is the probability that at least one coordinate differs from the true indicator vector. We need not assume the approximate vector is one-hot everywhere.

## 1. Elementary separation of low-degree functions

**Lemma 1 (minimum support).** For a nonzero function P of block degree at most d on G^n,

    Pr_z[P(z) != 0] >= q^(-d).

Proof. In the anchored decomposition choose a nonzero term on a support S of maximum cardinality, at most d. Apply all reset differences on S. All terms with support not containing S disappear; by maximal cardinality the only surviving term is the selected nonzero term. For each fixed assignment outside S, therefore, P cannot vanish at all settings of S. At least one of the q^|S| settings has nonzero value. Average over the other coordinates. The argument works in every characteristic. In particular two distinct functions of degree at most d differ on at least this fraction. This is the elementary bound used in increment 29; it is not a new estimate. QED.

## 2. Approximate functional extensions exactify gate by gate

**Theorem 2 (robust transport).** Suppose kappa <= d and 2d <= D. Let a binary acyclic circuit on the core inputs have a Boolean output with prediction error eta for f. Suppose each internal non-output wire admits a polynomial indicator-vector approximation of degree at most d and error at most epsilon. If

    max(3 epsilon, 2 epsilon + eta) < q^(-2d),                 (1)

then this circuit cannot exist. In particular, if its prediction error is at most epsilon and 3 epsilon < q^(-2d), at least one non-output wire has no such approximation. In the degenerate case that a circuit outputs an input directly, insert an identity gate, or apply the same proof to the difference between that input and f.

Proof. Use the exact input indicators as their approximations, and use [f=t] at the final output instead of any approximation to that output. For a gate g with parents u,v and output w, consider each polynomial defect

    E_{w,t} = P_{w,t} - sum_{a,b:g(a,b)=t} P_{u,a} P_{v,b}.

Every defect has degree at most 2d. On an input where the parent and child approximations are correct, the defect is zero. For an internal gate its nonzero probability is at most 3 epsilon by a union bound on the three indicator-vector errors; at the output it is at most 2 epsilon+eta. By Lemma 1 and (1), every defect is identically zero as a hidden function. This uses the probability of *individual* local discrepancies, not a simultaneous good event for all circuit gates.

Induction in a topological ordering now shows that the approximate internal indicators are the exact indicators on all hidden assignments: the input indicators are exact and the polynomial tables are exact once their parents are exact. In particular one-hotness, even if not originally imposed on the approximations, follows. The output must agree identically with f. More importantly the same induction under R_y sends every approximating indicator to a scalar: this is true for the inputs and follows from the exact gate identities and the multiplication rule because the sum of the two parental degrees is at most D. Thus R_y(f) is scalar for every y, contradicting the nonlocality hypothesis. QED.

The same proof allows nonuniform degree budgets d_u and per-wire errors epsilon_u: at each gate require d_u+d_v <= D, d_w <= D and

    epsilon_u + epsilon_v + epsilon_w < q^(-max(d_w,d_u+d_v)),

with the true target substituted at the output. This version does not require the syntactic degree of the circuit after expansion. There is no assumption about approximation on invalid public inputs, and there is no factor depending on circuit depth, fan-out or number of gates. The polynomial approximations themselves are not assumed easy to compute.

For the sparse core of the supplied note, D is a positive constant times n. With eta <= exp(-sqrt(n)), take epsilon=exp(-sqrt(n)) and, for example,

    d = floor((sqrt(n)-ln 4)/(2 ln q)).

For sufficiently large n, kappa <= d, 2d <= D, and 3 epsilon < q^(-2d). Every such predictor has an internal wire whose indicators cannot all be approximated in degree d at joint error epsilon. This is a robust version of the exact high-hidden-degree-wire obstruction, with threshold of order sqrt(n), not n at this error. It charges an actual computation in the prediction core rather than the high-stretch verifier. It gives no general lower bound on the cost of computing that wire, and its small error tolerance is essential to this proof.

## 3. Robust return through an arbitrary subcircuit

**Proposition 3 (weighted boundary).** Let f have hidden degree k <= D and be nonlocally determined, as above. Suppose an arbitrary subcircuit gives an approximate value of f from distinct boundary wires u_1,...,u_r, with error eta. Its computation on these wires can have unrestricted depth and size; only its finite input-output table is used. Suppose each boundary wire has indicator-vector approximations of degrees d_i and errors epsilon_i whose R_y images are scalar for every valid y. Put W=sum_i d_i. If W <= D and

    eta + sum_i epsilon_i < q^(-max(k,W)),                     (2)

then such a subcircuit is impossible.

Proof. Expand its Boolean output table as a sum over all accepting tuples of boundary values of the product of their approximating indicators (one factor per distinct boundary wire). The resulting hidden function P has degree at most W. On a point where every boundary approximation is correct and the subcircuit predicts f correctly, P=f. Thus Pr[P != f] <= eta+sum_i epsilon_i. Since deg(P-f) <= max(k,W), Lemma 1 and (2) give P=f identically. Apply R_y to the sum of products. Repeated application of the multiplication rule, with cumulative degree at most W <= D, makes each product scalar because all its factors reduce to scalars. Hence R_y(f) is scalar, a contradiction. QED.

This extends the first-return criterion of the supplied note to approximate boundary functions and an approximate output. It does not impose any approximation hypothesis on the potentially large high-degree subcircuit between the cut and its output. Repeated uses of the same wire cost only once in W. The loss is at the boundary, in the sum of its approximation errors, rather than in the number of internal gates. For an exact computation and exact boundary functions it reduces to the weighted-degree obstruction of Section 4.3. This does not show that suitable boundaries of low weight exist in general circuits.

## 4. Robust accounting with arbitrary dependence on retained wire values

The supplied note, Section 5, counts wires that must be retained when all earlier retained values are freely available. We extend that lemma to approximate, piecewise polynomial representations. The definition of error matters: use the **global** probability over z, not a separate fixed error guarantee on every refined conditional fibre. A coarse-fibre approximation need not retain its conditional error on a particular sub-fibre, but it does retain its global error when reused on the refinement.

Fix d>=kappa and epsilon>=0. Scan the actual circuit in any topological order. Maintain the ordered list of retained wires. At the current wire u, let b range over the realised tuples of previous retained values. Leave u unretained if there are K-valued indicator-vector polynomials A_{u,b,a}(z) of degree <=d such that the piecewise approximation, using the *true* current retained tuple b(z), has global joint error <=epsilon. Otherwise retain u. This is a mathematical measure; no efficient algorithm to find these approximants is claimed. Input wires are always unretained, with their exact input indicators. A retained wire has exact constant indicators on each subsequent realised fibre. Any unretained wire's chosen representation can be inherited by every later refined tuple, by ignoring later retained coordinates. This preserves its global error. Unrealised fibres can receive arbitrary constant approximations. Let s=s_{d,epsilon} be the number of retained wires.

**Theorem 4 (conditional approximate degree).** Every wire admits a global polynomial indicator-vector approximation of degree at most

    L = (2s+1)d

and joint error at most (2s+1)epsilon (or 1, whichever is smaller).

Proof. Number the retained wires in their scan order. For the i-th retained wire, choose inherited degree-d approximants to both of its parents, conditional on the prefix b of i-1 retained values. A retained parent can use a constant on this fibre. The probability, over the true prefix, that either parent vector is incorrect is at most 2 epsilon. Form the polynomial table for the gate producing retained value a,

    T_{i,b,a}(z) = sum_{x,y:g_i(x,y)=a} A_{u,b,x}(z) A_{v,b,y}(z).

Each T has degree <=2d. At all points where the approximations of these parents on their true prefix are correct, the vector T on that prefix is exactly the indicator vector of the next retained value. Define formal approximate prefix indicators by

    J_empty=1,
    J_{ba}=J_b T_{i,b,a}.

Define the tables on unrealised prefixes arbitrarily, with the same degree bound. Then deg J_b<=2i d for prefixes of length i. The event that any of the s retained gates uses an incorrect parent approximation on the true prefix has probability at most 2s epsilon. Outside this event, induction on prefix length gives *all* J_b equal to the true indicators of those prefixes: the true prefix is prolonged correctly, and every false prefix already has factor zero. There is no need to union-bound over the exponentially many unrealised or false prefixes.

For any wire u, use its inherited degree-d representation A_{u,b,a} on the final retained tuple (constant indicators if u was retained). On the true final tuple its joint error is at most epsilon. Define the global polynomial

    P_{u,a}(z)=sum_{b of length s} J_b(z) A_{u,b,a}(z).

Its degree is at most (2s+1)d. On the prefix-good event the sum selects exactly the true final tuple, so it is correct except on the error set of u's piecewise approximation. The total joint error is at most (2s+1)epsilon. This argument only bounds degree and error; the explicit sum may have exponentially many terms. QED.

**Corollary 5 (robust conditional resource bound).** For a predictor of the erased bit with error eta, its retained count s in the preceding definition must obey at least one of

    2(2s+1)d > D,
    3(2s+1)epsilon + eta >= q^(-2(2s+1)d).                   (3)

Otherwise Theorem 4 supplies the approximations required by Theorem 2, using exact input indicators and substituting the target at the output. If epsilon=eta=0 this recovers the exact retained-count bound of the supplied note, s>D/(4d)-1/2. For epsilon=eta=exp(-sqrt(n)), D=Theta(n), fixed d, either the first inequality gives a linear retained count or the second gives

    2(2s+1)d ln q >= sqrt(n) - ln(6s+4).

In the latter case one may assume s<=D/(4d), so the logarithmic term is O(log n). Thus every such predictor needs

    s >= (sqrt(n)-O(log n))/(4d ln q) - 1/2.

If both errors are bounded by exp(-gamma n) for fixed gamma>0, the analogous bound is Omega(n/d), under D=Theta(n). A nonretained wire is allowed arbitrary different degree-d functions on different realised fibres, regardless of the computational cost of choosing those functions. The bound is therefore robust to an explicit kind of reuse and conditional masking. It does not give a superlinear gate count; s is at most the number of circuit gates, and high-degree masks can themselves be produced cheaply. There is no claim of efficient evaluation of the retained-wire test or the constructed polynomials.

## 5. What has and has not been achieved

The supplied transport note offers a genuine exact obstruction on the sparse-core prediction problem: the erased bit requires a large degree excursion and a low-degree return which is not locally determined. The results here preserve this obstruction for approximate functional extensions at very small errors. Local exactification avoids a depth-dependent error loss. Conditional approximation avoids an exponential union over possible retained tuples, and the weighted-boundary statement does not approximate the high-degree interior at all.

The crucial remaining gap is a bound on the number, interaction, or construction cost of genuinely nonlocal low-degree returns in an unrestricted circuit, strong enough to defeat every polynomial gate budget. Neither large hidden degree nor a linear/sublinear retained count gives that. The proof does not supply a size-to-degree theorem for arbitrary circuits, does not exclude circuits with a large shared high-degree computation, and does not demonstrate a superlinear lower bound exceeding the M2 verifier. It is also compatible with solvable twins in the characteristics in which the transport hypotheses hold. The high-arity full M2 ensemble is not shown to satisfy the sparse-core transport condition for circuits reading all its outputs. The fixed-core erased-bit problem remains a sufficient NP vs P/poly target because the corresponding exact-on-promise language is in NP, as explained in the supplied note, not because (3) already separates the classes.

No new external literature claim; no Lean compilation, or numerical experiment. The deductions are paper proofs conditional on the supplied transport theorem and its nonlocality property. They are intended for independent review, not as evidence that the final open lower bound is quantitatively close.
