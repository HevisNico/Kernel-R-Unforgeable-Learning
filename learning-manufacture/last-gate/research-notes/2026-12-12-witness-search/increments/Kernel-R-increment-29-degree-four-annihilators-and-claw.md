# Kernel-R — increment 29: exact degree-four annihilator exclusion by private-leaf extraction and local support stabilization

> [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results in [HOST-MAP](../../../HOST-MAP.md) and Lean. The treatment below preserves the supporting derivations and finite experiments. See the [scope table](../README.md) for what carries over.

11 December 2026. **New paper theorem for arbitration: AI_p(4) under the stated local-cycle and uniformity hypotheses, hence on typical random simple 4-regular ternary hosts.** This is the degree-four *exact* annihilator statement of HOST-MAP §3.1, §3.2″ and §3.4, not a bound for unrestricted Boolean circuits. It also gives a small positive robustness threshold by the elementary low-degree support bound. It does not prove FOOL_p(4,δ) for small δ, the useful high-degree robust target, or NP⊄P/poly. The new proof handles both the claw and the short-cycle exceptional terms without assuming that the full nine-variable derivative is injective.

## 0. Setting and definitions

Let G be a finite group, e its identity, q=|G|, and K a field with Hom(G,(K,+))=0. For the intended case G=A5 this holds for every field because A5 is perfect. Let H be a simple ordered 3-uniform host: each line has three distinct vertices, no repeated unordered support. A line's ordered product is F_H(z)_j. All arguments below use the order actually specified by H.

The **block degree** of a K-valued function Q on G^m is its degree in one-hot output coordinates, counted by distinct output blocks, as in [HOST-MAP, merged PR #56, §3.1–3.2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md). Equivalently, it has a unique anchored decomposition

    Q(y) = sum_(S⊆[m], |S|≤d) h_S(y_S),

where h_S vanishes whenever any of its arguments equals e; h_∅ is a constant. This is inclusion-exclusion on coordinate resets, valid in every characteristic. Degree means degree as a function on G^m, not a syntactic polynomial that might already be zero on the full alphabet.

Define the line adjacency graph Γ: two lines are adjacent if their scopes intersect. An incidence cycle of length 2l has l distinct line nodes and l distinct variable nodes in the bipartite incidence graph. Let E consist of all lines at Γ-distance at most 20 from a line on some incidence cycle of length at most 16. The hypothesis on H is simply:

    the projection F_H(G^n)|_E equals G^E.                (U)

This is guaranteed if |E|≤k_H, using the private-variable uniformity lemma already in HOST-MAP §2.1. No independence of other outputs from E is assumed. The distance 20 is a sufficient fixed constant, not optimized. Neither E nor the exceptional set in the earlier degree-two proof needs to be empty. We first prove the exact deterministic theorem and then derive the random-host consequence.

## 1. The algebraic local lemma: keep shared letters fixed

Let A=K[G] be the group algebra, with augmentation map ε(sum c_g g)=sum c_g, and I=ker ε. The elements g−e span I. The map g↦g−e mod I² is a group homomorphism to the additive group of I/I², because

    gh−e=(g−e)+(h−e)+(g−e)(h−e).

It is zero under our Hom hypothesis: otherwise composing with a K-linear functional on the finite-dimensional quotient gives a nonzero homomorphism to K. As g−e span I, this proves

    I²=I, hence I^r=I for every r≥1.                    (1)

For fixed shared letters and r≥1 private variables of an ordered line, its product has the form

    a_0 x_1 a_1 ... x_r a_r,

with fixed group constants a_i. Apply the alternating reset difference in every x_i to a function f of the output. This is the pairing of f with the group-algebra element

    a_0 (x_1−e) a_1 ... (x_r−e) a_r.                    (2)

As the x_i range over G, the elements (2) span I^r=I: multiplication on either side by each group constant preserves I, and the constants can be absorbed into the factors before taking the span of their products. Thus zero reset differences imply that f is constant. On the anchored functions f(e)=0, the map is injective. This is true for every choice and placement of the fixed shared letters, not just for shared letters equal to e. For several lines with disjoint sets of private variables, tensoring these maps gives injectivity on functions anchored in each of their output blocks. Equivalently, products of their rows span the tensor product of the augmentation ideals, which pairs nondegenerately with the tensor product of anchored function spaces. All of this is over K, including characteristics dividing |G|.

In particular, this does not assert injectivity of the full nine-hidden-variable derivative of a claw. There is a concrete obstruction: take y0=x1 x2 x3, y1=x1 a b, y2=x2 c d, y3=x3 f g. A function of the form φ(y1^(-1)y0) ψ(y2) χ(y3) can have a nonzero anchored quartic component while its pullback is independent of x1. The nine-variable reset kills it. We will not reset the shared letters of the claw at the extraction stage.

## 2. The forest-cover lemma for at most four lines

For a nonempty line set T, write U(T) for its union of variable scopes, P(T) for variables in exactly one of its lines, and p_j=|P(T)∩vars(j)|. The incidence forest of a line set consists of those line nodes and their incident variable nodes. In a forest with d lines and c connected components, |U|=2d+c, by edge/vertex counting. If T is acyclic, any outside line in an acyclic union T∪T' meets at most one variable in each connected component of T; two intersections with a component would close a cycle. Moreover, after contracting the components of T to vertices, the incidence graph of new lines and touched components is a forest (multiple edges would themselves witness a cycle in the original union).

**Lemma 2 (small forest cover).** Suppose 1≤d=|T|≤4, |T'|≤d, the incidence graph of T∪T' is acyclic, P(T)⊆U(T'), and |U(T')|≤|U(T)|. Then either T'=T, or T consists of the central line of a claw and its three outside lines, and T' consists exactly of those three outside lines. Here a claw has the three other lines meeting the central line at its three distinct vertices, and otherwise six distinct private leaves. In the latter case the two variable unions coincide.

Proof. Let O=T\T', k=|O|, l=|T'\T|≤k. If k=0 then T'=T. Otherwise let b be the number of components of T containing an omitted line. The P=sum_(j∈O) p_j omitted private variables must be covered by new lines. Each hit of such a private variable gives an incidence between a new line and one of these b components. The forest property after contraction gives P≤l+b−1 whenever P>0. If T is connected we also have the sharper P≤l, valid even when P=0. We distinguish all possible patterns for d≤4.

- If every omitted line has at least two private variables, P≥2k>l+b−1. Impossible.
- A disconnected T with some p_j≤1 must consist of a three-line path and a disjoint singleton: three distinct lines are required to give a line two distinct shared variables. The private counts in that case are 2,1,2 in the path and 3 in the singleton. The above inequality permits only omission of the middle path line alone, with l=k=1. Indeed any additional omitted line in the same path increases P by at least two without increasing b; omission of the singleton adds three while increasing b by only one. More formally for k≥2, P≥2k−1, b≤2, and the only possible equality with l+b−1 when k=2,b=2 is ruled out by the singleton's count 3. The new line must cover the middle line's one private vertex; it meets no other variable of the original path component. The two retained path leaves are now in distinct components. Even if the new line meets the singleton, T' has at least three components instead of two. It has d=4 lines, so its variable union is strictly larger. Contradiction.
- Suppose T is connected and has no line with zero private variables. P≤l≤k forces every omitted line to have exactly one private variable, l=k, and each new line to cover one distinct omitted private variable. It meets no other original variable. Two new lines cannot meet each other outside T: their distinct attachments to the connected T would form a cycle in T∪T'. So they are disjoint from one another and the retained lines. At least one line is retained (a finite incidence tree with ternary line nodes has some line with at least two private variables; for instance root at a line and take a furthest leaf line). Consequently T' has at least two components, with the same d lines as T, giving a strictly larger union. Contradiction.
- Finally, a line with zero private variables in an incidence forest of at most four lines requires three distinct other lines, one meeting each variable, so T is exactly a claw. The three outer lines each have two private leaves. If the centre is not omitted, the first case applies. If it is omitted, P=2(k−1)≤l≤k gives k≤2. For k=2 we have l=2 and both new lines must cover the two omitted leaves of the omitted outer line. They are disjoint from the retained outer lines and from each other as above. Hence |U(T')|=12>9. For k=1, l=1 would add at least two new variables to the union of the three outer lines, which already equals U(T); this also contradicts the bound. The only remaining option is k=1,l=0, i.e. omit just the centre. This is precisely the exception stated. ∎

The lemma uses the *private* set of T, not its entire variable union. The proof explicitly accounts for competitors with fewer lines. Its range d≤4 is essential for the use below: a polynomial term on at most d−1 ternary lines covers at most 3(d−1)≤2d+1 variables, no more than an incidence forest with d lines. We do not extrapolate it to higher degrees.

## 3. Handle the claw by varying the centre after differentiating the leaves

If T is the claw, its P(T) has six variables, all private to the three outside lines. Fix all three central hidden letters temporarily. The centre output is g=x1 x2 x3 (in its actual order), and each outside line has exactly two private variables and one fixed shared letter in an arbitrary slot.

Suppose a combination of anchored functions on T and on its three outer lines has zero six-leaf derivative for every choice of central letters and leaves. Write this function of four output letters as

    h(g,y1,y2,y3)+l(y1,y2,y3),

where both summands are anchored in the outside outputs, and h is additionally anchored in g. By (1)–(2) the three tensor factors on the private leaves are injective for every choice of the central letters, regardless of slot order. Thus for each attainable g the entire anchored function h(g,·)+l is zero. Every g∈G is attainable (set two central letters to e and the third to g). At g=e, anchoring gives l=0. Then h=0. This separates the quartic term from the competing cubic term without asking the full derivative to distinguish them. It works with arbitrary extra parameters independent of the claw's hidden variables.

## 4. Main deterministic theorem, including exceptional short cycles

**Theorem 3.** Under hypothesis (U), for every 0≤d≤4, no nonzero K-valued function of block degree at most d vanishes on Im F_H. In particular AI_p(4) holds for every prime p with Hom(G,F_p)=0.

Proof by induction on d. The constant case is immediate. Suppose Q of degree ≤d is an annihilator and not identically zero, with the anchored expansion of §0. If every nonzero term is supported on E then Q is a function only of y_E. By (U) it cannot vanish on the image unless it is identically zero. Thus some nonzero term contains a line j∉E.

For r≥0 let B_r be the Γ-ball of radius r about j. For every nonzero anchored term h_S, define its local support S∩B_r. Let

    M_r = lexicographic maximum_(h_S≠0) (|S∩B_r|, |U(S∩B_r)|).

The pair is nondecreasing in r. It has first coordinate at least one at r=0, because j occurs in a nonzero term. For r≤20, every union of at most eight lines in B_r is acyclic: any incidence cycle in such a union has length at most 16, and would place j within distance 20 of a line on that cycle, contrary to j∉E. In particular all nonempty local supports have forest variable count 2s+c with 1≤c≤s and s≤4. There are at most 1+2+3+4=10 possible nonzero pairs. Inspect the 11 radii 0,2,...,20. There is an even r≤18 with M_r=M_(r+2), since there can be at most nine strict increases. Choose a term S attaining M_r and set T=S∩B_r. It is nonempty. The same S has no extra lines in B_(r+2)\B_r, since that would increase the first coordinate of the maximum at r+2. Its local support in B_(r+2) is therefore exactly T.

Now apply the alternating reset difference on the variables P(T) to Q∘F_H. A term h_(S') can survive only if P(T)⊆U(S'). Any line touching P(T) is at Γ-distance at most one from a line in T⊆B_r, so lies in B_(r+1). Consequently T'=S'∩B_(r+2) covers P(T). By the stable maximal pair, |T'|≤|T|; if equality holds, |U(T')|≤|U(T)|. If |T'|<|T|, use |U(T')|≤3(|T|−1)≤2|T|+1≤|U(T)|. Both T,T' lie in B_(r+2) and together have at most eight lines. Their union is acyclic, so Lemma 2 applies: T'=T, or T is a claw and T' is its three outer lines. All terms with other local supports have zero reset difference, including terms arbitrarily far away and terms near exceptional cycles.

Let O=[m]\B_(r+2). Every line in O is disjoint from U(T); otherwise its distance from j would be at most r+1. Group all nonzero terms with local support exactly T into a function

    K_T(y_T,y_O)=sum_(S': S'∩B_(r+2)=T) h_(S')(y_(S')).

This is anchored in each coordinate of y_T, and as a function of y_O for any fixed y_T it has degree at most d−|T|<d. It is not identically zero on the independent output alphabet: the selected h_S is one of its distinct anchored components, and anchored decompositions are unique. In the claw case also group terms with local support the three outer lines into L(y_outer,y_O), anchored in the three outer coordinates. This grouping imposes no claim of independence of the *actual* public outputs; only the underlying hidden variable disjointness will be used.

Fix any assignment to the hidden variables outside U(T), so that the O outputs are fixed independent of every variable in U(T). Also temporarily fix all shared variables of T. If T is not a claw, all its lines have at least one private variable. The zero reset difference of Q∘F_H is precisely the tensor product of the injective operators (2) applied to K_T(·,F_O(z)). Hence K_T(y_T,F_O(z))=0 for every independent choice of y_T. In the claw case the only extra surviving term is L; §3 proves the same conclusion for K_T (and L), using the freedom of the central hidden letters. The argument works for every assignment outside U(T). Since the O outputs depend only on those outside variables, it follows that for each fixed y_T the function K_T(y_T,·), regarded as a function on all m outputs that ignores non-O coordinates, vanishes on Im F_H. By the inductive AI statement at degree d−|T|, every such slice is identically zero on the whole output alphabet. Thus K_T is identically zero, contradicting the selected nonzero anchored component. This completes the induction. ∎

The stabilization step avoids an invalid global assumption that all competitors are forest-shaped. Only the local part of each competing term is placed in the clean ball; every term outside the ball is handled by the strictly lower-degree induction. The exceptional set need not be independent of that ball's outputs as a distribution. It is used only via surjectivity (U) in the terminal case of the induction. This is why cycles elsewhere in the host do not invalidate the proof.

## 5. Consequences for the original random-host ensemble

**Corollary 4 (typical AI_p(4)).** On the simple random ordered 3-uniform 4-regular hosts of HOST-MAP §1.13 and §2.2, with probability 1−o(1), Theorem 3 applies simultaneously for every field satisfying the Hom hypothesis. In particular it applies for A5 in every prime characteristic, including p=2,3,5.

Proof. The incidence configuration model has bounded degrees on both sides. For fixed 2≤l≤8, the expected number of incidence cycles of length 2l is O_l(1): specify l distinct variable vertices and l distinct line vertices (O(n^(2l)) choices), specify the two incident slots at each vertex and line (a fixed constant per l), and the probability of the specified 2l pairings is O_l(n^(-2l)). Simplicity conditioning costs a bounded factor, as in the repository. The line adjacency graph has maximum degree at most 9, so the number of lines within distance 20 of these cycles is at most a fixed constant times the number of cycles. Thus E|E|=O(1) (the constant can be very large), and Markov gives |E|≤n/3600 with high probability. The host uniformity result k_H≥n/3600 holds with high probability by HOST-MAP §2.2; its proof is not re-audited here. Intersect these events. Projection onto E is exactly uniform by the repository's private-variable peeling lemma, so (U) holds. The deterministic proof of Theorem 3 is characteristic-uniform under its Hom hypothesis. ∎

This is the full degree-four *zero-error* statement, not just a statement on a host after discarding its short cycles or on polynomials avoiding exceptional outputs. It includes all mixed terms using those outputs. The constants make the asymptotic event impractical to certify at the experimental sizes, and the paper proof needs independent review.

### 5.1. A minimal robust consequence, and its limit

For a nonzero K-valued function of block degree ≤D on G^N, its probability of being nonzero under uniform input is at least q^(−D). Proof: pick a nonzero anchored component of maximum support size and reset-differentiate in its support. All other terms are killed unless they contain that support, and no larger such nonzero term exists. The resulting difference is that nonzero component, independent of all exterior coordinates. For every assignment of the exterior coordinates there is therefore at least one setting of the selected coordinates on which the original function is nonzero. This gives q^(−D).

If Q≠0 has output degree ≤4, its pullback Q∘F_H has hidden block degree at most 12, since each output depends on three letters. Theorem 3 says the pullback is nonzero. Hence

    Pr_z[Q(F_H(z))≠0] ≥ q^(−12).

In particular R-AI_p(4,ε₀) as defined in HOST-MAP §3.1 holds for every ε₀<q^(−12): such a near-annihilator must be the zero function on all outputs. This is only the elementary small-error consequence of exact AI, about 4.59·10^(−22) for q=60. It is not FOOL_p(4,exp(−Ω(n))), does not transfer the degree-two spread-rank argument to quartic forms, and does not give the polylogarithmic degrees required in Lemma 3.1 for a polynomial-size AC⁰[p] circuit. The argument uses Hom(G,K)=0, not a distinction from every solvable twin: it works also for C3/F2, A4/F2 and S3/F3. Perfectness provides the condition simultaneously for all p in A5, but this exact degree-four proof is not a new nonsolvability-specific robust distinguisher bound.

## 6. Executed finite checks and proof status

[`Kernel-R-increment-29-claw-check.py`](../checks/Kernel-R-increment-29-claw-check.py) uses Python 3 and NumPy; its actual output is [`Kernel-R-increment-29-claw-results.json`](../checks/expected/Kernel-R-increment-29-claw-results.json). It checks three separate ingredients, not the rank of the full exponentially large global quartic evaluation matrix.

- For A5, all 60 possible shared letters and all three positions in an ordered ternary product: the two-private-variable reset matrix has rank 59 in each of characteristics 2,3,5,7. This is 720 rank certificates. A deterministic seeded row subset is used first; when necessary it falls back to all rows. For A5, row sums are zero, so a subset of rank 59 certifies the full rank. Analogous checks cover A4, S3 and C3. In the characteristics with a nonzero additive homomorphism, the corresponding smaller rank is exact by the group-algebra upper bound from I²: rank 10 for A4/F3, 4 for S3/F2, 1 for C3/F3. No rank computation on a q^4-sized claw tensor is needed; injectivity follows from the tensor product argument.
- Enumerate all incidence forest shapes obtainable by successively appending a disjoint line or a line with one existing vertex and two fresh vertices, up to four lines. Every forest has such an insertion ordering up to relabelling; repetitions of isomorphic shapes are harmless. For each shape, every omitted subset and admissible number of new lines is checked against the necessary private-hit forest inequality in Lemma 2. The generated shape counts by degree 1,2,3,4 are 1,4,25,211; the total number of omission/new-edge-count cases is 10,422. Only the connected internal replacements (198 cases), the three-line path plus singleton (48), and the claw candidates (60) survive the necessary inequalities. The exclusion of larger variable unions and the exact claw exception are the paper case analysis, not a claim that every possible embedding of new lines was enumerated.
- Explicit full-derivative failure on the claw: the checker uses Q=[y1^(-1)y0=g][y2=h][y3=k], with nonidentity g,h,k. Its anchored quartic component is checked nonzero in all four primes. The nine-variable reset is exactly zero on the displayed probe, while the six-leaf reset is −1. Independence of x1 gives the full nine-variable kernel obstruction for every hidden assignment for this Q. The successful extraction in the proof keeps the central argument free, including the anchoring check at e.

The core theorem is a paper proof; the finite checks certify local algebra ranks and audit the combinatorial case distinctions, not the asymptotic host event or the full global polynomial space. No new Lean compilation, no independent re-audit of HOST-MAP's existing uniformity theorem, and no external novelty claim. The user review's status reports about PR #59 and Lean are taken as reported, not independently verified. No P=NP, P≠NP or NP⊄P/poly conclusion follows. The next mathematical target is the genuinely robust quartic analogue of the degree-two spread-rank/structured-low-rank dichotomy, or an extension of the exact argument to degrees growing with n; neither is proved here.
