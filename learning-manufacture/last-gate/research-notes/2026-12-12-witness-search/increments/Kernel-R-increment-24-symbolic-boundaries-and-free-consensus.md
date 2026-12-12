# Kernel-R — increment 24: symbolic boundary elimination and free-valued consensus blocks

11 December 2026. **Research note for arbitration. No general polynomial-time public inverter, and no resolution of P versus NP.** Increment 23 solved exact counting and reconstruction for the paired (degree-two) network with fixed pins. The remaining difficulty is preserving or adding equalities while allowing their common group values to change. Here we compile the pinned counts into exact symbolic boundary factors, then remove universally feasible components for decision and factor the remaining interaction graph. This gives a new exact parameterized solver for free-valued equalities, a rigorous linear-size unrestricted consensus reservoir on typical paired hosts, and a scaling obstruction to finishing by small independent blocks alone. All finite computations reported below were executed; the asymptotic arguments are separate paper proofs.

## 0. Setting and dependencies

Use the ordered simple 3-uniform 4-regular host H, with n original vertices and m=4n/3 lines, targets Y_j in G=A5=SL2(F4), and the pairing of the four occurrences of each original vertex into two edges of the cubic line graph D. Its edges are 2v and 2v+1 at original vertex v. A paired assignment z has actual group letters on the edges, with the three ordered letters at each line multiplying to Y_j. Full consensus requires z_(2v)=z_(2v+1) for every v. A **required equality set** P means impose these equalities at every v in P, without fixing their common values. Write g_v for the unknown common letter. This is different from the fixed pins of increment 23.

References: [PR #57, archival commit 05cb422](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/05cb4220af8463c0b8516ebd4a5b4f852f47859d), increments 21 (barbell initializer and random cubic graph argument), 22 (exact local maximum), and 23 (quadratic-word counting and reconstruction); [merged PR #56, HOST-MAP §3.7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62b52ae225b561595b601615ef25e30f9273440e/learning-manufacture/last-gate/HOST-MAP.md#L2608-L2624), and increment 12 for expansion, closure and constant exterior quotient. Only the results explicitly cited below use the asymptotic host hypotheses; the symbolic compilation is deterministic on every paired host. No independent re-audit of the earlier asymptotic estimates is claimed.

## 1. Symbolic compilation of conditional counts

Let Z[G] denote the group algebra with basis delta_a, a in G, and convolution *, so delta_a*delta_b=delta_(ab). A distribution in this section is an unnormalised table of nonnegative integer multiplicities. Define

    S = sum_(x in G) delta_(x^2),
    T = sum_(x,y in G) delta_([x,y]),
    J_b = sum_(x in G) delta_(x b x^-1).

All three are central in Z[G]; their total masses are q, q^2, q respectively, where q=|G|. In particular J_b depends only on the conjugacy class of b. All tables have constant size for our fixed group.

**Theorem 1 (symbolic boundary factors).** For an arbitrary required equality set P there is a deterministic polynomial-time compilation of the following kind. Remove the two edges 2v,2v+1 of every v in P from the free-edge graph D, retaining all line vertices. For each connected component C of the resulting graph, the compiler produces nonnegative integers k_C,h_C and words B_C,0,...,B_C,l_C involving only public constants and common variables g_v (v in P), with inverses allowed. The exact number of paired assignments extending any prescribed vector g_P is

    N(g_P) = product_C N_C(g_P),
    N_C(g_P) = ( delta_(B_C,0(g_P)) * S^(*k_C) * T^(*h_C)
                 * product_(i=1..l_C) J_(B_C,i(g_P)) )(e).             (1)

The exponent notation denotes repeated convolution. If C has a free-edge count a and a line count b, then its number of non-tree free variables is r_C=a-b+1 and r_C=k_C+2h_C+l_C. Across all boundary words, every g_v appears at most four times. The final symbolic word representation has total length O(n+m); the compilation, exact evaluation at any g_P, and integer bit complexity are polynomial. The sum of (1) over all g_P is *not* claimed to be computable in polynomial time.

Proof. In the original line words replace each occurrence of an edge belonging to v in P by the formal symbol g_v. Treat these symbols as constants with respect to elimination of the remaining free edge variables. Append the inverse public target to each line word. Contract a spanning forest of the free-edge graph using the exact substitution in increment 23 §1: if a child aggregate is L x^s R=e, solve x^s=L^-1 R^-1 and substitute into the parent aggregate. Each eliminated free edge occurs exactly once in each aggregate at the moment of substitution. No symbol is duplicated. Inversion reverses a word and inverts its tokens. After contraction each component is one quadratic word in its r_C free non-tree variables, interspersed with group constants and formal g_v tokens. All original assignments of those non-tree variables that satisfy the aggregate extend uniquely to assignments of the tree edges.

Apply the two symbolic variable changes of increment 23 §2. For a same-sign pair C X A X B, with X=x^s, use u=C X A C^-1 to extract u^2 and leave C A^-1 B. For two interlacing opposite-sign pairs C X A Y B X^-1 D Y^-1 F, set u=X A, v=Y B A, K=D B A, H=C K, U=H K^-1 u H^-1 and V=H v H^-1. Then the word is [U,V] C D B A F. In either case the change is bijective in the removed free variables for every fixed assignment of all remaining free variables and all common variables. Thus the extracted distributions S and T are independent convolution factors. The residual word has only noncrossing opposite-sign free pairs. The transformations preserve the multiset of non-eliminated tokens up to order and signs, with possible valid cancellations.

Parse the residual word as a nesting forest of conjugations x^s A x^-s. For each conjugation take B_i to be the concatenation of the public constants and symbolic common-value tokens directly inside its bracket, omitting all nested brackets. Take B_0 to be the corresponding concatenation at the outermost level. Inductively, if the distribution of A is delta_b times a central convolution factor D, summing over x gives

    sum_x delta_(x^s) * delta_b * D * delta_(x^-s) = J_b * D.

All the free variables at disjoint brackets are independent; central factors commute with constants. This proves that the residual distribution is delta_(B_0) times the product of the J_(B_i), including a factor J_e=q delta_e for an empty bracket. Combining with the extracted factors proves (1). Each free variable is accounted for once (twice per commutator), giving the formula for r_C. Each common variable had exactly four original occurrences, and no token duplication has occurred, so the occurrence bound holds. Word contraction and reductions never increase the number of active tokens and each extraction removes at least one free variable. A simple implementation using repeated scans is polynomial, without needing a fast normal-form algorithm. Every count is at most q^(2n) and hence has O(n log q) bits. A fixed-g_P completion can be reconstructed by the already proved degree-two solver of increment 23. ∎

Thus the compiled factors express **free-valued consensus** without fixing the letters during symbolic elimination. Evaluating (1) is exact even when no global witness exists. It does not evaluate the sum over common values, and we must not confuse a compact symbolic expression with an efficient optimization or summation procedure for it.

## 2. A5 class support and removal of universally feasible components

For the decision/reconstruction task, replace each central count table by its support. The support of a convolution of nonnegative tables is the product of their support sets, without cancellation. Each such support is a union of conjugacy classes. A5 has five classes of sizes 1,15,20,12,12. Store a union as five bits; precompute the class-product table by enumerating the group multiplication table. For each compiled component, the support of the central factors in (1) is a product of the square support, the commutator support, and the conjugacy classes of the boundary words B_i for i>=1. Feasibility is precisely that this support contains B_0(g_P)^-1. Thus it depends only on the classes of the boundary words, although their values are noncommutative products of shared unknowns.

**Finite lemma.** In A5 the product of any four nonidentity conjugacy classes is G. Three nonidentity classes do not always suffice. The product of the square support with any two nonidentity classes is G. Also the commutator support is G and the product of the square support with itself is G.

Proof. Exhaustively enumerate the 60 group elements and their classes, and their products. The checker verifies the following complete finite table of possible support sizes of the product of r nonidentity classes, allowing repetitions:

| r | possible sizes |
|---:|---|
| 1 | 12, 15, 20 |
| 2 | 45, 47, 59, 60 |
| 3 | 59, 60 |
| 4 | 60 |

It checks every product with the square support and two nonidentity classes and the remaining support assertions. This is exact finite arithmetic, not sampled evidence. ∎

In particular, a component with h_C>=1 or k_C>=2 in (1) is feasible for every assignment of its common values. More generally, first multiply the supports of the extracted square/commutator factors and of all inner boundary words containing no common variables (these words can be evaluated publicly). If this product is G, the component is universally feasible regardless of the other boundary words and the outer word. The same test applies after assigning just some common variables: the support may already become G, eliminating the need to decide its other arguments. These are sufficient tests for universal feasibility, not asserted to characterize all possible such components. The finite lemma also gives an explicit short witness of full support for any evaluated boundary word vector: four nonidentity inner classes suffice, or a square and two such classes.

**Important distinction.** A universally feasible component may have a conditional *count* that varies with its common values. It can be dropped from a Boolean feasibility search, not from an exact count or marginal calculation. The reconstruction step still satisfies every line of every such component.

## 3. Exact free-valued block solver

For each compiled component that is not certified universally feasible by §2, make one factor on the common variables occurring in its boundary words. Connect two variables in an interaction graph if they occur in the scope of the same factor. Include an explicit consistency check for factors with empty scope. Let b be the maximum size of a connected component of this graph, with b=0 if it has no vertices. Let B be its set of vertices.

**Theorem 2 (block reconstruction).** Deciding existence of a paired assignment satisfying all required equalities P, and constructing one if possible, costs at most

    q^b poly(n+m).

There is no exponential factor in |P\B|. Moreover, conditional on any feasible assignment to B, every assignment to P\B extends to a valid paired assignment. Thus the previous common values outside B may be changed arbitrarily without releasing their equalities. The algorithm is polynomial whenever b=O(log n), even if |P| is linear. Alternatively, given a tree decomposition of the active interaction graph of width w, Boolean factor-table dynamic programming gives q^(w+1) poly(n+m) time: every factor scope is a clique and lies in a bag.

Proof. Drop only the certified universally feasible factors for the feasibility test. Check empty scopes and solve the independent connected components by enumeration of their at most b common variables, evaluating (1) by its class support table. Every remaining factor lies wholly in one component. Combine any feasible assignments and choose arbitrary values on P\B. Theorem 1 and the full-support certificates guarantee that the exact original fixed-pin count is positive. Reconstruct actual paired edge letters by increment 23 and check every product and required equality. The same argument proves the converse: any solution of the original problem supplies a feasible assignment in each active block. The tree-decomposition variant uses the standard explicit table recursion on a tree of bags, enforcing equality on their intersections and local factors within a bag. Its complexity follows by trying assignments of a single bag, and reconstruction by recording compatible choices. No assertion that a suitable small-width decomposition exists on large random hosts is used. ∎

The implementation strengthens simple enumeration by propagating single-unassigned-variable constraints, recognizing support certificates after partial assignment, and solving the blocks independently. Old values may be used as search preferences but are never imposed as pins. A node cap yields UNKNOWN, not a negative decision, if reached. A complete search is sound and complete for the required equality set; this is not yet a guaranteed progression algorithm for full consensus.

## 4. A linear free-consensus reservoir, independent of targets

The barbell theorem of increment 21 gives a further constructive consequence that was not quantified there. A *skeleton* consists of two disjoint odd cycles, a connecting path, and trees attached so as to span the connected cubic graph D. It contains m+1 edges. The barbell initializer can extend every assignment of letters on the remaining f=2n-(m+1)=2n/3-1 edges to a paired assignment for every Y: the two cycle-port images of size 45 have a nonempty intersection after path transport.

**Theorem 3.** In the random configuration model, with the uniform occurrence pairing and with probability 1-o(1), there is a publicly computable required equality set P_0 of size (1/9+o(1))n such that **every** assignment of common letters on P_0 extends to a paired assignment for every target Y. Computing P_0 and extending a given assignment take polynomial time. This continues to hold with high probability jointly over the simple host and pairing, by the bounded-factor conditioning to simplicity used in the repository. Consequently for a 1-o(1) fraction of simple hosts the random pairing succeeds with probability 1-o(1).

Proof. In the ordered configuration model fix the two pairings of the four tokens of each original variable and then uniformly shuffle all 4n tokens into the line slots. The unlabeled matching on the slots, with line vertices fixed, is a uniform cubic configuration matching. Conditional on that matching, the 2n pair identifiers are uniformly assigned to its edges; hence the grouping of those edges into n original-variable pairs is a uniform grouping independent of the graph geometry. Choose the spanning barbell skeleton using only the slot matching, not the original variable identifiers. Theorem 2 of increment 21 proves its existence and polynomial search with probability 1-o(1); adjacency choices can be ordered by line and slot positions to ensure this independence. Conditional on the matching and skeleton, the f free edges correspond to a uniform f-subset of the 2n pair identifiers.

Let I_v indicate that both pair identifiers of v are in that subset. Its expectation is (f)_2/(2n)_2. For distinct v,w, the joint expectation is (f)_4/(2n)_4, at most the product of their expectations, since the sampling ratios (f-i)/(2n-i) decrease with i. Here (a)_j is a falling factorial. Therefore Var(sum_v I_v)<=n, while its expectation is n/9+O(1). Chebyshev gives sum_v I_v=n/9+o(n) with high probability (for example take a deviation of n^(2/3)). Set P_0 to these original vertices. Given any common values there, put the prescribed letter on both of their free edges, assign any other free edges arbitrarily, and invoke the barbell fill algorithm. This constructs a paired assignment satisfying all required equalities, for every Y. Conditioning on simplicity loses only a bounded probability factor; the joint success probability implies the typical-host conditional statement by Markov. ∎

This produces a macroscopic set of equalities without searching their common values. It is not a set of known true letters, and it is not a partial assignment guaranteed to extend to full consensus. It works even on public NO words. If the arbitrary common values on P_0 are frozen, it can lead to the same wrong-value obstruction as increment 23.

## 5. Why small blocks cannot be the final general argument

The new factorization has a precise limitation near full consensus. Let U=V(H)\P, u=|U|, and suppose the good-host small-set expansion of §3.7 holds:

    |partial_1 A| >= (3/2)|A| for |A|<=kappa n.

Here partial_1 A is the set of lines containing exactly one variable of A. Every public line avoiding U has no free edges after removing P's pair edges; it becomes an isolated line vertex of the residual graph. Its compiled factor is precisely the original group product equation, with scope its three distinct original variables and no universal support certificate. In particular all these triple cliques are retained in the active interaction graph.

**Proposition 4 (macroscopic active block near full consensus).** If n-u>8u, at least one active interaction block has more than kappa n vertices. More precisely, the total number of P vertices in blocks of size <=kappa n (counting absent/inactive vertices as singleton blocks) is at most 8u.

Proof. For any such block A, a line avoiding U and meeting A must lie wholly within A, because its three-variable clique is active. Thus partial_1 A is contained in N(U). Sum the expansion inequalities over the disjoint small blocks. Each line in N(U) can be counted in at most three of their partial_1 sets. As |N(U)|<=4u, this gives

    (3/2) sum_(small A)|A| <= 3|N(U)| <= 12u.

The bound and conclusion follow. ∎

This proves that the polynomial small-*block-cardinality* guarantee alone cannot bring us into the final small-erasure regime of Kernel R. It is not a bound for arbitrary treewidth solvers, for algorithms using additional algebraic structure within a macroscopic block, or for all inversion algorithms.

There is a second limitation using the constant exterior quotient. Assume the hypotheses of increment 12, and |N(U)|<=min(delta,kappa/2)n. Let C be its two-mark closure. Every paired assignment respecting P defines actual group letters on P; extend arbitrarily on U. All the extensions agree with Y outside N(U), so there are at most K different exterior configurations on V\C. If the free-valued equality problem is feasible, the proof of Theorem 2 allows arbitrary letters on P\B simultaneously for one feasible assignment to B. In particular there are at least $q^{|P\setminus(B\cup C)|}$ distinct exterior configurations. Thus

$$
|P\setminus(B\cup C)|\le \log_q K.
$$

In the localized finishing regime, one cannot hope to make many exterior common values completely unconstrained by deleting universal components. This does not forbid algebraic compression that actually computes their correlated values. We use the joint count only on actual group assignments, not on spurious linear relaxations.

## 6. Executed finite controls

[`Kernel-R-increment-24-symbolic-boundary-check.py`](../checks/Kernel-R-increment-24-symbolic-boundary-check.py) implements the symbolic compiler, exact integer convolution counts, class support table, independent-block solver, and reconstruction via the increment 23 oracle. It imports the increment 20 finite group implementation, increment 21 paired graph and barbell constructor, and increment 23 count oracle. All arithmetic and support tests are exact. No known group witness is supplied to the solver. Planted letters are used to generate some public targets only. These tests are small finite controls, not proofs of asymptotic graph or complexity properties.

### 6.1. Exact symbolic counts and the strict-local-maximum control

On 15 random hosts (three each at n=6,9,12,30,60), choose arbitrary public targets, four random equality masks (sizes 0,floor(n/4),floor(n/2),n), and three random common-value assignments per mask. Compare the product of symbolic counts with the old exact pinned-count oracle. The 180 comparisons all agree (77 positive, 103 zero); the Boolean class support test agrees with positivity in every evaluated component. This checks the new compilation against the earlier exact oracle, not an independent proof of that oracle.

Return to the explicit nine-vertex YES word of increment 22. Its initial synchronized set is P={0,1,2,4,8}, with all five actual values wrong relative to its independently verified unique full witness. For each of the four other vertices v, solve the problem with all six equalities P union {v}, leaving *all six common values free*. Prefer old values as search ordering only. No equality is released at the endpoints. All four searches succeed:

| new required vertex | largest active block | DFS nodes | old common values changed | total synchronized vertices in returned model |
|---:|---:|---:|---:|---:|
| 3 | 6 | 92 | 5 | 9 |
| 5 | 6 | 92 | 5 | 9 |
| 6 | 6 | 92 | 5 | 9 |
| 7 | 6 | 33 | 4 | 6 |

The three full-consensus outputs are genuine verified witnesses. They did not freeze the old letters. Explicitly requiring all nine equalities also reconstructs the unique word in 92 DFS nodes. On the independently exhaustive NO word from increment 21 §5 (3600 choices of the original two-letter peeling set, zero witnesses), requiring all nine equalities returns UNSAT after a complete search of 3661 DFS nodes, below the cap 20000. The known witnesses/verdicts are used only for checking. The number of nodes is not a uniform complexity guarantee; all these cases use the tiny original host. These controls demonstrate the distinction from increment 23's frozen-value exchanges; they do not prove that the same block solver can resolve the large coupled component.

### 6.2. Structural scaling and partial consensus

Four independent hosts at each n=30,60,120,300,1200, with nested random masks P of fractions 0.10,0.20,0.30,0.40,0.60,0.80,1.00. The same host, word and pairing are used across its seven masks. The 140 compiled networks measure the symbolic active scopes and largest independent block. For masks at most 30% with largest block <=10, actually run the free-valued solver with a 2000-node cap. All 48 attempted cases return verified paired assignments respecting every requested equality; the other 92 are **not run**, not rejected. The program also chooses the barbell skeleton with adjacency ordering independent of original edge-pair identifiers, tests arbitrary common values on its fully free pairs, and verifies all 20 such completions. No asymptotic threshold is inferred from this sample.

At n=1200 the four largest active block sizes are:

| fraction of required equalities | sizes of largest blocks in the four runs |
|---:|---|
| 0.10 | 3, 3, 3, 0 |
| 0.20 | 9, 10, 8, 7 |
| 0.30 | 140, 151, 165, 162 |
| 0.40 | 414, 429, 421, 423 |
| 0.60 | 720, 720, 720, 720 |
| 0.80 | 960, 960, 960, 960 |
| 1.00 | 1200, 1200, 1200, 1200 |

All four 20% problems are solved without supplied common letters, in respectively 57,39,34,43 DFS nodes across their separate active blocks. Their total active boundary sizes are 61,44,38,46. At 30%, the much larger blocks are not attempted by this benchmark. The four barbell-derived unconstrained equality sets at this size have sizes 123,122,126,139, consistent with the separate n/9 proof. The data preserve every individual run, its random seed, class-factor statistics, and the solver status when attempted. These experiments show a useful early-stage factorization, and why its observed scaling cannot be extrapolated to full consensus. The deterministic expansion proposition gives a rigorous separate obstruction near the end.

## 7. Conclusion and remaining target

This pass computes an exact symbolic representation of the conditional counts, rather than evaluating a sequence of frozen-value choices. It eliminates universally feasible components for decision and permits the common values of entire independent blocks to change jointly. The linear-size unrestricted reservoir is a constructive random-host theorem, not just an experimental rate. It does not identify any true original letters. On the exact local maximum of increments 22–23 the block solver preserves all old equalities at its endpoints while changing their wrong values, and can reach full consensus.

What remains is to solve the macroscopic active block without enumerating its common letters. The compiled boundary factors use only class supports and words in variables occurring at most four times in total. Near full consensus, some factors are the original ternary group product equations, so the representation does not evade that problem. A potential next algebraic target is a compression of the coupled class-word relations (or exact symbolic weighted summation) that handles this macroscopic block. The small-block solver, universal-component deletion and exact conditional evaluation alone do not provide such a compression. No polynomial uniform public inverter, no general progress theorem, no NP-hardness proof for typical random hosts, and no P=NP/P≠NP/NP⊄P/poly statement follows.

No new literature search, external novelty claim, Lean compilation or independent re-audit of earlier host estimates. The earlier manuscripts are tracked in [PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57). The necessary modules are included here for standalone reproduction.

## Reproduction

For a standalone run, work in a disposable copy of [checks](../checks/) with Python 3 and NumPy.

    python3 Kernel-R-increment-24-symbolic-boundary-check.py

The [checks directory](../checks/) contains the program, its increment 20/21/23 dependencies, two input fixtures and a reference result. The checker performs the exact support-table checks, 180 count comparisons, four free-valued endpoint searches, full YES and independent NO controls, and structural scaling benchmark. Earlier exploratory runs were superseded by the completed final run. The proof of Theorem 3 uses the label-independent skeleton choice and the graph theorem of increment 21, not the finite samples. The exact solver does not implement a general treewidth algorithm; Theorem 2's treewidth variant is a paper consequence. No general mixing or polynomial search-time guarantee is inferred from the recorded node counts.
