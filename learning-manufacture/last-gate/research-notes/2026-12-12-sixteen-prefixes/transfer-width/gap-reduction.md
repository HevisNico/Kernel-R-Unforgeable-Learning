# Kernel R · A proposed gap reduction for local parity votes

**Section 6 of [Unanimous parity votes and global consistency](local-votes.md) · 12 December 2026**

> **Status.** This is a proposed proof for independent review. In particular, §6.1 requires the per-address noise and occurrence bounds in addition to the usual gap theorem. The tests in this directory implement neither the PCP verifier nor the template search. The list constructions, rank bounds and prism examples do not rely on this reduction.

The notation for checks, blocks, boundaries and the two list criteria comes from §§2–5 of the [main note](local-votes.md). References to the verifier paper are identified separately.

## 6. A harder test for the proposed shortcut

The prism gives a counterexample to a decoding rule. One can ask a stronger question. Would **some other** polynomial procedure always get a fixed advantage when short votes are unanimous and a witness has very few parity errors through each variable? The following reduction concerns this promise itself. The details matter because ordinary gap hardness does not immediately supply these properties.

**Proposed gap theorem.** Fix an integer $h\ge4$, a power of two $q\ge2$, and constants $0<\eta<1/8$, $\xi>0$. Consider E3-CNF on distinct variables per clause, with linear supports, meaning that two different clauses share at most one variable. Impose these structural restrictions on both sides of the gap.

1. Each row participates in exactly $q-1$ four-row checks. Its sets of three predicting rows are pairwise disjoint.
2. Every check involving at most $h$ rows passes. The rows can even be presented in the blocks of §3.

The proposed reduction would establish NP-hardness of the following distinction.

* **YES.** A satisfying assignment exists with at most a $\xi$ fraction of incident parity errors at each variable.
* **NO.** Every assignment satisfies at most a $7/8+\eta$ fraction of the clauses.

All parameters here are fixed **before** the input size grows. The degree bound in the construction depends on these parameters, in particular on the soundness slack. This statement gives no hardness for an advantage allowed to shrink with that degree. The proof does not cover checks whose length grows with the input size.

### 6.1. The source gap with very few errors per queried proof bit

The external input is the verifier in [Johan Håstad, *Some optimal inapproximability results*, §§2.5, 3 and 6, Theorem 6.5](https://people.kth.se/~johanh/optimalinap.pdf). We use the [three-query test on printed page 42](https://people.kth.se/~johanh/optimalinap.pdf#page=43) and [its mixture on printed page 48](https://people.kth.se/~johanh/optimalinap.pdf#page=49). We spell out the extra properties used here.

Choose the verifier soundness at most $7/8+\eta/16$ and all noise parameters below $\xi/8$. The verifier's small parameter can be made arbitrarily small. For fixed parameters take the repetition count $u$ sufficiently large. The verifier starts from the three-literal, five-occurrence instance of §3 of Håstad’s paper. It samples $u$ clauses and one variable of each. Discard tests with intersecting sampled clauses. This drops probability $O(u^2/m_0)$ for $m_0$ starting clauses, by the degree bound. Thus it preserves perfect completeness and costs arbitrarily little soundness slack for sufficiently large inputs. Small starting sizes can be decided directly. On retained samples the selected set $U$ has size $u$, the set $W$ of all sampled variables has size $3u$, and $H$ denotes the conjunction of the sampled clauses.

In the paper's signs, reject only if all three answers are $+1$. The disjunction uses literal truth for a $-1$ answer. Under a correct proof, the answers are the evaluations of $f,g_1,g_2$ at the corresponding restrictions of the satisfying assignment, since folding and conditioning preserve those evaluations. The functions $f,g_1$ are independent and uniform. When the relevant $f$ value is $+1$, $g_2$ is the negative of $g_1$. When it is $-1$, $g_2$ equals $g_1$ except for a noise flip of probability $\epsilon_j$. Thus the answer product is $-1$ except in the latter noise event. This is precisely an odd number of true literals except for that event.

**Local accounting.** Fix the sampled clauses, selected coordinates and mixture index. Conditional on $f$, the error probability is at most $\epsilon_j$. Conditional on $g_1$ it is also at most $\epsilon_j$. The whole function $g_2$ equals $g_1$ times a sign vector determined by $f$ and independent noise. A uniform $g_1$ makes $g_2$ independent of that vector and of the data generating it. The same bound therefore holds conditional on $g_2$. The actual proof address at a position is a deterministic function of that queried function and the fixed context, including its folding and conditioning. Averaging proves the error bound per address, counting occurrences by slot. This reasoning does not condition on the simultaneous values of two queries.

One technical precaution preserves that argument. Keep repeated underlying addresses as separate slots in this intermediate test list. They will be replaced by distinct clone variables. Their total test mass can be made less than $\eta/8$. Indeed the first table is separate since $|U|\ne|W|$. A collision between the other two addresses requires $g_1,g_2$ to agree up to a global sign on all inputs satisfying $H$. For each of the $2^u$ assignments on $U$, choose one satisfying extension to $W$, possible by disjointness. The relative signs at those extensions are independent, using distinct uniform entries of $f$ and independent noise. Each sign has probability at most $3/4$ for noise below $1/2$. Collision probability is at most $2(3/4)^{2^u}$. Choosing $u$ large suffices.

The parameters can be made rational with all noise probabilities below $\xi/4$ and $1/2$. After fixing $u$, the random tables have constant size. Approximate the noise probabilities themselves sufficiently closely to make the change in total variation arbitrarily small, for example by coupling the finitely many noise coins. This preserves the per-address argument and perfect completeness. Clear common denominators by integer replication. Conditional on the outer choices, these denominators depend only on fixed parameters. All disjoint outer choices are uniform.

The result is a polynomial list of three-slot tests with NO optimum at most $7/8+\eta/4$, repeated-address mass at most $\eta/8$, and YES error rate at most $\xi/4$ per proof variable by occurrence. Each proof variable occurs a bounded number $\Delta_0$ of times. For a fixed table $U$ there are at most $u!5^u$ ways to choose its ordered incident starting clauses and selections. For a fixed table $W$ the starting clauses contained in it come from at most $15u$ incidences. Again only constantly many ordered choices are possible. The function tables, mixture and multiplicities add constant factors. This degree observation is why the next construction can use a fixed finite template.

### 6.2. A finite template with mixing and no short incidence cycles

Give the test occurrences colors so that any two tests sharing a proof variable have different colors. Greedy coloring with $3\Delta_0+1$ colors suffices. Fix a rational $0<\tau<\min(1/4,\eta/8)$. For these fixed constants we need a template on clone indices $[B]$ with the following properties. Its blocks are ordered tuples of $3q$ distinct indices, split into three sides of size $q$. Each block has one of the colors. For an integer $D_0$ the requirements are

* At each color, position and index, the number of blocks using that index at that position lies between $(1-\tau)D_0$ and $(1+\tau)D_0$.
* For every color, one fixed position on each of the three sides, and any three subsets $A_1,A_2,A_3$ of $[B]$, let $T$ count the blocks having the three entries in the respective subsets. Require
  $$
  \left|\frac{T}{BD_0}-\prod_{i=1}^3 \frac{|A_i|}{B}\right|\le\tau.
  $$
* The bipartite graph joining blocks to their indices has no cycle of length at most $2h$.

Here is an existence proof and a deterministic way to use it. Let $B$ tend to infinity through powers of two and $D_0=(\log_2 B)^2$. For each color independently sample $BD_0$ blocks with all positions independent, initially allowing repeated entries. The counts at any fixed index and position have mean $D_0$. Binomial concentration with tolerance $\tau/2$ and a union bound over $O(B)$ choices give the first property with room to spare. For a fixed box and positions the count is binomial on $BD_0$ trials with mean $BD_0\prod_i(|A_i|/B)$. The two-sided tail bound at additive tolerance $\tau BD_0/2$ is $\exp(-\Omega_\tau(BD_0))$. This absorbs the at most $2^{3B}$ boxes times a fixed number of color and position choices.

Count a repeated entry as a two-edge cycle in the incidence multigraph. With probability tending to one no two distinct cycles of length at most $2h$ are at graph distance at most two. To see this, take their union with a shortest connecting path when needed. This is a connected multigraph of bounded size with at least two independent cycles. If it has $v$ index vertices, $t$ block vertices and $e$ edges, then $e\ge v+t+1$. There are finitely many patterns, including the choices of distinct positions for the incidence edges at a block. For each, the expected number of embeddings is at most

$$
O(B^v(BD_0)^t B^{-e})=O(D_0^t/B)=o(1).
$$

Delete every block on a short cycle. An index loses incidences from at most one such cycle, hence at most $h$ blocks per position. This fits within the reserved slack. For the box counts we also bound the total deletion. The expected number of short cycles is $O(\sum_{j=1}^h D_0^j)$, by the same pattern count with $e=v+t$. With probability tending to one there are at most $\sqrt B$ such cycles by Markov's inequality. Deleting at most $h\sqrt B$ blocks in total preserves the two-sided box bound within the reserved slack. All remaining blocks have distinct entries. This proves existence. Every requirement is decidable on a finite candidate, so a deterministic search over increasing finite sizes and templates finds one. That expense is a constant depending on the fixed parameters, potentially enormous. It does not depend on the input. No randomized complexity assumption is used.

### 6.3. Replace tests by addition tables

Give each proof variable $v$ clones $(v,i)$ for $i\in[B]$. For every test with ordered signed slots on $v_1,v_2,v_3$ use all template blocks of its color. A template index $i$ on side $j$ denotes the clone $(v_j,i)$. Within each such block write the $q^2$ disjunctions of §3, using the test's literal sign on every occurrence on that side. The $3q$ indices of the template block are distinct, so even repeated original proof addresses now give distinct variables per clause.

The incidence graph of the resulting **blocks** and variables maps to the template by forgetting proof-variable names and test identifiers. It is locally injective. At a block all indices are distinct. At a clone no two different incident tests have the same color, and a given test uses each template block of its color only once. Thus a cycle would project to a closed nonbacktracking walk, which contains a cycle no longer than the walk. The block incidence graph has no cycles of length at most $2h$. In particular two blocks meet in at most one variable. Within each block the supports were linear already.

Every check using at most $h$ rows decomposes into internal checks. Indeed the involved blocks and their variables form a forest. Take a leaf block after removing variable leaves, so that at most one of its variables is shared with another remaining block. Its boundary in the check can only use that one point. The boundary parity argument of §4 forces zero. Remove the block and continue. All internal checks pass, since labels are constant within a block and each check contains an even number of rows. This proves the claimed structural promises and the exact number of votes.

**YES.** Copy the proof bit to every one of its clones. Every new disjunction is satisfied. Each old test occurrence at a proof variable contributes between $(1-\tau)q^2D_0$ and $(1+\tau)q^2D_0$ incident rows to each of its clones. There are $q$ positions per side and $q$ rows through a position. The local parity-error fraction is at most $(\xi/4)(1+\tau)/(1-\tau)<\xi$.

**NO.** Fix any assignment on clones. Independently for each original proof variable, choose a uniform clone and read that bit. For tests on distinct proof variables, the failure probability is the product of the three false-literal densities. For any one of the $q^2$ index triples in the addition table, apply the box estimate to the three sets of clone indices making the corresponding literals false. Hence the number of failures per distinct-address test is at least $q^2BD_0$ times its rounded failure probability minus $\tau q^2BD_0$.

Discard the contribution of repeated-address tests to this lower bound, losing at most $\eta/8$ in the original average. Since the expected old failure fraction is at least $1/8-\eta/4$ and each color has at most $(1+\tau)BD_0$ blocks, the new failure fraction is at least

$$
\frac{1/8-\eta/4-\eta/8-\tau}{1+\tau} > 1/8-\eta.
$$

All constants can be fixed in the stated order. This completes the proposed reduction.

### 6.4. Consequence for the two transfer questions

Suppose a uniform polynomial constructor beats $1/25$ in the signed model by a fixed positive amount on the YES instances described above, for all sufficiently large sizes. Choose $\eta$ strictly smaller than the induced margin and take $K$ odd sufficiently large compared with $s$, still polynomial. A width $w$ gives a list whose average false fraction is at most $sw/(KM)\le(25/8)w/K$. In the pinned model a fixed improvement below $1/9$ in the maximum failure fraction gives the analogous bound $(9/8)w/K$. Direct verification of the best list member separates the gap cases. Off promise cap the computation and reject malformed outputs. Subject to the proposed gap theorem, either constructor for a fixed margin uniform over the chosen gap instances would give $\mathrm P=\mathrm{NP}$.

The structural promise can include global inconsistency of the parity labels for this implication. If the equations are consistent, elimination already gives a satisfying assignment. The reduction can accept that case immediately. The unresolved case is the one in which the full parity system is inconsistent and the original disjunctions must be used to decide which equations to relax.
