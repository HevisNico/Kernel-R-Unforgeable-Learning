# Kernel R · Choosing a dependence from public clauses

*Research note for review · 12 December 2026*

**Main result.** On an explicit family of ordinary 3-CNFs, two elimination runs in different characteristics recover the unique live prefix, even with many witnesses. The procedure reads the clauses. It receives no witness, flow labels, graph, shared counter, moduli or oracle answers. It uses a specified variable order. It constructs a rank-14 trace and a nonzero dependence as required in [Sixteen prefixes and one safe deletion, §3](README.md).

**Boundary.** The same procedure can return no information on an instance with a unique live prefix. Section 5 gives a linear-size transformation of arbitrary 3-CNF preserving the original solutions under projection while defeating the precise local extraction and preprocessing rules used here. The uniform choice problem for arbitrary formulas remains open. This note proves neither equality nor separation of P and NP.

## 1. The information to exchange

Let $j=(j_0,j_1,j_2,j_3)$ be four Boolean variables. Write $J=j_0+2j_1+4j_2+8j_3$ as an integer. A prefix is live if a satisfying assignment realizes its index. In the general sixteen-prefix problem, add a circuit requiring the witness to extend the prefix indicated by $j$. For the family here the four index bits are already the first four witness bits.

Consider one modular consequence on Boolean variables $z=(x,j)$,

$$
                         c+\sum_i a_i z_i=0\pmod p.
$$

Choose integer representatives for the coefficients. The interval

$$
 \left[c+\sum_i\min(a_i,0),\quad c+\sum_i\max(a_i,0)\right]
$$

contains every possible integer value of the left side. If the interval contains no multiple of $p$, the batch is empty. If it contains exactly one multiple $kp$, the equation holds over the integers with right side $kp$. Otherwise skip this row. **The interval test must precede subtraction across different moduli.**

Stack the resulting integer equations as $Ax+Bj=b$. Projecting away $x$ over the rationals leaves a necessary affine system on $j$. Its rank, in the consistent case, is

$$
 r=\operatorname{rank}_{\mathbb Q}[A\ B]-\operatorname{rank}_{\mathbb Q}A .
$$

Check all 16 indices against this projected system. Let $S$ be the set retained. Every live index belongs to $S$. An index outside $S$ is safe to remove even when several prefixes are live.

**Lemma 1.** If $S$ is nonempty, its points satisfy at least $r$ independent affine parities. Subtract a fixed point of $S$ from the others over the integers. The difference matrix has rational rank at most $4-r$. Reduction modulo two cannot increase this rank, by the minor criterion. Its binary nullspace gives the claimed parities. Direct enumeration can find more than $r$.

For two independent parities, let $t_1,t_2$ indicate their satisfaction on a selector $s$. Complete them to affine coordinates $t_1,t_2,t_3,t_4$. The common trace is

$$
                    g=t_1t_2,\qquad h=g t_3.
$$

Its quadratic readouts span the 11 raw quadratics, $t_1t_2t_3,t_1t_2t_4$ and $t_1t_2t_3t_4$. Thus its moment rank is 14. The four points with $t_1=t_2=1$ are exposed, as multiplying the corresponding literals gives each point indicator. Each of the two opposite half-cubes supplies a row dependence. The first such dependence is the vector $1+t_1$. Its support misses every live point. One known parity already permits deletion by the parity criterion in [§3 of the first note](README.md). In that case the script also exhibits a rank-15 trace using **three** products. Only the rank-14 construction above uses two products.

## 2. A family on which the choice can be computed

Take a connected graph with $m$ vertices, an arbitrary orientation and a root $o$. Let $\partial$ denote outgoing minus incoming flow. Choose distinct primes $P,Q>m+15$. Use a common private bit $x_v$ at each vertex and two independent sets of private edge residues $y,z$. The public charges are $c_v,d_v$. Require

$$
 \begin{aligned}
 (\partial y)_v&=x_v-c_v &&\pmod P,\\
 (\partial z)_v&=x_v-d_v-[v=o]J &&\pmod Q .
 \end{aligned} \tag{1}
$$

Let $a$ and $b$ be the least nonnegative residues of the respective total charges. Assume $m/3\le a\le 2m/3$, $m/3\le b\le b+15\le 2m/3$ and $0\le a-b\le15$.

**Theorem 2.** Either network alone admits all 16 indices. Together they admit exactly $J=a-b$.

Summing the first and second network respectively eliminates the edges. With $X=\sum_v x_v$ this gives $X=a\bmod P$ and $X=b+J\bmod Q$. Since $0\le X\le m$ and the moduli exceed $m+15$, both lift to integer equalities. Conversely any demands of sum zero on a connected graph can be routed by processing the leaves of a spanning tree, leaving the root equation automatic. Each of the $\binom{m}{a}$ choices of the common word of weight $a$ thus extends at $J=a-b$. For the individual networks take a word of weight $a$ or $b+J$, respectively. $\square$

The statistic $X$ has the **same integer meaning** in both networks. Comparing two residues of unrelated quantities would give no such conclusion.

### A worked public example

In the largest test the program received a shuffled 3-CNF on 80,855 variables with 290,136 clauses. From an elimination scan through the primes up to 91 it recovered the two rows

$$
                 X=31\bmod 83,\qquad X-J=22\bmod 89 .
$$

Here $0\le X\le64$ and $-15\le X-J\le64$. The integer difference gives $J=9$. The trace uses $g=s_0(1+s_1)$ and $h=g s_2$. Its four exposed indices are $1,5,9,13$. The even indices give a nonzero dependence, so the algorithm can delete index 0. No satisfying assignment or list of live indices enters the calculation. The concrete instance is a finite test of the procedure. For this six-dimensional cube, the star bound in §4 is $4\cdot 6=24<32=m/2$. The 16-vertex cube tests in §6 fall outside the sufficient size and weight conditions.

## 3. Recovering the rows without labels

The following procedure operates directly on the CNF. A scope is the set of variables of a clause. The order used for the positive theorem places $j$ first, the shared $x$ next and all other variables later. Neither the end of the shared block nor the internal order of the later variables is supplied. Clause order is immaterial.

1. For each scope and each union of two ternary scopes sharing two variables, enumerate the assignments to at most four variables satisfying **all** clauses contained in the selected scope. Compute a rational basis of the affine equations on these assignments and clear denominators.
2. For each prime up to a polynomial cutoff, reduce those rows modulo the prime and eliminate with **largest variable first**. Treat the constant as column zero. Keep the echelon rows. For every initial segment of the variables the rows whose pivots lie inside it span the projected row space. In a combination using a later pivot, the largest used pivot cannot cancel.
3. Center the nonconstant coefficients and apply the interval test of §1. The implementation groups lifted rows with identical hidden coefficient vectors and subtracts each from a representative of its group. All resulting equations involve only $j$. This inexpensive special case of the rational projection suffices here. A second entry point performs full projection on a supplied list of modular network components.
4. Enumerate the surviving Boolean indices and generate a trace when possible. Return an explicit inconclusive result if all 16 remain.

All these steps have polynomial cost for a polynomial scan bound. Soundness requires only that the supplied clauses are genuine constraints. In particular this algorithm never treats survival of the rational tests as a certificate of satisfiability.

### Encoding (1) with ordinary clauses

Here 3-CNF allows clauses of width at most three. The generated inputs use unit clauses for fixed bits and ternary clauses for gates and padded equalities. Take the charges in their canonical ranges. Encode a residue by a binary word of $\lceil\log_2 p\rceil$ bits. Extra representatives are harmless because the congruence uses their integer values modulo $p$. At a vertex enforce the integer equality

$$
 \sum_{\mathrm{out}}Y_e+c_v+[\text{second network and }v=o]J+pL_v
       =\sum_{\mathrm{in}}Y_e+x_v+pR_v ,
$$

using the appropriate charge in each network. The nonnegative local quotient words can hold at least $\deg(v)+3$. Canonical residues always fit this bound. A multiple of a constant is a sum of shifted copies, with fresh copies constrained equal. Use full-precision addition, pinned constants and equality of the two sides. A mismatch on high bits is forbidden.

A half adder uses two ternary truth tables on the same pair of inputs, enforcing XOR and AND outputs $s,c$. Step 1 sees $u+v=s+2c$. For a full adder, use two half adders and a ternary carry table that forbids two simultaneous carries and adds their values. This is correct for the outputs of the two half adders. Equality can be encoded by padding its two binary clauses with both signs of a fresh variable. Each needed affine equality is in a scope of the scanned kinds.

The rational basis used by the script continues to span the needed local equalities modulo the two large primes. Indeed independence of the pivot columns is witnessed by a nonzero minor of a matrix of at most five Boolean columns including the constant. Subtracting the first row when the constant is present reduces the determinant bound to that for at most four columns with entries of magnitude at most one. Hadamard's inequality gives 16. The same bound holds for minors without the constant. Hence primes greater than 16 preserve those pivots and the denominators are invertible. Summing the local adder identities, with binary place weights, produces the vertex equation modulo its own prime. The quotient words cancel modulo that prime. Summing vertices produces the two desired rows in the respective row spaces.

### Why these particular rows survive elimination

Membership in a large row space alone would be insufficient. The algorithm examines a basis. For a concrete infinite family, use the graph of the $h$-dimensional Boolean cube on $m=2^h$ vertices and sufficiently large $h$. In characteristic $P$, every projected affine equation on $(x,j)$ must hold for **every** $j$ and **every** Boolean $x$ of weight $a$. The first network is then genuinely satisfiable. The second admits the consistent local averages proved below. In characteristic $Q$ the roles reverse, and the weight is $b+J$.

For fixed $j$, swapping a one and a zero in such an $x$ forces all coefficients on the $x_v$ to be equal. Both weights are strictly between 0 and $m$. Varying $j$ on the four-cube then forces the remaining coefficients. Thus the respective projected spaces have dimension exactly one, spanned by $X-a$ and $X-b-J$. At the end of the shared block the basis must therefore contain the claimed rows. The last shared variable has coefficient one in each normalized row. Their centered hidden coefficients coincide as integers. Even if a third lifted row was stored first for this hidden vector, subtracting the two differences from that representative recovers $J=a-b$ in the projected system. Soundness and the witnesses of Theorem 2 then give exactly one surviving index.

**Prime cutoff.** The scan must include both primes. For a fully specified family take the first two primes greater than $m+15$. Let $t=4(m+17)\lceil\log_2(m+17)\rceil$. Each prime contributes at most a factor $t$ to $\binom{t}{t/2}$ by the floor counts in the three factorials. Thus $t^{\pi(t)}\ge 2^t/(t+1)$, where $\pi(t)$ counts primes up to $t$. Taking logarithms gives $\pi(t)>m+17$ for sufficiently large $m$. Both primes are below $t$. The two sets of edge words on the cube alone use at least $m(\log_2 m)^2$ variables, so the default prime limit equal to the variable count eventually suffices. The examples use shorter explicit limits. The proof of the positive result for this family is complete once the local averaging assertion below is established.

## 4. A local averaging proof

This section justifies the basis argument. It also explains why the two calculations can each look consistent on all small windows when their global demands are incompatible.

In the Boolean cube, every vertex set $U$ of size at most $m/2$ has at least $|U|$ boundary edges. For a direct induction split the cube in half and let the two part sizes be $u\ge v$. The internal boundaries contribute at least $\min(u,m/2-u)+\min(v,m/2-v)$ by induction, and the crossing matching contributes at least $u-v$. Their sum is at least $u+v$ when $u+v\le m/2$. Consequently deleting $r<m/2$ edges leaves a unique component larger than half the vertices. Otherwise summing the boundary inequalities gives $m\le 2r$. The complement of that component has at most $r$ vertices.

Work over a field of characteristic different from the modulus $q$ of one flow network. Fix all bits $x,j$, satisfying the other network exactly. The $q$-network may have demands $b_v'$ of nonzero sum. For a set $S$ of fewer than $m/2$ observed edges, choose a vertex in the large component of the graph after deleting $S$. Move the entire demand discrepancy to that vertex. Take the average over the resulting consistent flows, restricted to $S$. The number of flows is a power of $q$, since the non-tree edges are free. Division by this number is legitimate.

These averages agree on overlaps. Moving the discrepancy between two vertices of the large component translates flows along a path avoiding $S$ and fixes the observed edges. For nested sets the larger deletion leaves a large component inside the earlier one. This proves marginal consistency. If the set contains the full star of a vertex, that vertex is isolated and cannot carry the discrepancy. Its equation therefore holds exactly in every term being averaged.

Evaluate all compiled Boolean wires using the canonical residues and local quotient choices at each vertex. Choose arbitrary local outputs at a failed equation. Each wire depends on at most one vertex star, apart from constants, fixed bits and copies. Every scope of Step 1 touches at most four stars. For sufficiently large $h$, $4h<m/2$. The discrepancy can be placed away from all touched vertices. Every local equation holds on every term of that average. The consistent single-wire averages give a simultaneous solution of the **affine** row system in the given field with the chosen $x,j$. These averaged values of auxiliary wires need not be Boolean. This proves the assertion used in §3. It does not construct an actual inconsistent flow.

The same locality argument applies to fixed-width checks on the canonical group construction. For each satisfied clause choose a fixed local realization of its [seven-line gadget](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L1804-L1850) from its three inputs, with an arbitrary default on a failed clause. For copies and ties use the [explicit extension in #62](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L1999-L2007). Each selected local wire then uses only a constant number of stars. The actual solver takes the sparse clause description, obtainable from the visible [presence slots](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L1905-L1912). It does not materialize the full regularized host. The argument concerns designed inputs only.

## 5. What can be hidden from the extractor?

The interval argument is sound for every input. Its effectiveness depends on which identities reach it.

### A failure that can be repaired

Take two disjoint implication paths from $x$ to $\neg x$ and from $\neg x$ to $x$, of length $L\ge3$ each, with fresh internal variables. A directed edge $a\to b$ denotes $\neg a\lor b$. Guard every edge by adding the literal $\neg u$. The resulting formula forces $u=0$. With $u=1$ the two paths contradict each other. Every proper subset of the edges is satisfiable even at $u=1$. Break one arm and choose the starting value to make the intact arm vacuous, satisfying the remaining two segments of the broken arm separately.

Replace an original three-literal clause $\ell_1\lor\ell_2\lor\ell_3$ by

$$
 (\neg t_1\lor\neg t_2\lor\neg t_3)
 \ \wedge\ \bigwedge_{i=1}^3(\ell_i\lor t_i\lor u_i)
$$

using fresh $t_i$ and fresh guarded paths forcing $u_i=0$. This preserves exactly the original satisfying assignments under projection.

Every subformula of fewer than $2L$ clauses has full rational affine span, even after fixing arbitrary original variables, on the remaining coordinates. To see this, turn all guards on and satisfy the selected path fragments. The old variables are free, and the $t_i$ can be varied individually from zero. To toggle one guard, set the corresponding $t_i=1$ and the other two to zero. Use the same path assignment on both sides. To toggle an internal path variable, turn its guard off and use that same setting of the $t_i$. Thus every unfixed coordinate can change alone. No nonconstant affine equality can hold. The same argument works whenever every guarded pair of paths is missing at least one edge. A scope of at most four variables cannot contain a complete pair, which uses $2L$ variables including its guard. Thus the argument applies to every scope used in Step 1, regardless of its clause count.

The separate probe in the program pins one literal at a time and uses the binary implications from ternary clauses shortened by the pin. It finds all these forced guards. On the 352- and 736-clause examples it recovers the 48 guards and bounded resolution restores the live index 15.

### A counterexample to both steps together

The script contains a fixed formula named GUARD with 54 clauses on nine bits. The following finite facts are checked from its literal list.

- Only the all-ones assignment satisfies it, by enumeration of all 512 assignments.
- The affine scope scan returns no rows. Neither polarity of any single pin yields a contradiction by the binary probe.
- Every variable appears at least twice with each sign. No pure or single-positive, single-negative elimination in the script applies.

The following transformation works for **every** input formula with three distinct variables in each clause. Use the preceding three-selector replacement, now with $\neg h_i$ in place of $u_i$, where each $h_i$ is the first bit of its own disjoint GUARD copy. For each original variable $v$ append two clauses of each sign $(\pm v\lor h'\lor h'')$ using new independent copies in every position. They are always true and ensure frequent occurrences of both signs.

**Proposition 3.** This is a linear-size transformation preserving the projection of all solutions. The combined probe, bounded elimination and affine scan return no prefix information on the transformed formula.

*Proof.* The private copies force every $h_i$ to one. Each old clause now needs at least one selector $t_i=0$ and its corresponding literal true. Such selectors exist exactly when the old clause holds. This proves projection.

Call the clauses outside the private copies connectors. Different connectors share at most one variable. Each connector meets a given private copy in at most one variable. Thus every union of two ternary scopes sharing two variables comes from a single private copy and contains no connector. Each individual connector allows seven points of a three-cube and has full affine span. The finite GUARD check therefore exhausts the remaining affine scopes.

When an original variable is pinned, the newly shortened connectors are satisfiable on disjoint pairs. When a selector is pinned, at most one of its two oppositely signed occurrences shortens. Pinning a private variable either affects only its own copy or adds one shortened connector on two variables outside the copy. The latter is disjoint from the internal binary clauses. In all cases the shortened binary clauses are jointly satisfiable, so the probe forces nothing. The only variables eligible by sign counts for bounded elimination are the selectors. Each such resolution would yield four distinct literals and is skipped. Repeating these same rules changes nothing. $\square$

The bounded elimination rule drops pure non-prefix variables and resolves a non-prefix variable occurring once with each sign only if the resulting clause has at most three literals. The program checks this construction on 5,272 clauses whose only live prefix is 15. A nine-variable truth-table recognizer could undo these specific copies. The proposition is limited to the specified rules. It shows why independently increasing the number of primes in the scan cannot make those rules complete.

## 6. Reproduction and scope

The [companion program](kernel_r_public_choice.py) uses Python 3.10 or later and the standard library. Run the following commands from this directory with assertions enabled. Both masking routines reserve variables 1 through 4 even if one of them is absent from the clauses. The default tests include this case and the empty formula.

- Run `python3 kernel_r_public_choice.py` for the network, CNF, masking and guard tests.
- Run `python3 kernel_r_public_choice.py --extended` for the three shuffled hypercube tests.
- Run `python3 kernel_r_public_choice.py input.cnf 101` for DIMACS input with clauses of one to three distinct variables. Variables 1 through 4 give the index in little-endian order. The optional number caps the prime scan. Append `--probe` to use the binary probe and bounded elimination before the scan.

| Input | Check | Outcome |
|---|---|---|
| 48 paired charge arrays | Positive unit-slot labels only, known layout | All 16 index values recovered at three sizes |
| 250 small modular systems | Exhaustive Boolean comparison | No viable index removed |
| 32,280 shuffled clauses | Cycle, 9,297 variables | Index 11, rank 14 |
| 41,096 shuffled clauses per case | Two four-dimensional cubes | Indices 0 and 15, rank 14 |
| 290,136 shuffled clauses | Six-dimensional cube, 80,855 variables | Index 9, rank 14 |
| 54 clauses, then 5,272 clauses | Fixed guard, then wrapped formula | All indices retained despite unique live index 15 |

The unit-slot tests use the known layout and consecutive moduli $m+16,m+17$, which may be composite. They exercise the integer lift directly. The clause-only tests recover the modular consequences by prime elimination.

The generated CNFs are structured tests. Their expected indices are used in generation and verification only. The solver receives the clauses and the prime scan bound. The affirmative theorem uses the shared variables preceding all the flow and auxiliary variables. The counterexample does not use a hidden permutation of those variables.

**Remaining question.** Can a uniform algorithm obtain a usable global relation when the relevant constraints are hidden by arbitrary solution-preserving encodings? In the [sixteen-prefix formulation](README.md), one correct nonconstant parity in the single-live case suffices. The construction above obtains that information on a family and exhibits a failure on general formulas.

## Appendix. Why passing only small predicates between fields can fail

Here is a stronger restricted statement about (1). It explains the importance of exchanging a relation on the whole common word. This argument is separate from the correctness of the solver.

Use the cube graph of §3. Fix an index, even a wrong one. A reasoning procedure has the usual Boolean variables of the given encoding. Over any chosen field it may use polynomial calculus of degree at most $d$ with linear combinations and multiplication by a variable. Boolean reduction is allowed. It may discard a tuple on at most $k$ variables when adding its pins yields a degree-$d$ refutation over any field. These discarded tuples can be used as local forbidden-pattern axioms over **all** fields. The procedure can repeat this rule arbitrarily. It may not exchange unrestricted equations on many variables, change the encoding, introduce arbitrary new extension wires, or combine a case split recursively without accounting for the pins.

For a fixed index, every variable is a function of primitive coordinates consisting of the common bits and the two sets of edge residues. Choose a bound $L$ on the number of primitive coordinates needed for one variable, and also for one original axiom including all the stars it needs to be true. One can take $L=32(h+1)$ for the local encodings above, enlarging it by a fixed factor if necessary. A canonical local assignment on a failed vertex can be defined by an arbitrary fixed default at that vertex. Put $D=L(d+k+1)$ and assume $16D\le m$.

**Claim.** This procedure cannot refute any of the 16 index choices. In particular it cannot refute the 15 wrong choices on the instances of Theorem 2.

### Legal local tuples

For a tuple of at most $k$ variables collect the primitive supports of those variables. Mark the common bits in these supports and delete the supported edges in each network. Call the tuple legal if it is realized by a common word and two flows obeying all vertex equations except possibly at one vertex of the large remaining component of each network, using the canonical local assignments. The empty tuple is legal. Legality passes to restrictions. The two defects may differ.

Fix any legal tuple and any field $K$. Choose one network to be the potentially inconsistent network so its prime $q$ is different from the characteristic of $K$. This is always possible. Keep the supported edges fixed. Keep the marked common bits and all common bits outside either large component fixed. The total number of fixed bits is at most $3Lk$, by the boundary estimate in §4. Fill the remaining bits to the exact required weight of the **other** network, possible because both required weights lie in $[m/3,2m/3]$.

After subtracting the contributions of the fixed edges, all small components of each network retain demand sum zero. The other network can therefore be solved exactly, without changing its supported edges. Freeze this solution. In the potentially inconsistent network let $H$ be the remaining graph and let $\beta$ be the residual demand. Only the large component of $H$ may have nonzero total demand. In particular the pinned tuple stays fixed under these choices.

### A linear reduction that respects multiplication

Pass to an algebraic closure of $K$ and choose a primitive $q$-th root $\zeta$. A refutation over $K$ would remain one there. Expand functions of the remaining edge values $y$ in characters $\chi_u(y)=\zeta^{u\cdot y}$ with labels in $\mathbb F_q^{E(H)}$. These form a basis, since $q$ is invertible. Every substituted variable has characters supported on at most $L$ edges. All products used in a proof have character supports of size at most $D$, including a multiplication just before Boolean reduction.

Identify labels modulo the image of the transpose incidence map $\partial^\top$. When $u-v=\partial^\top a$, normalize the vertex potential $a$ to be zero on the large component left after deleting the support of $u-v$ in $H$. This is possible because $a$ is constant along all remaining edges. Define the ratio of the two reduced character values to be $\zeta^{a\cdot\beta}$. Choices of constants on the small components of $H$ do not affect it. For any three labels of support at most $D$, deleting their combined supports and the originally fixed edges still leaves a component larger than half the vertices. All the normalizations agree there, so the ratios multiply consistently.

Map each character to a nonzero scalar times the basis vector of its coset, respecting these ratios and sending the constant to its own unit vector. Extend linearly. This reduction commutes with cancellation under a common shift of labels whenever the individual supports involved stay within the bound. Indeed a shift preserves the difference and the normalized potential, and sends distinct cosets to distinct cosets. A zero reduction therefore remains zero after multiplication by any one substituted variable, by expanding that variable in characters.

### Why the axioms reduce to zero

For an original axiom or a previously transmitted forbidden pattern take the union of its local edge supports, including any needed stars. Put the residual defect at a vertex in the large component after deleting that union in $H$. This gives an actual nonempty affine space of flows, and every assignment in it satisfies the axiom locally. For a transmitted pattern this follows inductively because its local projection is legal. The exact network has no defect, and the other defect lies in the large component for the projected supports. For an original axiom all inspected vertices are away from the defect. Pins hold by construction.

On that affine space the ratio of two characters from the same coset is precisely the prescribed phase. Their difference potential is zero at the defect. Distinct cosets restrict to linearly independent characters up to nonzero scalars. To see this, subtract a vertex potential to zero the label on a spanning forest. The remaining non-tree labels determine the coset, and the corresponding edge values are free coordinates. Therefore vanishing on this affine space implies zero reduction for the entire local axiom.

Every proof line now reduces to zero by linearity and the multiplication argument. The constant one does not. This excludes refutation of the chosen legal tuple. Induction over transmissions preserves every legal tuple, including the empty one. $\square$

The solver communicates the integer interpretation of two equations involving all $m$ common bits. This operation lies outside the restricted model of the claim. The claim is a paper proof for review. The finite tests exercise the extractor and the counterexamples. The asymptotic proof requires independent review.
