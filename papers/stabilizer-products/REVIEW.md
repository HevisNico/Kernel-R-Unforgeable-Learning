# Internal proof review

**Manuscript under review** — [Local stabilizer codes on graphs and their Cartesian products](paper.pdf), 23 December 2026.

**Disposition.** The arguments support circulation as a research preprint under the stated model. The exact product converse and the deletion bound deserve independent review. This is a self-audit produced during drafting. It carries no independent referee endorsement or formal verification. The [priority review](PRIORITY.md) addresses attribution separately.

## What survives scrutiny

| Claim | Assessment and conditions |
| --- | --- |
| The optimized stabilizer rate is at most the locally expanding fraction. | Supported by the separated-union argument and peeling. For a finite graph the statement needs the cut error and the distance cutoff. A limsup allows subsequences. |
| Positive expanding fraction suffices on the given host. | **False.** Regular graphs of degree at least three with diverging girth have expanding fraction one. For each fixed radius, eventually even one logical qubit forces bounded distance. Replacing the host by its product with a single edge still gives a counterexample, now with every edge in a square. |
| Theorem 1 on a prescribed product. | The converse requires bounded degrees and diverging girth in the second coordinate. The lower bound uses the second factor as a full witness at every fixed cutoff. Regularity of degree at least three guarantees this. |
| Theorems 3 and 4, Corollary 5. | The power formula uses synchronized copies at a fixed exponent. The scale theorem needs uniform expansion of the second factor and a scale at most proportional to its order. The square-root conclusion concerns squares of high-girth expanders of growing order. |
| Necessity of expansion in the short-cycle subgraph. | Proposition 9 is a fixed-radius condition. It gives no sufficiency test. The sharpness example concerns the universal length cutoff, without claiming optimality of the constants multiplying the rate. |

## Principal objections and their resolution

### 1. The original upper bound needs a buffer

Two small pieces in the peeled graph can be coupled by a generator. Even if each is individually correctable, this alone does not make their union correctable. Use the radius-$r$ interiors. A ball meeting two interiors would have a center in two distinct parts. At most $2an b_r(G)$ sites outside the remainder are lost. Given a Pauli on the interior union that centralizes every generator, its restrictions centralize separately. The strict condition $d>K$ puts each restriction in the original stabilizer.

The dimension calculation on page 12 then gives the finite bound. This avoids applying the commuting-projector union lemma without its additional hypothesis. The same buffer proves the classical bound for arbitrary predicates because one can replace a single interior while leaving every other predicate satisfied.

### 2. A strip may be arbitrarily large

After peeling the first coordinate, $F_i\times V(T)$ can have size $K|V(T)|$. Comparing $K$ with $d$ does not establish correctability of the strip. Proposition 10 requires $\operatorname{girth}(T)>4r$ in its statement. This permits Lemma 6 on every edge when each strip is projected into a separate copy of the full second graph. Only the regions over individual balls have to be small. Their sizes are bounded by $K b_r(T)$.

One must also avoid paying a factor of $K$ in the cut error. A physical qubit belongs to at most $b_r(T)$ routed regions, independent of the number of qubits in its fiber. The supports of all crossing checks are covered by the first-coordinate endpoint neighborhoods, even with arbitrarily many redundant generators. Thus the error in (11) survives sending $K$ to infinity before $a$ goes to zero.

### 3. Degeneracy and singular edge matrices

A small undetected Pauli can be a stabilizer. The localization proof requires a dimension statement. Check each direction of the argument in Lemmas 6 and 7.

1. For a site where two rows anticommute, the parity of the concatenated walk on an edge counts exactly the two directional contributions. A mod-two difference of walks with the same endpoints is Eulerian, including when a walk immediately backtracks. Its total edge count is at most $4r$. The even number of local anticommutations gives symmetry on every eligible crossing edge.
2. The generating list may be dependent. The rows of the binary matrix $\Omega_e$ index restricted checks and the columns index full checks. The syndrome of $A_e u$ is $\Omega_e^\top u$. Symmetry places the image of the right kernel in the local centralizer of either incident part.
3. For $L\in W^\perp$, its edge vector annihilates this kernel under the ordinary binary dot product. Hence the edge equation has a solution even for a singular matrix. The same solution works on both sides. Applying the incidence identity cancels the local commutators and summing the pieces cancels the corrections.
4. The resulting inclusion $W^\perp\subseteq W$ gives $\dim W\ge n$. If all local regions are smaller than the original distance, $W\subseteq\mathsf S$ implies $k=0$. No assumptions on directness, nondegeneracy of the code, or a unique correction enter this step.

The critical algebraic statements can be checked in [check.py](check.py). The cycles include exact path regions, singular matrices, zero-length incidences and nontrivial corrections. The [partition counts](data/partitions.csv) use the exact routed regions for one deterministic choice of basis and centers per space. Excluded partitions violate the crossing hypothesis. No conclusion is drawn about inclusion for them. The toric examples exhibit actual failures of inclusion.

### 4. Deletion can reduce the distance

In Lemma 8 the retained code has no assumed distance. Compute its local centralizers first. The space $Y=W_s+\mathsf V(R)$ contains $W$, so $Y^\perp\subseteq Y$. On the complement of $R$ this gives an inclusion for the **projection** of $W_s$. Replacing projection by intersection here would be an error.

Next impose the missing syndromes on each small centralizer separately. Only at this point do the resulting small Paulis centralize the original code and lie in its stabilizer by the original distance. The rank loss in the sum is bounded by the sum of the individual losses, even with overlapping regions. The rank cost factors through two binary coordinates per affected site. The data include all 256 sublists of the Shor checks, with the original distance computed by enumeration. These tests check intermediate ranks, but the right side of (8) never drops below nine.

For the [generalized Shor tests](data/shor_blocks.csv), write $p=5$ or $7$. Commutation with the adjacent $ZZ$ checks makes the $X$ component constant along each row. The $X$ checks on adjacent pairs of rows force all row parities of the $Z$ component to agree. At weight below $p$ the first component vanishes and all parities are even. The remaining Pauli is a product of the $ZZ$ checks. A column of $Z$ operators is a logical of weight $p$, so the original distance is exactly $p$.

The $u$ touched rows occupy $pu$ large-region sites. On each of the $2(p-u)$ small segments, every retained $ZZ$ check is internal. The allowed $X$ component is constant on the segment. Its nonzero value detects the discarded $ZZ$ check at the cut. The parity of the $Z$ component detects the discarded row-pair checks through that row. The two syndromes are independent, with disjoint sets of check coordinates. Each small segment therefore costs two ranks in (8), even if its syndromes overlap those from other segments. The sum is $pu+4(p-u)$. The code compares this value to the elimination result for every cut and mask. It improves on $k\le p^2$ in 388 of 448 cases. The minimum values, 20 and 28, are still far above $k=1$.

### 5. A hypergraph product needs row sites as well as variable sites

Taking abstract matrices with locally supported rows does not by itself give a one-qubit-per-vertex placement. Lemma 11 reserves a separated set of potential row sites, then samples on its complement. Coverage supplies at least $uh$ independently randomized rows for any $h\le K/C$ eligible columns. Connected zero sums suffice because columns in distinct components cannot share a possible row. The count by a tree walk is an upper bound even when different walks describe the same set. The geometric series becomes small for fixed degree, expansion and target loss before choosing $K$.

Deleting one column from each bad set cannot introduce a dependence among surviving columns. Selecting a subset of the original rows spanning their restricted row space preserves both kernel and locality. A row-reduced matrix with arbitrary linear combinations could destroy locality. The two active rectangles are disjoint, and the inactive sites count in the denominator.

### 6. The directional distances need not coincide

With the orientation in (12), $Z$ logicals induce maps from $\ker M_2$ to $\ker M_1$. A vanishing induced map means the error factors through the surjective $M_2$, so both blocks come from one combination of $Z$ checks. A rank-one representative realizes $d_Z=d_1$. Transposition gives $d_X=d_2$. The overall distance is the minimum, including for mixed Paulis. A preliminary test incorrectly expected identical directional distances. The corrected test searches independently in both directions. The row pair in the example on page 10 already falsifies that equality. The [full pair histogram](data/product_pairs.csv) now varies the second matrix as well. A second implementation finds unequal distances in 69,074 of the 131,044 ordered pairs.

### 7. Order of limits and synchronized indices

- The proof selects one positive expansion constant and one finite radius for each approximation to the target rate. The radius is independent of every later cutoff and graph size. A fixed radius cannot give rate one for growing distance by the support-count argument on page 11.
- Supremizing over indices allows subsequences. To choose a sufficiently late index with a witness, first impose a cutoff larger than all the orders in a finite prefix. Positive witnesses survive a reduction of the cutoff. The entire high-girth factor is then admissible at the required scale.
- For a prescribed scale, fix $r,c$ in the upper bound before choosing $\delta$. In the lower bound decreasing $\delta$ preserves witnesses. The obtained positive distance coefficient may depend on the target rate.
- The power construction uses the same witness in all coordinates. It makes no claim that independently chosen optimal subsequences of two arbitrary graph families coincide.
- In the interpolation example the three vertex counts are asymptotic to fractions $t-q,q,1-t$ of $h^3$. For each tuple of components, the eigenconditions factor exactly over disjoint supports. A subspace selected by an extra global constraint could violate the factorization. Such selection is outside the definition of a locally generated stabilizer code.

### 8. The auxiliary graph does not prescribe physical links

Theorem 12 and Section 9.2 use a graph-state description of a maximal isotropic extension. The local changes of Pauli axes preserve every support. The extension is a mathematical choice. Adding its generators to the physical code could erase all logical degrees of freedom.

For a fixed auxiliary graph $H$, its binary cut kernels describe supports of graph-state Paulis. Check the signs in (19) by starting from the dimension of the restricted syndrome map. The two complementary cut matrices have the same rank. This leaves $k+q(F)-q(\overline F)$. At $F=\varnothing$ the answer is zero and at $F=V$ it is $2k$. Both inequalities $q(F)\ge0$ and $q(\overline F)\le k$ are needed. Equality at zero implies both tests separately.

The reduction to one graph requires **strictly** $d>b_r(G)$. Otherwise the span of all ball kernels can contain small logical operators. The complete graph on five vertices shows why saturation fails at distance three. In the finite rule require the subspace $W$ to be generated by its intersections with the kernels. For CSS require both a bipartition and the splitting of $W$. Every cut kernel for a bipartite graph splits because the two odd-neighborhood equations live on different sides.

### 9. Five sites and the larger witness

For a pair of sites the supported stabilizer dimension exceeds that on its complement by $k-1$ at distance three. Two disjoint pairs force equality. Every two-subset of a triple must support the entire stabilizer subspace of that triple, so the latter vanishes. This rules out weight-three checks even for degenerate presentations. Two four-site balls must be distinct as sets. Four independent generators fitting these two balls are displayed on page 16.

The check on 1,024 labeled hosts uses this dimension bound to reduce to hyperplanes, whereas the smaller-host test independently enumerates isotropic spaces. The 144-site toric computation certifies a witness. It neither enumerates all auxiliary graphs at that order nor proves optimality. Fixed center qubits contribute independent one-site checks and cannot reduce the distance.

### 10. Independent cuts and arbitrary bundle holonomy

Lemma 15 enlarges the routed spaces of Lemma 7. The inclusion of the symplectic orthogonal is preserved under enlargement. Kill a regional buffer **inside** each centralizer space. The cost in the sum is at most the sum of the regional codimensions. After projecting off the union of large pieces the dimension is at least $N-|R|$, yielding (21).

The center of a check need not project into the chosen chart. Close a walk between the two chart sites by their paths to the chart center. Its length is at most $4r$, so the return walk reduces by immediate reversals. Inverse edge maps then give identity transport, even for noncommuting automorphisms. At most $b$ copies of the remainder occur in any fiber. Their union has expansion at least $a/b$ by selecting the copy meeting the largest portion of the test set. This avoids multiplying the asymptotic rate by $b$.

### 11. The matching construction for cycle fibers

A cluster in a regular base is a tree of radius two when girth exceeds ten. Parallel edges after contraction would give a cycle of length at most ten. Each cluster sees at least six edges, so the two requests for distinct incident carriers per cluster satisfy Hall's condition. One deleted incidence row per component of the selected graph leaves a surjective binary matrix without changing its kernel.

The parity adjustment for an odd physical cycle changes a matched site by at most two physical steps. The effective edge and vertex permutations must intertwine the same incidence matrix. The program checks the metric adjustment for every rotation and reflection at lengths 6 through 59 and the chain-complex identities on 14 examples.

For the $X$ distance, align coordinates only on the incidence forest of rows with nonzero error in the second block. A common empty position exists after these choices because the weight is below the fiber length. Choosing the free constants so that the row primitives vanish there also makes the adjusted column words vanish there. They are constant by the commutation equation. A global trivialization would be unjustified. The lower bound is uniform over twists, and equality of the distance with the abstract cycle length is asserted only in the stated girth range.

### 12. A check can omit its center

The one-hop proof keeps every center label after removing fixed qubits. It never infers membership from geometric proximity alone. If a surviving site has only a one-dimensional image, its axis commutes and is a weight-one stabilizer. This contradicts having already removed all such factors. After removal, each surviving site therefore has rank two. A one-way incoming image has to commute with every other image there. A nonzero line would force rank one. The private site conclusion follows, including when its old center label is still needed for a different group.

### 13. Two adjacent groups can overlap twice

The simple one-point argument is insufficient for mutual arrows. On an A–A link all four linear functionals are nonzero, so the binary tensor identity identifies them in pairs. For A–D the surjective projection onto the type D site forces the other projection there to lie in one axis. A controlled-Z gate on that link can leave an extra Z at the A center of its own group. That term need not vanish. It cannot reach a third group. The separating Clifford may change distance. The proof pulls the fixed X at a D site back to a two-site operator before invoking the original distance.

D–D links are disjoint from those gates. Their two images are rank-two orthogonal complements. Coincident isotropic planes fix the pair by the original distance. Nondegenerate planes split the pair into one qubit per group. Finally an A site of link degree at least two may spread an X to many neighbors under the inverse transformation. The argument imposes zero X bit before pulling the logical back. This is possible even for one encoded qubit since the logical quotient has dimension two.

### 14. A width bound must allow arbitrary degeneracy

The cleaning induction removes only child interiors outside the parent bag. Their boundary is contained in the bag, even when a generator extends outside the child bag. In the design algorithm a centralizing Pauli of low weight is allowed when it is a stabilizer. The second test Pauli detects precisely the nontrivial cosets. It has no weight restriction. Future generators must commute with the restriction of every previously chosen row. Restricting the stored space to rows entirely supported in the bag would lose this condition.

The implementation stores the orthogonal complement of the projected span and a cost-layered bit table. When a row is added, local commutation signs are summed modulo two over its entire support. A sitewise commutation test would incorrectly reject even numbers of local anticommutations. At a forget step equal boundary assignments keep their minimum past weight. An identity-boundary anticommuting witness of sufficiently low weight survives every future choice and is rejected immediately. The 202 small sweep results agree with the existing two methods. A path with 1,000 sites and a connected chain of 100 stars illustrate reuse of identical normalized transitions. No general polynomial-time design algorithm on two-dimensional arrays is implied.

### 15. Static capacity and the archived graph

The 144 undirected edges were compared as a set with the pinned Qiskit configuration. Native gate directions were ignored. The radius-two ball size is at most seven. Twenty-five disjoint supports occupy 125 distinct sites. A chosen center may be in a different block. No readout wire is reserved by the static proof. At radii four and six the retained centers admit saturating matchings. The standard library verifier checks all matrix ranks, self-orthogonality, absence of lower-weight kernel words and existence of a non-row-space word at the displayed distance for each CSS component. For these disjoint blocks the only optimization claim is the trivial five-site packing count. The overlapping designs are reviewed separately below.

### 16. A fault during the return path

A relay fault is propagated to the end of its path before internal wires are discarded. The ideal relay output is a product with those wires, even for an entangled input. A propagated Pauli acts separately on endpoints and internal wires. Preparing each route anew is essential. The proof would need to be reconsidered for leakage, shared live relays, persistent reset faults, non-Clifford propagation or correlated faults across locations.

A sector error seeded by one location touches at most one transversal row or column of even–even data. Distinct representatives force at least the claimed distance for an undetected logical. Cyclic ordering limits a propagated suffix to at most two detector events. The final syndrome is perfect. It closes the time boundary and allows a recovery class to be determined from the detector history and logical bit. This is a memory test, with no state-preparation or noisy final-readout claim.

### 17. Finite failure intervals and the sufficient noise condition

The path count uses the sum of single-location probabilities incident on a detector. Different sector edges from the same physical location are alternatives. The proof sums over distinct realizing locations first, so independence between detector edges or between the X and Z sectors is unnecessary. The degree bound includes four possible suffix diagonals and two vertical edges. The worst-case charge of 5,832 locations comes from two rounds, nine effective wires and at most 324 physical locations per wire per round. Constants are deliberately loose. The result is a sufficient small-noise condition under explicit assumptions. The critical probability is unknown here.

In the distance-three pair count the 15 tickets are conditioned on a faulty location, including outcomes invisible to one sector. Combining two choices from the same location would overcount. One calculation removes these artificial pairs and the other combines different locations by group multiplicities. Forward propagation independently reproduces the joint one-fault histogram. The arithmetic in the data file uses 60-digit decimal intermediates. The PDF gives the exact expression and outward-rounded bounds. At the example rate the square and routed intervals are disjoint. The two routed intervals overlap.

### 18. Whether a matching determines a quantum code

Theorem 21 fixes the centers, the number of independent rows and purity on active sites. The proof of necessity cannot assume any particular Pauli choice. Two distinct primary neighbors of a vertex have physical two-balls meeting only at that vertex because a second meeting point would give a short cycle. Thus the restrictions of their rows there span at most one axis. A nonzero syndrome vector remains after cancelling that axis, since the local plane has rank two. If there are no neighboring rows to cancel, the plane is already supported on the stated coordinates.

For a matched vertex the primary plane and the selected midpoint plane each meet its two-coordinate subspace. An incident edge from an exposed vertex takes another of its three nonzero vectors. This argument also handles planes contained in the subspace, which can only make the restriction stronger. If both endpoints see exposure, the vector on the matching coordinate alone has to occur at the common midpoint. At a degree-two endpoint the row from the exposed neighbor has to act at both of the overlapping sites. Cancelling it leaves different matching bits, so commutation fails. This obstruction excludes an exposed-to-exposed gap of three on a cycle. Using separation alone at a degree-two boundary would give incorrect optima.

For sufficiency, exceptional edges have disjoint replacement sites. An exposed vertex may be shared, but its own columns are unchanged. The four changes in the alternating products on page 33 sum to zero. At an exceptional edge the six vectors with that single matching bit have six distinct primary parts. Elsewhere the list with one matching bit uses the partner and an outside matched neighbor. Without the correction that neighbor may be missing. Girth excludes both a second common neighbor and multiple edges joining two matched pairs. The X projection has a basis on the primary sites and selected midpoints. Requiring a single X bit at a selected midpoint forces an additional X at an unselected midpoint. This proves nonmembership of the specified logical triple even in the X projection.

### 19. Scope of the degree bound

Write $P$ for the matched vertices and $m$ for the number of base edges. The degree sum on exposed vertices counts only edges crossing to $P$, at most $|P|$ by separation. Hence $2m\le(b+1)|P|$ holds for irregular graphs as well. Equality of the rate in Corollary 22 forces equality in this inequality and in the mean-degree bound. The two conditions amount to a regular graph and a partition by closed neighborhoods of exposed vertices, with the remaining vertices perfectly matched. Each construction uses the matching to give a local commuting list. A packing of neighborhoods by itself is insufficient.

The cyclic shifts in the regular examples have distinct nonzero ordered differences since the valuation at two determines the lesser exponent and the remaining odd part determines the gap. Reduction modulo the indicated length keeps these differences distinct. Each hub has exactly one neighbor in each copy. No cycle of length less than five can pass through a hub. The witness family has fixed distance three. Its high-degree limit does not give a growing-distance result at bounded degree.

The program tests 31 cubic instances through 640 sites, the separate regular construction at degrees 3 through 6, and the optimal cycle constructions for base lengths 5 through 64. At each matching edge it checks the zero syndrome and nonmembership in the projected row space. These finite samples supplement the proof.

### 20. Degeneracy in the integer cover

An argument using four incident checks on each pair would silently exclude degenerate codes. On a correctable pair the projection rank is four minus the rank of the stabilizers supported entirely there. The latter all belong to the space generated by weight-one and weight-two stabilizers, including products that were absent from the local list. The proof first takes a basis of that space, then extends it using actual local rows. Only the extension requires one permitted support per row.

The Bell-pair case has two projected dimensions on one tested endpoint. Two site choices pay for it even when the pair itself is untested. After clearing fixed and Bell sites, adjacent weight-two checks share their local axis. A connected component gives all even subsets on its chosen axes. To exclude an additional fixed site some generator must be off axis somewhere in the component. Commutation propagates that requirement to the full component, placing it inside one allowed support. When a component contains an untested pair, a support choice and all the other site choices suffice because any tested pair inside the component contains one of the paid sites. For a clique, the triangle column gives three on an internal pair and one on a single endpoint. Components are disjoint, and support counts can be truncated at four after all charges have been added.

### 21. What the finite certificates decide

The Brisbane verifier constructs the 144-edge topology from row starts and connectors and compares it with the edge list. It reconstructs the 49-qubit witness from the two column tables with the 22 selected midpoints. All three 127-site files are then checked directly as Pauli strings. The checks include independence, commutation, support, every one of the 72,390 nonidentity errors through weight two, and a commuting triple outside the row span. All three witnesses have logical $Z_0Y_1Z_2$. The 50-qubit code has one fixed site, so it is degenerate on all 127 sites.

To beat 49 in the specified class, the two sides of the base bipartition must each leave 6 through 9 vertices exposed. An increasing-order enumeration chooses the first side and then the second, retaining every set satisfying separation. It tests the residual graph for perfect matchability after deleting the edges forbidden at the boundary. All 146,170 candidate sets fail. The two larger cardinalities have no separated candidates. This argument applies to the matching class after fixing both leaves. A single fixed leaf and other choices of centers are allowed in the unrestricted problem.

The first unrestricted upper certificate tests every branch interval and every leaf in integer arithmetic. The smallest numerator exceeds $66\cdot10^9$ by 876,659. A feasible cover of cost 67 proves tightness **for that cover**. The cost bound alone allows 60 logical qubits. The following commutation constraints exclude 60. An unrestricted optimum of 51 would require a further argument excluding rank at most 75.

### 22. Upper bound with arbitrary degeneracy

The projection of the space generated by low-weight stabilizers and the subspace supported on the tested pair have distinct roles. For two sites in the same single-axis component of size two their combined contribution to the required rank is two. In a component of size at least three it can be three. The extra unit when both fees are four is needed even if the remaining rows are all local. Granting it also to sites in different such components enlarges the relaxation. This is safe for an upper bound on the number of logical qubits.

For two distance-two centers on different branches, a second intersection of their radius-two balls would contradict girth above eight. Thus at the root any two such rows commute locally. A branch contributing rank two rules out any nonzero contribution from a different branch. A rank-one action shared between branches must use the same axis. In the syndrome count, the extra single-axis vector commutes with the whole low-weight space, cannot have zero syndrome, and cannot coincide with the syndrome of a site outside that space's support. Counting one such vector is safe even if more than one such site occurs.

The verifier checks girth by removing each edge. It computes the price of each local inequality and checks the 44 leaves, including the contribution from variable bounds after branching. The denominator is $10^8$. The least numerator, $40{,}200{,}369{,}458$, exceeds $6\cdot 67\cdot 10^8$ by 369,458. Integer rank is essential to conclude $k\le 59$. No floating-point solver status enters this inference.

### 23. Where the required-center optimum applies

The separate lower bound on rank assumes a pure presentation, no center used twice and 52 required primary centers. It counts only independent generators. In particular a list with redundant checks at required centers need not qualify after extracting a basis. For each crossing edge the two residuals are truncated at two, exactly the maximum rank of a single syndrome plane. The boundary test forbids the two exposed singleton vectors but leaves every row-pair commutator unconstrained if it could also be supported off the patch. A missing optional coordinate can be filled with zeros. This makes the patch test a necessary condition even where the exterior is unknown.

The four local exclusions are recomputed by direct search. The sweep counts each selected midpoint at its two ends and each selected pendant twice. With zero, one or two of the exceptional primaries omitted the resulting lower bounds on rank are 77, 76 and 76. The witness attains the latter bound. The sweep minimizes the cost of necessary conditions. It would be invalid to infer the existence of a code just from the final table. None of the exclusions removes the need to check the actual witness.

### 24. Reduction of extensions to free logical qubits

A general systematic form can make a short row or a logical operator arbitrarily long. Here the inverse pivot matrix mixes rows only inside singleton and three-site blocks. A free site reaches at most two such blocks. A pivot reaches at most $2b-2$ free edges. The lift has purely $Z$ support on the pivots and hence preserves the alternating form. Subtracting the normalized pivot combination clears every pivot $X$ and the commutation equations then force all pivot $Z$ components. This proves inverseness modulo the inner stabilizer and ensures nontrivial logical classes survive in each direction. The check of finite examples supplements the general proof.

The rate converse allows outer checks mixing different layers. The physical-to-logical map must preserve bounded radius in this direction as well. A bounded number of qubits per vertex changes region sizes and discarded supports in the upper bound by a fixed factor. It leaves the cover multiplicity unchanged. Losses of a fixed factor in distance can be absorbed in the prescribed-scale constant. Both steps would require new arguments if cell size or base degree diverged. The normalized rate is a supremum over fixed radii. The radius-two obstruction remains in force on the stated large-girth hosts.

### 25. Linked cells, equality of distances and hardware scope

Replacing matching edges by pairs of cross edges preserves the perfect 1-code in the regular base. Deleting the ports leaves each base connected through a second intact copy. New cycles using two crossings must return along the endpoints of removed matching edges. With at least three crossings there is an intervening internal step at each visit. Both cases preserve the required girth. For the Brisbane example the bounded path of cells per product vertex is needed at higher degrees. The count of logical and physical sites changes by the same factor.

A minimum outer logical has a specified Pauli at each occupied cell. The proof chooses its image independently in each cell, then completes the corresponding symplectic pair to a basis. This gives distance equality for some choices. It would be incorrect to impose equality for every choice. For the five-cell example the verifier reconstructs 584 independent commuting rows, checks all radii and exhibits an anticommuting pair with a weight-nine member. The lower bound uses the distance-three inner and outer proofs. It does not depend on enumerating all errors of weight eight. Radius 18 is the maximum for the supplied list and centers. No optimal-radius claim, circuit-distance statement or device experiment accompanies this calculation.

## Limits of this review

The results address distance and dimension of binary Pauli stabilizer codes. No claim has been checked for subsystem gauge generators, nonadditive quantum codes, general projector systems, or the fault tolerance of a physical implementation. The finite computations do not verify the probabilistic construction at its asymptotic constants. Large radii may be impractical. The scope of the search and plausible overlaps with earlier work are recorded in [PRIORITY.md](PRIORITY.md).
