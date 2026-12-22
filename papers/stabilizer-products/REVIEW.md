# Internal proof review

**Manuscript under review** — [Local stabilizer codes on Cartesian products of graphs](paper.pdf), 22 December 2026.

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

## Limits of this review

The results address distance and dimension of binary Pauli stabilizer codes. No claim has been checked for subsystem gauge generators, nonadditive quantum codes, general projector systems, or the fault tolerance of a physical implementation. The finite computations do not verify the probabilistic construction at its asymptotic constants. Large radii may be impractical. The scope of the search and plausible overlaps with earlier work are recorded in [PRIORITY.md](PRIORITY.md).
