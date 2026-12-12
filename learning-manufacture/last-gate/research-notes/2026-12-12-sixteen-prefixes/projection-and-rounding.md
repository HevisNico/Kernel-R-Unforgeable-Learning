# Kernel R · Recovering a formula from a scrambled graph

*Research note for review · 12 December 2026*

**Main result.** On the same explicit family of graphs, Boolean projection recovers the source formula in polynomial time while integer rounding can leave every prefix alive. One example has 159,936 edges. The graph alone, with four marked edges, gives four unit clauses forcing index 15. All 16 indices pass the continuous relaxation. They also all pass the integer equations when the bounds are removed. Section 3 explains why repeatedly looking for a single integer in a projected interval cannot resolve even one of the false indices on this family.

The graph result concerns an explicit class of encodings. Section 4 covers any fixed number of rounds of global integer cuts, with a much larger encoding. Section 5 separately removes the input-order requirement in [the paired-flow experiment of PR #63](public-choice.md). It also undoes the nine-variable mask used there.

**Scope.** Exact projection can return an arbitrary SAT instance. It need not make the instance easy. There is no general polynomial-time SAT algorithm or circuit separation here. The proofs below are arguments for independent review. The programs provide finite checks.

## 1. A graph with four marked edges

Use a simple bipartite graph. Each edge carries one Boolean variable. The four marked edges, in a specified order, form the four bits of the index, least significant first. An index is live if the partial assignment extends to all edges. At each vertex the number of selected incident edges must have a prescribed residue modulo $M$. The maximum degree is three.

For $M=2$ this is binary linear algebra. For $M\ge4$ every residue specifies at most one possible count. Subtract the contributions of pinned edges and delete them. Reject inconsistent counts or unequal remaining totals on the two sides. Connect a source to the left vertices and the right vertices to a sink, with capacities equal to the required counts. Give the graph edges unit capacity directed left to right. Augmenting along residual paths keeps the flow integral. When no path remains, the reachable cut certifies optimality. A flow saturating all required counts is exactly a completion. There are at most as many unit augmentations as graph edges.

At $M=3$ a degree-three vertex requiring residue zero allows the counts zero and three. It therefore copies one bit onto three edges. With $k$ remaining ambiguous vertices, guessing their counts and applying the preceding flow test costs at most $2^k$ flow tests. The unrestricted case already encodes SAT.

### 1.1. Exact-one equations

Use formulas with distinct variables in each clause, initially of length at least three. Introduce a complement $\bar x$ for each bit $x$ with $x+\bar x=1$. For a clause on literals $\ell_1,\ldots,\ell_w$ use fresh selector bits $t_i$ and fresh slack bits $u_i$ with

$$
             t_i+\overline{\ell_i}+u_i=1,\qquad
             \sum_{i=1}^{w}t_i=1 . \tag{1}
$$

The first equation permits a selected position only on a true literal. Any one true literal gives a choice. For a long sum, implement successive partial sums by $a+b+\bar c=1$ and $c+\bar c=1$, ending with three terms summing to one. All equations now have two or three positive terms. Their Boolean solutions project exactly onto the original solutions.

### 1.2. Realizing the equations as a degree-three graph

The left vertices all require zero modulo three and have degree three. The right vertices require one modulo three and have degree two or three. Their edge bits therefore sum to exactly one. Duplicate the list of equations three times, keeping the variables shared. For a variable occurring $d$ times before duplication, provide $3d$ outgoing copies of its value.

Start with one left vertex and three available incidences. To gain three more incidences, use one available incidence to connect through a new degree-two right vertex to a new left vertex of the opposite value. Send the other two incidences of this new vertex through two more degree-two right vertices to two new left vertices of the original value. These provide four available incidences, a net gain of three. Repeat $d-1$ times. Attach the available incidences to the required equations. The graph is simple because a variable occurs at most once per equation and each added connector is fresh.

This is a linear-size construction. Mark one edge carrying each original index bit. Copies and complements are forced, so both directions preserve **each of the sixteen live-index decisions**. Membership is verified by an edge assignment. Thus completion is NP-complete already for these two types of vertices. For a fixed marked pattern one can put in four independent variables constrained only by their complement equations and pin them as desired. For an arbitrary prefix batch, first impose the selector-to-prefix test of [PR #63, §§2–3](README.md). A uniform safe-deletion algorithm on this graph class would suffice for polynomial-time SAT.

## 2. Recovering a hidden clause by projection

Use nonempty source clauses with distinct variables, allowing unit clauses before padding. For each original clause $C$, take $K\ge2$ new variables private to that clause. Replace $C$ by all $2^K$ clauses obtained by adjoining the new variables in every possible sign pattern. A true $C$ satisfies the entire group. If $C$ is false, every setting of the new variables falsifies one member. The replacement is exact for every setting of the original variables. Compile these clauses by §1. Permute the two vertex sets and all incidence lists arbitrarily.

**Theorem 1.** Given the graph and marks only, the following algorithm recovers the source clauses up to signed renaming, with the corresponding signed index literals. It needs no copy map, clause boundaries, padding size or assignment. It permits different padding sizes for different source clauses.

1. Collapse each left vertex to a bit. A degree-two right vertex says its two neighbors are complements. Propagate signs along all such links, using an arbitrary representative for each connected component. Reject contradictory signs. Rewrite degree-three right vertices as signed exact-one triples and remove repeated triples.
2. Count the occurrences of each representative in the distinct triples. Original variables that occur and padding variables each occur at least $2^K$ times in one group. Every other participating representative occurs once or twice. Call those occurring more than twice boundary variables.
3. Join the triples linked by a twice-occurring variable. Each component is a tree. A leaf has a boundary literal, a private slack and one link. The leaf link has the **same sign** in its two triples. Every interior triple has three links. A link between two interior triples has **opposite signs** at its ends. Check these properties directly. The program abstains by raising a format error if they fail.
4. Replace this tree by the disjunction of the **negations of its boundary literals**. Then group the resulting clauses by unsigned support. Retain the literals common to every sign pattern of the group, after checking the count below.

**Proof of the tree step.** With $b$ interior triples, there are $b-1$ links between interior triples. Each contributes exactly one to the sum of all interior equations, since its signs are opposite. The leaf links therefore sum to $b-(b-1)=1$. A leaf can provide this one exactly when its boundary literal is false. Conversely choose such a leaf. Root the interior tree there. Give each other interior vertex its one on the link from its parent and give the parent zero on that link. Set all other leaf links to zero. The leaf slacks are then determined. This proves an existential equivalence for every boundary assignment. It uses no preferred variable order.

**Proof of the grouping step.** Let $S$ be a support and $T$ the intersection of its clauses as signed literal sets. There are at most $2^{|S|-|T|}$ distinct ways to choose the remaining signs. Equality forces all choices to be present. The conjunction therefore reduces to the single disjunction of $T$, including the empty disjunction if applicable. Private padding makes supports of different source clauses distinct. In the compiled family, copies collapse to the same signed triples, selector sums make the checked trees, and every shared bit has the stated occurrence count. This proves the theorem. $\square$

The code checks the conditions for this projection in the graph itself. The test generator retains a correspondence for checking fractional witnesses, but the recovery routine receives only adjacency lists and the four marks.

### Worked instance

Start from the four positive units $j_0,j_1,j_2,j_3$. Use $K=7$ private variables per unit. The 512 padded clauses have length eight. The resulting graph has 53,312 left vertices, 69,216 right vertices and 159,936 edges. After scrambling, the projection recovers exactly the four positive units relative to the designated marks. Thus $J=15$. For the rank-14 trace of #63 one may use $g=s_0s_1$ and $h=g s_2$ on the four selector bits. The exposed set is $\{3,7,11,15\}$. The even indices give a nonzero dependence. Index zero can safely be deleted.

## 3. Why repeated extraction of equalities stalls

Take the strongest vertex-by-vertex convex relaxation. The three incident edges of each left vertex are equal in $[0,1]$. Each right sum is exactly one. This includes the copying equalities that a naive modular relaxation might miss. By §1, eliminating copies, complementary bits, partial sums and slacks gives

$$
 0\le x_i\le1,\qquad 0\le t_{Ci}\le\ell_{Ci}(x),\qquad
 \sum_{i\in C}t_{Ci}=1 . \tag{2}
$$

Here $x$ includes the padding bits, $C$ now indexes padded clauses and $\ell_{Ci}$ is a literal value. All eliminated graph coordinates are integer-affine functions of these parameters. Any subset of the original bits may be pinned, even to an assignment that falsifies the formula. Padding bits remain unpinned.

Allow a procedure to take **any integer-affine objective on graph coordinates**, optimize it over the current relaxation and reject if its closed range contains no integer. If the range contains only one integer, it can add the corresponding equality and repeat. This includes exact lifting of modular combinations of row equalities. Indeed, if $Ey=d$ and $a=\lambda E+mb$ with integer data, then $(ay-\lambda d)/m=by$ on that affine space. An integral constant shift makes no difference. There is no restriction on the number, support or sizes of the row combinations.

**Theorem 2.** With $K\ge7$, every nonconstant such objective has at least two distinct integers in its range. Constant objectives have integral value. Thus these rules cannot add a new equality or reject a pinned batch, regardless of iteration count.

*Proof.* Remove selector positions whose literals are pinned false. After substitution the objective has the form

$$
 c+\sum_i\beta_i x_i+\sum_C\sum_{a}\gamma_{Ca}t_{Ca}
$$

with integer coefficients. Absorb the contribution of any clause whose remaining selector coefficients are constant into $c$. Call the other clauses varying. All unpinned variables can initially be set to $1/2$. Half of the selector mass on each of any two available positions is feasible.

If four or more clauses vary, each contributes at least $1/2$ of range independently. Compare half-mass on a highest and a lowest coefficient in turn, using the same third position for the other half. The total range has length at least two.

Suppose at most three clauses vary. If two unpinned variables have nonzero $\beta_i$, reserve them and choose a different fresh padding variable in each varying clause, distinct from the reserved ones and from the previous choices. Pin its literal true and put all that clause's mass on it. Vary the two reserved bits independently. At most five previously free bits have been fixed. Every other clause retains at least two half-valued positions. This gives range at least two.

There remains at most one nonzero $\beta_i$. If a clause varies, choose two of its available positions with different coefficients, and make both literals true. This is possible because the variables are distinct. Select one fresh true position in each other varying clause, avoiding the bits already used. Fix the single $\beta$ bit if necessary. At most five bits have been fixed. Choosing either of the two positions of the first clause gives two distinct integral objective values, with all other contributions the same. If no clause varies, a single nonzero $\beta$ can be toggled. In its absence the objective is an integral constant. $\square$

This result allows exact optimization over (2). It concerns a procedure that **retains equalities only**. Keeping the two rounded inequalities separately is stronger. We address that distinction next.

## 4. Even when all rounded inequalities are retained

Let $P^{(0)}$ be the graph relaxation with a chosen pinning of original variables. A Chvátal–Gomory round intersects $P^{(r)}$ with all inequalities

$$
   H(z)\ \le\ \left\lfloor\max_{y\in P^{(r)}} H(y)\right\rfloor
$$

for integer-affine forms $H$ on graph coordinates. All objectives in a round use the preceding relaxation. We allow all supports and all integer coefficients.

**Theorem 3.** Put $M_r=2\cdot10^r$. If each original clause receives at least $M_r$ padding variables, then $P^{(r)}$ is nonempty for every assignment to all original bits. In particular every one of the sixteen prefix restrictions remains feasible for $r$ rounds. Theorem 1 still recovers the original clauses. These statements compare a projection procedure with the specified relaxation on the input graph. Adding further variables or new Boolean constraints before rounding can change the comparison.

*Proof.* Use the parameterization (2), always mapping a point to its full graph coordinates. At level $r$ consider the following points.

- Each underlying bit is fixed at zero or one, or is free at value $1/2$. Respect all original pins.
- Each clause is settled on one true fixed literal, or open with mass $1/M_r$ on each of $M_r$ distinct free literal positions and zero elsewhere.

We prove that all these points belong to $P^{(r)}$. At level zero the assertion follows from (2). For the induction let $d=M_r$ and $M=10d$. A proposed level-$(r+1)$ point $z$ is already in $P^{(r)}$. Average over $d$-subsets of each chosen support of size $M$, keeping the underlying bits unchanged. To show that $z$ survives all new cuts, for each objective $H$ it suffices to find a level-$r$ point $y$ with

$$
                         H(y)\ge\lceil H(z)\rceil .
$$

Write the objective in the integer-affine form of §3. Only coefficients on the selected open supports matter. Call a support rare if fewer than $5d$ positions attain its largest coefficient.

**Many rare supports.** In each open support retain its $d$ highest coefficients with equal mass. For a rare support let $B$ be the coefficient at rank $5d$ in descending order. The top-$d$ average $A$ is at least $B+1/d$ by integrality. The upper half has average at most $A$, and the lower half at most $B$. The gain is at least $1/(2d)$. No support loses value. At least $2d$ rare supports therefore give gain at least one, since choosing a top subset never decreases the average on the other supports.

**Fewer than $2d$ rare supports.** Let their number be $g$. Take two copies of each rare support as left vertices and the underlying free variables as right vertices. Join each copy to its $M$ distinct variables. Each left degree is $M$ and every right degree is at most $2g<M$. Partition the edges into $M$ matchings, each saturating all left vertices.

For completeness, color edges one at a time with $M$ colors. For an uncolored edge choose a color missing at its left end and one missing at its right end. If no common color is free, interchange the two colors on the alternating path starting at the left endpoint. This path cannot reach the right endpoint. It would have odd length and would arrive via the color missing there. Now a common color is free. This gives the required partition.

Use one matching at a time. In each rare support make the first copy's selected literal true, put the entire selector mass on it and make the second copy's selected literal false. Variables selected in a matching are distinct. Averaging over the matchings preserves the previous selector contribution of every rare clause. It also preserves the value $1/2$ of each affected bit in expectation. Each occurrence is used once in each role, with opposite effects even for negative literals.

After these changes the contribution of the underlying bits is integral or half-integral. In the latter case fix one more free bit with odd coefficient in its favorable direction. At most $2g+1\le4d-1$ bits have been fixed. Every other open support started with at least $5d$ maxima, so it still has at least $d$ free maxima. Spread its mass uniformly over $d$ of them. Settled clauses need no change.

Each resulting point is of level $r$ and its objective is integral. The average objective is at least the original value. One of these points therefore reaches its ceiling. If $g=0$, use the same construction without any matching choices. This proves the induction. With all original bits pinned, the padding bits alone supply the initial supports required at level $r$. $\square$

**Size and interpretation.** For fixed $r$ the encoding has linear size in the source formula length, with a large factor of order $M_r2^{M_r}$ for bounded source width. The proof uses all sign patterns. At $r=1$ the stated sufficient width already gives $2^{20}$ copies per source clause. The 159,936-edge experiment tests §3 at $K=7$. The program checks the induction step on sampled overlapping supports, not an enumeration of all cuts. The theorem gives no obstruction to polynomially many rounds or to arbitrary preprocessing. In fact §2 solves the projection problem on the very same instances.

## 5. Removing the variable-order assumption in #63

The [two-counter decoder](recovering-the-two-counters.md) treats the four prefix bits as fixed variable names. Here the interface can itself be permuted and complemented. The following procedure works on the paired networks with the **adder encoding** specified in the earlier note and generated in the first script. It does not use a prime cutoff or a prescribed variable order. The four signed literals that define the requested index are supplied. Without this interface a permutation could change which question is being asked.

There are two connected, oriented simple graphs on $m$ vertices, one vertex per shared bit in each graph. Each private edge carries a binary word representing a residue modulo its layer modulus. The two layers have private quotient words for integer addition. Summing the intended equations gives $X=a\bmod P$ and $X-J=b\bmod Q$ with $X$ the weight of the common word. We allow composite and equal moduli, sufficient quotient widths and at least two bits per private edge. The script's generator uses moduli at least 16. The construction permits arbitrary orientations and permutations of vertices.

### 5.1. Cancel intermediate wires over the integers

Group clauses by their triples of absolute variable names and recover their local truth tables. A half adder has an XOR table and an AND table sharing the operand pair. The AND output is the only bit with unequal marginal counts on the four allowed points. Orient the two inputs and the carry to be one at the rare point. The sum is zero at that point. This recovers the integer equation $a+b=s+2c$ even after complementing arbitrary variables. The disjoint carry merge has three allowed points. Its two inputs are previously identified carries, so its unique new output is identifiable. Copy tables give equality or complementation, with the dummy coordinate ignored. Unit clauses fix constants.

The code checks the required incidences. In particular it requires unique pairing of each half adder, single production of each wire, and two occurrences of every produced wire in the resulting equations. A source copy is substituted with its sign. A terminal equality or pin supplies the second occurrence of a final output. In the generated networks the adder inputs have no repeated use within an addition, and no two different additions use an identical pair of operands. Two private words incident at two distinct vertices would require parallel graph edges. The supported class uses these structural properties. It excludes general circuits with arbitrary fan-out.

For a wire with coefficients $a,b$ in rows $u,v$, choose row multipliers satisfying $\lambda_v=-a\lambda_u/b$. Propagate the ratios from one row per connected component and check every cycle. Clear denominators, add the rows and divide by their common integer factor. Every result is an integer equality on all Boolean solutions.

In the generated circuits the ratios are the signed binary place weights up to a common scale. Successive columns of a two-word addition are connected by their carries. A tree of additions is connected through its intermediate outputs. The two sides of a vertex equality are joined by terminal equalities. Source variables are never contracted at this stage. Thus each component gives one vertex row. A unit coefficient on the shared bit fixes the primitive scale up to sign.

### 5.2. Distinguish shared bits from edge words

Group all non-interface columns with two occurrences by the unordered pair of vertex rows they meet. Multiple columns on the same pair are the bits of one private edge word. A single column joins the two copies of a shared bit's vertex across the two layers. The shared bits form a matching between layers. This distinguishes them without reading their names.

Contract again using only the multiple-column pairs. Balance of flow across an edge makes the ratios consistent. Connectivity leaves one total row per layer. Its remaining private quotient coefficients are signed multiples of the modulus and include the modulus itself in absolute value at the low bit. Their greatest common divisor recovers the modulus. Each shared coefficient is $+1$ or $-1$. Orient the two rows so their shared coefficient vectors agree. Adding the number of negative coefficients to the common linear form gives a Hamming weight $Z$ between zero and $m$. Depending on the orientation this may be $m-X$.

For each of 16 indices, test all $m+1$ weights against both congruences. Necessity follows from summation. Sufficiency on the specified network family follows by choosing a common word of the given weight and routing each layer's zero-sum demands up a spanning tree modulo its modulus. This uses no division in the residue ring. The supported quotient widths let the resulting canonical residues extend to the binary adders. Thus the retained set on this family is the **exact** live set. Outside the specified class any deductions are necessary conditions only, and the program can abstain.

The multipliers are products of ratios of input coefficients along paths, so their bit lengths and the lengths after clearing denominators are polynomial. The two contractions, truth tables, greatest common divisors and weight scan all have polynomial cost.

### 5.3. Undoing the previous nine-variable mask

In the [mask of #63, §5](public-choice.md), join variable names that occur together in at least two clauses. The private nine-variable blocks are connected in this graph. The exterior connector clauses share no pair, so they cannot merge the blocks. Enumerate at most 512 assignments per small component and retain only pins forced by its internal clauses. The algorithm never compares a block with the stored test gadget. All nine bits are forced for each copy in this mask, with their actual polarities.

After substitution, a central clause is joined to three binary arms via private selectors that occur with opposite signs in the two places. Projecting each such star gives one original clause. Its central clause needs one true selector literal, which is possible exactly when at least one of the opposite arms can be satisfied by its external literal. The interface bits are protected. The script can repeat this operation when the clause count decreases. This undoes the specified masking transformation, including when the recovered ternary clauses belong to the network encoding. A further mask on a general SAT instance may still leave an arbitrary SAT instance to solve.

### 5.4. Two congruences with multiple possible lifts

In a scrambled 128-vertex example the recovered equations are

$$
              Z=38\pmod{60},\qquad Z+J=16\pmod{91}.
$$

With $0\le Z\le128$ either $38$ or $98$ satisfies the first. With $0\le J\le15$ the second allows $Z+J$ equal to $16$ or $107$. For each index separately each layer has two feasible weights. The only simultaneous possibility is $Z=98,\ J=9$. No unique integer lift of either separate row is needed. The rank-14 trace from #63 exposes $1,5,9,13$ and leaves the even-index dependence intact.

## 6. Reproduction

Run these commands with Python 3.10 or later and assertions enabled. Both programs use the standard library only.

```sh
python3 kernel_r_order_free.py
python3 kernel_r_order_free.py --large
python3 kernel_r_degree_three.py
```

The [arithmetic program](kernel_r_order_free.py) also accepts a DIMACS file and four signed literals in least-significant-first order. The [graph program](kernel_r_degree_three.py) also includes a small exact search. That search is an independent test and can take exponential time. The projection in §2 does not call it.

| Test | Result |
|---|---|
| 54-clause guard and 5,272-clause mask | Index 15 on each of 16 signed scrambles per case |
| 290,136 scrambled clauses from the #63 cube | Recovered moduli 83 and 89, index 9, rank 14 |
| 397,952 scrambled clauses with two lifts per layer | Recovered moduli 60 and 91, index 9, rank 14 |
| 1,054,579 clauses after masking and signed scrambling | Recovered 3,571 ternary clauses, index 1, rank 14. The underlying graph has only two vertices per layer |
| 40 small formulas, 16 indices each | All 640 live-index decisions agree after compilation |
| 159,936-edge graph | All 16 fractional and unbounded integer lifts checked separately. Four original units recovered after scrambling |
| 12 more padded, scrambled graphs | All original clauses recovered relative to the signed interface |
| Rounding induction | 146 sampled objective tests with overlapping signed supports, including both branches |

[What one marked bit costs at modulus three](zero-three.md) studies how many coordinates must be tested together and what can be recovered by reusing deductions.

**Research implication.** The distinguishing step in §2 uses the two different values a bit can take. It proves an exact Boolean disjunction before using linear algebra. A constant number of rounds of global rounding need not discover this disjunction. Extending the result to general SAT still requires a uniform way to use the recovered constraints on instances without the certified tree and sign-pattern structure.
