# Kernel R · Combining affine directions without choosing a branch

*Research note with reproducible checks · 12 December 2026*

**Result.** The 396-column obstruction in §4 of [What one marked bit costs at modulus three](zero-three.md) is resolved by implications between distinct directions. In a larger family, both sides of each tested split survive individually. Retaining equations common to their two affine descriptions recovers a hidden system of parity equations and detects a global contradiction.

The same technique has a sharp limitation. On the encoding of $k+1$ objects competing for $k$ places, the precise number of nested levels needed by the affine procedure below is $k-2$. A separate polynomial counting certificate gets through this obstruction and a stronger example. On the latter, every proper subset of the colors passes an exact convex projection test, even with one common matrix of marginals.

These statements concern specified procedures. Section 6 gives an explicit family that still escapes the combined implementation. No general polynomial-time SAT algorithm or circuit lower bound follows.

## 1. Input and goal

Each left vertex has degree three and selected degree zero modulo three, so the three incident edges carry the same bit. Each right vertex has two or three neighbors and selected degree one modulo three. Thus the public data are rows of

$$
                   Ax=\mathbf 1,\quad x\in\{0,1\}^n .
$$

Four marked columns encode a word in low-bit-first order. A word is live if it has at least one extension. A proof that a marked value is impossible is enough to report the opposite bit on every nonempty instance. If there are no extensions, no prediction is required.

In the [sixteen-prefix argument](README.md), even a bit correct only when exactly one word is live would suffice. Delete **one** index disagreeing with it. If two or more indices are live any single deletion is safe. A uniform, total polynomial-time rule with that guarantee on every batch would decide SAT by repeatedly extending and trimming prefixes. Here the algorithm can abstain.

**Graph interface.** A two-term row means complementation. Follow these rows, reject odd complement cycles, and choose one representative per connected component. Rewrite every other row with signed literals and remove duplicate rows. Keep the signs on the marks. All of this uses only public incidences.

For the converse construction in the examples, triple the row list. For a symbol occurring $d$ times before triplication, begin with a left vertex with three free incidences. Use one incidence for a two-term row to a new vertex of the opposite value. Send the latter's two remaining incidences through two fresh two-term rows to two vertices of the original value. This gives three additional free incidences. Repeat $d-1$ times and attach the $3d$ copies. The signed contraction above undoes this construction up to renaming and choice of polarity. The generator shuffles vertices, rows and positions inside rows. The inference routines receive no copy map, clause boundaries, source graph or target index.

## 2. A precise rule for combining directions

### 2.1 Base closure $D_0$

Maintain the two affine systems implied by the signed rows and the proposed pins, over $\mathbb F_2$ and $\mathbb F_3$. In each system write a coordinate as $c_i+d_i t$ in free parameters. A constant must be Boolean. For proportional nonzero $d_i$ normalize to a common direction $D$ and write $x_i=c_i+a_iD$. Intersect the permitted values of $D$ that make every member Boolean. Over $\mathbb F_3$ each member excludes $(2-c_i)/a_i$. An empty intersection refutes. One value gives pins. Two values give copies or complements of one shared bit.

Use the Boolean information from **both** fields in one implication graph. For every pair $u,v$ in an exact-one row add $u\Rightarrow\neg v$ and $v\Rightarrow\neg u$. Add the implications of the pins and signed equalities, including contrapositives. A literal reaching its negation must be false. Mutually reachable literals agree. A component containing both polarities is impossible. Insert all these pins and signed equalities into both affine systems and repeat to stability.

Only affine consequences are carried between rounds. The pair exclusions from the input stay available throughout. The algorithm does not assume that a fixed point is extendible.

### 2.2 Split and retain common equations

For depth $d+1$, first close at depth zero. For each unfixed representative $v$, run depth $d$ separately on $v=0$ and $v=1$. In each field retain every affine equation holding in the two returned spaces. If one side refutes, retain the surviving space. Two refutations reject. Combine the results of all probes, close again and iterate until the ranks stop changing. Equivalent or complementary representatives need only one probe between them.

**Lemma 1.** If the two nonempty systems have augmented equation row spaces $R_0,R_1$, the equations to retain have row space $R_0\cap R_1$. This equals the equations of the affine hull of the union of the two point spaces.

Indeed, an equation vanishes on an affine solution space exactly when its augmented row belongs to the defining row space, by elimination with any solution as origin. Vanishing on both sides is equivalent to vanishing on their affine hull. In particular, inconsistent *combined assumptions* $v=0$ and $v=1$ are never asserted together.

For example, one side gives $y=z$ and the other $y=1-z$. Over $\mathbb F_2$ the two augmented systems both imply

$$
                         x+y+z=0
$$

when the probe is $x=0$ versus $x=1$ in that order. The relation survives even when neither value of $x$ is ruled out.

**Soundness and cost.** Every Boolean completion belongs to its own branch and satisfies every retained equation. Every strict top-level refinement increases the sum of the two ranks, which is at most twice the number of variables on a consistent instance. Each round tests at most one probe per coordinate. The procedure takes polynomial time for each fixed depth, with a bound of the form $n^{O(d+1)}$. This is a nesting parameter. It does not bound the number of successive rank improvements by a constant.

## 3. From four clauses to a hidden parity network

Encode a clause on literals $\ell_i$ by selectors $t_i$, slacks $u_i$ and equations

$$
             \sum_i t_i=1,\qquad t_i+\overline{\ell_i}+u_i=1.
$$

A selector may choose any true literal. A four-term sum uses a single carry $h=t_1+t_2$ with $t_1+t_2+\bar h=1$ and $h+t_3+t_4=1$. The carry and its complement have their own pair row.

**The 396-column case.** For each mark $m$ the old test uses all four clauses $m\lor a^\sigma\lor b^\tau$ with both signs of two shared bits. If $m=0$ its selector is zero. In a residual binary clause $u\lor v$, complementary selectors imply the path

$$
     \neg u\Rightarrow\neg t_u\Rightarrow t_v\Rightarrow v .
$$

Taking both signs of $v$ gives $\neg u\Rightarrow u$. Both signs of $u$ then contradict each other. This resolves the old example at $D_0$. With all marks one there is an obvious witness.

**Theorem 2.** Given any system of binary parity equations on triples of distinct variables, compile each triple into the four clauses excluding its four wrong assignments. Optionally guard every clause by $g$ in the first position and impose $g\le m_j$ via $g+\bar m_j+w_j=1$. Under any false logical mark, $D_1$ detects every inconsistency of the parity system.

**Proof.** The false mark gives $g=0$. The guard selector vanishes and the carry becomes a copy of the next selector. For each equation $x+y+z=b$ over $\mathbb F_2$, probing $x=c$ reduces two clauses to the binary clauses for $y+z=b+c$. Their implication paths make the correct signed literals mutually reachable. Both child systems thus imply the original parity equation with $x$ present. A refuted child is harmless to the argument. Intersecting equation spaces and collecting all probes recovers all the parity equations. Gaussian elimination detects inconsistency. If $x$ was already fixed, the same paths apply directly. $\square$

On a cubic source graph use one bit per edge and one equation per vertex. Give exactly one vertex odd charge. Summing all equations counts each edge twice and gives $0=1$ modulo two. With consistent zero charges the all-zero edge word works. In the inconsistent case the only live logical index is 15, with $g=1$ available. Marking complemented copies changes the public target arbitrarily.

In the 24-vertex experiment, a false pin survives $D_0$. Every one of the 30 probes actually performed keeps both sides. The search adds 23 independent binary equations before the contradiction. No failed probe supplies the answer.

## 4. An exact limit on nested affine composition

Use $k+1$ objects, $k\ge3$, and indicators $x_{ic}$ for choosing color $c$ at object $i$. For each object require exactly one ordinary color or the escape $d_i$. Impose $d_i\le m_j$ for each of the four marks. Implement the long sum by successive prefix bits $P_s=x_{i1}+\cdots+x_{is}$, for $2\le s\le k-1$, ending with $P_{k-1}+x_{ik}+d_i=1$. For every pair of objects and each color impose

$$
                       x_{ic}+x_{jc}+z_{ijc}=1 .
$$

A false mark disables every escape. All true marks allow every object to escape. In this section the depth measurement uses the affine procedure alone, before the extra counts in §5.

**Theorem 3.** With a false word pinned, the first rejecting depth is exactly $k-2$, even when the procedure may probe every individual graph column, including slacks, prefix sums and their signed copies.

### Why fewer levels survive

Use the following auxiliary spaces in each field. Fix any partial injective assignment of objects to colors. Delete those objects and colors. Also allow any subset of the other colors to be declared unused and deleted. An unused color has all indicators zero. This last option is needed when a slack probe reserves a color for nobody. Each remaining object has an independent vector of weights on the $q$ remaining colors, with sum one. Express all graph variables affinely in those weights, including each slack $1-x_{ic}-x_{jc}$. These spaces allow different objects to use the same color. They serve as witnesses for the relaxation only.

**Base case, $q\ge3$.** Parallel directions give only the constants, copies and complements already specified by those spaces. On one object, a nonconstant indicator of a subset of colors is proportional modulo constants to another precisely for the same subset or its complement. This follows by evaluating the forms at each unit vector. A slack on two active objects has nonzero directions on exactly those two objects. Different colors give nonproportional directions when $q\ge3$.

The pair implications cannot force any further pins or signed equalities. Here are explicit assignments to the implication graph after the existing equivalences have been imposed. One may leave every active object with all its indicators zero. In the sequence of prefix sums compress removed colors, identify the first prefix with the first indicator and the penultimate prefix with the complement of the last indicator. Start at zero and end at one, making a single jump at any allowed intermediate position. This respects every pair exclusion. A slack for two active indicators can be zero. Fixed or copied slacks take their specified values.

One may instead give one active object any one genuine color with its true prefixes. The other objects can remain blank. These assignments distinguish the indicators. Moving the jump one place toggles an interior prefix alone. With every object blank, each two-object slack can be toggled alone. Hence the pair graph implies no further constants, equalities or complements. These are models of the pair implications, not full exact-one solutions. This proves the base invariant.

**Induction.** Suppose $q\ge d+3$. For a probe of a single object's indicator or prefix, refine the two possible outcomes by giving that object each possible color in turn. A slack reduced to a constant or a signed indicator needs no separate argument. For a slack concerning two active objects and one color, refine by reserving that color for any one remaining object, or leaving it unused. In both constructions each refinement fixes the probed value and removes only one color. The induction hypothesis preserves the corresponding spaces at depth $d-1$.

For a slack probe, reserving the color for one of its two objects sets the slack to zero. Reserving it for any other object or leaving it unused sets the slack to one. Each refinement therefore belongs to one child, and the argument only needs containment in that child.

The affine hull across all these refinements is the parent space in each field. For an object probe, vary another object's weight between two unit vectors while reserving a third color for the probed object. To vary the probed object, place all other weight vectors on a common third color in both refinements. For a color probe, the unused case gives every variation avoiding that color. Assigning the color to one chosen object gives the missing direction for that object. The resulting differences span all zero-sum variations independently. Constants and signed copies add no direction.

Thus every probe restores the parent as a contained space. Repetition preserves it. This argument also applies if the current systems are larger than the auxiliary spaces, since any implication certified on a larger relaxation still holds on the contained witnesses. In particular $D_{k-3}$ survives.

### Why one more level suffices

With two colors and three or more remaining objects, the two indicators on each object are complementary. The pair implications already contradict the use of distinct colors by all objects. For $q>2$, setting any active indicator to one removes that object and color and forces zero on all rival indicators. Unused positions in a prefix sum now just transmit a copy. By induction the one-side refutes at depth $q-3$. Probing all indicators therefore forces every indicator to zero at depth $q-2$, contradicting a row sum. This proves the exact threshold. $\square$

The survival argument still applies if some pair exclusions are omitted from the construction along with their slacks. Partial injections remain valid witnesses. The rejection direction of Theorem 3 uses the complete conflict graph.

## 5. Counting across directions

### 5.1 A certificate from the public rows

Use the following test after closure. Every step may abstain.

1. Find a set $S$ of signed literals and add a collection of exact-one rows, canceling complementary terms, to certify $\sum_{a\in S}a=p$. The implementation proposes signs appearing in at least three surviving triples and more often than the opposite sign. It removes rows having a private, uncounted variable with no possible cancellation. It then **checks every coefficient** of the proposed sum. The proposal alone gives no inference.
2. Put a conflict edge between $a,b\in S$ whenever $a\Rightarrow\neg b$. Partition $S$ into cliques. The code tries the intersections of the closed neighborhoods at the ends of each edge, verifies each clique and takes larger ones first. A partition into fewer than $p$ cliques is a contradiction. Exactly $p$ cliques forces one choice per clique. Call these cliques rows of choices.
3. Remove conflict edges within the rows of choices. Call the connected components of the remaining conflict graph layers. Build a graph $B$ on the rows of choices. Two rows are adjacent in $B$ if some pair of their literals in a common layer is conflict-free. All rows whose actual choices lie in one layer must form a clique of $B$.
4. Optionally ignore a set $X$ of rows of choices. One layer can serve vertices of only one connected component of $B-X$. For each component $C$ find an upper bound $a_C$ on its clique size. A necessary condition is

$$
                 \sum_C\left\lceil\frac{|C|}{a_C}\right\rceil
                 \le \#\{\text{layers}\}.                              \tag{2}
$$

The code tests the empty set and every singleton $X$. If the complement graph on $C$ has $e$ edges and maximum degree $\Delta>0$, take $a_C=|C|-\lceil e/\Delta\rceil$. Indeed the vertices outside any clique must cover all complement edges. For $\Delta=0$ use $|C|$. A triangle-free component also permits the upper bound two. The search and verification take polynomial time. None of these checks needs to enumerate maximum cliques.

**Why it crosses the barrier of §4.** On the complete example the high-frequency literals are the $k(k+1)$ indicators. Removing private slacks leaves the sum of the object equations, giving $p=k+1$. Two choices conflict precisely when they have a common object or a common color. Prefix implications give the within-object edges and the coded rows give the within-color edges. To see the reverse, assign two nonconflicting indicators and leave the other objects blank as in §4. The largest proposed cliques are the $k$ whole color classes of size $k+1$. Counting them refutes immediately.

### 5.2 A graph with no short color projection refutation

Let $G$ consist of $t\ge3$ disjoint odd cycles of the same length $m\ge5$, with **all** edges between different cycles. Give it $k=3t-1$ colors. Use the rows of §4, with rival indicators excluded on the edges of $G$ only. Disable escapes with a wrong mark. A color is confined to one cycle. Each cycle needs three colors. The false word therefore has no completion.

Now give a competing test full access to the underlying color model. It seeks a **single** nonnegative marginal matrix $P$ with each vertex row summing to one. For every set $T$ of at most $h$ colors, the submatrix $P_T$ must belong to the convex hull of all proper partial colorings using those colors. A partial coloring may leave vertices blank. Each subproblem uses the exact set of Boolean partial assignments for its own colors. Different sets agree on all one-entry marginals, and may use different distributions. Imposing consistency of their full joint distributions would be a different test.

**Theorem 4.** The least rejecting width $h$ is $k-1$ for pentagons and $k$ for every odd $m\ge7$. Yet (2) refutes these same instances from the permuted exact-one rows.

**Proof of the projection statement.** Write $N=mt$. A partial coloring with $k-1=3t-2$ colors covers at most $N-2$ vertices. Leaving only one vertex blank would still require three colors on $t-1$ cycles and two on the last one. The bound is attained by leaving one vertex blank on each of two cycles and coloring each remaining path with two colors.

For $m=5$ the $k$ subsets omitting one color would imply $(k-1)N\le k(N-2)$ by summing their coverage bounds. This fails because $2k>N$ for $t\ge3$. At width $k-2$, leave one vertex blank in each of three cycles, covering $N-3$. Average over permutations of cycles, rotations and permutations of the selected colors. All entries now equal $(N-3)/(N(k-2))\ge1/k$. Mix with the empty coloring to obtain entries exactly $1/k$. This constructs the same uniform marginals for every such set. Restricting to smaller sets preserves feasibility.

For $m\ge7$, $N>2k$. The same averaging using the $N-2$ construction on $k-1$ colors gives $(N-2)/(N(k-1))>1/k$. Mix with the empty coloring again. Thus **every proper color subset passes**. At width $k$, the row sums force every vertex to be colored almost surely, which is impossible. $\square$

For example, three seven-cycles require nine colors. With eight available, each seven-color subproblem has a partial coloring of 19 out of 21 vertices. Averaging and retaining that mixture with probability $147/152$ gives $1/8$ at every entry. The script checks an explicit orbit of 147 partial colorings.

**Proof of the public certificate.** Frequency and cancellation recover the ordinary indicators exactly as in §4. An indicator appears in at least three distinct color exclusions. Carries have at most two uses after signed contraction, private slacks have one, and disabled escapes are pinned. The implication graph gives exactly the conflicts between choices of the same vertex and between choices of adjacent vertices in the same color. Any two other choices can coexist in the pair relaxation by leaving other objects blank.

Each within-vertex edge has its whole row of $k$ choices as the intersection of its two closed neighborhoods. The common neighborhood of any same-color conflict contains another entire cycle in that color and so fails the clique check. Thus the algorithm retrieves the vertex rows. Their number equals the demand. Removing the within-row edges leaves one connected copy of $G$ per color. The resulting $B$ has $t$ components, each the complement of an $m$-cycle. In each component $e=m$ and $\Delta=2$ in its complement. Hence $a_C=\lfloor m/2\rfloor$ and (2) requires $3t$ layers. Only $3t-1$ exist. $\square$

**Where the extra information enters.** A convex marginal can divide the use of one color across different cycles. In one Boolean assignment the *set of colors used* on each cycle is disjoint from the sets used on the other cycles. Rounding the requirement separately in each component and adding the integers enforces that constraint. No individual choice of a color is made.

## 6. A remaining obstruction

Consider an 11-vertex graph $H$. Start with a pentagon $v_i$ indexed cyclically. Add five mutually nonadjacent vertices $u_i$, each adjacent to $v_{i-1}$ and $v_{i+1}$. Add $w$ adjacent to all $u_i$. Four colors suffice by copying the pentagon colors onto the corresponding $u_i$ and giving $w$ a fresh color.

Three colors are impossible. If $w$ has color three, every $u_i$ has color one or two. Recolor any $v_i$ of color three by the color of $u_i$. Adjacent original vertices never both had color three, and each replacement avoids both neighbors. This would two-color the pentagon.

Join $t\ge2$ copies by all edges across copies and offer $4t-1$ colors. Each copy needs four private colors. The five $u_i$ form an independent set, so even the exact maximum number of vertices that one color could serve on this block yields a count of **at most** $\lceil11/5\rceil=3$ required colors by the size rule. Omitting one vertex still leaves an independent set of at least four and a bound of at most $\lceil10/4\rceil=3$. The complement of each block stays connected after any one deletion. The surviving $u_i$ form a clique there, every remaining $v_i$ has a neighbor among them and $w$ is joined to all remaining $v_i$.

For $t\ge3$ the same row recovery as in §5 applies, with the noncomplete third block witnessing failure of the other clique candidates. The partial injection argument in §4 still applies. Thus any fixed affine depth and this final counting rule together miss sufficiently large members of this family. The code also checks the two-block example directly at depth zero with counting.

This identifies the missing step accurately. Within a group, different maximal sets that one color could serve may not fit together into a cover. Their cardinalities alone discard that information. The limitation concerns this specific certificate. In particular these examples have a recognizable escape option. A solver could exploit that structure without proving that the opposite bit is impossible.

[Choosing between two branches under a promise](branch-transfers.md) does this explicitly by rewriting the private slack at each escape. On [the same two-block input](transfer-blocks-9569.json) the method returns index 11 under the unique-word promise. The argument leaves the depth and counting bounds above intact.

## 7. Reproduction

Run [affine_join.py](affine_join.py) from this directory with Python 3.10 or later and assertions enabled. The program uses only the standard library. The quick run skips the larger network examples.

```sh
python3 affine_join.py
python3 affine_join.py --quick
python3 -c 'from affine_join import *; r,m=cycles(3,index=10,seed=224,length=7); print(json.dumps(dict(rows=r,marks=m,depth=0)))' | python3 affine_join.py --json
```

The JSON example uses three seven-cycles. The screen refutes value 1 at position 0 by requiring nine layers when only eight are available. It returns value 0, the low bit of index 10. Only the graph and marks go to the screen.

JSON uses zero-based column identifiers in `rows` and four column IDs in `marks`. The default maximum `depth` is one. The optional `cap` restricts the number of probes in a round and can weaken the test. The theoretical depth statement uses no cap. The screen first tries depth zero with counting, then the requested depth with counting. An output of `one_side_refuted` gives a position, the excluded value and its opposite. An output of `abstain` carries no feasibility claim. The counting evidence uses normalized signed literal IDs $2i$ for $x_i$ and $2i+1$ for its complement. Replaying the algorithm reconstructs the normalization.

| Check | Result |
|---|---|
| 163 intersections of equation spaces | Exact agreement with explicit span intersection |
| 420 small exact-one inputs | All completions on the 240 feasible inputs preserved |
| Previous 396-column example | Correct word on all four signed scrambles, all 64 word tests checked |
| Parity networks on 4, 8, 16, 24 vertices | All contradictions recovered without a refuted side. The consistent control survives |
| Three and four colors on complete graphs | First refutations at depths one and two |
| 56,133-column complete example | 25 choices required, capacity 24 |
| 53,183-column joined pentagons | 18 layers required, 17 available |
| Odd cycles of lengths 7, 9, 13 | Nine required, eight available |
| Two 11-vertex blocks on 9,569 columns | The counting test abstains despite a false pin |

### Cross-check against the earlier graph

The following optional check uses the [original generator](zero_three.py) directly. It compares the earlier propagation test and the new depth-zero closure on the same 396 columns.

```python
from zero_three import padded_control, predict_by_propagation
from affine_join import Network, mark_pins

rows, marks, _ = padded_control()
assert predict_by_propagation(rows, marks) is None
net = Network(rows)
assert [i for i in range(16) if net.test(mark_pins(marks, i)) is not None] == [15]
```

The finite checks exercise the implementation. The proofs above are independent of their sizes. The general safe-deletion question remains open in this analysis.
