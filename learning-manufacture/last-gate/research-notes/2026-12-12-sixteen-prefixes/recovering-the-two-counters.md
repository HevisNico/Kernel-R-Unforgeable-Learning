# Kernel R · Recovering the two counters from signed, unordered clauses

*Research note and reproducible tests · 12 December 2026*

## 1. A direct decoder for the arithmetic encoding

[Choosing a dependence from public clauses](public-choice.md) obtains a rank-14 trace from a pair of modular flow networks. Its positive result places the common bits before the other auxiliary variables and scans primes. For the concrete generator there is a second way to recover the choice.

**Claim.** Take the exact arithmetic encoding of the function named **paired_cnf** in [the paired-flow generator](kernel_r_public_choice.py). Use a connected simple graph on $m$ vertices, oriented arbitrarily. Keep the four prefix bits numbered 1 through 4, least significant first. Permit an arbitrary permutation of the other variables, an independent complement of each of those variables, and arbitrary reordering of clauses and literals. Then the procedure of §§2–4 recovers the shared weight and the two moduli in polynomial time. It returns the unique live prefix under the parameter assumptions below. It receives no graph, wire names, module boundaries, shared block, prime list, cutoff, witness or live mask.

In fact the moduli may be composite and need not be coprime. The claim uses that each has at least two ones in binary. The code used for comparison also requires them to differ. The exact tables, fan-out conventions and full precision of the generator matter. Changing the encoding can defeat recognition.

Use moduli $p,q>m+15$, charges with totals $a$ modulo $p$ and $b$ modulo $q$, and assume
$$
             0\le b\le b+15\le m,\qquad 0\le a-b\le15.
$$
Write $J=j_0+2j_1+4j_2+8j_3$ and $X=\sum_v x_v$. The two layers require
$$
 \begin{aligned}
  \partial y_v &= x_v-c_v &&\pmod p,\\
  \partial z_v &= x_v-d_v-[v=o]J &&\pmod q,
 \end{aligned}
$$
where $\partial$ means total outgoing minus total incoming flow. Their sum over vertices gives $X=a$ and $X-J=b$ by the ranges. Conversely fix a common word of weight $a$. At $J=a-b$ each demand vector sums to zero in its residue group. Assign the non-tree edges zero and process the leaves of a spanning tree towards the root. Only addition and negation are needed. Canonical representatives fit the edge words. The integer mismatch at a vertex is a multiple of the modulus whose absolute quotient is at most the degree plus three. The two local nonnegative quotient words can absorb it. This proves existence as well as uniqueness of the prefix.

## 2. Undirected reconstruction of arithmetic equations

The code [choice63.py](choice63.py) groups clauses by unordered variable scope. On each ternary scope it builds an eight-bit mask of allowed assignments. It recognizes the following relations, including all independent sign changes. The implementation checks the actual mask. Every accepted relation implies the row used in the calculation on every satisfying assignment.

| Local evidence | Consequence |
|---|---|
| An AND relation on $a,b,c$ and an XOR relation on $a,b,s$ | $a+b-s-2c=0$ after restoring signs |
| A carry merge with three allowed assignments | $u+v=w$ in the native orientation |
| A padded equality with a free third bit | Equality or complement of the two relevant bits |
| A unit clause | An integer bit value |

In a signed AND table one variable takes a particular value only once among the four satisfying rows. That variable is the output. The rare row specifies the native one of every variable. Check that the entire table agrees with this interpretation. The XOR table on the same pair of inputs then determines the native sign of the sum bit. A carry merge is a one-hot relation after complementing the output and undoing any external sign changes. Its three rows differ from their coordinatewise majority by the three distinct unit vectors. This gives a linear equation up to an overall sign, which suffices. Padded equality is recognized by a constant parity of two coordinates on a four-point relation.

Each half adder has its intended XOR partner. In the generator, two XOR scopes cannot share an unordered pair. An internal adder output is consumed once and its inputs are never reused in that vertex arithmetic. The only possible common pair between distinct vertices would be two primary bits occurring together at both vertices. Between layers there is just one shared bit for any such pair of vertices. Within a layer a simple graph supplies at most one edge word between a vertex pair. Different bits of that word enter at different places and cannot form the two inputs of the same half adder. These facts also rule out a spurious partner for the AND input pair.

The arithmetic equations are now rows over the integers in the **printed** variables, including a constant column. A complemented bit contributes $1-v$.

## 3. Identifying vertex components

The parser marks a bit as a **port** when it is a half-adder input and is neither a gate output, a merge participant, a fixed bit, an equality endpoint nor a prefix bit. Each port must appear as an input twice. It marks bits occurring in at least two padded equalities as local quotient bits. It always keeps the prefix variables separate.

For the specified generator these tests have exact meanings.

- The ports are the shared bits and individual edge bits. Each occurs once per endpoint. Even a high edge bit participates in a half adder because all additions start at bit zero with two nonempty words, and a carry reaches every subsequent place up to the longer word's last bit.
- A quotient bit is copied once for each one in the binary modulus. Each copy is a fresh equality endpoint, and the original is used only by the equalities. There are at least two copies. All other equality endpoints occur in one equality apiece. The free padding bits enter no arithmetic row.
- Each remaining bit in the integer system occurs in two rows, one defining it and one consuming or constraining it. This includes fixed inputs, carries, added copies, final high bits required to vanish and equalities comparing the two completed sums.

Join rows sharing one of these remaining bits. The connected components are exactly the vertices in the two layers. Within a single addition the carry chain connects all bit positions. Where a third input occurs, the second half adder and the carry merge connect to the first half adder. The outputs of a completed addition feed the next addition or a final equality. The least significant equality connects the two sides. Pinned inputs and copy equalities are attached to the same component. The only intervertex bits are ports, which were excluded from the joins.

For two rows $r_i,r_k$ linked at an internal bit $v$, their coefficients are nonzero. Assign the root row weight one and propagate along a spanning tree using
$$
                   w_k=-w_i\,r_i(v)/r_k(v).
$$
The final rational sum is checked to have **zero** coefficient at every internal bit. A failed check causes abstention. In this encoding the familiar binary place weights give a nonzero solution throughout. To see it, weight the half-adder equation at place $t$ by $2^t$, giving the outgoing carry weight $2^{t+1}$. In a full adder the merge equation cancels both intermediate carries. Use opposite signs for the two sides, and propagate into each copy and fixing equation. Adjust row signs for the chosen orientations. Since the component is connected, the propagated vector agrees with this solution up to a common nonzero factor.

Consequently each component yields the intended integer vertex equation up to scaling, with only ports, quotient bits, prefix bits and the constant left. All computations use rational or integer arithmetic. Propagated weights are signed powers of two with polynomial bit length because every step changes the exponent by at most one.

## 4. Finding the layers and moduli

Each port now links two components. Group ports by that unordered pair. The PR generator has two different kinds of link.

- Exactly one bit links the copies of a vertex in the two layers.
- Each graph edge supplies a bundle of $\lceil\log_2 p\rceil$ or $\lceil\log_2 q\rceil$ bits within one layer. Each such size exceeds one.

The singletons are therefore exactly the common $x_v$. Removing those links gives two connected components in the graph of vertices. Each layer has the same collection of singleton variables, one at each vertex. The program checks this structure before using it.

Normalize each vertex equation so that the coefficient of its **native** shared bit is $+1$. The signed AND table reveals that bit's native sign. Add the normalized equations within each layer. Opposite occurrences of an edge cancel, including the constant shifts of complemented edge bits. Collect the shared terms as $X$, moving the shifts of complemented shared bits into its definition. The remaining relation has the form
$$
                   X+C+\sum_{k=0}^3 d_kj_k+\sum_i a_i z_i=0.     \tag{1}
$$
Compute $M=\gcd_i |a_i|$ over the remaining nonzero coefficients. They are signed copies of $p\,2^t$ or, in the second layer, $q\,2^t$. Each quotient word includes a low bit and these bits are private. Thus the gcd is exactly the layer modulus. A complemented quotient bit shifts $C$ by a multiple of $M$.

The implementation reports the admissible weights for each surviving index in `weights`. It tests each index with each possible common weight $0\le X\le m$ against both congruences from (1). On the stated family this identifies $J=a-b$. For the largest example after a signed permutation the program obtains
$$
                  X+52=0\pmod {83},\qquad X+67-J=0\pmod{89}.
$$
With $0\le X\le64$ this gives $X=31$, $X-J=22$ and $J=9$. It returns the rank-14 trace exposing $\{1,5,9,13\}$ and the dependence supported at the even indices. Deleting index 0 is safe.

**Soundness outside the family.** The parser is allowed to reject. Every row it does use follows from truth tables. The weight propagations are linear combinations, all internal cancellations and integral coefficients are checked, and divisibility in (1) is necessary. A misidentified common word is harmless if the same signed bits with coefficient one occur in both sums, which the code checks. Every assignment supplies a weight in the tested interval. Thus a surviving index is only a candidate, and indices discarded by these calculations cannot be live. A singleton result is a unique live index only when existence is known.

## 5. The 5,272-clause obstruction is accessible by projection

A separate fallback works when the arithmetic parser gives no information. It keeps variables 1 through 4 and repeatedly eliminates a non-prefix variable with the smallest number of current neighbors, provided that number is at most $w$. Two variables are neighbors when they occur in a common clause. The default is $w=8$.

For a variable $v$, write its clauses as $v\lor A_i$ and $\neg v\lor B_j$. Eliminating it replaces those clauses by all $A_i\lor B_j$, dropping tautologies. Indeed no choice of $v$ is possible precisely when some $A_i$ and some $B_j$ are both false. For dense incident clauses, the implementation sometimes performs the same projection by a bit-parallel truth table on the neighbors and forbids each failing assignment. This is exact existential quantification in either case. For fixed $w$ the increase per step is bounded by a function of $w$ after deduplication, and there are at most as many steps as variables. If the process stops early, keep only the constraints then involving prefix bits alone. This final discard can only enlarge the candidate set. There is no claim of finding an optimal elimination order.

On the ordinary 5,272-clause fixture, the program eliminates 914 non-prefix variables, never using more than eight neighbors. The remaining 15 clauses are all on prefix variables. Precisely index 15 survives. Repeating the test with 50 signed permutations of the non-prefix variables also gave exact projection onto $\{15\}$. This calculation uses no copy of the nine-variable guard inside the solver. The previous affine extraction and binary probe both return no information on that fixture.

## 6. A smaller failure and a limitation of fixed local windows

### An explicit 155-clause example

The fixture [projective31.cnf](projective31.cnf) uses the 31 nonzero vectors of $\mathbb F_2^5$ as variables. The first four are four independent unit vectors. For each unordered line $\{a,b,a+b\}$ put **one** signed clause on its three points. The signs in the file give a planted all-ones assignment. The companion verifier regenerates the signs with seed 116 and checks the file.

Every pair of distinct variables occurs in exactly one clause, giving $31\cdot30/6=155$ clauses. Thus the primal graph is complete, no two scopes share a pair, and pinning one variable gives binary clauses on disjoint pairs. Every single clause allows seven points and has full affine span. The full affine scan of PR 63 yields zero equations. Its binary probe yields no pin, and every sign appears at least twice. No arithmetic gate table is present and the degree-eight projection has no first step.

[check_choice63.py](check_choice63.py) independently verifies uniqueness by splitting a variable of a shortest remaining clause, exploring **both** values and propagating units until a conflict or a complete solution. The tree has 131 nodes, 65 conflict leaves and one accepting leaf fixing all 31 bits to one. Thus index 15 is the sole live prefix and the tested procedures keep all 16. The same test explicitly checks all 465 pairs of variables. This instance is small enough for ordinary branching to solve.

### An obstruction for every fixed window

**Proposition.** Fix integers $w\ge4$ and $d\ge1$. There is a linear-size transformation of any 3-CNF with three distinct variables in each clause, preserving its solutions under projection onto the old variables, with the following properties. Constants in the size bound may depend on $w,d$.

1. Every variable has more than $d$ neighbors and both signs occur at least twice.
2. Every subformula supported on at most $w$ variables has full affine span over every field. This remains true on the unfixed coordinates after fixing any old variables.
3. No two clause scopes share two variables. The PR's one-pin binary probe, its sign-count simplification, the arithmetic recognizer above and projection at threshold $d$ all give no prefix information when the prefixes are old variables.

Here property 2 also holds for scopes of $w$ **remaining** variables if the construction below uses girth greater than $w+2$. The claim addresses affine equations obtained from the input windows. General repeated inference can use larger supports.

**Supply of private formulas.** Use a three-uniform hypergraph with no incidence cycle having at most $g=w+2$ hyperedges. Such a cycle alternates distinct vertices with distinct incident hyperedges. Two hyperedges sharing a pair already form a cycle of length two in this convention.

For any fixed $C$ we can get more than $CN$ edges on $N$ vertices for some sufficiently large $N$ with this girth. Select triples independently with probability $12(C+1)/N^2$. The expected number of edges is asymptotic to $2(C+1)N$, with variance at most the mean. For each $2\le l\le g$, ordered choices for a cycle and the extra vertex in each triple number at most $N^{2l}$. Their expected contribution is bounded by $[12(C+1)]^l$. With positive probability there are more than $(C+1)N$ edges and fewer than $N$ short cycles. Delete one edge for each such cycle. The construction is needed only at a fixed size.

Take $C$ so large that $2(7/8)^C<1$. Choose signs independently on every remaining triple. The expected number of satisfying assignments is less than one, so some signing is unsatisfiable. Take a clause-minimal unsatisfiable subformula and remove one clause. The remaining formula is satisfiable and forces all three literals of the deleted clause false. Choose one as a distinguished literal $u$, changing polarity if necessary to regard it as a variable forced to zero. This supplies a private guard of the required girth.

**Carrying each occurrence.** Replace an old clause by a clause on three new terminal variables. For each old literal $\ell$ use a fresh path of length greater than $g$ from its terminal $t$ to $\ell$, with fresh intermediate variables. For each implication $a\to b$ put one clause $\neg a\lor b\lor u$ with an independent fresh private guard forcing $u=0$. Each true terminal implies the corresponding old literal. Conversely choose each terminal and all intermediates equal to its old literal and extend all private guards. This proves projection.

The connector part is a disjoint union of trees before the occurrences are identified with their old variables. Any cycle created by identification traverses at least one full long path. Each guard attaches by one vertex. Thus every incidence cycle uses more than $g$ hyperedges. No clause contains two old variables, and no prefix-only clause is created.

**Padding degrees and signs.** Take another hypergraph from the same supply with density greater than $D=\max(6,d+1)$. Repeatedly remove vertices of degree below $D$ with incident edges. A nonempty subgraph of minimum degree at least $D$ remains, since otherwise fewer than $DN$ edges were removed in total. Assign two distinct incident edges to each vertex, with no edge assigned twice. For any set of $k$ vertices at least $Dk/3\ge2k$ different edges are incident, so the matching condition for two copies of each vertex holds. Make the assigned vertex the only negative literal in each assigned edge and make every unassigned edge all positive. Every vertex now has two negative and at least four positive occurrences. For either chosen value of one vertex, assigning all the others one satisfies the formula.

Attach such a private padding formula by one vertex to every variable in the construction so far. The new variables already have the required degrees and signs. Such attachments create no crossing cycle and preserve projection. For fixed parameters all private objects can be found once by exhaustive search. Their existence proof gives no practical bound on the constant.

**Why the local tests fail.** On a small scope the clause incidence graph is a forest. After fixing old variables and dropping satisfied clauses each remaining clause still has at least two variables. A cycle using at most $w$ remaining variables would already have been a forbidden cycle before fixing. For any chosen remaining variable, root its tree there. Satisfy each child clause by one of its other variables and continue down the tree. Other components are handled in the same way. This gives two satisfying assignments differing only in the chosen root bit. Subtracting these witnesses for each root yields every coordinate direction over any field. Hence there is no nontrivial local affine equation.

Finally a single pin shortens clauses to disjoint pairs, both signs are frequent, each scope contains just one clause, and there is no permitted first elimination. This proves the proposition. It rules out completeness of these particular combined rules at any fixed width. It gives no hardness result against general algorithms.

## 7. Reproduction

Run from this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_choice63.py --stress
python3 -B choice63.py projective31.cnf
~~~

The [test program](check_choice63.py) imports the existing [public-choice module](kernel_r_public_choice.py) only for fixture generation and comparison. Omitting `--stress` uses one signed permutation of the 5,272-clause instance. The last command deliberately retains all 16 candidates. The solver itself imports no project code. All rows in the next table use signed permutations of hidden variables, with the prefix bits fixed.

| Graph | Vertices | Clauses | Recovered moduli | Sole candidate |
|---|---:|---:|---|---:|
| Cycle | 16 | 32,280 | 37, 41 | 11 |
| Cube | 16 | 41,096 | 37, 41 | 0 |
| Cube | 16 | 41,096 | 37, 41 | 15 |
| Cube | 16 | 38,632 | 36, 42 | 7 |
| Star | 20 | 54,040 | 45, 54 | 10 |
| Path | 17 | 39,294 | 39, 50 | 5 |
| Cube | 64 | 290,136 | 83, 89 | 9 |

The finite suite also checks all 256 ternary relations against the classifier, compares projection with exhaustive enumeration on 300 small formulas, and exercises the implication masks of lengths 3, 7 and 150. For a second decoder with a signed four-literal interface and possibly multiple lifts, see [Recovering a formula from a scrambled graph, §5](projection-and-rounding.md). The high-girth transformation is a separate existence proof. No practical instances of that general transformation are required by the finite suite.
