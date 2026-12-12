# Kernel R · What one marked bit costs at modulus three

*Research note for review · 12 December 2026 · Reproducible with Python 3.10+*

**Main result.** For every positive integer $L$ and every desired four-bit index, there is a connected zero/three graph with $52L+66$ left vertices and exactly that live index. For every false index, the minimum number of additional Boolean coordinates needed to refute it by the simultaneous projection test below is **exactly $L$**. A polynomial-time procedure recovers all four bits from the permuted incidence lists. It derives restrictions on intermediate variables and shares those restrictions between rows.

The lower bound concerns a precisely specified test. In particular it gives no lower bound for arbitrary algorithms. Section 4 gives a connected graph on which even repeated ternary direction tests and unit propagation leave all 16 indices possible. Section 5 gives an exact search bound for general instances. The exponent in that bound can grow linearly.

## 1. The decision needed by Kernel R

Use the [degree-three graph encoding](projection-and-rounding.md). The graph is simple and bipartite. A left vertex has degree three and selected degree zero modulo three. All three of its edges carry a common bit $x_v$. A right vertex has two or three neighbors and selected degree one modulo three. Writing their incidence matrix as $A$ gives

$$
                 Ax=\mathbf 1,\qquad x\in\{0,1\}^n.                 \tag{1}
$$

Every column has three ones. Distinct right vertices may have identical neighbor sets. Four specified edge bits, in low-bit-first order, form an index. An index is live when it extends to a solution. The number of extensions is unrestricted.

In [Kernel R PR #63, §§2–3](README.md), it suffices to find one correct coordinate when exactly one index is live. Delete **one** index disagreeing with that coordinate. With two or more live indices, any single deletion leaves one. With no live index the batch is irrelevant. Repeatedly expanding and trimming to 15 prefixes, then checking the surviving assignments, would give polynomial-time SAT if the predictor were total, uniform, polynomial-time and correct on every single-live batch. The partial procedures below can abstain.

### The projection test

Pin the four marks to a word $b$. Choose a set $T$ of additional left coordinates. Ask for two witnesses

$$
 Ar=Az=\mathbf 1,\qquad 0\le r\le1,\qquad z\in\mathbb Z^n,\qquad
 r_M=z_M=b,\qquad r_T=z_T .
$$

Agreement on $T$ automatically makes those values Boolean. The integer witness has no bounds away from $M\cup T$. A rejection rules out $b$. Write $w(b)$ for the minimum $|T|$ giving rejection, or infinity if none does. Different choices of $T$ are allowed **different witnesses**. This last quantifier is essential.

## 2. A sharp linear bound on projection width

**Theorem 1.** There is a connected family as described in the main result with $w(b)=L$ for every false $b$. The same minimum holds if the only test is whether a continuous solution can be Boolean on $T$ and equal the specified word on the marks.

### 2.1 Construction

Use states $s_0,\ldots,s_L$ and four bits $m_0,\ldots,m_3$. A barred symbol has its own row $v+\bar v=1$. At the ends put

$$
 \bar m_j+h_j+\bar s_0=1,\qquad s_L+k_j+\bar m_j=1
 \quad(0\le j<4).
$$

Thus any single $m_j=0$ forces $s_0=1$ and $s_L=0$. To request any target word, mark $m_j$ where the target is one and $\bar m_j$ elsewhere.

On link $i$, use private variables and suppress their subscript. Implement the four additions

$$
 p=x+y,\quad q=p+x,\quad r=q+y,\quad u=r+y
$$

by $a+b+\bar c=1$ and $c+\bar c=1$ for each $c=a+b$. Here $r$ denotes a local sum. Add the two rows

$$
                  s_i+h+w=1,\qquad s_{i+1}+u+w=1.
$$

Then $u=2x+3y$. For Boolean inputs $x=y=u=0$, so $s_i\le s_{i+1}$. A logical zero among the four $m_j$ is impossible. All $m_j=1$ and all states zero give an extension, with $h_j=0,k_j=1$, all private sums and private $h$ zero, and $w=1$.

**Cubic realization.** Triple the list of rows using shared variables. For each variable of original occurrence count $d$, start with one left vertex and three available incidences. Use one incidence to connect via a fresh two-term row to a new left vertex of opposite value. Send its remaining two incidences through two fresh two-term rows to two more left vertices of the original value. This increases the available incidences by three. Repeat $d-1$ times, then attach the $3d$ incidences. Each copy is the original value or its complement, over the reals, the integers and either field used below.

Before copying there are $13L+18$ variables, $10L+13$ rows and $26L+34$ incidences. Each variable contributes $3d-2$ left vertices and $3(d-1)$ extra rows. This gives $52L+66$ left vertices and $69L+87$ right vertices. The graph stays connected. A private group includes every signed copy of every private variable of that link. The $L$ groups are disjoint.

### 2.2 Lower bound

For any $|T|<L$ there is a link $g$ whose private group misses $T$. Use the required marked word. Set $s_i=1$ for $i\le g$ and zero afterwards. Set $h_j=k_j=m_j$. Outside link $g$ set $x=y=0$, all partial sums and private $h$ to zero and $w=1-s_i$. On the exceptional link put $h=w=0$ and use the following two rows of values.

| Witness | $x$ | $y$ | $p$ | $q$ | $r$ | $u$ |
|---|---:|---:|---:|---:|---:|---:|
| Continuous | 1/2 | 0 | 1/2 | 1 | 1 | 1 |
| Unbounded integer | −1 | 1 | 0 | −1 | 0 | 1 |

All equations hold. The witnesses agree and are Boolean **everywhere outside that one private group**, including all marks. Taking complements preserves this statement. The construction works for any marked word.

### 2.3 Upper bound and the role of reuse

Choose one positive copy of $p$ per link. In every bounded real solution,

$$
                        2p=2x+2y\le u\le1 .
$$

On these $L$ coordinates Booleanity forces $p=0$, hence $x=y=u=0$ throughout. A false word contradicts monotonicity of the states. This proves both versions of Theorem 1. $\square$

The inequality also explains a limitation of the result. An algorithm can infer $p=0$ on each link separately and **retain** all the deductions. The lower bound charges only the size of one projection that rejects the pinned word by itself. Independent feasibility answers lose information that a shared set of consequences preserves. The next method recovers such consequences without identifying the links.

## 3. Finding intermediate values without the copy map

For Boolean inputs and at most three terms, summing to one modulo three is equivalent to summing to one over the integers. Solve the affine system $Ax=\mathbf1$ over $\mathbb F_3$ by elimination. Write each coordinate as $c_v+d_v t$ in free parameters $t$. A constant two is impossible. A constant zero or one is forced.

Normalize each nonzero direction by scaling its first nonzero coefficient to one. Group proportional directions. The variables in one group take the form

$$
                 x_v=c_v+k_v D(t),\qquad k_v\in\{1,2\}.
$$

Each variable forbids the single value $(2-c_v)/k_v$ of $D(t)$. Three distinct forbidden values prove impossibility. Two force the remaining value and determine every variable in the group. One leaves both values possible within that group. Interactions between distinct groups are still present.

**Proposition 2.** One pass of these deductions, followed by testing each possible marked value with exact-one unit propagation, recovers every target bit of Theorem 1 in polynomial time.

On each link the full ternary equations imply $u=-x$. If the variables are constant, an existing Boolean solution forces both to zero. Otherwise their directions are proportional and only $(0,0)$ is Boolean. This applies to every signed copy. Under $m_j=0$, propagation sets $s_0=1$ and $s_L=0$. A state one forces $w=0$, then $u=0$ forces the next state one. Complement rows transmit the values between copies. The conflict excludes that mark. All steps use the incidence lists and marks alone. $\square$

The same argument also explains why a *direct* test of a marked coordinate against just one other coordinate misses the chain for $L>1$. For any such extra coordinate the lower-bound construction supplies an integer witness Boolean at both coordinates, hence also a ternary witness. No relation on that pair implied by the affine system can exclude the wrong bit. The intermediate restrictions are doing real work.

### A ten-row certificate on triples alone

In the following 18-row block, number rows and columns from zero.

```text
(0,4,6)   (0,7,12)   (0,12,14)  (1,2,11)   (1,5,12)   (1,5,16)
(2,5,17)  (2,7,11)   (3,6,15)   (3,8,17)   (3,10,13)  (4,7,11)
(4,8,10)  (6,8,14)   (9,10,15)  (9,13,17)  (9,15,16)  (13,14,16)
```

Writing $R_i$ for the left side of row $i$, direct cancellation gives

$$
 -R_1+R_2+R_9-R_{10}+R_{11}-R_{12}+2R_{14}-R_{15}-2R_{16}+2R_{17}
 =3x_{14}+x_{11}-x_9=1 .
$$

Thus $x_{11}-x_9=1\pmod3$, forcing $x_{11}=1$ and $x_9=0$. No knowledge of the ten rows is needed to discover a certificate. Reduce the targets $e_m\pm e_j$ against the ternary row space while tracking the row operations. The returned combination may use other rows.

Make four copies, with column 11 marked in each. In row 0 replace column 6 by the next copy's column 6, cyclically. Optionally do the same in row 6 with column 17. Neither change touches the certificate. Both graphs are connected and cubic on both sides. **All 16 indices pass the continuous and binary linear tests separately.** To verify this, use the following supports independently in each block. All three choices have zeros at 6 and 17.

| Required mark | Witness | Nonzero positions |
|---|---|---|
| 1 | Boolean ones | 0, 5, 8, 11, 13, 15 |
| 0 | Continuous halves | 0, 1, 2, 3, 4, 5, 7, 8, 9, 13, 14, 15 |
| 0 | Ones modulo two | 2, 4, 8, 9, 10, 12, 15, 16 |

The doubled connection removes all proper marked row components obtainable by deleting up to two left vertices from the 72-row example, as verified by enumeration. The ten-row certificate survives.

## 4. A limitation even after repeating the direction test

Take common bits $a,b$ and four marks $m_j$. For every $j$ include the four clauses

$$
                m_j\lor a^{\sigma}\lor b^{\tau},
$$

where the superscripts run over the two literal signs. All four marks must equal one. Any values of $a,b$ then work. For a clause with literals $\ell_i$, introduce three selectors and three private slacks with

$$
             t_1+t_2+t_3=1,\qquad t_i+\overline{\ell_i}+u_i=1 .
$$

A Boolean selector chooses one true literal. Use complement rows for the six original variables and the cubic realization of §2. There are 396 left vertices in one connected graph.

**Proposition 3.** Pin any of the 16 marked words and alternate ternary direction pinning with unit propagation to a fixed point. None is rejected.

For a zero mark, its occurrence has $t_1=u_1=0$. The remaining selectors satisfy $t_3=1-t_2$. For a one mark $u_1=1-t_1$ and $t_1,t_2$ are free with $t_3=1-t_1-t_2$. In either case $a,b$ remain free over $\mathbb F_3$. The two remaining slacks are the corresponding signed literals minus their selectors. Each contains a nonzero coefficient on its own shared variable and a nonzero private selector direction. Such directions cannot be proportional across clauses or between the two distinct literals in one clause. The only proportional forms remaining are copies or complements, all of which forbid the same direction value within their group. There is no further pin. The residual rows have at least two unset entries and no selected entry. This proves the fixed point claim. $\square$

A concrete way through this example is to project each selector gadget back to its clause and combine all four signs. That recovery can return an arbitrary formula on other inputs. The example rules out completeness of the stated propagation rule only.

The follow-up [Combining affine directions without choosing a branch](affine-composition.md) resolves this case by passing implications between different directions. Its [program](affine_join.py) also retains equations common to both sides of a probe when neither side has been refuted.

## 5. Exact search controlled by binary dependencies

This section uses binary linear algebra for a separate purpose. It bounds the cost of the general fallback. Rows may have size one, two or three. Ignore unused columns.

### 5.1 An exact projection on a single binary circuit

Let $H$ be a minimal nonempty support with $A\mathbf1_H=0$ over $\mathbb F_2$. Here **circuit** means a minimal column dependence. Each touched row meets $H$ in exactly two positions. Make a multigraph $D_H$ on $H$ with that pair as an edge. A support of a binary dependence is minimal exactly when its paired graph is connected. Each smaller dependence must be constant on the endpoints of every pair, and each component is itself a dependence.

Call $H$ obstructed if $D_H$ has an odd cycle. On every pair a rational kernel vector supported on $H$ satisfies $z_v=-z_u$. A bipartite graph gives an integral dependence with entries $\pm1$ on $H$. An odd cycle forces the vector to vanish. This proves an exact rational independence test on such supports.

Fix all outside variables to Boolean values and check the untouched rows. The remaining equations read $x_u+x_v=1-b_e$, where $b_e$ is the outside contribution on that row. If any $b_e=1$, the two endpoints are zero and propagation uniquely determines the whole connected component or proves inconsistency. If all $b_e=0$, a bipartite component gives two assignments. An odd cycle gives only the fractional solution with every entry one half. Consequently, for an obstructed circuit and **fixed Boolean exterior**, real feasibility plus $\sum_e b_e\ge1$ is necessary and sufficient. No conclusion of this kind about an arbitrary fractional exterior is needed.

### 5.2 The search theorem

Define

$$
 \beta(A)=\dim_{\mathbb F_2}\operatorname{span}
  \{\mathbf1_H: H\text{ is an obstructed binary circuit of }A\}.
$$

**Theorem 4.** Exact feasibility and witness recovery take $2^{\beta(A)}\operatorname{poly}(|A|)$ time with a polynomial-time rational LP algorithm. The search does not need to compute $\beta$. Given a set of $k$ columns meeting every obstructed circuit, the exponent can be replaced by $\min(k,\beta(A))$.

**Proof.** Propagate pins and delete satisfied rows after fixing all their remaining columns to zero. Reject a contradiction. On the active instance get a vertex of $Ax=\mathbf1, x\ge0$ or certify emptiness. The polytope is bounded since every active coordinate occurs in a row. One theoretical vertex procedure minimizes successive coordinates and fixes each optimum. Each step selects a face, so all the optima have polynomial bit length by the determinant bound for vertices. An integral vertex is a solution.

At a fractional vertex the positive support $S$ is rationally independent. Otherwise a small perturbation in both directions along a dependence contradicts extremality. Greedily build a binary column basis $B$, scanning **all of $S$ first**. For each column skipped, record the unique binary dependence on that column and the current basis. It is a minimal dependence.

* If any recorded circuit is obstructed, choose a coordinate of that support and branch on its two values. When given a hitting set, prioritize its intersection with the support. A preference based on the fractional value changes only branch order.
* Otherwise the signed dependence for each skipped column expresses it as an **integer** combination of basis columns. No column of $S$ could have been skipped, by rational independence. The binary basis is rationally independent since a full-rank minor is odd. Hence the coordinates of $\mathbf1$ on $B$ are unique and include a noninteger entry of the vertex. Every integer combination of all columns has integer coordinates on $B$. Thus there is no integer solution.

A residual circuit extends by zero to an original circuit. Removed rows have no remaining columns, so its paired graph and minimality persist. If the branch masks on a path are $H_1,\ldots,H_d$ and the split coordinates are $v_i$, then $v_i\in H_i$ and $v_i\notin H_j$ for $j>i$. The resulting triangular minor proves independence. Therefore $d\le\beta(A)$, and also $d\le k$ when the hitting set is used. Each node needs polynomial work. Independent row components can be solved separately. At a fixed branch depth the sum of active column counts over such components is at most $n2^d$, which preserves the bound. $\square$

**Why the scan order matters.** Consider these nine triples.

```text
(0,5,6) (0,5,7) (0,7,8) (1,2,5) (1,2,8) (1,3,6) (2,4,8) (3,4,6) (3,4,7)
```

With column order $0,\ldots,8$, the three fundamental masks are 30, 201 and 293, encoding $H$ by $\sum_{v\in H}2^v$. All three sign. Their XOR is 498, a minimal mask containing triangle $5,1,6,5$. Halves on 498 and zeros elsewhere give a fractional vertex. The graph also has four covers. A fixed list of signed fundamental circuits does not establish that the current vertex is supported by that basis.

### 5.3 The parameter can be small or large

**Zero despite many choices.** Take the circular ladder $C_{2k}\times K_2$, $k\ge2$. Use one column per edge and one incident-edge row per vertex. Duplicate each row on one side of the bipartition to make all columns cubic. Minimal binary supports are simple cycles, all even. Thus $\beta=0$ while binary nullity is $6k-(4k-1)=2k+1$ by a spanning tree. Match independently in $k$ disjoint squares to obtain at least $2^k$ covers.

**Linear despite an easy marked bit.** Take $t\ge4$ copies of the 18-row block in §3. Designate column 6 in each of the first four copies and column 4 in each later copy. In row 0 of each copy replace its designated occurrence by the next copy's designated column, cyclically. The four marks are column 11 of the first four copies. The ten-row certificate still applies. For $t>4$ there are $2^{t-4}$ covers, all at index 15.

Here are finite details for checking that count and the dimension. In an isolated block, binary elimination gives dimension three with masks 58303, 81461, 157931. Adding their eight combinations to the all-ones vector and checking row sums leaves exactly the two covers 203840 and 43297. On the ring, the sum of each block's 18 equations modulo three forces incoming and outgoing designated bits equal. Hence every block again satisfies its original equations. Both covers have bit 4 zero, while their bits 6 differ. For $t>4$ the common bit is zero. Each first block is fixed and each later block has two choices. At $t=4$ either common bit works and there are two covers.

For the homogeneous binary system, the XOR of original rows $0,2,4,5,12,13,14,16$ is zero. Thus the unchanged rows already imply the original row 0, and the replacement again equates the designated bits. Each block has dimension three and its designated coordinate can vary. The global dimension is $2t+1$.

Two independent obstructed masks avoiding the designated column are available inside every block. Use 81461 and 122250 for column 6, or 122250 and 157931 for column 4. One more obstructed circuit repeats mask 166740 in every copy. The edge $4,6$ in row 0 is rewired between copies. Within each copy its removal leaves a connected paired graph containing the odd cycle $4,11,2,17,8,4$. The new edges join all the copies. This last mask has every designated bit one, proving independence from the other $2t$ masks. Therefore **$\beta=2t+1$**. This growth gives no runtime lower bound for the exact search or for finding the marked bit.

## 6. Reproduction and scope

Run the [program](zero_three.py) from this directory with assertions enabled. It uses the Python standard library only.

```sh
python3 zero_three.py
python3 -c 'from zero_three import *; print(json.dumps(dict(rows=double_ring(4),marks=[11,29,47,65],pair_only=True)))' | python3 zero_three.py --json
```

The JSON input uses compact zero-based column IDs. Supply `rows` and optional `pins` for full feasibility. Optional `priority` lists preferred split columns. Supply `rows` and `marks` for an unpinned four-bit query. Each mark is the left column ID of its edge. The general marked fallback requires three occurrences per column. The output `position` is zero-based. With `pair_only` the script returns an explicit row certificate or abstains. With `propagation_only` it uses §3 and can abstain.

The default marked query tries §3 first. It next searches for a marked row component isolated by deleting up to two columns, trying small components up to a row cap. For a region $U$ its boundary variables must satisfy $\sum_v d_U(v)x_v=|U|\pmod3$, since internal columns occur three times. Here $d_U$ counts incidences in $U$. At most two boundary patterns survive when there are at most two boundary columns. A locally impossible mark is globally impossible. Finally the program solves one entire connected component containing a mark. Any solution there combines with the rest of any global solution. This last argument guarantees the reported bit under the single-live promise. An empty instance needs no prediction.

The exact search implementation uses a rational phase-I simplex with Bland's rule. Infeasibility multipliers are checked against the active equations. The search-depth theorem applies to this implementation. The polynomial per-node time in Theorem 4 assumes a polynomial-time LP routine. The script makes no polynomial pivot-count claim. Enumeration of the binary kernel is confined to small diagnostics.

| Reproducible check | Observed result |
|---|---|
| Five scrambled chains, $L=1,3,8,20,80$ | All four bits recovered in every case. The largest has 4,226 columns and index 13 |
| Continuous and integer assignments for chosen gaps | 560 pairs checked, including agreement on the entire exterior |
| Doubled and single connections | 48 ternary certificates independently verified across 12 scrambles |
| Rings with four through seven copies | 2, 2, 4 and 8 covers, all at index 15 |
| Padded control | All 16 pinned patterns survive the fixed point. Exact search on the graph and exhaustive search on six source bits both give only index 15 |
| Single-circuit projection | 128 boundary settings checked against all 512 words |
| Exact search | 260 regular systems and 315 mixed systems agree with exhaustive tests |

**What remains open here.** The polynomial procedure learns and reuses unary consequences of proportional ternary forms. Section 4 leaves dependencies involving different directions. Section 5 can decide these instances by branching, with an exponent that can be linear. To conclude $\mathrm P=\mathrm{NP}$ by the prefix argument still requires a uniform polynomial-time way to return one safe bit or deletion on every relevant batch. None of these bounds supplies that step.
