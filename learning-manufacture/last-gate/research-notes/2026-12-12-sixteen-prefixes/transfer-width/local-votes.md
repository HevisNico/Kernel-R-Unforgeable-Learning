# Kernel R · Unanimous parity votes and global consistency

**Research note · 12 December 2026**

On a single addition table, [majority correction](simultaneous-gain.md) recovers the true labels under a bound on the number of incident errors. What survives when tables share variables? Sections 2–5 answer this question for the parity system and for two measures of list quality.

## 1. Findings

* A four-row parity vote can be unanimously wrong even when the fraction of erroneous labels at every variable is arbitrarily small. There are examples where **every** parity check of any prescribed constant length passes and the full system is inconsistent.
* The number of independent relations lost when fitting blocks together gives a sufficient criterion for a constant gain in both list models. This criterion does not require bounded occurrences.
* One long contradiction can be handled directly in an explicit family. On a scrambled instance with 12,096 clauses the old vote rule left every sign unchanged. The new procedure found an assignment that passes all 12,096 clauses.
* [Section 6](gap-reduction.md) separately proposes a hardness reduction for the promise of unanimous short votes and low local error. That argument needs independent review. None of §§2–5 depends on it.

**P versus NP remains unresolved.** In particular no uniform constant improvement is established on all satisfiable formulas.

## 2. Which equations are being solved?

Assume each clause uses three distinct variables. Index the clauses by $e$. Let $H$ have their incidence vectors as rows over $\mathbb F_2$, and write

$$
 b_e=1\oplus(\#\text{negative literals in }e\bmod 2).
$$

The equation $H_e x=b_e$ says that the number of true literals is odd. It suffices for the disjunction. An assignment satisfying exactly two literals is the crucial alternative. It satisfies the clause while violating this equation. On a support occurring only once, $(-1)^{b_e}$ is precisely the sign of the cubic coefficient in the damage score $1-8\mathbf1[\text{clause fails}]$.

Call a set of rows a **check** if their incidence vectors sum to zero. It passes if their labels also sum to zero. Four rows in a check give a prediction for each label from the other three. All checks pass exactly when $Hx=b$ is consistent. Write

$$
 Z=\ker H^\top,\qquad Z_h=\operatorname{span}\{z\in Z:|z|\le h\}.
$$

Passing all checks through length $h$ means $b\in Z_h^\perp$. The gap to full consistency is the quotient $Z/Z_h$. The length of a check counts original parity equations. The resolution width in the [mask note](../branch-masks/union.md) and the number of source rows in a transfer support are separate parameters.

The distinction also explains why the earlier recovery theorem survives. It assumes **one** full addition table and fewer than $(q-1)/6$ erroneous incident labels per variable. A small fraction measured across many intersecting tables gives no such absolute bound inside an individual table.

## 3. What the local votes determine exactly

A block has three disjoint sets of variables $X_i,Y_j,Z_k$ for indices in $G=\mathbb F_2^d$, $q=2^d\ge2$. Its $q^2$ rows have supports

$$
\{X_i,Y_j,Z_{i+j}\}\qquad(i,j\in G).
$$

In this section $Z_k$ denotes a variable, separate from the check space $Z$. Two rows share at most one variable. For each $(i,j)$ and $a\ne0$ the other three corners $(i+a,j),(i,j+a),(i+a,j+a)$ predict the label at $(i,j)$. These are all the four-row checks through that row. Each of its variables must occur in a different other row, and cancellation of the other points forces the same shift. Different shifts use disjoint sets of three predicting rows.

**Block lemma.** Passing the four-row checks is equivalent to the existence of binary functions $U,V,W$ with

$$
 b(i,j)=U(i)+V(j)+W(i+j). \tag{1}
$$

The block rank is $3q-d-2$. In particular the four-row checks span its entire relation space.

**Proof.** Equation (1) makes every check pass. Conversely subtract the axis terms, replacing $b$ by $R(i,j)=b(i,j)+b(i,0)+b(0,j)+b(0,0)$. Both axes now vanish. The equal-shift rectangle identities imply

$$
R(x,x)=0,\qquad R(x,y)=R(x,x+y)=R(x+y,y).
$$

The last two symmetries also imply $R(x,y)=R(y,x)$ by composing them. Apply a rectangle with base $(x,y)$ and shift $x+z$. The symmetries give

$$
R(x,y)+R(x+y,z)=R(y,z)+R(x,y+z).
$$

When the shift is zero the identity holds as well. Define addition on $G\times\mathbb F_2$ by $(x,s)+(y,t)=(x+y,s+t+R(x,y))$. These identities give an associative commutative group of exponent two with zero $(0,0)$. It is a binary vector space. The projection to $G$ is linear and has a linear section obtained by lifting a basis. Write the section as $(x,W(x))$. Then $R(x,y)=W(x)+W(y)+W(x+y)$. Restoring the axes proves (1).

In the kernel of (1), setting either index to zero shows that the three functions share a common linear part and differ by constants whose sum is zero. This gives $d+2$ free bits. Rank-nullity proves the rank formula. Equality of the two kernels of label tests proves the span assertion. $\square$

The blocks are recoverable from the public support list in the constructions below. Join two rows when they occur in a common four-row check. Within one addition table these joins connect every row to its row and column neighbors. There are no four-row checks between different blocks in our constructions. The connected components therefore recover the partition without access to the original indices.

## 4. A single missing relation and its repair

### A family with arbitrarily many unanimous wrong votes

Fix an even length $L\ge6$. Form a connected cubic graph on $L$ vertices using two cycles of length $L/2$ and a matching of corresponding vertices. At each vertex put one block from §3. Its three index-zero variables are identified with the three incident graph edges, one edge per side. All other variables are private. Different blocks meet in at most one variable.

Use labels zero in every block except one exceptional vertex, whose labels are all one. For each ordinary clause use one negative literal. On the exceptional clauses negate the first side and one of the other two. Thus the all-zero assignment satisfies the formula. Its parity errors are the $q^2$ exceptional rows. We then permute variables, complement individual variable conventions and shuffle rows and literals. The public solver receives only the resulting formula.

For any integer $J\ge2$, add ordinary blocks to each variable of the exceptional block until it lies in exactly $J$ blocks. A new block touches just that variable and uses fresh variables elsewhere. Each variable in a block has $q$ incident rows from that block. Thus the maximum fraction of incident parity errors at the exhibited witness is $1/J$. All four-row votes are unanimous, including the $q-1$ votes predicting each of its wrong labels.

**Global calculation.** Within a block any selected rows have boundary defined by their sum of incidence vectors. The parity of the number of boundary points on each side equals the parity of the selected row count. A boundary of size one is impossible. A padding block in a global check can have only its attachment variable in its boundary, hence it has zero boundary. Remove the padding blocks from consideration.

In each graph block only the three shared positions can remain in the boundary. Their three bits agree by the same parity argument. An active boundary therefore uses all three positions. Neighboring blocks must agree on their shared edge. By connectivity either every boundary is inactive or every graph block has all three positions active. The second case requires at least $L$ rows. Choosing just $(0,0)$ in every graph block realizes it and the resulting check fails at the exceptional vertex.

Consequently the shortest failed check has length exactly $L$, and for every $4\le h<L$,

$$
\boxed{\dim(Z/Z_h)=1.} \tag{2}
$$

Indeed every check of the second kind differs from this particular check by internal checks only. The block lemma spans the internal checks with four-row relations. This shows how the old majority correction can return the original, inconsistent labeling regardless of the volume of local agreement.

### A polynomial correction

Eliminate the parity system while retaining a contradiction certificate. Test blocks touched by that certificate one at a time. Any successful removal of a single block has to touch the certificate. For the block being tested, retain its **original clauses** and remove just its parity equations. Try the remaining affine solution and, if necessary, try pinning each of its three sides to satisfy every literal from that side. The three sides can be read from the block's variable adjacency graph, which is complete tripartite. For one vertex on a side, that vertex and its nonneighbors form exactly the side.

Each test uses binary elimination and direct verification of the full disjunctions. The exceptional block is guaranteed to work. At least its first side has a common satisfying pin for each of its variables, and the transformed all-zero witness satisfies those pins and the remaining parity equations. Any solution of that affine system therefore satisfies the entire formula. The method is sound on other inputs because every candidate is checked. An unsuccessful search is an abstention.

### Reproduced instance

| Quantity | Value |
|---|---:|
| $q,L,J$ | $8,24,8$ |
| Variables / clauses | 4,335 / 12,096 |
| Blocks / unanimous four-row checks | 189 / 21,168 |
| Parity errors at the exhibited witness | 64 |
| Sum of block ranks / global rank | 3,591 / 3,590 |
| First failed check length | 24 |
| Unsatisfied clauses after repair | 0 |

The experiment verifies the witness and rank counts. The argument above proves the shortest length. A verified witness yields a constant width-zero signed transfer. The large test checks the CNF directly. The full signed table is also compiled and verified on a smaller member.

## 5. A constant gain from a bound on rank loss

This argument also applies to other partitions into individually consistent parity systems. For a set $S$ of blocks define

$$
D(S)=\sum_{B\in S}\operatorname{rank}H_B-
      \operatorname{rank}H_{\cup S},\qquad
\rho=\max_{S\ne\varnothing}\frac{D(S)}{|S|}. \tag{3}
$$

The denominator counts blocks. The full-system rank difference alone is not enough for this estimate, since weights can concentrate on a small subfamily.

**Weighted theorem.** Given any nonnegative clause weights, in polynomial time one can find a word missing at most a $\rho$ fraction of their total. The algorithm need not know $\rho$.

Sort blocks by decreasing total weight. Keep a block's parity equations if they are consistent with the previously kept equations, otherwise skip it. Every skip costs at least one unit of rank loss in the prefix including that block. In fact consistency inside each block implies that a contradiction with the kept system requires a nonzero common row vector with opposite right-hand sides. The increase of rank in the union of **all** blocks of the prefix is therefore at least one below the new block's individual rank. This proves that every prefix of $t$ blocks has at most $D(S_t)\le\rho t$ skips. Multiply each prefix bound by the nonnegative difference of successive weights, taking final weight zero, and sum. The total skipped weight is at most $\rho$ times the total weight. A solution of the kept system satisfies all its clauses. $\square$

On the prism family, a subfamily has loss one exactly when it contains every graph block. Otherwise the loss is zero, by the boundary proof. Thus $\rho=1/L$ even for arbitrarily large $q,J$. This supplies a constant gain already for $L\ge10$, without using the exact repair.

### Two ways to count failures

The [anchored signed encoding](simultaneous-gain.md) uses three private rows per clause plus one for each clause missed by the anchor. The following variant of the [mask construction, §§4–5](../branch-masks/union.md) uses one or two. Fix resolution width $b\ge3$. A target clause counts as a failure for a mask if, after pulling it back by the flips, no subclause belongs to the source resolution closure of width $b$. We minimize the maximum count over target clauses for a list of $K$ masks.

Use the shared coloring clauses with $k=b+1$ colors and $k+1$ objects. Disable every escape at the source with $m\vee\neg d_i$. Pin the variables of $F$ at the source to the affine sample anchor $\alpha$ using $m\vee L$ for the appropriate literal $L$. Keep each clause true at $\alpha$ on both branches. For each missed clause $(X\vee Y\vee Z)$ pin a fresh $y$ to zero at the source and use the two clauses

$$
 (\neg m\vee X\vee y),\qquad(\neg y\vee Y\vee Z).
$$

On these module variables the resulting pins satisfy the source clauses. The coloring guard has no width-$b$ refutation, even after adjoining this disjoint pinned module. The partial injections in the mask note extend by those pinned values. A pulled-back module clause is certified exactly when it is true at the pins. A true literal supplies a unit, while a false derived subclause could be resolved against the pins to refute the source within width $b$.

At the target $m=1$ a true disjunction extends by $y=1-X$. A false disjunction can fail either row by choosing $y=0$ or $1$. Every such completed word is realized by flipping the pins and leaving the shared coloring clauses unchanged. Conversely every mask induces a word on the pins. Thus list loads give the exact optimum for this mask criterion. A nonzero load alone does not certify a branch.

### From rank loss to a bound on each row

For the common list model let $r=3$ for the signed transfer or $r=1$ for pinned XOR masks. An anchor $\alpha$ misses at most $M/8$ clauses by the three-wise affine sample. Each clause has $r$ rows plus a further row if it fails at the anchor. Write $s$ for their sum. Each failed occurrence can be charged to any one of its rows. Let $K$ be the list length, odd for the signed cycle. Set $p=\rho$ when $\rho<1/8$ and $z=p/(r+p)$.

Give a row of current load $a$ weight $(1+1/h)^a$ and each clause the minimum of its row weights. Compute the weighted response and the anchor. Keep the one of lower failed weight and charge each failure to a minimum-weight row. If $U$ is total clause weight and $V$ the weight of the anchor misses, the smaller cost is at most

$$
(1-z)pU+zV=z(rU+V)\le z\Phi,
$$

where $\Phi$ is total row weight. Each round multiplies $\Phi$ by at most $1+z/h$. Taking $h=\lceil\sqrt{K/\lceil\log_2(2s)\rceil}\rceil$ bounds each load by

$$
\frac{p}{r+p}K+O(\sqrt{K\log(2s)}+\log(2s)). \tag{4}
$$

The implementation uses the equivalent integer expression based on the bit length of $s$. All comparisons can use integers of polynomial bit length. For $p\le1/8-\epsilon$ with a fixed $\epsilon>0$, the leading fractions are strictly below $1/25$ and $1/9$, respectively. For signed width use $N=K+s$ and the error is $o(N)$. For the mask fraction take $K/\log(2s)\to\infty$. The two models measure different quantities. A positive mask failure count alone is no proof of a forced bit.

The program can compare this response with the baseline rules in [damage_lists.py](damage_lists.py) and select the word of least failed weight. Equation (3) is a sufficient condition. The program does not enumerate subfamilies to estimate it during construction. On a non-linear support system it uses singleton blocks as a safe fallback. The rank estimate is conditional on individual block consistency. The baseline comparisons do not need that condition.

## Reproduction and scope

Run `python3 -B check_global.py` in this directory.

- [global_checks.py](global_checks.py) extracts components, computes ranks, tries the one-block repair and implements the weighted response. [prism.py](prism.py) generates the examples. The solver receives the formula alone. The tests use the planted word to measure disagreement and verify the construction.
- [parity_repair.py](parity_repair.py) supplies the earlier majority solver. [damage_lists.py](damage_lists.py) implements the comparison rules. [anchored.py](anchored.py) compiles lists to signed transfers.
- On the [nine-variable input](example.json), the signed baseline has width 12. Reusing the list from the pinned criterion in the signed compiler gives width zero, verified on all 201 probes. This comparison uses completed assignments. The prism repair separately solves equations across variables.

See [the recorded checks](results.txt) for the finite results and [§6](gap-reduction.md) for the proposed complexity argument.
