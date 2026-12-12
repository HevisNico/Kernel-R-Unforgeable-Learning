# First-gate survival, detector sharpness and balancing

**Proof notes for [How much can one gate eliminate?](../one-gate.md)**

A certificate with one specified positive gives an exact test of its loss. Several detectors may be necessary to recover all lost positives. Part I explains the quantifiers. Part II proposes $\delta_1=0$ by isolating degree-three interactions. Part III gives a sharp detector example and a balancing result for arbitrary multiplicities. The later [balanced-law argument](../loss-and-masking.md) treats longer traces.

## I. Proof details

Throughout, $P$ and $N$ are the positive and negative words of the chosen promise, $V$ is the span of the current trace including constants, and $H(V)$ consists of positives whose degree-two evaluation vector belongs to the span of those for $N$. The set $P$ is nonempty for the large sizes considered. The measure defining $\delta_r$ is chosen before the trace.

### 1. Negative restrictions, duality and deletion

The upper triangle of $vv^\top$ records all quadratic moments, including the linear ones via the constant. An evaluation vector is in the negative span exactly when every quadratic annihilating the negatives vanishes on it. A negative column basis thus gives the size bound in §2. The constant coordinate forces odd cardinality.

If $w=ab$ agrees on $N$ with $c\in V$, then $w+c\in V^2$ vanishes there. By (5), it vanishes on $H(V)$ as well. On these two sets the extension by $w$ is a linear transformation of the old features, with the old coordinates retained. The same negative representation survives. For later gates substitute $c$ in the affine inputs. All still possible points and all negatives see the same wires. An already lost point cannot return because the earlier obstruction remains available. This proves deletion for the loss sequence, with indices renumbered.

The shortened trace need not simulate the original final output on previously lost points. It preserves the loss cover, which is what the forward implication uses.

### 2. A simultaneous detector for a fraction of the loss

For $w=ab$ the new space is $V^2+wV$. A quadratic in this space that vanishes on the negatives has the form $Q+wc$ with $c\in C_w$. Fix a linear section for the choice of $Q_c$. On $H(V)$ any two choices agree by (5). Thus precisely the lost points yield nonzero functionals $\ell_z$. Each nonzero functional on a finite binary vector space is one on exactly half the space. This conclusion needs no independence between the responses at different positives.

For a fixed $z$ and a fixed successful $c$, the indicator of each pattern in $(a,b,c)$ has top term $abc$ and lower-degree remainder. Summing over any old lift plus $z$ therefore gives odd parity for every pattern. In the converse direction **the same $c$ must work for all old lifts of that $z$**. A surviving lift would then violate the new $wc$ moment. The seven patterns other than the one at $z$ occur on negatives, yielding independence of the seven degree-at-most-two squarefree monomials. Their evaluations on the eighth pattern are determined by even parity.

### 3. Quantifiers and compilation

If $H(V_0)=P$, an exact solver after deletion loses all positives in disjoint steps. For each law on $P$ one such step has mass at least $1/r$. Conversely $\delta_r\ge\epsilon$ holds against **every** law, including the uniform law on whichever positives the previous detectors have missed. The chosen trace can change at every covering round. The detector from §3 covers at least an $\epsilon/2$ fraction of the remainder without accepting a negative.

After $k$ rounds at most $|P|e^{-k\epsilon/2}$ positives remain. The stated ceiling makes this less than one. At step $j$ the old trace has $m+j$ coordinates. Grouping the quadratic terms by their first variable costs at most $m+j$ ANDs. The prefix, the two products for $abc$ and one OR charge add at most $j+2$ more. This fits $m+2r+4$. Hardwiring the selected traces is legitimate for the nonuniform implication.

Consequently, if (4) fails at a fixed exponent $d$, eventually $\delta_{n^d}\ge n^{-d}$ and the displayed compilation gives polynomial cost. Conversely, (4) contradicts any eventual polynomial bound by taking $d$ large enough to absorb its constant. This is an equivalence with the lower-bound objective. It supplies no independent estimate on $\delta_{n^d}$.

### 4. Promises and the former collision constructions

In §5 the fixed pin, the auxiliary swaps and the ten differences preserve the full count vector. A four-subset can belong to at most two rows on the stated event. There are only $\binom{20}{4}$ such subsets in the growing set. Thus the number of positions forbidden at a step of the auxiliary construction stays bounded. Keeping the unvaried row letters fixed before choosing the swaps ensures independent variation of the row differences. The proof in Part II provides a second way to control the overlaps.

In §6 the constant sign vector must be scored over **all $n$ positions**. It has absolute centered score $|\lceil n/120\rceil/n-1/60|=1/120-O(1/n)$ on the eligible part of the old constructions. The global reconstruction procedure in §3 of [A shortcut in Section 7](../section-7.md) uses a simultaneous good-host event and accepts only verified words. It applies to that union. Exact balance makes this particular score zero.

At the last balancing stage there are $2K-1$ unpinned positions left with the baseline letter. Backward interpolation is valid even when later choices depend on earlier ones. For each fixed earlier history the identity applies separately. Merging the two origins gives a two-sided certificate. The number of positives in it can be much larger than one.

The public indicator of the all-identity input on the first $3n$ rows also behaves as stated. For a fixed balanced word the chance is at most $(K/(n-8))^{3n}$. The factor $60^n$ for all words still leaves exponential decay. This kills a separate representation of the outside evaluation on the promise. The final bit is identically zero on the balanced domain, so its value by itself cannot change a joint parity there.

### 5. The direction of the seed bound

For a fixed seed set the discovery schedule is a function of host indices. While $s$ letters are known, the waiting time to the next determination is geometric with the displayed parameter. The bound $4n^8\sum_{s\ge b}s^{-8}\le(4/7+o(1))n^2$ uses $b=\lceil n^{6/7}\rceil$. The variance estimate is $o(n^4)$. Only successful updates must be compiled once the host is fixed.

The linear verification subset in §7 can be selected on the same host. The schedule and the verification event need only hold simultaneously. They need no mutual independence. For a positive law, a heaviest assignment to the seeds has mass at least $60^{-b}$. Hardwiring that assignment, propagating, verifying and testing the pin gives a detector of that mass, zero on all negatives by uniqueness.

Thus (6) is a **lower** bound on the best one-step loss. For a uniform balanced positive law it gives a large loss in absolute cardinality. A subexponentially small fraction can still be below every inverse polynomial. This explains why (6) and the desired upper bound can coexist.

There is a conditional improvement using [Choosing the initial letters](../choosing-initial-letters.md), §2. If its host-dependent schedule with $b'=O(n^{6/7}/\log n)$ seeds is used, each scheduled discovery still uses one row and a constant number of Boolean gates on the fixed alphabet. Intersect that event with the linear verification event. The same proof gives $\delta_{R'}\ge60^{-b'}/R'$ for some $R'=O(n)$. This refinement still points in the lower-bound direction.

## II. Proposed strengthening of §5 · The first loss is zero

**Claim for independent review.** For a fixed pin $i$, with probability $1-o(1)$ over the host, every binary public polynomial of degree at most three vanishing on the balanced negatives vanishes on the entire row cube. For sizes not divisible by 60, use a prescribed count vector with all counts equal to $\lfloor n/60\rfloor$ or $\lceil n/60\rceil$. For sufficiently large $n$ those negative words are eligible as well.

The degree is in public row indicators. The conclusion concerns all arrays in $G^{100n^2}$, including arrays with no preimage.

### A. Private positions and partners

Fix a set $A$ of $k$ distinct row names, $1\le k\le3$. Write

$$
c(A)=9k-\left|\left(\bigcup_{E\in A} E\right)\setminus\{i\}\right|.
$$

This counts every pin incidence and every nonpin repeat after its first appearance. In a sequential exposure of the slots, the conditional probability of hitting the pin or an earlier position is $O(1/n)$ because $k$ is bounded. Thus $\Pr[c(A)=c]=O(n^{-c})$ for each fixed $c$. A union bound over $O(n^{2k})$ choices gives $c(A)\le2k$ for every such $A$ with high probability.

Select **all** nonpin positions that occur in exactly one row of $A$. Each row has at least $9-c(A)\ge3$ such positions. Indeed each position lost by that particular row costs at least one unit of $c(A)$. Pair each selected position with a distinct auxiliary position outside the union and the pin, using a fixed deterministic rule depending only on the rows of $A$ and the pin. The rule must not inspect other rows.

We need the following property simultaneously for all $A$. For every other set $B$ of at most $k$ row names, there is a selected pair for which **neither** endpoint appears in any row of $B$.

Let $r=|A\setminus B|\ge1$. There are at most $r$ new row names in $B\setminus A$. No row of $A\cap B$ touches either endpoint of a pair private to a missing row. Let $u$ count these pairs. Conditional on $A$, for the new rows to hit all $u$ pairs costs $O(n^{-u})$ by choosing an endpoint and an incident slot for each. The endpoints of distinct pairs are disjoint, and the number of slots is bounded. The estimate also holds for sampling without replacement inside each row.

- If $r=1$, then $u\ge9-c(A)$. The joint cost of $c(A)=c$ and coverage is $O(n^{-9})$. There are $O(n^{2(k+1)})$ choices, at most $O(n^8)$.
- If $r\ge2$, then $u\ge9r-2c(A)$. A nonpin position appearing $j\ge2$ times can remove at most $j\le2(j-1)$ slots, and each pin incidence is charged directly. On $c(A)\le2k$, the joint cost at each $c$ is $O(n^{-(9r-c)})=O(n^{-(9r-2k)})$. There are $O(n^{2(k+r)})$ choices. The exponent margin is $7r-4k\ge2$.

The finitely many possible $c,k,r$ give the claimed simultaneous event. This argument counts the chance that the **union** of competing rows covers the switches. It does not impose a separate four-hit constraint on each competing row.

### B. Differences isolate the interaction

Write a degree-at-most-three polynomial in anchored indicator form, using at most one nonidentity indicator per row in any monomial. This is possible on the row cube because two distinct indicators of one row have product zero and equal indicators are idempotent. Take a nonempty set $A$ of maximum interaction size $k$.

Fix the unselected letters of its rows and the pin in advance, with a nonidentity at the pin. At each selected position use any ordered pair of letters, with the opposite assignment at its auxiliary partner. Complete the counts elsewhere. Only a bounded number of letters have been prescribed and each target count grows with $n$. Every setting of the switches now gives a negative word with exactly the prescribed counts.

Sum the polynomial over the switch cube modulo two. Every interaction on $B\ne A$ misses a switch by Part II.A and cancels. The sole surviving interaction is the coefficient tensor on $A$ evaluated on the independent full differences of its $k$ rows. Each row sees precisely its own private switches.

For a row with $j$ private positions the differences span all 59 nonidentity coordinates. Before dropping the identity coordinate, their span is the product of $j$ copies of the augmentation ideal $I$ in $\mathbb F_2[A_5]$, with fixed invertible group elements between them. Each pairwise difference spans part of $I$, and all such differences span $I$ together. Multiplication by a fixed group element preserves that ideal. As in §5, three-cycles generate the group and their image in the additive group $I/I^2$ vanishes, giving $I^j=I$ for every $j\ge1$.

The coefficient tensor is zero on a product of spanning sets, so it is zero. Descending in $k$ eliminates every nonconstant term. The constant vanishes on the negatives. This proves the claim.

### C. Consequences and the next obstruction

At the first gate, $(V_0+\langle ab\rangle)^2\subseteq V_0^3$. Every readout in that space vanishing on negatives vanishes everywhere on the row cube. Thus

$$
\boxed{H(V_0+\langle ab\rangle)=P\quad\text{for all }a,b\in V_0,\qquad \delta_1=0.}
$$

The result also excludes any loss along a trace for which every intermediate quadratic readout space remains inside $V_0^3$. For example, arbitrarily many gates $w_j=a b_j$ with a common affine factor and affine $b_j$ have $w_jw_l=a b_j b_l$ by idempotence. The first implication of (3) improves to $\delta_r\ge1/(r-1)$ for an exact cost at most $r\ge2$ on the same hosts.

**Limit of this proof.** For four target rows and one missing row, the preceding union bound compares $O(n^{10})$ choices with a cost $O(n^{-9})$ per choice. This estimate stops proving isolation. Degree-four rigidity would require a further argument. For actual traces the [short-budget proof](../loss-and-masking.md) rules out losses through many more steps without classifying every quartic table.

## III. Two additional checks on sharpness

### A. The best single detector and the difference between loss and recovery

For a fixed step with nonempty loss define

$$
D_w=\{c\in C_w:\ell_z(c)=0\text{ for every }z\in H(V)\},
\qquad t=\dim(C_w/D_w).
$$

All lost points define nonzero functionals on this quotient. Sampling a uniformly random **nonzero** coset and choosing a fixed representative for each yields detection probability $2^{t-1}/(2^t-1)$ for each lost point. This is strictly above one half for finite $t$. It tends to one half as $t$ grows.

The bound is sharp for general binary trace spaces. Consider the full binary cube on coordinates $a,b,y_1,\ldots,y_t$, with

$$
f=ab\left(1+\prod_{j=1}^t(1+y_j)\right).
$$

Positives have $a=b=1$ and $y\ne0$. Initially every positive is possible. A quadratic vanishing when $a=0$ or $b=0$ must be a scalar multiple of $ab$. At $(1,1,0)$ it must vanish too. Thus it is zero everywhere.

Append $w=ab$. The gate is independent on the negatives by the same quadratic argument. The functions $wy_j$ vanish on negatives and detect all positives collectively, so $H$ becomes empty. On the negatives $wc$ agrees with a scalar multiple of $ab$ for every affine $c$. On the positives the detector values are exactly the binary linear forms in $y$. Under the uniform positive law the best one catches $2^{t-1}/(2^t-1)$ of the mass.

Yet the exact production cost is $t$. The full degree-$t+2$ monomial survives in the unique binary multilinear expansion, giving the lower bound by (4) of [What survives one more gate?](../parity-repair.md). Forming the long product with its final multiplication left to the quadratic decoder attains the bound. Thus a single step can lose every positive while exact readout costs arbitrarily many gates. This is an abstract Boolean control, with no assertion that its inputs arise from the nine-letter host.

### B. Balancing for arbitrary multiplicities

For $n=60K$ write $L=2^{v_2(K)}$, the largest power of two dividing $K$. At each replacement stage in §6 use $K+L-1$ unpinned positions instead of $2K-1$. There are always enough. Then for $0\le j<L$,

$$
\binom{K+L-1-j}{K-j}\equiv[j=0]\pmod2.
$$

Indeed $(1+X)^K=(1+X^L)^{K/L}$ in characteristic two. Multiply this by $(1+X)^{L-1-j}$. For $j=0$ the coefficient at $K$ is one. When $0<j<L$ the required remainder $L-j$ exceeds the degree $L-1-j$ of the second factor. Repeating the backward argument yields a common two-sided certificate whenever $9(p+2)<L$.

The cutoff $L$ is sharp for reproducing the value of **all hidden block polynomials** at a constant origin from balanced words on just one side. Choose a letter $g$ different from the baseline letter and take the elementary symmetric polynomial of degree $L$ in the position indicators $[z_i=g]$. At the origin it is zero. On every balanced word it equals $\binom KL\bmod 2=1$ because $K/L$ is odd. Together with the constant this forbids such an interpolation at degree $L$. This observation leaves open other two-sided constructions and other restrictions on the public polynomial family.

## IV. Independent finite checks

The [independent program](../checks/check_one_gate.py) uses a fresh stream. The deletion and loss frequencies describe these generated examples.

| Test | Result |
|---|---|
| Eight missing corners | Each initial lift survived the old moments and failed after the specified gate. |
| 1,800 fresh binary transitions | 976 negative-dependent deletions, 315 nonempty loss steps and 924 lost points. Direct negative spans and dual tests agreed. The half rule held for every lost point. |
| Balance | All 2,047 power-of-two coefficient cases passed. The extension covered 1,280 further coefficient evaluations for $1\le K\le256$, including overlapping cases, and 16,462 low-degree monomials on six slices. |
| Detector example | Eight Boolean families exhibited complete loss with the predicted conditional coverage of a nonzero detector. |
| Group algebra | The computed ranks of $I,I^2,\ldots,I^9$ were all 59. |
| Cubic isolation | Sixteen balanced switch cubes, each with a triple of target rows having six repeats, covered 524,288 settings. Every direct sum agreed with its isolated tensor contraction. Ten sums were nonzero. |

The cubic experiment checks a fixed overlap pattern satisfying the coverage criterion, with a fixed nonidentity pin, three nuisance rows and fresh tables of orders one through three. It checks the cancellation mechanism only. It cannot certify the asymptotic host statement or the unrestricted one-gate bound.



See the [independent Python checks](../checks/check_one_gate.py) and [reproduction guide](../checks/README.md) for the finite experiments.
