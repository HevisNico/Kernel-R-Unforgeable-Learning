# Kernel R · Does a constant number of losses suffice?

*Proposed proof for independent review · 12 December 2026*

## 1. Two results and the open question

How many individual gates, taken from possibly different traces, would suffice to cover the positives if a polynomial-size solver existed? The construction cited as [F, §11] gives $O(n/\log n)$ losses. Here we propose **an absolute constant** for the random nine-letter host. The trace size increases by a polynomial factor. The final traces take only the original public bits as inputs.

**Theorem A, conditional on [F, §9].** There is an absolute constant $J$, independent of the size and the exponent of the solver, such that the following are equivalent on a sequence of hosts satisfying the typical properties below.

1. A polynomial-size circuit family computes the required bit on the promise.
2. For some fixed integer $d$ and all sufficiently large sizes, at most $J$ individual losses of normalized traces of length at most $n^d$ cover $P$.

The forward direction uses the 28 independent slots of [F, §9] in the precise form stated in §2. Our construction replaces [F, §§10–11]. The cohomological arguments cited in [F, §§6–7] remain an external dependency. The [finite checks](checks/check_constant_cover.py) do not establish this premise.

For the uniform balanced positive law, a polynomial-size solver would give a single loss of mass at least $1-\exp(-cn)$ in a polynomial-size trace. This conclusion concerns one fixed law. The minimum $\delta$ ranges over all laws.

**Theorem B, independent of [F].** With high probability, for $D=\lfloor c'\sqrt n/\log n\rfloor$, every binary polynomial in the public indicators of row degree at most $D$ vanishing on the balanced negatives vanishes on the whole public row cube. A nonempty loss therefore requires at least one trace value whose restriction to the negatives has no public polynomial representation of row degree at most $\lfloor D/2\rfloor$. The trace may have arbitrary length. Section 8 proves the assertion and bounds the lost mass when approximations have errors.

**Open question.** For every polynomial budget, are there infinitely many sizes at which every family of $J$ losses misses a common positive? That point may depend on all the traces. Theorem B treats a restricted class of traces. General circuits need not preserve low row degree.

For a separate argument via long addresses and a finite-list criterion, see [Exceptional addresses](exceptional-addresses.md). The present proof uses repeated table lookups within one prefix and obtains the small affine restrictions in §6 directly from Theorem B.

## 2. Model and the input from [F]

Take $60\mid n$ and $G=A_5$. The host consists of $100n^2$ independent, uniform ordered rows of nine distinct positions. Row $E$ returns the ordered product $Y_E(z)$ of the corresponding letters. The public vector $x$ includes the 59 nonidentity indicators of each row. At a fixed pin $i$, positives $P$ have $z_i=e$ and negatives $N$ have $z_i\ne e$. The balanced promise requires $n/60$ copies of every letter. The full eligible promise requires between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ copies of the identity and requires the letters of multiplicity at least $\lceil n/54000\rceil$ to generate $G$. Either promise is allowed. Section 5.1 justifies identifying words with their public inputs.

Over $\mathbb F_2$ a trace starts with $V_0=\operatorname{span}(1,x)$ and appends products of pairs of forms in the current span. Write $V^2$ for the span of products of two members of $V$. Define survivors and losses by

$$
H(V)=\{x\in P:\ \forall Q\in V^2,\ Q|_N=0\Rightarrow Q(x)=0\},
\qquad L_j=H(V_{j-1})\setminus H(V_j).
$$

A normalized trace increases the dimension on $N$ at each gate. If a product agrees with an old form on $N$, the quadratic test before the gate gives agreement on the current survivors as well. Substitution preserves all subsequent values on these points and the negatives. Earlier losses persist. Thus normalization preserves each nonempty loss.

For fixed $V$, evaluation at any point in $P\setminus H(V)$ is a nonzero binary linear functional on the space of readouts in $V^2$ vanishing on $N$. A uniform member accepts that point with probability exactly $1/2$. We use this for the union of losses of an entire prefix.

**Imported hypothesis.** Given a polynomial-size solver, assume the prefix of [F, §§1–9] with $K=28$ independent slots. Slot $s$ has a binary alphabet $\Lambda_s=\mathbb F_2^{m_s}$ of size at most $M=\operatorname{poly}(n)$. Redundant encodings are allowed. Write $\lambda$ for the collection of codes. The observation list $W(x,\lambda)$ contains the constant, the inputs, the wires and a basis for unary functions of each slot. Its length $D_*$ is polynomial. Fix it before choosing the addresses. We use two properties.

- On every restriction of the original inputs where each public quadratic vanishing on negatives vanishes on positives, the same implication holds for quadratics in $W$ when **all** assignments of $\lambda$ are allowed for each input.
- One more product allows a quadratic readout of the answer for every $x,\lambda$. The product described in [F] is $u_1u_2$. The readout is $b+u_1u_2u_3+u_1u_4+u_2u_5+u_3u_6$, with $b$ already in the prefix span.

A fixed translation of any slot code preserves these properties. Access to the unary functions in the list is essential.

## 3. Several repetitions in one trace

### 3.1. Fixing rows

Let $B$ be a family of rows such that every prescribed value of $Y_B$ is realized by a balanced negative and, on each such fiber, every public quadratic vanishing on negatives vanishes on positives. Section 5 constructs these families. Split $B$ into $A$ and a reserve $P_0$. Write $a=Y_A(x)$. Use one bit from each reserve row, for example a table with 30 ones. Every combination of these bits is possible at every $a$ on the cube of $B$.

Take a polynomially bounded power of two $R$ and $q$ repetitions. For repetition $j$ and slot $s$ use an address $t_{js}\in[R]^2$ with a row index and a column index. The address vector has $2Kq\log_2 R$ bits. Take that many distinct reserve bits to form $p$ and set

$$
t=H_0(a)\oplus p .
\tag{1}
$$

The public function $H_0$ is chosen before the tables. Its internal wires depend only on $a$. For fixed $a$, **every** address vector occurs on the negatives. Fixing the complete value of $B$ fixes $a,t$ and the wires of $H_0$.

For each $(j,s)$ choose an independent table $h_{js}:[R]^2\to\Lambda_s$ with independent uniform entries. Supply [F] with

$$
\lambda_s=\bigoplus_{j=1}^q h_{js}(t_{js}).
\tag{2}
$$

Compute the prefix of [F] just once. Decode each address index by a tree of indicators. For each row and output bit multiply its row indicator by the appropriate sum of column indicators. Sum the products to obtain the value. With $v_{js}=h_{js}(t_{js})$, the observed products equal

$$
[\text{row index of }t_{js}=\ell]\,(v_{js})_b.
$$

The other lookup values lie in the span of row and column indicators and these products. XORs are free. The formal list $\mathcal G$ consists of these functions of $(t_{js},v_{js})$ and the wires computing $H_0(a)$. It is independent of the table contents. With $G_0$ product wires for $H_0$ we can take

$$
|\mathcal G|=O(G_0+q K R(1+\log M)).
$$

### 3.2. A restriction on the addresses of lost points

Before the last gate, write any quadratic readout as

$$
F=T+S,\qquad
T=Q(W)+\sum_{g\in\mathcal G} g L_g(W).
\tag{3}
$$

Here $Q$ is quadratic, the $L_g$ are affine and $S$ sums products of two functions from $\mathcal G$, allowing constants. There are at most $2^b$ formal choices for $T$ with $b=D_*^2+D_*|\mathcal G|$. We never count the choices for $S$.

Fix a repetition $j$, an expression $T$ and all the tables outside $j$. Write $t_j$ for its $K$ addresses. Call $t_j$ bad if **some** complete prescription on $B$ yielding this address fails the following test. On the negatives of that fiber, with the $K$ values $v_{js}$ free, $T$ must be a common function of the free values for all those negatives, expressible as a sum of functions of at most two free slots each. Evaluate all other tables at their addresses on the fiber. This definition uses no entries of the tables of $j$.

Suppose the realized $F$ vanishes on $N$. For good $t_j$, $F$ vanishes on every positive at that address. Indeed, on the full $B$-fiber of that positive, let $C$ denote the common function. Each $g$ on the fiber is constant or unary in one free slot, and (2) translates the free codes. Thus $T+C$ is quadratic in $W$. It vanishes on every negative for all free codes. The premise in §2 transfers this to the positives. At the actual table values, one negative witness gives $C=S$ throughout the fiber, proving the claim.

The witness for badness can have **any** other addresses. The other tables influence badness, but a single set of bad addresses for $j$ works for all points.

### 3.3. Eliminating $S$ and bounding the lists

Pair up the $R^2$ addresses in each slot. Before exposing the tables of $j$, choose a witness fiber for each bad $t_j$. An event of probability at least $\eta=M^{-(K+3)}$ prevents every $S$ from completing this $T$ to a readout vanishing on negatives. It uses only entries in the address pairs of $t_j$.

- If two negatives in the fiber have different $T$ values for some free codes, prescribe those codes. The two values of $S$ coincide.
- Otherwise the common function has a nonzero mixed difference in three distinct slots. This follows by expansion in the tensor basis of constants and nontrivial slot indicators. Keep $a$ and all other addresses fixed. Vary these three addresses between the original and the paired value. Every one of the eight full addresses has a negative witness because the bits of $p$ vary freely at fixed $a$. Use the witness negative at the original corner and choose arbitrary negatives at the other corners before exposing the tables of $j$.

The sum of $S$ over the eight corners vanishes. Each product depends on at most two addressed slots and the wires of $H_0$ are constant. The sum of $T$ is a nonzero function of the table entries involved. Its mixed difference in the three **original table values** keeps only the original corner and equals one for some choice of the remaining values. Prescribing at most $K+3$ entries suffices. The two differences act on different variables, as in [F, §10.3].

For $l$ bad addresses with disjoint pairs in every slot, the obstruction events are conditionally independent given the other tables. The union bound over $T$ and the repetitions costs at most

$$
q\,2^b \exp(-\eta l).
\tag{4}
$$

If such a collection exists, select one before exposing the tables of $j$. This needs no union bound over collections. The witnesses may have different values of $a$. Condition separately for each $j$.

When (4) is below one, fix successful tables. For every $F$ vanishing on negatives and each $j$, take a maximal collection of pairwise disjoint bad addresses in this sense. It has fewer than $l$ members. Their pairs give lists $I_{js}\subseteq [R]^2$ of size at most $2l$ such that

$$
\boxed{\quad F(x)=1,\ x\in P
\ \Longrightarrow\
\forall j\le q,\quad \exists s\le K,\quad t_{js}(x)\in I_{js}.\quad}
\tag{5}
$$

The lists may depend on $F$ and the tables. This assertion controls all points detected by a **single** readout. To handle losses due to different readouts we use the factor $1/2$ of §2. We assume no independence between the lists of different repetitions.

## 4. Reducing the number of missed projections to a polynomial

Assume $|P_0|\ge\beta n$ for an absolute constant $\beta>0$ and $|A|\le n$. Choose $R=2^{4u}$ between $n^C$ and $16n^C$ for a sufficiently large constant $C$ that may depend on the solver exponent. Put

$$
q=\left\lfloor\frac{\beta n}{2K\log_2 R}\right\rfloor,\qquad
l=R^{5/4},\qquad k=R^{3/2}.
\tag{6}
$$

Then $q=\Theta(n/\log n)$ for this choice of $C$. We reserve $j,s$ for repetitions and slots.

### 4.1. Hashing and the cost of intermediate values

We can choose a random $H_0$ with independent uniform outputs on $k$ **distinct** arguments $a$ using only $G_0=O(n^2\sqrt k)$ products. Injectively encode $a$ in $\mathbb F_{2^v}$ with $v=O(n)$ large enough for both input and output. Evaluate a polynomial of degree less than $k$ with independent uniform coefficients at the encoded point. Retain the required bits in a binary basis. Vandermonde invertibility gives independence, also on smaller sets of distinct arguments.

For the cost let $d_0=\lceil\sqrt k\rceil$. Compute powers through $d_0$, then evaluate coefficient blocks of length $d_0$ using the small powers. Those evaluations are affine in the power bits because the coefficients are fixed. Apply Horner's rule in the $d_0$-th power. This uses $O(\sqrt k)$ field multiplications of $O(v^2)$ binary products each. Every intermediate value depends only on $a$, which is encoded by affine forms in the indicators.

The square root in the cost matters. In (4) we have

$$
b=O\left(D_*^2+D_*(n^2 R^{3/4}+q K R(1+\log M))\right).
$$

Since $D_*,M$ are fixed before $R$, we can choose $C$ large enough that $b+\log q=o(\eta R^{5/4})$. Then (4) is strictly below one and the total gate count remains polynomial. The table argument works **for every fixed hash**. Equation (4) requires no union bound over hashes.

### 4.2. Avoiding lists simultaneously for all sets of points

For uniformly random addresses and fixed lists the probability of satisfying the right side of (5) is at most

$$
p_*=\left(\frac{2Kl}{R^2}\right)^q\le e^{-\gamma n}.
\tag{7}
$$

Take $\gamma=\beta\log(2)/(8K)$ for large $n$. Indeed $2K R^{-3/4}\le R^{-1/2}$ and $q\ge\beta n/(4K\log_2 R)$. **The constant $\gamma$ is independent of $C$.** The logarithm of the number of possible list families is bounded by

$$
qK\log\left(\sum_{u=0}^{2l}\binom{R^2}{u}\right)
=O(qKl\log R)=o(nk).
\tag{8}
$$

Fix $k$ positives with pairwise distinct projections $a$. Their vectors $p$ are fixed. Under the random hash of §4.1 their addresses are independent and uniform, even if reserve bits and data are fully correlated. For fixed lists the chance that at least $k/2$ points meet the list condition is at most $2^k p_*^{k/2}$. By (8) the probability that **some** lists do so is at most $e^{-\gamma nk/3}$ for large $n$.

Take $J_0$ independent hashes with $J_0\gamma/3>\log 60+1$. The chance of finding $k$ positives of distinct projections such that each hash admits lists hitting at least half the points is bounded by

$$
60^{nk}\exp(-J_0\gamma nk/3)<1.
\tag{9}
$$

Fix hashes with the resulting avoidance property. Choose successful tables separately for each hash via (4). The union over all possible lists precedes their selection, so they may depend on the actual tables and readouts.

### 4.3. From readouts to losses

Append the final gate of [F] to each of the $J_0$ prefixes. Its exact readout makes the last loss precisely the positives surviving the prefix. Omit a trace if that set is empty. Otherwise the gate is independent on negatives and the loss persists under normalization.

Let $U_0$ be the positives already lost **before** the last gate in every one of these prefixes. If $U_0$ contained $k$ points with distinct projections $a$, then for each prefix some readout vanishing on negatives would accept at least $k/2$ of them by §2. The accepted subsets can differ between prefixes. Their lists from (5) would contradict the choice in (9). Thus

$$
\boxed{\,|\{Y_A(x):x\in U_0\}|< k.\,}
\tag{10}
$$

The number $J_0$ of losses used here is independent of the solver. No assumption on the distribution of positive mass was needed.

### 4.4. One loss under the uniform balanced law

Set $H_0=0$ and choose the reserve predicates to split $G$ equally. Under independent uniform hidden letters with $z_i=e$, the disjoint reserve rows avoiding $i$ give independent uniform bits. Conditioning on exact balance costs only a polynomial factor by multinomial counting. For any prefix readout vanishing on negatives, (5)–(7) bound its acceptance mass on balanced positives by $n^{O(1)}e^{-\gamma n}$. The factor two from §2 bounds the mass lost over the entire prefix. The last gate therefore loses at least $1-e^{-\gamma n/2}$ of this law for large $n$.

More generally, (5) bounds mass whenever the law of the addresses avoids the list families in (8). A law supported on one address need not satisfy this criterion. Hence Theorem A uses a count of losses.

## 5. Available row families on the host

We need an absolute constant number of families $A$, each with a linear reserve. We adapt the bounded-degree core of [I28] and the fiber argument of [M, §2], accounting for how the core is selected.

### 5.1. A determining family of bounded degree

Let $\delta=10^{-3}$ and $\zeta=10^{-10}$. Suppose $z$ is eligible and $z,z'$ disagree in product on at most a fraction $\zeta$ of all ordered nine-tuples. They then differ in fewer than $\delta n$ letters. Recall the proof of [G, §7]. Use ten distinct random positions to compare two tuples differing only in their first position. Both products agree between words with probability at least $1-2\zeta$. Taking a ratio shows equality of the two right multipliers $z_j^{-1}z'_j$. The most frequent multiplier $g$ thus has frequency at least $1-2\zeta$. Now vary the second position. Except with probability at most $8\zeta$, both products agree and the leader and the two varying positions have multiplier $g$. Their ratios show that $g$ commutes with $z_jz_l^{-1}$ for those two positions. If $g\ne e$, some frequent generator fails to commute with it since the center is trivial. Drawing this generator at $j$ and the identity at $l$ has probability at least $1/(54000\cdot120)>8\zeta$. Thus $g=e$, as required.

In a first part of $O(n)$ draws, accept $C_1 n$ rows for a sufficiently large fixed integer $C_1$. Reject a row if one of its positions has already been accepted $L_1$ times. The saturated fraction is at most $9C_1/L_1$. Take $L_1$ large enough to keep the probability of hitting a saturated position below $\zeta/2$. Each accepted row then separates a fixed distant pair with conditional probability at least $\zeta/2$. With $C_1\zeta/2>2\log 60+1$ a union bound separates all such pairs. Analyze an infinite stream and take the first $4C_1 n$ attempts. The probability of needing more tends to zero by binomial domination.

In a second part of $\Theta(n^2)$ draws, group rows by their leading position. With high probability every position leads between $c_1n$ and $c_2n$ rows for positive constants $c_1,c_2$. Conditional on leaders, the tails are independent uniform ordered samples of eight other positions without replacement. Process leaders in order, accepting four rows per leader and rejecting tails touching any position already used $L_2$ times in accepted tails. At most $32n/L_2$ positions are saturated, so for large $L_2$ each attempt has conditional success probability at least $1/2$. The available streams suffice with high probability. Again one may extend each stream independently for the analysis.

For a fixed difference set of size $v\le\delta n$, conditional on acceptance, a tail whose leader is in the set hits it again with probability at most $10v/n$ for large enough $L_2$. A single avoiding tail distinguishes the words. The failure probability is bounded by

$$
\sum_{v=1}^{\lfloor\delta n\rfloor}
\binom nv(10v/n)^{4v}
\le\sum_v [e\,10^4(v/n)^3]^v=o(1).
$$

Together the two selections give a family $T_0$ of size $O(n)$ and degree at most $\Delta_0=L_1+L_2+4$ per position. It determines any eligible word even against arbitrary competing words. In particular $P\cap N=\varnothing$ on public inputs.

### 5.2. Simultaneous control of merged positions

Add the first $\lfloor n/10^4\rfloor$ rows of a third independent part to the candidate pool alongside $T_0$. Among the new candidates, greedy selection yields at least $\kappa n$ disjoint rows avoiding the pin for an absolute $\kappa>0$ with high probability, by binomial domination. They provide the reserve.

For each choice of disjoint candidate rows avoiding $i$, merge the nine positions of each row into a block. All other positions are singleton blocks. For $j$ distinct host row names outside the selection, the defect is $9j$ minus the number of distinct nonpin blocks they meet. We remove $O(\log n)$ candidates so that every selection from those remaining and every $1\le j\le4$ satisfy

$$
\text{defect}\le 2j,\qquad
\text{defect}<2j\quad\text{if a block merges two distinct used positions.}
\tag{11}
$$

The raw defect $u$ before merging counts pin hits and repetitions. Exposing the $9j$ slots and taking a union bound over $O(n^{2j})$ choices gives the raw bound. For mergers fix a pattern of $z$ disjoint groups of $d_1,\ldots,d_z\ge2$ distinct nonpin positions, each group to be merged by a distinct candidate outside the $j$ names. The extra defect is $b'=\sum_\ell(d_\ell-1)$. There are boundedly many patterns. For $j$ unconditioned names the prescribed raw defect costs $O(n^{-u})$ and the sum over candidate names for mergers costs $O(n^{-b'})$. In the two parts of size $O(n)$ this uses $O(n)$ choices and probability $O(n^{-d_\ell})$ per name, ignoring whether it was accepted.

For the adaptive second part, condition on leaders satisfying the count bounds. In summing over an outside witness name from this part, there are at most $c_2n$ choices per leader and the tail is uniform. Summing over leaders costs at most a constant times $n^2$ times the expectation for one uniform row. Tails of distinct names are independent. After using independence for distinct names, the sum of product bounds can drop their distinctness constraints.

Specify each second-part merger candidate by leader and attempt rank within that leader's list. At a fixed rank, summing over the leader and requiring containment of $d_\ell$ positions costs $O(n^{1-d_\ell})$. To sum over ranks, even after fixing the tails of all $j+z$ designated names, the probability of accepting all designated merger candidates is at most $C_2 e^{-c_3 r_{\max}}$, where $r_{\max}$ is their largest rank in this part. Indeed, the corresponding list must have seen fewer than four successes before that attempt. At most $j+z$ attempts have prescribed outcomes or values. Every remaining trial while processing that list has conditional success probability at least $1/2$ by the deterministic saturation bound. The binomial tail gives the stated uniform estimate. It is summable over rank vectors of bounded dimension. When there is no such candidate we need no rank factor.

Thus on the good count event the expected number of witnesses with $b'>0$ and $u+b'\ge2j$ is $O(1)$. Remove all their merger names from candidacy. Markov's inequality gives $O(\log n)$ removals with probability $1-o(1)$. They remain public inputs and may still occur as outside rows. Also remove candidates containing $i$, at most $\Delta_0$ in the core and $O(\log n)$ in the reserve with high probability. This gives (11).

### 5.3. Why these families have the fiber property of §3.1

We spell out the passage from (11) to the fiber argument of [M, §2]. Take any disjoint subfamily $B$ of retained candidates of size at most $n/10^4$. Prescribe its row values and a nonidentity at $i$, then complete the histogram outside $B$. At most $9n/10^4+1$ letters have been assigned. A public quadratic on this fiber reduces to unary tables and interactions between two outside names $E,F$, plus a constant.

If their defect is $a$, we can find five positions per side in nonpin blocks met just once by the pair. Without mergers at most $a\le4$ slots per side are unusable. With mergers $a\le3$ and at most $a+1$ slots per side are unusable. Indeed (11) for one row allows at most one repeated block, with multiplicity two. A block meeting both sides charges at least its full multiplicity on either side to the defect.

Choose the ten blocks so each third outside row sees at most four. For $a\ge2$ this follows from (11) for three names. For $a\le1$ at most one third row meets five available blocks, by (11) for four names. It meets at most $6-a$. Each side offers at least $9-a-1$ choices, allowing up to $2-a$ of those contacts to be omitted.

At each of the ten positions switch between two letters. Within a block of $B$ adjust another letter to maintain the prescribed product. That position is outside $E,F$. For every variable letter, including compensators, use a fresh position outside the fixed rows, $E,F$ and the pin that takes the two values in reverse order. Thus counts remain fixed on the cube of ten choices. Initially include the chosen blocks in the switch supports. At each addition avoid all outside rows already hitting four distinct supports. The union of supports has bounded size and with probability $1-o(1)$ no four positions belong to three distinct host rows, by an $O(n^4 n^6 n^{-12})$ bound. This leaves linearly many choices. Fix the remaining letters of $E,F$ beforehand. Each fixed block meeting them has a spare slot to complete its product, since five positions in one block would cause at least four mergers, forbidden by (11). Fill the remaining counts outside all involved supports.

The binary sum over the ten switches keeps only the $E,F$ interaction. The fivefold differences on each side span the 59 coordinates independently. In $\mathbb F_2[G]$ the augmentation ideal $I$ satisfies $I=I^2$ because $g\mapsto g-1\bmod I^2$ is additive and $A_5$ is perfect. Hence $I^j=I$ for $j\ge1$. Products of differences span that ideal even with fixed group elements interleaved. Deleting the identity coordinate identifies $I$ with the 59 coordinates. Thus the interaction vanishes. Five switches on a single row next treat each unary table, since (11) for two names prevents another outside row from seeing those five blocks. Evaluation on one negative fixes the constant. This proves transfer to the whole public row cube of the fiber.

### 5.4. A constant number of projections

If necessary reduce the disjoint reserve to $\lfloor\kappa_0 n\rfloor$ rows for a small positive $\kappa_0<10^{-5}$. The reserve and core come from distinct host parts. Color the remaining core rows greedily into at most $9\Delta_0+1$ disjoint families. Each row has fewer than $9\Delta_0$ neighbors meeting it. Split each family into groups of at most $\lfloor\kappa_0 n/40\rfloor$ rows. Their number $J_1$ is bounded by an absolute constant.

For each group $A$, choose $\lfloor\kappa_0 n/2\rfloor$ reserve rows disjoint from $A$. Each row of $A$ excludes at most nine of them. The union $B=A\cup P_0$ satisfies §5.3. The same reserve may be reused across traces. Take $\beta=\kappa_0/3$ in §4. Only $O(\log n)$ core rows were dropped. Once all $J_1$ projections are fixed, those rows leave at most $60^{O(\log n)}$ possible public inputs by §5.1.

## 6. Completing the cover

Apply §4 to each group. The positives still uncovered after at most $J_0J_1$ losses have fewer than $k$ distinct values in each projection. Their total number is at most

$$
k^{J_1}\,60^{O(\log n)}=\operatorname{poly}(n).
\tag{12}
$$

The degree of this polynomial can be large. The constant bound on the number of groups is essential.

One more loss handles the remainder, following the last observation of [F, §11]. For $L$ distinct public points, $2\lceil\log_2(L+1)\rceil+1$ random affine bits suffice to separate them by the collision union bound. On every resulting slice, a public quadratic vanishing on the slice negatives vanishes on the slice positives. Multiply the quadratic by the indicator of the affine conditions. The product has row degree $O(\log n)$, so §8 applies. This justification uses no phase comparison.

On each occupied slice, computing equality to the prescribed point eventually gives a sound detector. Stop the local trace just before the point's first loss. Compute all slice selectors using only the separating bits. Run each prefix with its inputs and constant multiplied by its selector. On an occupied slice the selector wires are constant and the other branches vanish. Thus the intended point still survives globally. Write $a_j,b_j$ for the localized next factors and append the gate

$$
\left(\sum_j a_j\right)\left(\sum_j b_j\right).
$$

Lift each local detector by replacing the constant by the selector. Write all terms involving the new product as that product times a localized affine form, using idempotence. The readout vanishes on other slices and all negatives, and accepts its prescribed point. After normalization this single loss therefore contains the entire list. An empty list costs no loss.

This gives $J=J_0J_1+1$ in Theorem A, using the absolute upper bound for $J_1$ in §5.4. Conversely, a uniform sound readout accepts any given point of its loss with probability $1/2$. By a union bound $\lceil n\log_2 60\rceil+1$ readouts suffice for each loss. The OR of these readouts over all $J$ traces is a polynomial-size solver. Ordinary polynomial-size circuits implement the affine operations and quadratic readouts.

## 7. The criterion and its limits

Let $\mathcal L_r$ contain all individual losses realizable by normalized traces of length at most $r$ and the empty set. For $p\ge1$ put

$$
\Delta^{(p)}_r =
\min_{\nu\in\Delta(P)}\;
\max_{L_1,\ldots,L_p\in\mathcal L_r}
\nu\left(\bigcup_{j=1}^p L_j\right).
$$

We have $\Delta^{(1)}_r=\delta_r$. By finiteness $\Delta^{(p)}_r<1$ is equivalent to the absence of a cover by $p$ losses. The uniform law suffices whenever each union misses a point. Conditional on §2, Theorem A gives the following equivalence for the host sequence under consideration, where $\Pi(f)$ is the [exact production cost](one-gate.md).

$$
\Pi(f)\notin n^{O(1)}
\quad\Longleftrightarrow\quad
\forall d\ge1\ \text{integer},\quad
\text{for infinitely many sizes},\quad
\Delta^{(J)}_{n^d}<1.
\tag{13}
$$

One may impose the conditions from up to $J$ gates in different traces together. A single positive must lie outside all their losses. The proof does not give $J=1$. A cover would imply $\delta_r\ge 1/J$ by averaging its $J$ masses under any law. No general upper bound on $\delta_{n^d}$ in the hard regime follows.

Section 4.4 gives another **sufficient** criterion. For example, suppose that for each fixed $d$ there are infinitely many sizes at which every loss within $n^d$ gates misses at least $e^{-\sqrt n}$ of the uniform balanced positives. Then there is no polynomial-size solver. Necessity of this fixed-law condition remains unknown.

A polynomial-size exact circuit family for product completion with a prescribed pin would decide this bit on the promise by §5.1. Completion lies in $\mathrm{NP}$ with the hidden word as certificate. The host description has polynomial length and may be hardwired. Thus proving the right side of (13) under the stated premise would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and then $\mathrm P\ne\mathrm{NP}$. The equivalence alone proves neither statement.

## 8. A direct obstruction for readouts of moderate degree

This section is independent of [F] and of phase comparison. It uses maximization over row families from [T] and private differences from [G]. Group terms by their closures and retain at each stage only those still capable of contributing. A row of a given term may initially lack any private position.

### 8.1. Balance and expansion

On the public cube write binary polynomials in the tensor basis of the constant and the 59 nonidentity indicators per row. The row degree is the maximum size of a support with nonzero coefficient. It accounts for idempotence and mutual exclusion within a row.

Partition the $n$ positions into blocks of 60 and place a permutation of all 60 letters in each. Fix the pin block with $z_i=u\ne e$. Every other block permits all permutations. For a family of row names $J$ write $U(J)$ for the blocks it meets, excluding the pin block. A slot in a previously met block or in the pin block costs one unit of defect. Each row has nine slots even when several meet the same block.

There are constants $a_0,c'>0$ such that for $r_0=\lfloor a_0\sqrt n\rfloor$ and $D=\lfloor c'\sqrt n/\log n\rfloor$ the following holds with probability $1-o(1)$ for a fixed partition.

$$
\begin{aligned}
|U(J)|&>6|J| &&(1\le |J|\le r_0),\\
|U(J)|&>6|J|+9D &&(r_0/3\le |J|\le r_0).
\end{aligned}
\tag{14}
$$

For $v$ rows the conditional chance at any slot of hitting a seen block or the pin block is at most $Cv/n$. Summing over names and patterns of slots gives the following upper bound for defect at least $3v$.

$$
\binom{100n^2}v 2^{9v}(Cv/n)^{3v}
\le (C'v^2/n)^v .
$$

Choose $a_0$ to keep the base at most $1/4$. The sum tends to zero by geometric domination and convergence for each fixed size. In the second range, asking for defect at least $3v-9D$ multiplies the bound by at most $n^{9D}$ for large $n$. Choose $c'$ small enough that $9D\log n\le r_0\log(4)/6$. This gives (14).

### 8.2. A closure for small supports

For each public support $A$ of size at most $D$, take the largest maximizer under inclusion among all $J$ of size at most $r_0$ of

$$
\Phi_A(J)=6|J|-|U(J)\setminus U(A)|.
$$

Call it $C(A)$. By (14) every maximizer has size strictly less than $r_0/3$, since the empty set scores zero. The union of two maximizers is admissible and still maximizes by supermodularity. This gives existence and uniqueness of the largest. We have $A\subseteq C(A)$ since adding a row of $A$ gains six. Also $C(\varnothing)=\varnothing$ by (14).

Two properties will be used.

1. If $U(B)\subseteq U(C(A))$ and $|B|\le D$, then $C(B)\subseteq C(A)$. Adding $C(B)\setminus C(A)$ to $C(A)$ in $\Phi_A$ costs at most as many new blocks as adding it to $C(B)\cap C(A)$ in $\Phi_B$. The second gain is nonnegative by maximality of $C(B)$. Thus the first gain is nonnegative and the admissible union cannot enlarge the largest maximizer.
2. For $K=C(A)$ and every nonempty $J$ disjoint from $K$ with $|K\cup J|\le r_0$ we have

$$
|U(J)\setminus U(K)|>6|J|.
\tag{15}
$$

Otherwise adding $J$ would not decrease the score. In particular any row with at least three of its nine slots in blocks of $U(K)$ belongs to $K$.

By (15) some row of $J$ has **at least three slots in blocks outside $U(K)$ met just once by all of $J$**. With $v=|J|$ and $b=|U(J)\setminus U(K)|$, the number of such blocks is at least $2b-9v>3v$. In fact one row has at least four such slots. Three suffice.

### 8.3. Choosing differences before isolating a single term

Let $Q$ be nonzero of row degree at most $D$. Write

$$
Q=\sum_A h_A(Y_A)
$$

in the tensor basis with anchored tables. The table $h_A$ vanishes if any of its arguments is the identity. Ignore zero tables. A constant $Q$ gives the conclusion immediately.

Choose $C$ maximal under inclusion among the closures $C(A)$ that occur. It is nonempty. Start with the family $\mathcal A$ of all supports of closure $C$ and an empty collection $I$ of selected names. While $K=C(I)$ differs from $C$, form

$$
J=\left(\bigcup_{A\in\mathcal A} A\right)\setminus K .
$$

The family $\mathcal A$ is nonempty and all its supports contain $I$. By property 1 of §8.2 we have $K\subseteq C$. If $J$ were empty, every remaining support would have closure contained in $K$, a contradiction. Since $K\cup J\subseteq C$, apply (15) to $J$. Choose a row $E\in J$ with three slots in three private blocks outside $U(K)$ and reserve those blocks for differences. Add $E$ to $I$ and retain in $\mathcal A$ only supports containing $E$.

At least one support remains since $E$ belonged to their union. The new name lay outside $K$, so the closure grows strictly and $|I|\le D$. The procedure ends with $C(I)=C$. Each chosen block meets the rows of the supports still under consideration at that step only in the selected row at the specified slot. This includes rows in $K$ because their blocks are excluded. The blocks chosen at different steps are distinct.

Take simultaneous differences in all selected blocks. Only the final family can contribute.

- A support of closure $C$ discarded at a given step lacked the row selected then. It misses all three of that row's private blocks.
- If any support $A'$ meets **all** selected blocks, its closure contains each successively selected row. Three of the row's slots lie in blocks of $U(A')\subseteq U(C(A'))$, so property 2 of §8.2 forces membership in $C(A')$. Property 1 now gives $C=C(I)\subseteq C(A')$, hence equality by maximality of $C$. Such a support cannot come from a different class.

Every excluded term misses a difference block and cancels in the binary sum.

### 8.4. The surviving contribution is nonzero

Expand the remaining tables in indicators for rows in $I$, one nonidentity indicator per row, with coefficients that are functions of $J'=(\bigcup_{A\in\mathcal A}A)\setminus I$. At least one coefficient is nonzero on the cube of $J'$ by uniqueness of the tensor basis. No row of $J'$ touches a difference block.

Prescribe a joint assignment to the rows of $J'$ making that coefficient nonzero. Each nonempty subfamily of $J'$ is contained in $C$ and by (14) has a nonpin block met just once. Repeatedly remove a row with such a block, then solve the rows in reverse order. At each step fix any other unassigned blocks of the row arbitrarily. Bijectivity in the private slot gives the letter realizing the prescribed product. Choose a permutation of the private block having that letter there. It meets no already solved row. The private blocks of earlier removals are absent from all rows solved before them.

Once all blocks outside the differences are fixed, each row of $I$ has three free slots in its own blocks. Its other slots are fixed. Triple differences of its indicators span the 59 coordinates by $I_{\mathrm{aug}}^3=I_{\mathrm{aug}}$ as in §5.3. Any desired pair of letters in a slot is realized by two permutations of its block. Choices are independent across rows. The nonzero coefficient tensor thus has a nonzero evaluation on a product of such differences. The binary sum of $Q$ on that cube is one. Some balanced word with $z_i=u$ satisfies $Q=1$.

This proves Theorem B. One partition satisfying (14) works simultaneously for every polynomial chosen after observing the host and for all pin values.

### 8.5. Mass and cost at a loss

Write $\mu_u$ for the uniform balanced law with $z_i=u$. On a host event of probability $1-o(1)$, every nonzero public polynomial of row degree $d\le D$ satisfies

$$
\Pr_{\mu_u}(Q=1)\ \ge\ \tfrac12(60!)^{-9d}.
\tag{16}
$$

Choose a uniform partition. By (14), averaging and Markov's inequality, at least half the partitions work on a typical host. On a good partition fix even the permutation of the pin block with the prescribed letter. By §§8.3–8.4 the function on independent permutations of the other blocks is nonzero and has block degree at most $9d$. A nonzero coefficient of maximum support stays unchanged on fixing the other blocks. One assignment on that support suffices. This gives $(60!)^{-9d}$ on the partition. A uniform partition followed by uniform permutations conditioned on the pin gives exactly $\mu_u$ by symmetry of nonpin positions.

There are two direct applications to a last gate.

- Suppose every value produced through some step has a representation on negatives by a public polynomial of row degree at most $\lfloor D/2\rfloor$. All positives survive through that step. Substitute such representations for the inputs to each gate. The difference between the product and its representation has degree at most $D$ and vanishes on the negatives. Theorem B makes it zero everywhere on the public cube. Induction validates the representations everywhere, then applies to any final quadratic readout. Representations on just the balanced negatives suffice. This includes arbitrary-length traces of multiplicative depth $h$ with $2^{h+1}\le D$.
- Let $\nu$ be a positive law, $L$ a loss and $F$ a binary readout vanishing on $N$ and capturing at least $\nu(L)/2$ by §2. If a public polynomial $Q$ of degree $d\le D$ approximates $F$ with error strictly below $\tfrac12(60!)^{-9d}$ under some $\mu_u$, $u\ne e$, then $Q$ is identically zero by (16). Consequently

$$
\nu(L)\le 2\Pr_\nu(F\ne Q).
\tag{17}
$$

In particular a loss of mass at least $1-1/n$ forces a detector for which **every** such $Q$ has either error at least $(1-1/n)/2$ on the positives or error at least $\tfrac12(60!)^{-9d}$ on the fixed-pin balanced negatives. The permitted negative error is very small. No such approximation is constructed for general traces.

## 9. References and checks

- [F] *Kernel R · Concentrating the loss at one AND gate*, §§1–11. This manuscript is unavailable in this collection. Section 2 states the operational premise from §§1–9 explicitly. It is distinct from [G].
- [G] [How much can one gate eliminate?](one-gate.md), §§1–5 and 7.
- [M] [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md), §§1–2.
- [I28] [Bounded-degree determining core, increment 28](increments/Kernel-R-increment-28-linear-core-and-puncture.md), §1. Section 5.1 adapts selection to this pin and promise.
- [T] [Closures by maximization and consistency](notes/proof-details.md), first section. Section 8 combines supermodularity with selection over the supports still under consideration.

Run the [independent checks](checks/check_constant_cover.py) from this directory with `python3 -B checks/check_constant_cover.py`. They test polynomial evaluation, repeated lists, closure selection, reverse assignment, triple differences in $A_5$ and small two-loss families. See the [run record](checks/README.md) for counts. The asymptotic estimates and [F] need independent mathematical review.
