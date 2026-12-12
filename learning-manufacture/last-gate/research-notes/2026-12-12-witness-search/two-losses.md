# Kernel R · One loss with polynomially many exceptions, then a second loss

*Proposed conditional proof for independent review · 12 December 2026*

## 1. Statement

The new ingredient is Theorem B in [Does a constant number of losses suffice?](constant-cover.md). It permits a computation on **formal public row assignments** after a low-degree test on the actual negative inputs. This allows one hash to see an identifying part of the input. The rows that supply the other address bits need not be disjoint in their hidden positions.

Let $60\mid n$. The host has $100n^2$ independent uniform ordered nine-tuples of distinct positions. For a hidden word $z\in A_5^n$, each row supplies the ordered product of its nine letters. Use the 59 nonidentity indicators per row. Write $X=A_5^{100n^2}$ for the entire formal public cube, $m=5900n^2$ for the number of input bits and $P,N$ for the valid positive and negative public strings, according as $z_i=e$ or $z_i\ne e$ at the fixed pin. Exact balance means $n/60$ occurrences of every letter. Alternatively use the larger eligible promise with between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ identities and generation of $A_5$ by the letters occurring at least $\lceil n/54000\rceil$ times. We assume the bit is well-defined. Section 2 gives the identification property we use.

All trace arithmetic is binary. Start with the span of 1 and the input bits, and append products of two current affine forms. Write $V^2$ for the span of products of two elements of the current span $V$. A positive survives if every element of $V^2$ vanishing on $N$ also vanishes there. A single loss is the set of positives surviving immediately before a gate and failing immediately afterwards. Normalize by retaining only gates that increase dimension on $N$. Let $\mathcal L_r$ denote the possible single losses through $r$ gates of normalized traces, including the empty set.

**Proposed theorem.** Under the inputs specified in Section 2, the following are equivalent on a sequence of the specified hosts.

1. The bit has polynomial-size Boolean circuits on the promise.
2. There is a fixed integer $d\ge1$ such that at every sufficiently large size some $L\in\mathcal L_{n^d}$ satisfies
   $$
                             |P\setminus L|\le n^d . \tag{1}
   $$
3. At every sufficiently large size, two individual losses from polynomial-size traces cover all positives.

The two traces in part 3 may differ. The loss in part 2 uses only the original public input. The set in (1) counts individual public strings, with no distribution chosen by the circuit. The cost of the cleanup trace can use a larger exponent.

On exactly balanced positives,
$$
             |P|=\frac{1}{60}\frac{n!}{((n/60)!)^{60}}
                  =60^n n^{-O(1)}.
$$
Thus the conditional deficit in (1) is at most $60^{-n}n^{O(1)}$ under the uniform law. This is stronger than the bound $2^{-c n}$ with an unspecified small $c$ in Section 8.6 of [A constant cover by single-gate losses](exceptional-addresses.md).

**Direct result for a restricted family.** Section 10 uses the quantitative part of Theorem B alone. A loss misses at least $2^{-n/\log_2 n}$ of the uniform balanced positives if the prefix satisfies the local rank condition (13). This allows traces of arbitrary length and some exceptional negative evaluations. Section 10.1 gives a zero-loss example showing why the rank condition itself cannot be automatic.

**What is open.** No lower bound ruling out (1) is proved here. Section 8 gives the precise remaining obstruction. In particular this argument does not establish a separation of complexity classes.

## 2. Inputs and the scope of the conditional argument

### 2.1. Row degree and identification

Let $\mathcal R_b$ be the space of functions on $X$ of row degree at most $b$ over $\mathbb F_2$. The row basis consists of the constant and the 59 nonidentity indicators. Products add degrees as an upper bound because a function of one row is again a row table.

We use the following conclusion of Theorem B, Sections 8.1–8.4 of the parallel note, for $D=\lfloor c'\sqrt n/\log n\rfloor$.

$$
        Q\in\mathcal R_D,\quad Q|_N=0
                   \quad\Longrightarrow\quad Q|_X=0. \tag{2}
$$

The same conclusion holds when the negative set is reduced to balanced words with any one prescribed nonidentity pin. In the two-loss argument any $D$ growing faster than $(\log n)^3$ works. No quantitative lower bound on the probability of nonzero evaluations is required. Section 9 records the main steps behind (2) to clarify the dependence.

A consequence used repeatedly is the following. If a cell in $X$ has indicator of row degree $b$ and $2d+b\le D$, then every degree-$2d$ identity on the negatives in that cell holds on the entire cell. Multiply the discrepancy by its indicator and apply (2). In particular every nonempty such cell has a negative.

Reserve at most $O(n)$ public rows for address bits and use the others as a string $a$. We will reserve a deterministic suffix of the host. With probability $1-o(1)$ the first $90n^2$ rows already distinguish any eligible word from every competing word. To check this, for an ordered pair of words let $p$ be the fraction of all ordered rows on which they disagree. The chance a pair with $p\ge1/(4n)$ agrees on the first $90n^2$ rows is at most $\exp(-22.5 n)$. Union over $60^{2n}$ pairs.

If $p<1/(4n)$, for any two distinct positions $j,l$, there is a common tail of eight other positions for which both rows starting at $j,l$ agree between the words. Each marginal conditions a uniform row on one specified slot and avoiding the other position, an event of probability at least $1/(2n)$ for large $n$. The sum of the two conditional failure probabilities is less than one. Taking the ratio gives $z'_j=z_j h$ with $h$ constant over $j$. Repeating in slot two with common first letter shows that $h$ commutes with every $z_jz_l^{-1}$. An eligible word contains the identity and generates $A_5$, which has trivial center. Hence $h=e$. This establishes the required injectivity of $a$ on $P$.

### 2.2. The independent-slot input, with extra observed raw functions

We use the proposed construction in Sections 1–9 of *Concentrating the loss at one AND gate*, denoted by [F]. Its difficult invariant decomposition and coordinate argument remain inputs to this proof.

Given a polynomial solver, assume the construction in [F] gives a fixed polynomial prefix using $K=28$ independent slots $\lambda_s$ with alphabets $\Lambda_s=\mathbb F_2^{m_s}$ of size at most $M=\operatorname{poly}(n)$, where $M\ge2$. The list $W(x,\lambda)$ includes 1, all original inputs, all prefix wires and a basis for unary functions of each slot. Its length $D_*$ is polynomial. It is fixed **before** the hash and the tables are chosen. A single next product permits the exact answer in the quadratic readout for every assignment of the independent slots.

We need the following version of the transfer property. On a restriction of the original promise, let $Z(x)$ be any finite list of additional functions. Suppose every quadratic in $(1,x,Z)$ vanishing on the restricted negatives vanishes on the restricted positives. Then, with the slots varying freely, the same implication holds for quadratics in $(W,Z)$.

**Scope of the additional hypothesis.** The separate manuscript [F] is unavailable here. The following proposed extension requires verification against its construction. We assume the enlarged transfer for the **same prefix** throughout. The [proof supplement](proofs/two-losses.md) gives a sufficient restricted version and a 16-point example showing why ordinary transfer for $W$ alone would be insufficient.

- Regard $Z$ as further public input coordinates on the graph of $x\mapsto Z(x)$. The solver ignores them. The group program, loops and strips can be exactly those for the used inputs. No new gate, group variable or slot is required for an unused input coordinate.
- In [F, Section 2], after fixing the negative original datum, the six-bit graph calculation is unchanged. For fixed boundary mask and decoded bit, coefficient transfer now uses the assumed quadratic implication on $(x,Z)$.
- In [F, Section 7], add $Z$ to the boundary coordinates. Each new bit has empty interior support and uses one boundary degree. The coefficient space in (8) there still has total degree at most two in the enlarged boundary coordinates. The paths, invariant decomposition and deletion argument are unchanged.
- In [F, Section 9], the added coordinates are constant when the original datum is fixed in the sparse-input test. They are allowed in the uncompressed list of observations and its affine forms throughout the changes preserving the sum. The terms involving only slots still depend on at most two slots. The lifting argument therefore uses precisely the enlarged quadratic implication.

The extra functions are used only to justify transfer, never as new inputs to the final circuit. The list can be large. In particular its size is **not** included in the union bound of Section 6, which counts only actual circuit readouts. If one assumes only an abstract ordinary-slot transfer without the construction in [F], this enlarged transfer must be included as an additional hypothesis.

## 3. One hash on almost the whole public input

Write $\log_2$ for binary logarithms and $\ln$ for natural logarithms. Fix $\beta=1024K$. Choose $R$ a power of 16 between $n^C$ and $16 n^C$ for a sufficiently large fixed $C$. Set

$$
 q=\left\lfloor\frac{\beta n}{2K\log_2 R}\right\rfloor,\quad
 l=R^{5/4},\quad k=R^{3/2},\quad b_p=2Kq\log_2 R . \tag{3}
$$

Use one predicate with both values possible on each of $b_p$ separate reserved rows. Together they form the string $p$. For large $n$, $b_p\le\beta n<10n^2$. The remaining public rows supply $a$. On the formal cube $X$ one may set $p$ arbitrarily while keeping $a$ fixed. The same assertion for valid words would be false in general.

Choose a hash $H(a)$ with $b_p$ output bits as in Section 4.1 of the parallel note, using the following parameters. Encode $a$ injectively by six bits per row, each affine in the indicator encoding. Embed this string in a binary field of dimension $v=O(n^2)$ large enough for both input and output. Evaluate a polynomial of degree less than $k$ with independent uniform field coefficients, then project onto $b_p$ bits. Values on up to $k$ distinct inputs are mutually independent uniform strings by Vandermonde interpolation.

The hash must satisfy **two** bounds.

1. The number of ANDs is $O(n^4\sqrt k)$. With $h=\lceil\sqrt k\rceil$, build powers up to $h$, form coefficient blocks as linear combinations of those powers, and use Horner evaluation in the power $h$. Each field multiplication uses $O(v^2)$ binary products.
2. Every individual wire of this implementation has row degree $O(\log k)$. For clarity, in a binary field, $x\mapsto x^{2^j}$ is linear, so $x^s$ has binary degree at most the number of ones in the expansion of $s$. Each completed power, coefficient block and Horner accumulator is a polynomial in the field input of ordinary degree $O(k)$, hence has binary degree $O(\log k)$. An internal multiplication wire is a product of two coordinates of the completed operands, or a sum of such terms, and has the same order of degree. The field input is affine in the public indicators. These bounds concern the actual functions on $X$, even when the multiplication circuit is deep.

Split $t=H(a)+p$ into $q$ repetitions of $K$ addresses $t_{js}\in[R]^2$. Independently choose random tables $h_{js}:[R]^2\to\Lambda_s$ with independent uniform entries. Supply the original compiler with

$$
         v_{js}=h_{js}(t_{js}),\qquad
         \lambda_s=\sum_{j=1}^q v_{js}. \tag{4}
$$

Run the prefix only once. To read a table, decode the row and column separately with indicator trees. For each row and each output bit, multiply the row indicator by the appropriate affine combination of column indicators. Sum over rows. The products are exactly $[\operatorname{row}(t_{js})=b](v_{js})_h$ on actual data.

Each address bit has degree $O(\log n)$. The indicators fix $O(\log n)$ such bits. Each table output, selector and selected product therefore has row degree $O((\log n)^2)$. Here and below constants may depend on the fixed exponent $C$. Choose $g=O((\log n)^2)$ bounding these degrees and all hash wires. The XOR of any number of inactive outputs still has degree at most $g$.

## 4. Why a formal cube is needed

Before the final gate write an actual quadratic readout as

$$
 F=T+S,\qquad
 T=Q(W)+\sum_{\gamma\in\mathcal G}\gamma L_\gamma(W). \tag{5}
$$

Here $Q$ is quadratic and the $L_\gamma$ are affine. The list $\mathcal G$ consists of hash wires, row and column indicators and the formal selected products from Section 3. The pure generator part $S$ is a sum of products of at most two of these listed functions. Put all original raw bits in $W$, including the bits from the reserved rows. Each listed function is either a function of $a$ or a function of one addressed table and its supplied value. This separation is important for the cancellations.

There are at most $2^b$ choices of formal $T$, where

$$
 b=D_*^2+D_*|\mathcal G|,\qquad
 |\mathcal G|=O(n^4R^{3/4}+q K R(1+\log_2 M)).
$$

This list is fixed before sampling the table entries, for a fixed hash. For instance the table-dependent affine combination used as a multiplicand belongs to the fixed span of column indicators. We do not count the choices for $S$.

Fix a repetition $j$ and condition on all tables outside it. Write $t_j=\tau$ for its tuple of $K$ addresses, and $X_\tau,N_\tau,P_\tau$ for the corresponding cell of the formal cube and its two promise subsets. In this section the vector $v=(v_{j1},\ldots,v_{jK})$ is free and

$$
             \lambda=v+\delta(x),\qquad
             \delta_s(x)=\sum_{j'\ne j}v_{j's}(x).
$$

For a fixed $T,\tau,v$, let $T_{\tau,v}(x)$ denote the evaluation with those free values in the active repetition and the resulting $\lambda$. An active selected product uses the formal value of $v$ as in (5). This definition is independent of the active tables.

For fixed $\tau,v$, any candidate $S$ lies in $\mathcal R_{2g}$ on the cell. The indicator of $X_\tau$ has degree $O((\log n)^2)$ because it specifies $2K\log_2 R$ address bits. By (2), a function on $N_\tau$ having a representative in $\mathcal R_{2g}$ has a **unique restriction of that representative to $X_\tau$**. Only the function on the slice is unique. Its extensions outside the slice may differ.

Define $B_{\tau,v}$ on $X_\tau$ by that unique extension if $T_{\tau,v}|_{N_\tau}$ has such a representative. If no representative exists, mark the entry as missing and use zero as a placeholder. This definition can require exponential work. It is only an existence argument.

The following implication is central. If the actual $F$ is zero on $N$, then in every cell, at its **actual** tuple $v$, the entry is present and
$$
                      B_{\tau,v}(x)=S(x)\qquad(x\in X_\tau). \tag{6}
$$
Indeed $S$ itself is a low-degree representative on the negatives at that tuple. This proves (6) even at formal row assignments which no hidden word realizes. No low-degree assertion about $T$ or the solver is used.

## 5. Three ways an address can fail

Fix $j,T$ and the inactive tables as above. Call $\tau$ good if the following three properties hold.

1. All entries $B_{\tau,v}$ are present.
2. At every $x\in X_\tau$, the function $v\mapsto B_{\tau,v}(x)$ has zero mixed differences in every three distinct slots, for all pairs of values and all other fixed values.
3. For each pair of distinct slots the mixed difference in those slots is independent of $x\in X_\tau$, for any fixed values used in the difference and in the remaining slots.

Differences are binary sums over the two choices in each indicated slot. The third requirement addresses a potential gap. A function of two slots times a nonconstant raw coefficient would generally use three observed factors.

### 5.1. Good addresses protect their positives

Expand $B_{\tau,v}$ by differences from the all-zero slot tuple. Property 2 kills all interactions involving at least three slots. Property 3 makes the two-slot terms independent of $x$ on $X_\tau$. Thus on the cell,

$$
 B_{\tau,v}(x)=b_0(x)+\sum_s b_s(x,v_s)+
                         \sum_{s<t} b_{st}(v_s,v_t). \tag{7}
$$

For each fixed argument, the constant and unary coefficients have representatives in $\mathcal R_{2g}$, being sums of at most two of the original representatives. Each pair table is a sum of products of two unary slot indicators.

Refine the cell by fixing $\delta(x)$ to any specific value. The indicator of this refined cell has degree $O((\log n)^3)$, because the offset has $O(\log n)$ bits of degree at most $g$. On the refined cell $v$ and $\lambda$ differ by a fixed translation. Add as observed raw functions a basis of $\mathcal R_{2g}$. Every quadratic in these functions and the raw bits has row degree at most $4g$. Multiplication by the refined cell indicator still has degree below $D$ for large $n$. Therefore (2) gives the raw quadratic implication required in Section 2.2.

On this refined cell $T_{\tau,v}+B_{\tau,v}$ is a quadratic in the enlarged observation list with free $\lambda$. The generator factors in (5) are either unary expressions in a free slot or known raw functions of degree at most $g$. Formula (7) uses the enlarged list for the coefficients of the single-slot terms. Each pair table needs only two slot indicators. The expression vanishes for all negatives of the refined cell and all free slot values by construction of the representatives. The transfer in Section 2.2 makes it vanish on its positives as well.

At the actual table tuple, (6) now gives $F=0$ on every positive in the original good cell, whenever $F$ is sound globally. No decision procedure for the refinement or basis of raw functions is built into the circuit.

### 5.2. A bad address costs a trial of the active tables

Pair the $R^2$ addresses in each slot by any fixed partition into pairs. For each bad $\tau$ we exhibit an event of probability at least

$$
                          \eta=M^{-(K+3)}
$$

that prevents any $S$ from making $F$ sound. Its entries lie in the $K$ paired addresses of $\tau$ in the active repetition. All witnesses and representatives are selected before sampling the active tables.

**Missing entry.** Force the $K$ entries realizing the missing $v$. This contradicts (6).

**Nonzero triple difference.** Take a formal point $x\in X_\tau$ witnessing it. At each of the three chosen slots let the active address independently stay at its original value or move to its paired alternative. For the eight corners keep $a$ and all inactive predicate bits fixed. Set the reserved predicates in the active repetition to realize each change by $p_j=t_j+H_j(a)$. This is possible on $X$ independently in the corresponding separate rows. At the original corner keep the original formal point.

Sum the eight $B$ values, each evaluated at its corner and actual active entries. If $F$ is sound, (6) identifies this sum with that of $S$. The latter is zero since each term sees at most two active addresses and all inactive generator values stay fixed. On the other hand, viewed as a function of the $K+3$ distinct active table entries, the sum of the $B$ values is not identically zero. Take its mixed difference in the three entries at the original addresses. Only the original corner contributes, giving the chosen witness. Hence some prescription of those entries makes the sum one. If a placeholder is realized, soundness is already impossible.

**A pair difference varying with the raw point.** This case needs a different cancellation. Take two formal points $x,x'\in X_\tau$ where the same two-slot difference has different values. Make a four-corner address square at each point, changing the same two addresses to their same alternatives, and keeping each square's own background fixed. In particular $a$ need not be the same between the two squares.

For the sum of $S$ on one square, every term missing a varying slot cancels. A term seeing both varying slots must be a product of two active slot functions, since it has only two factors. It is independent of the background. The active addresses and table entries coincide at corresponding corners. Therefore the sums of $S$ on the two squares are equal and the combined sum is zero.

Take the combined sum of the eight $B$ values as a function of the $K+2$ distinct active entries. Its mixed difference in the two original entries equals the discrepancy between the chosen pair differences, namely one. Thus one prescription makes the combined sum one, contradicting (6) for every possible $S$. Again any realized placeholder already excludes soundness.

These arguments use formal points only **after** (6). In particular no claim is made that the addresses can be changed this way while retaining the other products of a valid hidden word.

## 6. A uniform choice of tables

For fixed $j,T$ and inactive tables, if there are $l$ bad tuples using disjoint address pairs in each slot, select one such collection. The corresponding events in Section 5.2 use disjoint entries and are independent. There is no union bound over the choices of collection. The conditional probability that some $S$ works for this $T$ in spite of the collection is at most $\exp(-\eta l)$.

Average over the inactive tables and take a union bound over $j,T$. The bound is
$$
                  q\,2^b\exp(-\eta l)<1 \tag{8}
$$
eventually. Indeed $R^{3/4}=\sqrt k$, $l=R^{5/4}$, and $q=O(n)$. Both $D_*$ and $M$ were bounded by fixed polynomials before choosing $C$. Taking $C$ sufficiently large absorbs every factor in $b+\log q$ by $\eta l$. The construction uses polynomially many ANDs, including its hash, its selector trees and its single copy of the compiler. This argument works for each fixed hash.

Fix successful tables. For every sound $F$ and each $j$, take a maximal collection of pairwise disjoint bad tuples for its expression $T$ in (5), using disjointness in every slot. There are fewer than $l$ tuples. Their pairs give lists $I_{js}\subseteq [R]^2$ of at most $2l$ addresses. Every bad tuple must meet these lists somewhere, or it could be added. Section 5.1 yields

$$
 F(x)=1,\ x\in P
    \quad\Longrightarrow\quad
      \forall j\le q\quad\exists s\le K\quad t_{js}(x)\in I_{js}. \tag{9}
$$

The lists may depend on $F$, the hash and all the tables. For one $j$ they control all backgrounds at once. The existential witnesses to badness were allowed to use arbitrary formal points in the cell.

## 7. A single hash rules out large exceptional sets

We now choose the hash, logically before choosing its successful tables. For any fixed family of lists satisfying the size bound, an independent uniform vector of addresses satisfies the right side of (9) with probability at most

$$
       \left(2Kl/R^2\right)^q\le 2^{-\beta n/(8K)}=2^{-128n}.
$$

Indeed $2K R^{-3/4}\le R^{-1/2}$ eventually and $q\ge\beta n/(4K\log_2 R)$. The logarithm of the number of families of lists is at most

$$
             O(qK l\log R)=O(nl)=o(nk).
$$

For any $k$ distinct positives the strings $a$ are distinct. Their hash values are independent uniform, and the addition of the fixed predicate strings $p$ preserves that law. For prescribed lists, the probability of at least $k/2$ hits among the $k$ points is therefore at most $2^k 2^{-64nk}$. Union over the lists and over at most $60^{nk}$ choices of the points. The resulting bound is less than one for large $n$. Fix a hash for which no such configuration exists, then use (8) to choose its tables.

If $k$ positives were lost during the prefix, the space of sound quadratic readouts at the end of that prefix would accept each of them with probability $1/2$ under a uniform random member. This follows by linearity of the evaluation functional and monotonicity of the readout spaces. Some one sound readout would accept at least $k/2$ of the points. Its lists from (9) contradict the choice of hash.

Consequently strictly fewer than $k=R^{3/2}$ positives have been lost before the designated last gate. The last gate gives the exact answer by the slot compiler. It loses every remaining positive. This proves (1) after increasing the fixed exponent to dominate both $k$ and the gate count.

To normalize, a product agreeing on negatives with an old affine form agrees with it on current survivors, since their difference is a previously available sound quadratic. Substitution cannot change the survivor set at that step or any later one. Already lost points cannot return. Delete such products until every remaining gate increases dimension on the negatives. The designated step has nonempty loss for large $n$ and survives normalization.

## 8. Cleanup and the precise obstruction

### 8.1. A second loss suffices

Suppose (1) holds. Let $E=P\setminus L$ be the list of at most $n^d$ remaining points. If it is nonempty, use $2\lceil\log_2(|E|+1)\rceil+1$ affine bits to separate them, possible by a union bound over collisions of a random affine map. Each slice has initial survival by (2), after multiplying any proposed distinguishing quadratic by the slice indicator.

In an occupied slice, compute equality to its one listed point and stop just before the first gate losing that point. A first loss exists since equality separates it from all negatives. Compute indicators of the occupied slices and localize the inputs and constant of each branch by its indicator. Run the prefixes with these localized values. Every wire in a branch vanishes off its slice. On the slice of a listed point all selector wires are constant and every other branch vanishes. Restricting a global sound readout therefore gives a local sound readout. The listed point survives.

With $a_j,b_j$ the two localized next factors in branch $j$, append
$$
                        \left(\sum_j a_j\right)\left(\sum_j b_j\right).
$$
A local sound detector lifts by replacing its constant by the selector and writing the part involving the new product as that product times a localized affine form. This uses idempotence of a bit. The lifted detector vanishes outside the branch. All listed points are lost at this one step, which persists under normalization. The size is polynomial. This is the cleanup construction from Section 6 of the parallel note.

Conversely, for either of two losses, $m+1$ sound readouts after its step suffice to cover that loss. Uniform independent choices miss each point with probability $2^{-(m+1)}$, so the union bound over at most $2^m$ positives applies. Hardwire successful choices and take their OR across the two traces. The resulting circuit has polynomial size. The same proof would work for polynomially many traces.

### 8.2. Exact quantifiers

Define
$$
                     e_r=\min_{L\in\mathcal L_r}|P\setminus L|.
$$

The result of Sections 1–8 is the conditional equivalence

$$
 \boxed{\begin{gathered}
 \text{No polynomial circuit family on the promise}\\
 \Longleftrightarrow\\
 \forall d\in\mathbb Z_{\ge1},\quad
 \text{infinitely often}\quad e_{n^d}>n^d .
 \end{gathered}} \tag{10}
$$

For the implication from right to left, a polynomial solver would give a single polynomial budget for the trace and a polynomial bound on all its exceptions. Increase $d$ to dominate both. For the other implication, if (10)'s right side fails, at all large sizes there is one loss with a polynomial list of exceptions. The readouts covering that loss plus equality tests for the list give an exact polynomial solver directly. This latter implication needs no slot compiler.

An equivalent lower-bound target on these hypotheses is to show that for every fixed polynomial budget, at infinitely many sizes **every pair** of single losses has a common missed point. In the notation of the parallel note this is $\Delta^{(2)}_{n^d}<1$ at those sizes. It is not enough to exhibit separate missed points for the two losses. No argument here proves that one loss suffices for exact coverage.

On the balanced problem the earlier sufficient bound was $|P|2^{-n/\log_2 n}$ missed points. The new single-loss condition asks for strictly more than $n^d$ missed points at budget $n^d$. A point missed by a particular loss can have been eliminated earlier. Thus one may prove a lower bound either by finding points that survive the step or by proving that enough have disappeared before it.

There is also a gate-by-gate test with no minimax. Let $a_j$ be the total number of positives eliminated in a given trace through step $j$, with $a_0=0$ on this host. Then
$$
                      |P\setminus L_j|=a_{j-1}+|P|-a_j . \tag{11}
$$
For an integer $r$ with $|P|>2r$, in each trace of length at most $r$ only its **first** step with $a_j\ge |P|-r$ can possibly have at most $r$ exceptions. If no such step occurs there is nothing to test. After that step the earlier eliminations alone exceed $r$. At the first such step one needs the sum in (11) to exceed $r$. In particular a sufficient obstruction would be a mandatory visit to the interval $r<a_j<|P|-r$ before the first crossing. This stronger sufficient condition has not been proved.

The completion language with a prescribed pin is in NP by verification of a proposed hidden word. On a host sequence with identifiable labels, polynomial circuits for this language would solve the pinned bit after the host is fixed. Proving the right side of (10) would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and hence $\mathrm P\ne\mathrm{NP}$. No such proof is claimed.

## 9. Review of the row-degree input

This section records why the specific closure argument in the parallel note is useful. Fix a partition of the positions into 60-element blocks. In the block containing the pin fix one permutation with the desired negative letter there. Allow independent permutations of the group alphabet in all other blocks. For a set $J$ of rows let $U(J)$ be the blocks touched outside the pin block.

For $r_0=\lfloor a_0\sqrt n\rfloor$ and small positive $a_0,c'$, the two bounds in (14) of the parallel note are

$$
 \begin{aligned}
 |U(J)|&>6|J| &&(1\le |J|\le r_0),\\
 |U(J)|&>6|J|+9D &&(r_0/3\le |J|\le r_0).
 \end{aligned} \tag{12}
$$

For $v$ given rows, each slot hits an already seen block or the pin block with conditional probability at most $C v/n$. Counting patterns and choices of row names gives $(C'v^2/n)^v$ for defect at least $3v$. Make its base at most $1/4$. The second range costs at most an additional $n^{9D}$, absorbed by choosing $c'$ small. This is simultaneous over all supports.

For $|A|\le D$ take the largest maximizer $C(A)$, ordered by inclusion, of $6|J|-|U(J)\setminus U(A)|$ for $|J|\le r_0$. Every maximizer has size below $r_0/3$ by the second bound. The union of two maximizers is admissible and is again a maximizer by supermodularity. In particular $C(\varnothing)=\varnothing$ and $A\subseteq C(A)$. For $K'=C(A)$ one has

- $U(B')\subseteq U(K')$ and $|B'|\le D$ imply $C(B')\subseteq K'$. Adding the difference to $K'$ costs no more new blocks than adding it to $K'\cap C(B')$ in the maximization for $B'$, where the gain is nonnegative.
- A nonempty $J$ disjoint from $K'$ with admissible union adds strictly more than $6|J|$ new blocks, by maximality. Thus a row with at least three positions in $U(K')$ belongs to $K'$ whenever a single row can be added. In the same range more than $3|J|$ new blocks occur just once, by counting the $9|J|$ slots.

For a nonzero polynomial in anchored row tables choose a maximal closure appearing among its nonzero supports. Start with all supports of that closure and an empty chosen set $I$. If $C(I)$ is still smaller, take the union of the surviving supports outside $C(I)$. It is nonempty by the first property and small enough by containment in the chosen closure. Some row there has at least three private new blocks by the second property. Pick three, add the row to $I$, and retain only supports containing it. The closure strictly increases, and at least one support remains. Stop when $C(I)$ is the chosen closure.

A support discarded during this procedure misses an entire chosen difference block. Any support from a different closure touching every chosen block would have all of $I$ in its closure by the three-position rule. Its closure would then contain the chosen maximal closure, forcing equality. Consequently the simultaneous differences in the chosen blocks isolate exactly the surviving family.

In that family, expand in the nontrivial indicators of the rows of $I$. Some coefficient is a nonzero function of the other remaining rows. Their values can be prescribed by repeatedly peeling a row with a block hit once, then solving in reverse, using bijectivity of a product in a single position. None of those rows touches a chosen difference block. Each row of $I$ has its own three independent difference blocks. The corresponding differences span all 59 coordinates over $\mathbb F_2$ because the augmentation ideal $I_{\mathrm{aug}}$ has $I_{\mathrm{aug}}^3=I_{\mathrm{aug}}$ by perfection of $A_5$. Fixed intervening group elements preserve this spanning property. The nonzero coefficient tensor thus has a nonzero evaluation on a product of differences. Some balanced negative has nonzero polynomial value. This is the argument for (2).

The proof uses row-degree immunity only for the hash, indicators, offsets and low-degree representatives. The true functions $W(x,\lambda)$ and $T_{\tau,v}$ can have arbitrarily large row degree. Substituting them directly in (2) would be invalid.

## 10. A direct lower bound for traces of arbitrary length

This part attacks the complement of the loss directly. It does not use [F] or the two-loss construction. It extends the low-degree case of Section 8.5 of the parallel note by allowing a subspace of completely arbitrary extra functions on the negatives, and by requiring a description on just one region.

Use the quantitative version of (2) in the parallel note, equation (16). With $\mu_u$ uniform on balanced words of pin $u$, define
$$
          \sigma(d)=\tfrac12(60!)^{-9d}.
$$
Every nonzero member of $\mathcal R_d$ for $d\le D$ takes value one with probability at least $\sigma(d)$ under every $\mu_u$. Indeed the good-partition event in Section 9 holds for at least half the partitions on a typical host, by averaging and Markov. On each good partition choose the pin block permutation with the given pinned letter, then use independent uniform permutations on the other blocks. The polynomial is nonzero and has block degree at most $9d$. A maximum-support nonzero coefficient in the product basis survives arbitrary fixing of the other blocks, giving the factor $(60!)^{-9d}$. Averaging over partitions and permutations gives the stated balanced law.

**Local rank test.** Let a trace have any length and consider its step $j$. Write $V=V_{j-1}$ for its span immediately before the step. Choose any nonzero raw selector $\chi\in\mathcal R_s$ on $X$, any nonidentity pin $u$, and any $b\ge1$. Let $G$ be a subset of the balanced negatives with pin $u$ and $\chi=1$. Suppose
$$
 \begin{aligned}
 k&=\dim\big((V|_G+\mathcal R_b|_G)/(\mathcal R_b|_G)\big),\\
 d&=s+(k+3)b\le D,\qquad
 \mu_u\big(\{\chi=1\}\setminus G\big)<\sigma(d).
 \end{aligned} \tag{13}
$$

Then **no positive with $\chi=1$ is lost at or before step $j$**. In particular
$$
      \boxed{\quad \mu_e(P\setminus L_j)\ \ge\ \sigma(s)
                            \ >\ 2^{-n/\log_2 n}\quad} \tag{14}
$$
for all sufficiently large $n$. The comparison is uniform for $s\le D$. When $G$ is the entire negative slice there is no approximation requirement. Otherwise the allowed error is measured under the original pinned law and can be very small.

**Proof.** Traverse the old products in chronological order. Retain one whenever its restriction to $G$ is independent of the earlier retained restrictions modulo $\mathcal R_b|_G$. Exactly $k$ products are retained, since raw inputs already belong to $\mathcal R_b$. Every other old output on $G$ has a representation by a raw degree-$b$ polynomial plus a binary linear combination of earlier retained outputs. These representations are chosen once. The $k$ extra directions may originally have been arbitrary functions, with no supplied circuit or ordering.

Build a model of the prefix on $X$. For each retained gate, use its actual product rule on the previous modeled values. For each skipped gate, use the chosen representation. The model agrees with the trace on $G$ by induction. With $h$ retained products built, let $U_h$ be their span together with $\mathcal R_b$. Every modeled value is in $U_h$. Boolean idempotence gives
$$
                      U_h^a\subseteq\mathcal R_{(h+a)b}.
$$
Indeed, remove the latest retained product from a monomial using it at most once. This replaces one factor by two factors of the preceding span, and iteration proves the claim.

For a skipped gate, its modeled output plus the product of its two modeled factors belongs to $U_h^2$. The discrepancy vanishes on $G$. Multiplying by $\chi$ yields a polynomial of degree at most $s+(k+2)b\le d$, with probability of value one under $\mu_u$ strictly below $\sigma(d)$. It is therefore identically zero on $X$. This validates every skipped gate on the whole formal region $\chi=1$, including the positives. Retained gates obey their rules by construction.

Append the actual gate at step $j$ to the model. Any post-step quadratic readout now lies, after modeling, in $U_{k+1}^2\subseteq\mathcal R_{(k+3)b}$. For a sound readout its product with $\chi$ vanishes on $G$ and the same probability argument makes that product identically zero. Agreement of the model on the region proves survival there. Earlier readout spaces are nested, so earlier losses are excluded as well. Finally $\mu_e(\chi=1)\ge\sigma(s)$ and $D=o(n/\log n)$, proving (14).

**What an almost complete loss would require.** Fix the entire negative slice for $G$. If a step misses less than $2^{-n/\log_2 n}$ of the uniform balanced positives, then for every nonzero selector of degree $s\le D$, every nonidentity $u$ and every $b\ge1$ it must satisfy
$$
 \dim\big((V|_G+\mathcal R_b|_G)/(\mathcal R_b|_G)\big)
                   >\frac{D-s}{b}-3 .
$$
The approximate variant follows by contraposition of (13) with the stated error budget. For instance, on every cell fixed by at most $\lfloor D/4\rfloor$ affine tests that is nonempty on the formal cube, taking $b=\lfloor\sqrt D\rfloor$ requires order $\sqrt D$ independent directions beyond raw degree $b$.

The restriction has real force only for prefixes admitting the indicated compression. A general polynomial circuit can have more than that many independent directions. There is no proof here that such a region must exist for every trace, and (14) cannot be asserted without (13).

### 10.1. A control on the local rank test

There is a concrete limit to this method. A polynomial prefix with **no** losses can already have very large rank in (13) on every full negative slice simultaneously.

Take $h=\lfloor D/3\rfloor+1$ and partition the public row names into $p=\lfloor100n^2/h\rfloor$ disjoint groups of $h$ rows, ignoring the remainder. In each group compute the successive prefix products of one fixed nonidentity indicator per row. This costs $p(h-1)$ ANDs. All quadratics of this prefix have row degree at most $2h\le D$ for large $n$. Thus (2) gives no loss, and distinct produced monomials are independent modulo earlier ones and raw affine functions on the negatives. The prefix is normalized.

For any nonzero $\chi$ of degree at most $s$ and any $b\ge1$ with $s+3b\le D$, choose a maximum-support monomial of $\chi$, of support $A$. At least $p-s$ groups avoid $A$. From each such group take its monomial of length $b+1\le h$. These monomials are independent modulo $\mathcal R_b$ on the full slice of pin $u\ne e$ with $\chi=1$.

Indeed take a nonempty sum of the chosen monomials, add any $Q\in\mathcal R_b$, and multiply by $\chi$. The product has degree at most $s+b+1\le D$. For a selected group, the term on the union of $A$ and that group's prefix, with the specified indicator labels, has coefficient one. Another selected prefix lives in a disjoint group avoiding $A$, so cannot produce that support. A lower-degree term cannot contribute at the required degree $|A|+b+1$. Thus the product is nonzero on $X$ and, by (2) for the prescribed nonidentity pin, on the corresponding negatives. This proves independence.

The rank is at least $p-s$, much larger than $D$. Even the approximate version cannot evade this independence by deleting a set smaller than the applicable minimum-support bound. This example rules out any unconditional assertion that *every* polynomial prefix admits the compression in (13). It does not construct a large loss. A proof using this test would have to select relevant parts of the computation or exploit a consequence of the loss itself.

## 11. Finite checks and review priorities

Run `python3 -B checks/check_two_losses.py` without optimization. The [companion program](checks/check_two_losses.py) uses the standard library.

**Why the two-square test matters.** With a background bit $z$, three binary addresses and three binary table outputs, the function $zv_1v_2$ passes all the triple-address tests. It fails the two-square test when both of the first two tables change value across their address pair. A comparison that ignored the background of a two-slot coefficient would miss this case.

The finite calculation considers all 128 inputs $(z,t,v)$ of that model. It uses binary linear algebra to test whole spaces of functions, including arbitrary values at all address corners.

| Component | Check |
| --- | --- |
| Address cancellation | The triple-address rows have rank 54. Adding the two-square rows raises rank to 81. The kernel has dimension 47, exactly the span of pair functions of the background and the three addressed slots. |
| Formal extension | In a 13-bit example with eight address cells, the degree-three evaluation rank equals 292 on each full cell and on its negative subset. |
| Hash degree | For 2,048 field evaluations, the blocked evaluation agrees with direct Horner evaluation and all completed powers, blocks and accumulators have binary degree at most four for degree below 16. |
| Local rank condition | 123 small post-gate moment comparisons satisfy the predicted survival test. |
| High-rank control | A nine-bit prefix loses no positive. The lower bound on its quotient rank holds on 2,046 affine selector and degree pairs. |

The most sensitive steps for independent review are the extra raw coordinates in Section 2.2, the transfer to unrealized public inputs in (6), and the background-dependent pair coefficient in Section 5.2. The tests do not establish the asymptotic statements, validate [F]'s cohomological argument or prove the right side of (10).


[One exact loss](one-exact-loss.md) develops a conditional alternative to the cleanup step. [Two finite lists](finite-lists.md) studies survival at the end of a trace without assuming the slot compiler.
