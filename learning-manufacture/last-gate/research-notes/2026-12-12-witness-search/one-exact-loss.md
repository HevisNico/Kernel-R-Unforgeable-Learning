# Kernel R · One exact loss on the original inputs

*Conditional proof for review · 12 December 2026*

## 1. Statement and scope

Given a polynomial solver and two structural inputs, [Two losses](two-losses.md) [T] obtains one loss missing at most polynomially many positives, followed by a second loss. We propose to eliminate the second loss by changing how the compiler receives its 28 auxiliary slots.

**Proposition.** Under hypotheses A and S of §2, if a polynomial circuit computes the pivot bit, there is a normalized polynomial trace on the public inputs alone with a final gate satisfying

$$
             H(V_{\text{before}})=P,\qquad
             H(V_{\text{after}})=\varnothing,\qquad
             f\in V_{\text{after}}^2.                       \tag{1}
$$

All wires computing addresses, tables and decoding are visible. We need only the ability to vary addresses from different repetitions separately **on the formal public cube**. This requires no statistical independence on valid hidden words. Distinct public row names suffice even when the nine-tuples of positions overlap.

Section 8 gives the conditional equivalence

$$
 \boxed{\quad
   \Pi(f)\notin n^{O(1)}
   \quad\Longleftrightarrow\quad
   \forall d\ge1\ \text{integer},\ \exists^\infty n,\quad e_{n^d}\ge1 .
 \quad}                                                     \tag{2}
$$

Here $e_r=\min_{L\in\mathcal L_r}|P\setminus L|$ as in [T], whose target was $e_{n^d}>n^d$. In (2), **one missed point per loss** suffices. The point may depend on the trace and gate. Existence of this point for the pivot is open, as is the proposed separation.

Section 5 varies a logical slot while preserving the binary averages of the wires supplying its bits. Section 6 uses agreement of the resulting identities on intersections of two repetitions. Both operations take place in the proof and add no circuit wires.

## 2. Model and two hypotheses

Let $X=A_5^{100n^2}$ be the cube of formal row values, with the 59 nonidentity indicators per row. The disjoint sets $P,N\subset X$ consist of public inputs of valid words according to whether the pivot letter is the identity or differs from it. The argument applies to the balanced or the eligible promise. All function spaces and sums of binary values are over $\mathbb F_2$.

Starting at $V_0=\operatorname{span}(1,x)$, a gate adjoins $ab$ for $a,b\in V$. A readout belongs to $V^2=\operatorname{span}\{ab:a,b\in V\}$. It is sound if it vanishes on $N$. The survivors $H(V)$ are the positives on which every sound readout vanishes. The loss of a gate is the set difference between survivors before and after it. The cost $\Pi$ is the least number of gates giving an exact readout.

**A. Transfer by row degree.** Let $\mathcal R_d$ consist of functions of row degree at most $d$ on $X$ in the tensor basis of indicators. A product of functions of degrees $d_1,d_2$ has degree at most $d_1+d_2$. Assume

$$
     Q\in\mathcal R_D,\ Q|_N=0\quad\Longrightarrow\quad Q|_X=0,
     \qquad D/(\log n)^2\longrightarrow\infty .           \tag{3}
$$

The proposed Theorem B in [C, §8](constant-cover.md) gives more. We need only this qualitative version. In particular, in a region with an indicator of degree $a$, a degree-$d$ identity on its negatives holds throughout the region if $a+d\le D$.

**S. Compiler with extra observations.** We assume the version in [T, §2.2](two-losses.md) of the construction attributed to [F, §§1–9]. A polynomial solver gives a fixed polynomial prefix with $K=28$ independent slots $\lambda_s\in\Lambda_s=\mathbb F_2^{m_s}$ of cardinality at most $M=\operatorname{poly}(n)$, $M\ge2$. The list $W(x,\lambda)$ contains the constant, inputs, prefix wires and a basis for unary functions of each slot. One further gate yields an exact readout for every assignment of the slots. Require the following transfer for this same prefix.

On any restriction $P',N'$ of the promise and for any extra list $Z(x)$, suppose every quadratic in $(1,x,Z)$ vanishing on $N'$ vanishes on $P'$. Then every quadratic in $(W,Z)$ vanishing on $N'\times\prod_s\Lambda_s$ must vanish on $P'\times\prod_s\Lambda_s$.

The prefix is chosen before the tables and stays fixed as $Z$ changes. Section 7 keeps certain positives while removing negatives. This is a common restriction by $P'\cup N'$ because the two classes are disjoint. Stability under extra $Z$ is a substantive hypothesis. Transfer for $W$ alone does not imply it formally, as the [16-point example](proofs/two-losses.md) shows. The cohomology and coordinate arguments attributed to [F] remain unverified here.

**Follow-up.** [Nine slots and one exact loss](nine-slots-and-one-exact-loss.md) proposes an independent construction for S, including the extra observations and the order of choices. Nineteen unused slots extend its nine-slot statement to the 28-slot interface. See also the [six-slot variant](six-pulse-slots.md).

## 3. Generating the slots

### 3.1. A map with affinely spanning fibers

Temporarily replace $\lambda_s$ by $z_s\in E_s=\mathbb F_2^{4m_s}$. Decode each four-bit group by

$$
                 \phi(a,b,c,d)=ab+cd.
$$

Write $\Phi_s:E_s\to\Lambda_s$ for the complete decoder and $\Phi$ for the product of these maps. Each fiber of $\phi$ affinely spans $\mathbb F_2^4$. The zero fiber contains zero and the four basis vectors. The one fiber contains five affinely independent points

$$
             1100,\quad 1110,\quad 1101,\quad 0011,\quad 1011
$$

Taking products shows that each fiber of $\Phi_s$ affinely spans $E_s$.

For a reference point $z_s^0$ and target $\lambda_s$, choose a binary combination of fiber points with coefficients $\rho_s(z_s)$ satisfying

$$
 \sum_{z_s}\rho_s(z_s)=1,\qquad
 \sum_{z_s}\rho_s(z_s) z_s=z_s^0 .                         \tag{4}
$$

When $\lambda_s=\Phi_s(z_s^0)$ use the unit mass at the reference. This choice depends only on $z_s^0,\lambda_s$. For reference $z^0$ and target $\lambda$, put

$$
 \mathcal A_\lambda U=\sum_z\left(\prod_s \rho_s(z_s)\right)U(z).
$$

This sum modulo two preserves constants, factors products across distinct slots and sends each coordinate of $z$ to that of $z^0$. On its support $\Phi(z)=\lambda$. For $\lambda^0=\Phi(z^0)$ it evaluates at $z^0$.

### 3.2. Tables and visible signals

Set $q=\lceil(\log_2 n)^3\rceil$ and take a power of 16 with $n^C\le R<16n^C$, for a sufficiently large constant $C$. Each repetition $j$ uses $K$ addresses $t_{js}\in[R]^2$. Each address bit is a nonconstant predicate on a different public row. This uses $2qK\log_2 R=O((\log n)^4)$ rows in total, disjoint **as row names**. On $X$ we can prescribe any combination of addresses without changing other rows.

Choose tables $h_{js}:[R]^2\to E_s$ with independent uniform entries. Their actual values give

$$
 v_{js}=h_{js}(t_{js}),\qquad z_s(x)=\sum_{j=1}^q v_{js},\qquad
 \lambda_s(x)=\Phi_s(z_s(x)).
$$

The compiler prefix runs only once. Both products per decoded bit are unary functions of $z_s$. To bound what a readout can see, adjoin to $W(x,\Phi(z))$ a **basis** of unary functions for each $z_s$, one indicator per symbol. Their span allows all unary functions. The enlarged list $\bar W(x,z)$ has polynomial length $D_*$ independent of $C$, since $|E_s|\le M^4$.

For the tables, compute row and column indicators by binary trees. For each row $b$ and bit $h$, multiply its indicator by the sum of the desired column indicators. This gives

$$
       [\operatorname{row}(t_{js})=b]\,(v_{js})_h .
                                                               \tag{5}
$$

Intermediate tree products are sums of indicators. Thus the entire generator before decoding lies in the span of a list $\mathcal G$ of indicators and products (5) of size $O(qKR(1+\log M))$. An operand sum may depend on the tables, but the formal expressions (5) refer only to the address and supplied value. With tables fixed, each $\gamma\in\mathcal G$ is a function on $X$ of row degree at most $g=2\log_2 R$.

Readouts before the last gate have the form

$$
 F=T+S_0,\qquad
 T=Q(\bar W)+\sum_{\gamma\in\mathcal G}\gamma L_\gamma(\bar W).
                                                               \tag{6}
$$

The $L_\gamma$ are affine, $Q$ is quadratic and $S_0$ is a sum of products of at most two functions of $\mathcal G$. The public inputs remain in $\bar W$. A quadratic readout cannot multiply two generators and then multiply the result by a compiler wire.

## 4. Good addresses for a sound readout

We adapt [T, §§4–6](two-losses.md) to slots $E_s$. Section 5 needs the full structure of good addresses, including the paired-square test.

### 4.1. Representatives on the formal cube

Fix a repetition $j$, the tables outside $j$ and a formal expression $T$ in (6). At fixed $t_j=\tau$ let the $K$ active values $v_s$ vary freely. The other tables supply an offset $\delta_j(x)$ so that $z=v+\delta_j(x)$ in $\bar W$. Active products (5) use $v$. Denote this expression on the cell $X_{j,\tau}$ by $T_{j,\tau,v}$.

If its restriction to the negatives in the cell has a representative of degree at most $2g$, write $B_{j,\tau,v}$ for the restriction of that representative to the formal cell. It is unique by (3), since the indicator of the cell has degree at most $a=Kg$. Otherwise the entry is absent, with value zero by convention. Everything here is defined before drawing the active tables.

If the actual readout $F$ is sound, then for every $\tau$ and the actual active values $v^*(\tau)$ the entry exists and

$$
           B_{j,\tau,v^*(\tau)}=S_0\quad\text{on }X_{j,\tau}.
                                                               \tag{7}
$$

Indeed $S_0$ itself represents the expression on negatives. Only after this step do we vary addresses at points that may have no hidden preimage.

Call $\tau$ good if all entries exist and on its cell

$$
 B_{j,\tau,v}(x)=b_0(x)+\sum_s b_s(x,v_s)+
                             \sum_{s<t} b_{st}(v_s,v_t).       \tag{8}
$$

For fixed arguments the constant and unary coefficients are restrictions of functions of degree at most $2g$. The two-slot coefficients are independent of $x$ within the cell. Expanding in differences from zero gives an equivalent test once all entries exist. Mixed differences in three distinct slots must vanish, and every two-slot difference must be independent of the background $x$.

### 4.2. Ruling out too many bad configurations

Pair the $R^2$ addresses of each slot arbitrarily. A bad tuple yields an event of probability at least $\eta=(M^4)^{-(K+3)}$ that prevents any choice of $S_0$ from making $F$ sound. It involves only the address pairs of that tuple.

- For an absent entry, prescribe its $K$ values. This contradicts (7).
- For a nonzero triple difference, form a cube of eight tuples by switching the three addresses to their partners. Keep the witness at the original corner and change only the relevant reserved rows consistently across the cube. The sum of $S_0$ vanishes because each term misses a varying address. The sum of the $B$ entries is a nonzero function of the $K+3$ table entries. Its mixed difference in the three entries at the original addresses retains only the original corner and gives the witness. Some prescription therefore contradicts (7).
- If a two-slot difference varies with $x$, take the two witness points in the same cell. Form the same four-address square at each. In each sum of $S_0$ only products of two active functions of the two varying addresses can remain. They are identical across the two sums and cancel. Differencing the sum of the eight $B$ entries in the two original entries gives the disagreement between witnesses. Prescribing $K+2$ entries suffices. Realizing any absent entry already contradicts (7).

There are at most $2^b$ formal choices of $T$, where $b=D_*^2+D_*|\mathcal G|$. The $S_0$ terms are excluded from this count. For each $j,T$ and fixing of inactive tables, if $\ell=R^{5/4}$ bad tuples with disjoint pairs in every slot exist, choose such a collection **before** exposing the active tables. The exclusion events are independent across this collection. Averaging over inactive tables and taking a union bound over $j,T$ gives failure probability at most

$$
                         q\,2^b e^{-\eta\ell}=o(1).
$$

Indeed $D_*,M$ are bounded by polynomials fixed before choosing $C$, and $|\mathcal G|=O(qKR(1+\log M))$. We may also require each $h_{js}$ to be surjective. A union bound gives probability at most $qK M^4\exp(-R^2/M^4)=o(1)$ of missing any value. Fix tables with both properties.

Now fix a sound readout and its representation. In each repetition a maximal collection of bad tuples with disjoint pairs contains fewer than $\ell$ elements. The pairs used give lists $I_{js}$ of size at most $2\ell$ for which the region

$$
           Y_j=\{x\in X:\ \forall s,\ t_{js}(x)\notin I_{js}\}
                                                               \tag{9}
$$

is entirely good for $j$. Each $Y_j$ is nonempty, depends only on the rows of repetition $j$ and has an indicator of degree at most $a$. The lists may depend on the readout. Write $Y=\bigcup_jY_j$. We will not need to count points of $P\setminus Y$ or $N\setminus Y$.

## 5. One expression valid in every repetition

Fix a reference $z^0$ and the region $C_0=\{x:z(x)=z^0\}$. Its indicator has degree at most $e=g\sum_s4m_s=O((\log n)^2)$. The target $\lambda$ varies freely. On all of $X$ define

$$
 T^\sharp(x,\lambda)=
  \mathcal A_\lambda Q(\bar W(x,z))+
  \sum_{\gamma\in\mathcal G}\gamma(x)\,
              \mathcal A_\lambda L_\gamma(\bar W(x,z)).        \tag{10}
$$

Here the $\gamma(x)$ take their actual values with tables fixed. This expression singles out no repetition. It is quadratic in $W(x,\lambda)$ and the $\gamma(x)$. Indeed the wires of $W$ are constant on the fiber of $\Phi$ for fixed $\lambda$. A unary function of $z_s$ gives a function of $\lambda_s$ alone. The product of two such functions remains unary within one slot or factors across distinct slots. Unary functions of $\lambda_s$ are available in the span of $W$.

Fix $j$ and a good tuple $\tau$ from (9). On $C_0\cap X_{j,\tau}$ the inactive offset is constant. To obtain a free code $z$ take

$$
                        v=v^*(\tau)+z+z^0 .
$$

The term $Q$ now agrees with that in (10) before applying $\mathcal A_\lambda$. The only changes to coefficients of the $L_\gamma$ come from active products (5). Their difference from the actual value is

$$
       [\operatorname{row}(\tau_s)=b]\,(z_{s,h}+z^0_{s,h}).
$$

Applying $\mathcal A_\lambda$ to this difference times $L_\gamma(\bar W)$ kills the terms in $W$ and constants by (4). Unary functions of a different slot contribute zero by factorization. Only terms of the following form remain

$$
 [\operatorname{row}(\tau_s)=b]\,
      \mathcal A_\lambda\big[(z_{s,h}+z^0_{s,h})\,u(z_s)\big],
$$

For fixed $\tau,z^0$ they depend only on $\lambda_s$. Write $U_{j,\tau}(\lambda)$ for their sum. This correction vanishes at $\lambda^0$. It is essential because a product with a decoder wire from the same slot need not have zero binary average.

For negatives in $C_0\cap X_{j,\tau}$ the definition of each present entry therefore gives

$$
 T^\sharp(x,\lambda)
   =\mathcal A_\lambda\big[B_{j,\tau,v^*(\tau)+z+z^0}(x)\big]
       + U_{j,\tau}(\lambda)
   =:P_{j,\tau}(x,\lambda) .                                \tag{11}
$$

By (8), for fixed $\lambda$ choose a representative of $P_{j,\tau}$ of degree at most $2g$. We can retain a constant term, unary terms with raw coefficients and two-slot terms independent of $x$. Choose representatives of the coefficients in (8), then apply the binary combination and unary correction. These choices remain purely mathematical.

The advantage of (11) is that its left side is **the same** for every $j$. A plain XOR of undecoded slots would lack (4) for a target other than the reference. Active factors could then leave mixed terms involving compiler wires that depend on $j$.

## 6. Gluing on the formal cube

### 6.1. A lemma for disjoint blocks of rows

Take $q$ disjoint row blocks. Each nonempty $Y_j$ depends only on block $j$. Let $R_j$ replace this entire block by a fixed assignment in $Y_j$. These operations commute. For $I\subseteq[q]$ write $R_I$ for their composition, with $R_\varnothing$ the identity. For every row polynomial $A$ of degree strictly below $q$,

$$
                        \sum_{I\subseteq[q]} A(R_Ix)=0.      \tag{12}
$$

Each monomial misses a block, giving pairwise cancellation. In particular such a polynomial vanishing on $Y$ vanishes everywhere, since all nonempty terms of (12) then vanish.

Suppose polynomials $A_j$ of degree at most $d<q$ agree on $Y_j\cap Y_k$. A polynomial $A$ of degree at most $d$ extends them on their union. For each $I\ne\varnothing$ choose $i(I)\in I$ and put

$$
                   A(x)=\sum_{\varnothing\ne I\subseteq[q]}
                               A_{i(I)}(R_Ix).                \tag{13}
$$

Replacing rows by constants cannot raise degree. If $x\in Y_k$, then $R_Ix\in Y_k$ whether or not $k$ is replaced. Thus each term equals $A_k(R_Ix)$ and (12) gives $A(x)=A_k(x)$. The number of terms may be large. Formula (13) costs no gates.

### 6.2. Preserving quadratic dependence on the slots

For each target $\lambda$ put

$$
 A_j(x,\lambda)=[C_0](x)
    \sum_{\tau\text{ admitted by }(9)}
       [t_j(x)=\tau]\,P_{j,\tau}(x,\lambda).
$$

The row degree is at most $d_0=e+a+2g=O((\log n)^2)$. On the negatives of $Y_j\cap Y_k$, the expressions $A_j,A_k$ agree on $C_0$ by (11) and both vanish outside $C_0$. Multiplying their difference by $[Y_j][Y_k]$ gives degree at most $d_0+2a\le D$. By (3) they agree on the entire formal intersection. Since $d_0<q$ for large $n$, (13) gives $A(x,\lambda)$ of degree at most $d_0$ for every $\lambda$, equal to $T^\sharp$ on $N\cap C_0\cap Y$.

We still need to ensure that two-slot coefficients require no third observed factor. Take differences anchored at $\lambda^0$. For fixed values of distinct slots $s,t$, the two-slot difference of $P_{j,\tau}$ is constant on its cell by (11). This constant is the same for all admitted tuples in all repetitions.

Indeed prescribe two admitted tuples in distinct repetitions. On $X$ they can be realized together with $z(x)=z^0$. Fix all other addresses arbitrarily except those of a third repetition. Surjectivity of its $K$ tables lets us adjust the $K$ sums separately to the desired values. At this point of $C_0\cap Y_j\cap Y_k$, agreement of $A_j,A_k$ for all targets forces equality of the differences. Compare two tuples of the same repetition via another one. Denote the common terms by $c_{st}(\lambda_s,\lambda_t)$. They vanish if either argument takes its reference value.

For the target $\lambda^{(s)}$ changing only slot $s$ of $\lambda^0$ to $\lambda_s$, put

$$
 B_s(x,\lambda_s)=A(x,\lambda^{(s)})+A(x,\lambda^0).
$$

Define the final representative

$$
 P^\sharp(x,\lambda)=S_0(x)+
          \sum_s B_s(x,\lambda_s)+\sum_{s<t}c_{st}(\lambda_s,\lambda_t).
                                                               \tag{14}
$$

On $N\cap C_0\cap Y$ this equals $T^\sharp$ at every target. Indeed on every good cell the decomposition in (11) has no interactions above order two. Its first and second order coefficients are exactly those in (14) and its reference value is $S_0$ by soundness of $F$ and (4). On **all** of $X$, including outside $Y$, we have $P^\sharp(x,\lambda^0)=S_0(x)$ by definition. This choice of constant term avoids any assumption about unknown values outside the good regions.

## 7. Transfer to exceptional positives

Consider the restricted sets

$$
                 N'=N\cap C_0\cap Y,\qquad P'=P\cap C_0 .
$$

The second keeps all reference positives, even those outside every $Y_j$. For $Z(x)$ use the actual generators $\gamma(x)$, $S_0(x)$ and the $B_s(x,\alpha)$ for every slot and every value $\alpha$. Their degrees are at most $d_0$.

Let $Q_1$ be a quadratic in $(1,x,Z)$ vanishing on $N'$. For each $j$ the polynomial

$$
                          [C_0][Y_j]Q_1
$$

vanishes on $N$. Its degree is at most $e+a+2d_0=O((\log n)^2)\le D$, so (3) makes it zero on $X$. Hence $[C_0]Q_1$ vanishes on $Y$. Its degree is at most $e+2d_0<q$. Identity (12) makes it zero on all of $X$. This establishes the raw transfer from $N'$ to $P'$ required by S. If $C_0$ meets $P$, the same argument with the constant one rules out empty $N'$.

By (10) and (14), $T^\sharp+P^\sharp$ is quadratic in $(W,Z)$. Each term $B_s(x,\lambda_s)$ expands into coefficients $B_s(x,\alpha)$ times indicators of $\lambda_s=\alpha$. Each table $c_{st}$ uses two slot indicators. The mixed terms $\gamma L_\gamma$ also use at most two factors. The sum vanishes for all $x\in N'$ and all free targets. Hypothesis S gives vanishing for all $x\in P'$ and all targets.

Evaluate at $\lambda^0$. On $P'$, (4) gives the actual value $T^\sharp(x,\lambda^0)=T(x)$ and (14) gives $P^\sharp(x,\lambda^0)=S_0(x)$. Thus $F(x)=0$. Both the reference $z^0$ and the sound readout were arbitrary. No positive is lost before the designated gate.

The wires come from address trees, tables, XORs across repetitions, decoding with two products per bit and the compiler prefix. Total cost is polynomial. The combinations (4), extensions and extra observations $Z$ enter only the transfer proof. By S the last gate gives an exact readout for each actual slot assignment, hence loses every positive.

If a prefix gate is affine in earlier wires on $N$, its difference from that form is a sound quadratic before the gate. It vanishes on all positives since all survive. We can substitute that form throughout the promise and remove the gate. The final gate, which loses all positives, cannot be dependent. This yields (1) after normalization.

## 8. Consequences, directions of implication and limits

Conversely, if a single loss equals $P$, a uniform readout in the space of sound quadratics just after that gate accepts each positive with probability $1/2$. Evaluation there is a nonzero linear functional. With $m$ public input bits, a union bound over at most $2^m$ points gives $m+1$ readouts whose OR accepts all positives. They give a polynomial circuit for a polynomial trace. This direction requires neither A nor S. Together with (1) it proves (2).

At fixed budget the following conditions are equivalent.

- $e_r\ge1$.
- In every normalized trace of length at most $r$, **if all positives survive before a gate**, at least one survives after it.

Any point lost earlier is already missed by the gate. Thus only the **first nonempty loss** needs study. To rule out total loss, it suffices to find a positive whose post-gate quadratic moment vector is a sum of negative vectors. The sum may depend on the trace and the point.

At fixed size, $e_r\ge1$ is also equivalent to $\delta_r<1$. The uniform law gives one direction and a total loss forces $\delta_r=1$. The strict inequality need not give $\delta_r<1/r$ at the same budget. The transition is asymptotic. If $\delta_r\ge1/r$, apply the definition to the uniform law on the remainder and average over sound readouts. Each round covers at least $1/(2r)$ of the remainder. After $O(r\log(2|P|))$ rounds the OR of the readouts gives a solver of cost polynomial in $m,r$. If this holds eventually at $r=n^d$ for some fixed exponent, (1) eventually gives total loss at another polynomial budget. Thus the obstruction in (2) would imply the strict bound $\delta_{n^d}<n^{-d}$ at infinitely many sizes for each exponent.

On hosts determining the bit on the promise, a circuit for completion with prescribed pivot solves the bit after fixing the host. Completion is in $\mathrm{NP}$ with the hidden word as certificate. The lower bound in (2) would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and then $\mathrm P\ne\mathrm{NP}$. **The obstruction in (2) remains open.** Sections 3–7 construct a trace assuming a solver. They give no impossibility result for arbitrary traces.

### 8.1. A control on another bit of the same host

Here is why quadratic phase comparison alone cannot establish the obstruction. This section is independent of §§3–7. It changes **the requested function** while keeping the public rows and balanced words.

Assume the comparison proposed in [D, equation (2)](differences.md) at scale $B=n^{5/7}$, or that of [M](loss-and-masking.md) at $B=n^{4/7}$. For a law $\nu$ on balanced words, such as the equal mixture of the corrected fixed-pivot laws, and uniform $U$ on $X$, we have

$$
 \left|\mathbb E_\nu(-1)^Q-\mathbb E_U(-1)^Q\right|
       \le e^{-c_0 B}
$$

for every public quadratic. Thus on any formal slice defined by at most $\kappa B$ affine constraints, quadratics transfer from balanced words to the whole slice. Indeed if a quadratic is one somewhere on the slice, the system imposing these equations and this value has probability at least $60^{-\kappa B-2}$ under $U$. Its binary indicator has row degree at most $\kappa B+2$, and fixing the other rows preserves a nonzero coefficient of maximal support. Its real indicator is a signed average of quadratic phases. Choosing $\kappa\ln 60<c_0$ therefore gives a balanced witness.

Take $h=\lfloor cB\rfloor$ with $4c<\kappa$ and $c\ln 2<c_0$. On $3h$ distinct rows choose predicates $a_i,b_i,c_i$ each splitting the 60 values into equal halves. Ask for the bit

$$
                       g_h=\sum_{i=1}^h a_i b_i c_i .
$$

Then on this relabeled promise

$$
                        \Pi(g_h)=h,\qquad \delta_h(g_h)=1.
$$

**Total loss.** Produce $a_i b_i$ in succession. Before the last gate any quadratic of the prefix vanishing on balanced words of value $g_h=0$ vanishes throughout the formal locus $g_h=0$. Fix the $3h$ predicates to apply the preceding transfer since all prefix products are then constant.

Pass to any binary subcube with one value from each half on each selected row and the other rows fixed. Write $u$ for the first $h-1$ triples and $w$ for the last. A pre-final readout has the form

$$
             A(u)+\sum_{j=1}^3 L_j(u)w_j+
                         \sum_{j<k} d_{jk}w_jw_k .
$$

Each $L_j$ is affine in the bits of $u$ and the available products $a_i b_i$. If the sum of the first $h-1$ cubics is zero, the readout vanishes at seven points of $w$. Its parity on the three-dimensional cube is zero, so it vanishes at the eighth as well. Hence $d_{jk}=0$ and the $L_j$ vanish for every $u$ with zero cubic sum. These include all $u$ of weight at most two, determining each $L_j$ of degree at most two. The remaining $A(u)$ vanishes for every $u$ because some $w$ always completes it to $g_h=0$. The subcubes cover $X$. Every positive therefore survives until the last gate, which makes $g_h$ readable. Normalization preserves the loss.

**Minimum cost.** For an exact trace of cost $r<h$, fix the first factor of each product along a computation. Products become affine on this branch and the output becomes quadratic. Also fixing the $3h$ predicates, transfer with at most $r+3h$ constraints extends correctness to the whole formal cube branch by branch.

On one of the binary subcubes above a nonempty branch is an affine space with direction $V$ of dimension at least $3h-r$. The third difference of $g_h$ there vanishes if the function is quadratic. Its trilinear form is

$$
                \omega(x,y,z)=\sum_{i=1}^h\det(x_i,y_i,z_i),
$$

where indices denote triples. A subspace on which this form vanishes has dimension at most $2h$. Extend scalars to an infinite field of characteristic two, preserving dimension and trilinear vanishing. If $V$ projects nontrivially onto $p$ blocks, some $x\in V$ has nonzero projection onto all $p$ simultaneously since a finite union of proper subspaces cannot cover $V$. On the $3p$ active coordinates $\omega(x,\cdot,\cdot)$ has rank $2p$ and radical dimension $p$. Passing to the symplectic quotient bounds each isotropic subspace by dimension $p+p$. Thus $3h-r\le 2h$, a contradiction.

**Phase comparison for the two new classes.** Under $U$ condition on a pair of representatives per chosen row, one from each half, and on the remaining rows. Within such a uniform binary cube, three applications of Cauchy–Schwarz over translations give, after averaging,

$$
          \left|\mathbb E_U(-1)^{Q+g_h}\right|
                     \le (11/32)^{h/8}.
$$

Indeed the eighth power of the correlation on each cube is bounded by the mean sign of the third difference over three independent uniform directions. The quadratic disappears. In each triple the determinant is one with probability $168/512$, giving $1-2(168/512)=11/32$. The triples are independent on the cube.

Expanding over the $h$ values of the bits $a_i$ leaves on each branch a quadratic phase times an affine-slice indicator. Hence

$$
      |\mathbb E_\nu(-1)^{Q+g_h}|
             \le (11/32)^{h/8}+2^h e^{-c_0B}=:\varepsilon .
$$

The same bound with $Q=0$ controls the bias of the new bit. Each conditional law of $\nu$ given $g_h$ thus approximates the quadratic phase means under $U$ within $(e^{-c_0B}+2\varepsilon)/(1-\varepsilon)=e^{-\Omega(B)}$.

This example retains exponential comparison and admits a first total loss. Its new negatives violate (3) for $D\ge3$ because $g_h$ itself is a nonzero cubic vanishing on them. This is consistent with both hypothesis A for the true pivot and reduction (2). [Batch interactions, §11](batch-interactions.md) strengthens this control by retaining row-degree immunity on both new labels.

## 9. Checks and dependencies

- [T] [One loss with polynomially many exceptions, then a second loss](two-losses.md), §§2, 4–6 and 8. We reuse formal-cube representatives and both address tests. Equations (4) and (12)–(14) replace hashing in §7 and cleanup in §8.1.
- [F] *Concentrating the loss at one AND gate*, §§1–9. We assume transfer with extra observations as stated in [T, §2.2](two-losses.md). The separate manuscript [F] is unavailable here.
- [C] [Does a constant number of losses suffice?](constant-cover.md), §8. The proposition needs (3) without a mass bound or row independence on the promise.
- [D] [Eight or nine differences for controlling losses](differences.md), §8, and [M] [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md), §§5–6. Only §8.1 uses their estimates.
- [G] [How much can one gate eliminate?](one-gate.md), §§1–4, gives definitions and normalization.

Run `python3 -B checks/check_exact_loss.py`. The [companion program](checks/check_exact_loss.py) tests decoder fibers, mixed terms, polynomial gluing and address cancellations on finite instances. These checks prove neither A nor S nor the obstruction in (2). The key points for independent review are the unary correction in (11), agreement of two-slot coefficients in §6.2 and application of S when negatives are restricted more tightly than positives.
