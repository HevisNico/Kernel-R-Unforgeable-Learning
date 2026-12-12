# Kernel R · Exceptional addresses and a constant cover by single-gate losses

*Conditional research argument for review · 12 December 2026*

## 1. What the extra differences buy

The proposed improvement from $n^{4/7}$ to $n^{5/7}$ in [Eight or nine differences for controlling losses](differences.md) has an application beyond the first possible loss. The useful statement here is its Section 8 assertion about **simultaneous tests with a prescribed pin**. It lets us use addresses of length proportional to $n^{5/7}$ in a polynomial circuit.

The difficulty is that a general table on one such address has exponentially many entries. We replace it by evaluations of polynomials over a binary field. The argument includes every intermediate wire of this implementation. A second issue is that the table evaluations are only partially independent. We prove that all premature losses occur at a polynomial number of exceptional values of individual addresses.

**Proposed consequence.** Write $B=n^{5/7}$. Assume the two inputs in Section 2. If a polynomial-size solver exists, there are a polynomial gate budget $r(n)$, a polynomial $Q(n)$ and a constant $c>0$ such that

$$
 \boxed{\begin{gathered}
 \forall A\subseteq P\quad \exists\ \text{one loss }L
 \text{ within }r(n)\text{ gates},\\
 |A\setminus L|\le Q(n)+2^{-cB}|A| .
 \end{gathered}} \tag{1}
$$

The circuit may depend on $A$. The budget and the exception bound are independent of $A$. The trace uses only the original public bits. All negative inputs of the original promise are retained in the definition of its loss.

Four consequences follow.

- **A direct cover from the exponent.** At most $O(n^{2/7})$ individual losses of polynomial-size traces cover all positives. Each loss may come from a different trace. The previous bound in Section 11 of *Concentrating the loss at one AND gate* was $O(n/\log n)$. The same argument with the earlier exponent $4/7$ would give $O(n^{3/7})$.
- **A constant cover on the random host.** Section 8 uses additional structure of the original host. On a high-probability event an absolute constant $C_*$ of losses suffices. The construction repeats the address test on families of rows with disjoint positions within each family, then deals separately with the small set that escaped every test. The constant is asymptotic and very large.
- **One loss for the uniform balanced population.** A separate use of a single matching gives $\mu(P\setminus L)\le2^{-c_*n}$ for a fixed $c_*>0$ under a polynomial solver. This improvement in Section 8.6 is specific to the distribution. It does not replace (1) on an arbitrary subset.
- **A finite obstruction to look for.** There is an equivalent lower-bound question using just $O((m+n^d)^2)$ selected positive points at each exponent $d$, where $m=5900n^2$. The full negative set is still used. See Section 9 for the exact quantifiers and why the size of the selected set matters.

The [constant cover by repeated tables](constant-cover.md) gives another route that replaces H with a direct row-degree argument for the small restrictions. Both routes use the independent-slot premise S.

This is a necessary consequence of an efficient solver under the two inputs below. **I have no proof that Kernel R violates (1), or that the proposed small covers are impossible.** The argument does not prove a circuit lower bound for polynomial budgets.

## 2. Model and explicit dependencies

Take $60\mid n$ and a fixed host of $100n^2$ ordered nine-tuples of distinct positions of a hidden word in $A_5^n$. The public array consists of the ordered products, represented by 59 nonidentity indicators per row. The positive bit asks whether the letter at a specified position is the identity. Work on the balanced promise with $n/60$ occurrences of each letter, or on the larger eligible promise from the project. Assume the answer is well-defined on public inputs. Write $P,N$ for the disjoint sets of positive and negative public strings, respectively.

A trace over $\mathbb F_2$ starts with the span of 1 and the $m$ raw bits. Each gate appends $ab$ for $a,b$ in the current span $V$. Put $V^2=\operatorname{span}\{ab:a,b\in V\}$. A sound readout is a member of $V^2$ vanishing on $N$. A positive survives if every sound readout vanishes there. A loss is the difference of the survivor sets immediately before and immediately after a gate. A normalized trace increases the dimension of $V|_N$ at each step. Section 6 explains normalization.

The argument uses two inputs. The first is a consequence of the [phase comparison](differences.md). The second is an external premise about a prefix with 28 independent slots. The manuscript *Concentrating the loss at one AND gate* is unavailable in this collection. It is distinct from [How much can one gate eliminate?](one-gate.md). The argument here is conditional on the precise statements below.

**H. Affine restrictions on the host.** There is an absolute $\kappa>0$ such that on fixing at most $\kappa B$ affine bits of the raw input, any slice meeting the ambient public row cube contains a negative. On that slice every raw binary quadratic vanishing on negatives vanishes on positives.

This follows from Section 8 of [Eight or nine differences for controlling losses](differences.md). In fact impose the affine equations and add $q(x)=1$ if a quadratic distinguishes a positive. The system is consistent on the public row cube. The cited statement supplies a balanced solution with any fixed nonidentity pin, a contradiction. Decrease $\kappa$ to leave room for the extra equation. The application uses the estimate for systems, which is stronger than initial survival on the full host.

To see the numerical dependency, under the phase comparison (2) in that note, the indicator of any system of $k$ binary quadratic equations is an average of signed quadratic phases. It therefore has expectation error at most $e^{-c_0B}$. If it is nonzero on the row cube, its binary row degree is at most $2k$, so its independent-row probability is at least $60^{-2k}$. This follows by fixing all rows outside a maximum-support nonzero monomial in the row-indicator basis. Taking $2k\ln60<c_0B$ gives a witness. This step does not use a union bound over the number of systems.

**S. A circuit with independent slots.** Use Sections 1–9 of *Concentrating the loss at one AND gate*. Given a polynomial-size solver, there is a polynomial-size prefix with $K=28$ additional independent slots $\lambda_i\in\Lambda_i$, each a binary string of length $b_i=O(\log n)$. Let $M=\max(2,\max_i|\Lambda_i|)$. There is a list $W(x,\lambda)$ of at most $D=\operatorname{poly}(n)$ observations, containing 1, the public bits, all prefix wires and a basis for arbitrary unary functions of each slot. On **every** restriction of the original inputs satisfying the quadratic implication in H, the following holds for the same prefix.

1. Any quadratic in $W$ vanishing on all restricted negatives for all slot assignments also vanishes on all restricted positives for all slot assignments.
2. One prescribed next product gives a quadratic readout equal to the answer for every slot assignment.

Only these two properties of the proposed compiler are needed. In particular the proof below does not assume the previous argument for replacing the slots by public input bits. Slot sizes can be taken to be powers of two by using their binary codes. All asymptotics below are for fixed $K$.

## 3. Long addresses with a short circuit

Set $\ell=\lfloor\kappa B/(2K)\rfloor$. Choose affine maps $t_i(x)\in\{0,1\}^{\ell}$ so that all joint addresses $t=(t_1,\ldots,t_K)$ occur on the ambient public row cube. Section 7 makes this choice adapted to $A$. By H each cell of fixed $t$ contains a negative and satisfies the quadratic implication. The set of negatives in it is denoted by $N_t$.

Pair the addresses in each slot by flipping their last bit. The common first $\ell-1$ bits are the pair name $p(t_i)$. Let $J=\ell$ and let $R$ be a sufficiently large polynomial power of two, meaning a power of two between $n^u$ and $2n^u$ for a large fixed $u$. In particular $R<2^{\ell-1}$ eventually.

### 3.1. A family of maps separating short lists

We need $J$ maps $c_j:\{0,1\}^{\ell-1}\to[R]$ with the following property.

$$
 \left|\{p:c_j(p)\in C_j\ \text{for all }1\le j\le J\}\right|<R
 \quad\text{whenever } |C_j|\le\lfloor\sqrt R\rfloor . \tag{2}
$$

Here $[R]$ is a set of $R$ labels. The same maps may be used for every slot.

Identify $\ell$ bits with the field $\mathbb F_{2^\ell}$ in a binary basis. Embed a pair name by appending zero. For each $j$ independently choose a uniform polynomial of degree less than $R$ over the field and retain $\log_2 R$ binary coordinates of its value as $c_j$. On any $R$ distinct names these labels are independent and uniform, by the invertible Vandermonde evaluation matrix. This construction needs no efficient algorithm to find good coefficients.

For fixed lists and $R$ distinct names, the probability of satisfying all the list constraints is at most $R^{-JR/2}$. There are at most $2^{\ell R}$ choices of the names and at most $(R+1)^{J(\lfloor\sqrt R\rfloor+1)}$ choices of the lists by padding. With $J=\ell$ the product of these three bounds is less than one for large $n$. Fix a successful family. This establishes (2).

### 3.2. Generating the slot values

For each slot $i$, layer $j\in[J]$ and label $a\in[R]$, take a new independent uniform polynomial $P_{ija}$ of degree less than $R$ over the same field. Write $\pi_i$ for projection onto $b_i$ coordinates. Use

$$
 \rho_{ij}(v)=\pi_i P_{ij,c_j(p(v))}(v),\qquad
 \lambda_i(v)=\bigoplus_{j=1}^J\rho_{ij}(v). \tag{3}
$$

Unlike the maps $c_j$, these polynomials are evaluated at the full address $v$. The two members of a pair are distinct field points even though they select the same polynomial.

The size of this circuit and the dimension of the observed functions need separate checks. For each slot compute the powers of its full address and of the zero-extended pair name up to degree $R-1$. Field multiplication has an $O(\ell^2)$ AND implementation by expanding in a binary basis. These powers need $O(R\ell^2)$ ANDs per slot. Each evaluation at fixed coefficients is then affine in the computed powers, even when many different polynomials are evaluated. The indicators $[c_j(p(v))=a]$ use $O(R)$ ANDs per layer via a binary tree of prefix tests. For each label and payload bit the only additional product is the selector times that bit of the corresponding polynomial. Its actual value is

$$
              [c_j(p(v))=a]\ (\rho_{ij}(v))_h . \tag{4}
$$

XOR all the selected products. Ordinary binary XORs, if charged, also have polynomial cost. There are polynomially many coefficients and the polynomial degrees are polynomial in $n$.

## 4. What a sound prefix readout can see

Fix one active layer $j_i$ for each slot, written $\mathbf j=(j_1,\ldots,j_K)\in[J]^K$. Condition on all the other polynomials in (3). The maps $c_j$ are already fixed. For slot $i$ the XOR of all inactive layers is now a fixed function $d_i(v)$. In (4) for the active layer, write $\rho_{i j_i}=\lambda_i+d_i$. This identity only describes actual wires. It does not expose a new wire.

The generator observations lie in the span of a list $\mathcal G_{\mathbf j}$ of formal functions depending on at most one pair $(t_i,\lambda_i)$ each. This list is **fixed before exposing the active polynomials**. It consists of the power-computation wires, selector wires, inactive selected products and the expressions (4) with the indicated substitution for the active layer. All affine evaluations of individual polynomials are in the span of the power wires. The list size is bounded by

$$
 G_*\le C K\big(R\ell^2+JR(1+\log_2 M)+\ell+1\big).
$$

The bound has one factor $R$, even though there are $R$ coefficients for each of $R$ different labels. This is the reason for sharing the powers.

Every quadratic readout of the actual prefix, including the generator, can now be written

$$
 \begin{aligned}
 F&=T(x,t,\lambda)+S(t,\lambda),\\
 T&=Q_0(W(x,\lambda))+
       \sum_{g\in\mathcal G_{\mathbf j}}g(t,\lambda)L_g(W(x,\lambda)).
 \end{aligned} \tag{5}
$$

Here $Q_0$ is quadratic and the $L_g$ are affine. The term $S$ is a sum of functions of at most two addressed slots $(t_i,\lambda_i)$. The identity in (5) need hold only for the actual slot values. The formal coefficients can be selected after all tables are known. With $1\in W$ there are at most $2^b$ choices for $T$ before exposing the active polynomials, with

$$
 b=D^2+DG_*\le R\,p_0(n).
$$

One can take the polynomial $p_0$ independently of the exponent $u$ in the choice of $R$. In particular the selector tree uses fewer than $2R$ nodes per layer and the bit length of the field is $\ell$. We will never count the possible functions $S$.

### 4.1. Bad cells and the eight-address test

For fixed $\mathbf j$ and a formal $T$, call a cell $t$ good if on all $x\in N_t$ and all formal choices of $\lambda$,

$$
                   T(x,t,\lambda)=A_t(\lambda)
$$

for a sum $A_t$ of functions of at most two slots. This is a property of the formal expression before the active polynomials are sampled.

If the actual $F$ is sound, no positive in a good cell can be accepted by $F$. Indeed at fixed $t$, each $g$ becomes a unary slot function. Thus $T+A_t$ is a quadratic in $W$. Apply S on the cell using H and all formal slot values. At the actual values, $A_t$ and $S$ agree because $F$ vanishes on any one negative in the cell.

A bad cell supplies an event of probability at least $\eta=M^{-(K+3)}$ that prevents **every** $S$ from making the expression sound. The event uses only the paired addresses of that cell.

- If two negatives in the cell give different values of $T$ at some $\lambda$, it suffices to realize those $K$ slot values.
- Otherwise $T$ on those negatives is a function of $\lambda$ having a nonzero mixed difference in three distinct slots. Indeed, expand a function by differences from fixed base values in its coordinates. If every third mixed difference is zero, every coefficient involving three or more slots vanishes.
- Vary those three original addresses independently to their paired alternatives. In each of the eight cells take a fixed representative negative. Sum the eight values of $T$. The corresponding sum of $S$ vanishes, since every summand misses a varying address. Viewed as a function of the slot values at the original and alternative addresses, the sum of $T$ is not identically zero. Take its mixed difference in the three slot values at the original levels, fixing the other original values as in the witness. Only the original corner contributes. Some prescription of at most $K+3$ values therefore gives sum one.

Every required value fixes the corresponding projected active polynomial value up to the already fixed offset. The two addresses of a pair are distinct, and $R\ge2$, so the stated probability bound follows from interpolation. These eight addresses implement three differences of slot variables. This is a separate calculation from the eight or nine hidden-letter differences used to obtain H.

## 5. From partial independence to polynomially many exceptional addresses

A collection of cells is admissible for $\mathbf j$ if, in each slot $i$,

- the pair names $p(t_i)$ in the collection are distinct, and
- each label $c_{j_i}(p(t_i))$ occurs at most $R/2$ times.

The obstruction events of Section 4.1 on any fixed admissible collection are mutually independent. For one polynomial there are at most $R/2$ pairs, hence at most $R$ distinct evaluation points. The joint value at these points is uniform by interpolation. Different polynomials are independent. Distinct slots use separate polynomials even when their addresses coincide.

Set

$$
 H_*=\left\lceil\frac{b\ln2+K\ln J+2}{\eta}\right\rceil .
$$

For fixed $\mathbf j,T$, if the bad cells contain an admissible collection of size $H_*$, select one such collection before sampling the active polynomials. The probability that any $S$ can make $F$ sound is at most $(1-\eta)^{H_*}$. Union over the $2^b$ expressions for $T$. This bound is valid for every fixing of the inactive polynomials, so it remains valid after averaging over them. Finally union over the $J^K$ choices of $\mathbf j$. The failure probability is at most $e^{-2}$. The argument uses no independence between different choices of active layers. Fix a successful realization of all polynomials.

### 5.1. The exceptional lists for one actual readout

Take a sound readout $F$ and for each $\mathbf j$ fix a representation (5) of that readout. For that representation choose a maximal admissible collection of bad cells. It has size less than $H_*$. In each slot record two lists.

1. Record every used pair name. There are fewer than $H_*$ of them.
2. Record every label used $R/2$ times. There are at most $2H_*/R$ of them.

Every bad cell hits one of the recorded lists in some slot, since otherwise it could be added. In particular any positive accepted by $F$ hits such a list for **each** $\mathbf j$. The slot witnessing the hit can vary.

For each slot $i$ let $E_i$ be the union of its recorded pair names over all choices of $\mathbf j$. For each layer $j$ let $C_{ij}$ be the union of the recorded labels for slot $i$ over the choices with $j_i=j$. Then

$$
             |E_i|\le J^K H_*,
     \qquad |C_{ij}|\le 2J^{K-1}H_*/R . \tag{6}
$$

There is no circular dependence on $R$ here. Since $b\le Rp_0(n)$, the bound $H_*/R\le p_1(n)$ holds for a polynomial $p_1$ independent of $u$. Both $J$ and $\eta^{-1}$ are also polynomial independently of $u$. Choose the fixed exponent $u$ large enough that $2J^{K-1}p_1(n)\le\lfloor\sqrt R\rfloor$ eventually. All circuits remain polynomial.

Suppose a positive accepted by $F$ avoids every $E_i$. Then

$$
          \exists i\quad\forall j\qquad c_j(p(t_i))\in C_{ij}.
$$

Indeed if every slot had one avoiding layer, choosing those layers together would contradict the preceding maximality statement. By (2) fewer than $R$ pair names per slot can satisfy this condition. Counting both addresses for each pair, the positives accepted by $F$ therefore lie in a union of conditions $t_i\in Z_i(F)$ with

$$
                       |Z_i(F)|\le 2(J^K H_*+R).
$$

### 5.2. Simultaneous control of all premature losses

Take a basis of the space of sound quadratic readouts on the actual prefix, after fixing the polynomials. Its dimension is at most $(m+r+1)^2$ for a prefix with $r$ products. In particular it is polynomial. A positive accepted by any sound readout is accepted by at least one member of this basis, by binary linearity. Union their exceptional address sets in each slot.

Consequently there is a polynomial $E(n)$, independent of the affine addressing maps, such that for these maps there exists a realization of (3) and lists $Z_i$ with $|Z_i|\le E(n)$ satisfying

$$
   \{x\in P:\ x\text{ is lost anywhere before the final product}\}
      \ \subseteq\ \bigcup_{i=1}^{K}\{x:t_i(x)\in Z_i\}. \tag{7}
$$

Earlier readout spaces are contained in the prefix readout space. The lists are proof objects. The circuit never computes membership in them. Adding gates to do that could change the losses.

## 6. The actual last step

On substituting the supplied slot values (3), the prescribed product from S gives an exact readout on the original promise, since it worked for every assignment of the independent slots. Every positive surviving the prefix is therefore lost at that product. For its loss $L$, (7) bounds $P\setminus L$.

For normalization, if an appended product agrees on negatives with a previous affine form, it agrees on the currently surviving positives as well. Their difference was already a sound quadratic before the step. On these points and the negatives, every new quadratic readout reduces by substitution to an old one. There is no loss there. Delete this product and substitute the affine form in later uses. The same readouts continue to agree on negatives and points still surviving, while earlier losses cannot return. Induction preserves each nonempty loss. If the designated final loss is empty, the upper bounds that permit this are vacuous for the tested set. In that case select any nonempty step of the normalized exact computation, which exists on a nonempty positive promise with initial survival.

## 7. Choosing the addresses and covering the promise

Let $\nu$ be any law on positive public strings. For each slot choose independent uniform affine output bits for $t_i$. For distinct inputs the probability of a collision in that slot is $2^{-\ell}$. With positive probability, all slots simultaneously satisfy

$$
 \sum_{v}\sum_{\substack{x\ne y\\t_i(x)=t_i(y)=v}}
              \nu(x)\nu(y) \le 4K\,2^{-\ell}, \tag{8}
$$

and all joint addresses occur on the ambient cube. Indeed the expected collision sum for each slot is at most $2^{-\ell}$, so Markov and a union bound cost at most $1/4$. For the other requirement take two choices per row, obtaining an affine binary cube of dimension $100n^2$. The probability that the joint linear part fails to have full rank on this cube is at most $2^{K\ell-100n^2}$ by testing all nonzero row combinations. Fix such maps and apply Sections 3–6.

In each exceptional fiber remove a heaviest atom for the purpose of estimating its mass. If the fiber has mass $s$ and largest atom $a$, its ordered distinct-pair collision sum is at least $s^2-as\ge(s-a)^2$. By Cauchy–Schwarz and (8) the mass remaining in all exceptional fibers of one slot is at most $\sqrt{4K E(n)}\,2^{-\ell/2}$. Write $\mathrm{Top}_q(\nu)$ for the mass of the $q$ heaviest distinct atoms, or one if there are fewer than $q$. Counting the selected atoms only once gives

$$
              \nu(P\setminus L)
       \le \mathrm{Top}_{K E(n)}(\nu)
                 + K\sqrt{4K E(n)}\,2^{-\ell/2}. \tag{9}
$$

The second term is at most $2^{-cB}$ for a fixed $c>0$ and all large $n$. For the uniform law on a nonempty $A$, multiply (9) by $|A|$ to get (1), with $Q=K E$. The empty set is trivial. On the injectivity event of §8.1, distinct balanced words have distinct public strings. Under the uniform balanced positive law each public atom then has mass $60((n/60)!)^{60}/n!$ by the multinomial count. Thus the first term is exponentially small in $n$ on this event. For a law concentrated on a few atoms the first term can be one. In particular (9) does **not** by itself imply an exponentially small deficit for the minimax over all laws.

### 7.1. Iteration with an additive remainder

Let $a_j$ be the number of uncovered positives after $j$ chosen losses of separate traces. Apply (1) to the set still uncovered. With $\rho=2^{-cB}$ this gives

$$
                a_j\le \rho^j |P|+\frac{Q}{1-\rho}.
$$

Since $|P|\le60^n$, taking $j=\lceil(n\log_2 60+1)/(cB)\rceil$ leaves at most $2Q+1$ points for large $n$. In particular the first term is now below one. This calculation keeps the additive remainder.

**One final loss for the list.** For any polynomial list of $q$ distinct remaining positives choose $\lceil 2\log_2(q+1)\rceil+1$ affine bits separating them, possible by the pair collision bound. Each occupied slice has initial survival by H. In that slice compute equality to its listed point up to just before the first gate where the point is lost. Such a gate exists because equality separates the point from every negative. Compute the slice indicators, localize the inputs by multiplying by the indicators and run the prefixes with each local indicator as constant one. Every localized wire vanishes off its slice. On any occupied slice, the indicator computations are constant and every other branch vanishes, so the planned point still survives. If $a_j,b_j$ are the localized next factors, append $(\sum_j a_j)(\sum_j b_j)$. A local quadratic detector lifts to the full input by using the selector as its constant and writing the term containing the new product as that product times a localized affine form. This works since the new bit is idempotent. Thus every listed point is lost at that single gate. The construction uses polynomially many gates and can be normalized.

In total, $O(n/B)=O(n^{2/7})$ individual losses suffice. Neither applying (1) after restricting the negative promise nor splicing several traces end to end is needed. A loss is always measured with the original negative set.

## 8. A constant number of losses on the random host

There is a further improvement specific to the nine-letter random host. Here the number of losses can be bounded by an absolute constant, independent of the degree of the hypothetical solver. The polynomial gate budget still depends on the solver.

**Claim.** With probability $1-o(1)$ over independent uniform ordered rows with distinct positions within a row, under H and S, a polynomial-size solver implies that $P$ is the union of at most $C_*$ single losses of polynomial-size traces. The converse follows by the sound-readout argument in Section 9. The constant obtained here is very large.

The proof needs affine restrictions only on particular families of public rows, with a much larger number of bits on these families. The next steps build such families simultaneously. Their number must be bounded independently of $n$ since we will multiply their polynomial list sizes.

### 8.1. A determining family with bounded incidences

Use either the balanced promise or the eligible promise. In the latter, the frequency of the identity is between $1/120$ and $1/30$ up to the prescribed rounding, and the letters with frequency at least $1/54000$ generate $A_5$. Every balanced word is eligible.

First, if $z$ is eligible and $z'$ differs at least at $n/1000$ positions, their ordered products disagree on at least a fraction $\gamma=10^{-10}$ of all ordered nine-tuples. Here is the argument. Suppose the disagreement is at most $\gamma$. Compare two tuples differing in their first position, chosen using ten distinct uniform positions. With probability at least $1-2\gamma$ both products agree between the words, so the two right multipliers $z_j^{-1}z'_j$ are equal. The largest multiplier frequency is at least this probability. Call its value $a$. Compare two tuples differing in the second position now, with common leading position. Except with probability at most $8\gamma$, both products agree between words and the multipliers at the three relevant positions are $a$. Taking the ratio gives that $a$ commutes with $z_jz_l^{-1}$. If $a$ is nonidentity, some frequent generator fails to commute with it since $A_5$ has trivial center. Drawing this generator and the identity at $j,l$ has probability at least $1/(54000\cdot120)>8\gamma$. This forces $a$ to be the identity, contradicting the distance.

Expose the first position of every host row. With high probability every position leads at least $\lceil100\ln n\rceil$ rows, by binomial concentration. Form a candidate pool from the first $\lceil100\ln n\rceil$ rows for each leader in host order. Conditional on the leaders, all tails remain independent uniform ordered samples of eight other positions. We select a fixed number $D_0\ge4$ of rows per leader, with

$$
             D_0\gamma/2>2\ln60+1.
$$

Process the leaders in order. Accept a row if its tail avoids every position already used $T_0$ times in accepted tails, where $T_0$ is an absolute integer chosen so large that $64D_0n/(T_0(n-1))<\gamma/2$ for all large $n$. Stop at $D_0$ acceptances per leader. The number of saturated positions is at most $8D_0n/T_0$. Thus the rejection probability at any draw is at most $\gamma/2$.

For analysis, extend each leader's stream by independent tails. Each accepted tail is uniform among the currently allowed tails. With probability tending to one no extension is needed. Indeed $D_0$ is fixed, and the chance of fewer than $D_0$ successes in $\lceil100\ln n\rceil$ attempts is bounded by the corresponding binomial lower tail with success probability $1/2$, which is $o(1/n)$. All constants here are asymptotic.

For a fixed far pair, let $d_j$ be the disagreement probability for a uniform tail at leader $j$. We have $\sum_j d_j\ge n\gamma$. Each accepted row at $j$ has conditional disagreement probability at least $\max(0,d_j-\gamma/2)$. Therefore the probability of agreement throughout is at most $\exp(-D_0n\gamma/2)$. A union bound over $60^{2n}$ pairs suffices.

For a difference set of size $1\le s\le n/1000$, any selected row led in the set and avoiding it in its tail distinguishes the two words. At each acceptance the conditional probability of hitting this set in the tail is at most $9s/n$ for large $n$, by the cap and the eight available draws. Just the first four acceptances at each affected leader give a total failure bound

$$
 \sum_{s=1}^{\lfloor n/1000\rfloor}
     \binom ns(9s/n)^{4s}
 \le \sum_{s=1}^{\lfloor n/1000\rfloor}
        \big[e\,9^4(s/n)^3\big]^s=o(1).
$$

The base is bounded by a constant strictly below one and tends to zero for fixed $s$. We obtain $D_0 n$ determining rows, with at most $\Delta=D_0+T_0$ incidences at any position. Those rows determine every eligible word even against arbitrary competing words.

### 8.2. A simultaneous guarantee for matchings chosen after the host

A matching is a family of rows with pairwise disjoint position sets. We adapt the block argument of Section 2 of [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md). It is essential that one event work for all the matchings we will choose.

Let $i$ be the pin. For $h\le4$ distinct outside names define the raw defect to be $9h$ minus the number of distinct nonpin positions in those rows. With high probability the raw defect is at most $2h$ simultaneously. A prescribed pattern of $u$ repetitions or pin hits costs $O(n^{-u})$ and there are $O(n^{2h})$ choices. Also no four positions belong to three distinct host rows, since the expected number of violations is $O(n^4 n^6 n^{-12})$.

Collapse each row of a matching avoiding $i$ into a block. All other positions are singleton blocks. The block defect of $h$ outside rows is $9h$ minus the number of distinct nonpin blocks they meet. We may mark at most $\lceil(\ln n)^{20}\rceil$ candidate rows, with high probability, so that every matching of unmarked candidates avoiding $i$ satisfies

$$
  \text{block defect}\le 2h,\quad
  \text{strictly if distinct nonpin positions were merged}. \tag{10}
$$

To see this, fix the outside names and a pattern of raw defect $u$. A witness to extra defect $b>0$ specifies disjoint groups of $d_a\ge2$ of the distinct nonpin positions in the outside rows, with $\sum_a(d_a-1)=b$, and distinct candidate rows different from the outside names, one containing each group. There are at most 18 groups. Condition on all leader labels and the outside rows. For a specified group of size $d$, the sum of containment probabilities over the remaining candidate names is $O(\log n\,n^{1-d})$. At most $d\lceil100\ln n\rceil$ names have their leader inside the group and need $d-1$ further hits. The other $O(n\log n)$ names need $d$ hits. For distinct candidate names the remaining tails are independent. Thus the conditional sum over assignments to all groups is at most $O((\log n)^{18}n^{-b})$, uniformly in the conditioning. Average this bound with the raw-pattern probability $O(n^{-u})$ under the original host law.

After summing over outside names and the bounded number of patterns with $u+b\ge 2h$, the expected witness count is $O((\log n)^{18})$. Mark every candidate used for a merger in such a witness. Markov's inequality gives the stated bound with high probability. This calculation uses the entire candidate pool before selection. No conditional independence of the adaptively accepted rows is presumed.

### 8.3. Fixing an entire matching

Let $B_0$ be any matching of unmarked candidates avoiding the pin, with $b_0=|B_0|\le n/10^4$. At every prescribed value of $Y_{B_0}$ there is a balanced negative. Moreover every public quadratic vanishing on the balanced negatives there vanishes on the whole public row cube at those prescribed values.

Here is a proof to make the large restriction explicit. In two outside rows $E,F$ choose five positions per row in nonpin blocks met just once by $E,F$ together. With no merger at most four slots per side are unusable. With a merger the block defect $a$ of the pair is at most three. By the one-row condition, at most one block can repeat within one row and then only twice. On either side at most $a+1\le4$ slots are unusable. Indeed a block occurring on both sides charges at least its full multiplicity on either side to the defect.

Choose the ten blocks so no third outside row hits five of them. A third row hitting five distinct available blocks consumes at least five additional units of defect. This is impossible for $a\ge2$. For $a\le1$ there is at most one offending third row by the four-row bound. It hits at most $6-a$ available blocks. Each side has at least $9-a-1\ge7$ choices, so up to two offending hits can be omitted.

At each chosen position switch between any two letters. If it lies in a fixed row of $B_0$, adjust one other position of that row to keep its prescribed product. That position is outside $E,F$ and is determined by the switch and the fixed letters. For every position that changes, including compensation positions, give a fresh position outside all fixed rows, $E,F$ and the pin the two values in opposite order. This preserves the histogram. When choosing these fresh positions, avoid all outside rows already hitting four distinct switch supports. The union of the supports has bounded size and no four positions belong to three distinct rows, so this forbids only a bounded number of positions at each choice. The ten switch supports can initially include their whole chosen blocks.

Fix a nonidentity at the pin and prescribe the other letters of $E,F$ before choosing switch values. Fixed rows intersecting their positions can be completed since the defect bound leaves a spare slot in each such block. All fixed rows together use at most $9n/10^4$ positions. Even with the additional bounded number of fixed letters, the remaining counts can be filled to exact balance for large $n$. The same filling works on each switch cube.

Sum the vanishing quadratic over all $2^{10}$ switch settings modulo two. Only the interaction between $E,F$ survives. Its bilinear form vanishes on all pairs of fivefold differences of the row indicators. Each set of differences spans all 59 coordinates. Indeed the augmentation ideal $I$ in $\mathbb F_2[A_5]$ satisfies $I=I^2$ since $g\mapsto g-1\bmod I^2$ is additive and $A_5$ is perfect. Thus $I^5=I$, also with fixed translations between the factors. Omitting the identity coordinate identifies $I$ with the 59-dimensional space. The values in the two sets of switches can be chosen independently, so the entire interaction block vanishes. For one remaining unary term use five switches on its row in the same way. The one-row bound leaves at least seven usable slots and the two-row bound prevents another outside row from seeing five switches. The unary terms are constant, and a single balanced negative sets the total constant to zero.

Consequently any joint addresses formed by affine functions of these matching rows satisfy the implication in H on each cell, regardless of their number. Fix the complete matching values of the positive being tested and use the just-proved statement. Every cell attainable on the matching cube contains a negative.

### 8.4. Repetition on a single matching

Discard the marked rows of the determining family and the at most $\Delta$ rows containing the pin. Color the remaining rows into matchings greedily. A row intersects at most $9(\Delta-1)$ others, so at most $9\Delta+1$ colors suffice. Split each matching into groups of at most $\lfloor n/10^4\rfloor$ rows. The number of groups is bounded by an absolute constant, for instance $C_0=9\Delta+1+20000D_0$. Set aside groups of fewer than $\lceil(\ln n)^2\rceil$ rows. The total number of determining rows left out is $O((\log n)^{20})$.

For each remaining matching of size $b_0$, use addresses of length $\ell=\lfloor b_0/(2K)\rfloor$ computed by affine maps of its public indicators alone. Sections 3–6 still apply. Their size bounds require $\ell$ polynomially bounded and $\ell/\log n\to\infty$, and their only restriction requirement is the cell property from Section 8.3. Uniform polynomial bounds can be used across all these matchings.

Take $H_0=64K$ repetitions, each with a fresh set of $K$ affine maps. They can be chosen with two properties.

- In each repetition all joint addresses occur on the matching cube.
- For **every** transversal choosing one slot per repetition, the tuple of the chosen addresses is injective on the entire matching cube.

For the first property use a binary subcube of dimension $b_0$ and the same rank bound as in Section 7. The total failure probability is at most $H_0 2^{-b_0/2}$. For the second, any two distinct matching assignments collide on at least one slot in each repetition with probability at most $(K2^{-\ell})^{H_0}$. Union over at most $60^{2b_0}$ pairs. Since $H_0\ell\ge32b_0-64K$, this also tends to zero. Fix successful maps.

For each repetition take the single loss furnished by (7) and Section 6, with a common polynomial upper bound $E(n)$ on list sizes. A positive missed by all these losses has at least one exceptional address in each repetition. Choose one such slot in each. There are at most $(K E(n))^{H_0}$ choices of the slots and their values. By the transversal property each choice determines at most one public assignment to the whole matching. Hence all the simultaneously missed positives have only polynomially many possible values on that matching.

### 8.5. Counting the remaining words

There are at most $C_0$ matching groups. The positives missed by all their losses have at most $(K E(n))^{H_0C_0}$ possible tuples of group values. The omitted determining rows contribute at most $60^{O((\log n)^{20})}$ additional choices. Since the full determining family is injective on eligible words, the total number of remaining positive strings is at most

$$
      (K E(n))^{H_0C_0}\,60^{O((\log n)^{20})}=2^{o(B)} .
$$

One application of (1) on this residual set leaves at most $Q(n)+1$ points. Section 7.1 covers those by a final single loss. This proves the claimed absolute bound

$$
                 \boxed{C_*=64K C_0+2.} \tag{11}
$$

Only the last reduction of the residual set uses the large family of general affine restrictions in H. In fact the older $4/7$ estimate would suffice at that particular step, since a fixed power of $\log n$ is smaller than either power of $n$. The $5/7$ estimate is what gives the stronger error term in (1) and the $2/7$ exponent in the direct argument.

This is a cover by separate traces. No proof is given that their last products can be combined into a single simultaneous loss. Some positives lost too early in one trace are deliberately counted through a different trace.

### 8.6. A sharper estimate for one fixed distribution

For the uniform balanced positive law $\mu$, the same argument gives a particularly simple test for a lower bound. On the host event above there is a matching of size $b_0\ge c_3 n$ for an absolute $c_3>0$. Indeed $D_0n-O((\log n)^{20})$ rows are distributed among at most $C_0$ groups. Take one such matching avoiding the pin and set $\ell=\lfloor b_0/(2K)\rfloor$.

Use one binary predicate splitting the group into two sets of 30 letters on each of $K\ell$ distinct matching rows. Such predicates are affine in the indicator encoding. Group them into the $K$ addresses. All joint addresses are attainable. Under independent uniform hidden letters with the pin fixed to the identity, the row products used here are independent uniform since the rows are disjoint and avoid the pin. Each address is uniform on $\ell$ bits.

Apply (7) and Section 6 to these addresses. The exceptional lists may have been chosen after the circuit, but each contains at most $E(n)$ values. The union of the address events has probability at most $K E(n)2^{-\ell}$ under the independent hidden letters. The inclusion for $P\setminus L$ is needed only on the promise. Conditioning the letters on balance costs at most a polynomial factor, since the probability of exact balance given the identity pin is $n^{-O(1)}$ by the multinomial formula. Consequently for some constant $c_*>0$,

$$
                  \mu(P\setminus L)\le 2^{-c_* n}.
$$

In this argument the matching property of Section 8.3 supplies the cell condition directly. This particular conclusion needs S and the matching argument, independently of the general exponent in H.

Thus it would suffice to show that for every polynomial gate budget, at infinitely many sizes every one-step loss misses at least $2^{-n/\log_2 n}$ of the uniform balanced positives. This is a sufficient condition for a lower bound. There is no claim of necessity for this particular law. The older example of one loss containing $60^{n-o(n)}$ points does not settle the size of its complement.

## 9. Two equivalent targets for the lower bound

**The constant cover.** On the host event in Section 8, under H and S, a polynomial solver exists if and only if $C_*$ single losses of polynomial-size traces suffice to cover the positives at every sufficiently large size. For the reverse implication, each loss is covered by $m+1$ sound readouts of its trace, as verified below. Thus one sufficient and necessary lower-bound target is to show that for every fixed $d$ and infinitely many sizes, every choice of $C_*$ losses within $n^d$ gates leaves one common positive outside their union.

**A finite list.** Let $r=n^d$ for a fixed positive integer $d$, and put

$$
                 U=(m+r+1)^2,\qquad s=4U .
$$

Write $\mathcal L_r$ for the family of single losses in normalized traces of length at most $r$. Under H and S the following is equivalent to the absence of a polynomial circuit family on the specified sequence of hosts.

$$
\boxed{\begin{gathered}
 \text{For every fixed }d\ge1\text{ there are infinitely many }n\\
 \text{with a set }A\subseteq P,\quad |A|=4(m+n^d+1)^2,\\
 \text{such that }\quad |A\setminus L|>n^d
                      \quad\text{for every }L\in\mathcal L_{n^d}.
\end{gathered}} \tag{12}
$$

The set may depend on $n,d$ and the host. The trace is allowed to see the chosen set. All tests defining $\mathcal L_r$ still refer to the **full** negative population. In particular (12) is not a polynomial-time verification procedure.

**Why a polynomial solver rules out (12).** Choose $d$ large enough to dominate both the common gate budget in (1) and $2Q(n)$ for all sufficiently large $n$. Then for every set of size $s$ the additive remainder is at most $r/2$, and the other term $2^{-cB}s$ tends to zero. A loss within $r$ gates misses at most $r$ listed points. The uniformity of the polynomial bounds in (1) matters here. Using an equality test for each listed point would exceed this gate budget.

**Why failure of (12) gives a polynomial solver.** This direction needs neither H nor S. There are fewer than $2^U$ possible losses at this budget. Record the ordered pair of affine input forms at every gate up through the relevant step. For length $j$ the encoding uses at most $2jm+j(j+1)$ bits. Summing the resulting bounds for $1\le j\le r$ gives fewer than $2^U$ encodings.

If (12) fails there is one fixed $d$ such that at every large size each set of $s$ positives has a loss missing at most $r$ of them. Consider any still uncovered population $A'$ of size at least $s$. If every loss covers at most half of $A'$, sample $s$ distinct points uniformly from $A'$ in order. For one fixed loss to cover at least $s-r$ sample points the probability is at most

$$
                 \binom{s}{r}2^{-(s-r)}.
$$

Indeed for a prescribed set of $s-r$ positions the probability that all hit the loss is bounded by the corresponding product with replacement. Take a union bound over the positions. Since $r\log_2 s=o(U)$ and $s=4U$, multiplying by $2^U$ still gives less than one for large $n$. Some sample contradicts the assumed property. Thus a fresh loss covers more than half of $A'$. Repeat until fewer than $s$ points remain. The number of rounds is $O(m+1)$.

For each chosen loss, the space of sound quadratic readouts after its step accepts every lost point with probability $1/2$ under a uniform random member. This follows because evaluation there is a nonzero binary linear functional. Some $m+1$ readouts cover the loss by a union bound over at most $2^m$ positives. Compute their OR over all rounds and include direct equality tests for the fewer than $s$ remaining points. This is a polynomial-size Boolean circuit. No search algorithm for the traces is required.

### The remaining question

Equation (12) remains a conjectured obstruction. A positive in $A\setminus L$ may already have been eliminated before the chosen step. Furthermore the negative moment span varies with the trace. The eight or nine hidden-letter differences control raw quadratics, while the tests after a polynomial prefix are quadratics in all of its computed functions. The new argument never bounds those readouts from above for an arbitrary trace. It constructs particular traces under the solver assumption.

On hosts for which the bit is identifiable, completion with a prescribed pin is in NP by verification of a proposed hidden word. A polynomial-size circuit for that decision language would solve this bit on the valid promise after fixing the host. A proof of (12) for such hosts would therefore imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$. The construction above does not establish (12).

## 10. Review notes and checks

The proof of H in [Eight or nine differences](differences.md) requires its high-rank extraction. In using it here, the following distinctions are important.

- The second pivot procedure of Section 6 there charges removed **initial pairs**. A bound on the number of removed scalar coordinates is not available. The listed groups have bounded cost because the five outside positions have bounded degree after Section 3.3.
- In the compensated nine-column case, the shared position and the compensating position vary in the same column. The compensated product misses that column. The argument for a new ten-column selection uses the original letters. Mixing the two coordinate systems in that branch would require another justification.
- The factor $2^r$ in equation (12) of [Eight or nine differences](differences.md) is still prohibitive at $r=n$. Simply replacing $4/7$ by $5/7$ there yields no estimate at a linear gate budget. Here the exponent determines the address length. The circuit uses only polynomially many powers of a field element even when the number of addresses is exponential.

The other imported step is S, in particular the invariant decomposition and the preservation of the coefficient spaces in Sections 6–7 of the earlier single-gate argument. This note gives no independent proof of S. Its new steps most in need of review are the conditioned span count (5), the packing with capacities, and the order of quantifiers in (6)–(7).

### Reproducible finite checks

From the research directory run `python3 -B checks/check_exceptional_addresses.py` with assertions enabled. The [independent program](checks/check_exceptional_addresses.py) uses only the standard library. See also the [other finite checks](checks/README.md).

| Component | Finite calculation |
|---|---|
| Local choices in [Eight or nine differences](checks/check_differences.py) | 68 parameter triples and 432,000 identities for the two compensation orders in $A_5$. |
| Polynomial evaluations | All 70 four-point and 56 five-point subsets of the field of order eight have binary rank 12 for degree below four. A fifth evaluation cannot be independent. |
| Conditioned wires and differences | 32,768 selected-bit identities with inactive layers fixed and 1,024 mixed differences in the original slot values. |
| Short lists | All 1,296 four-layer list systems on eight names, retaining at most two names. |
| Capacity and layer choices | 873 maximal collections, 448 hits requiring capacity and all 512 patterns of three slots and three layers for the quantifier switch. |
| Weighted exceptions and sample counts | 46,656 collision inequalities and 1,200 parameter pairs for the counting bound. |
| Matchings | 301 cases for choosing five blocks on each side in the presence of a third row. |

These checks exercise algebraic components and small combinatorial models. The high-rank extraction, the independent-slot premise, the random-host event and condition (12) require separate mathematical arguments.
