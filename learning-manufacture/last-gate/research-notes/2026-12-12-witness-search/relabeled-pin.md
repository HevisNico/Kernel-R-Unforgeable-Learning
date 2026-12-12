# Kernel R · A 60-way control on the original host

*Research argument for independent review · 12 December 2026*

## 1. What the example tests

The majority construction in [I, §11](batch-interactions.md) shows that a different bit on the same nine-letter host can have high row-degree immunity and still admit a first total loss. Here is a stronger control. It retains the full interaction test in [I, Theorem 1], the individual-label probability $1/60$ under the cell laws, independence of polynomially many batches after conditioning on a new label, and the corresponding sound-rectangle lower bound. It has an explicit polynomial trace with an exact final jump. The identical unmodified trace loses no point for the true identity pin.

There is a distinction between the cell laws and counting all balanced words. Section 6 gives a variant with **exactly equal cardinalities on the whole balanced population**. That variant uses a fallback on rare inputs. The explicit trace argument of §3 does not cover that fallback. Both constructions change the labels. Neither computes the true pivot.

Use [I]'s consecutive full public batches of size $s=\lfloor n^{0.73}\rfloor$, apart from the last batch. Let $G=A_5$, let $h=\lfloor10^{-3}\ln n\rfloor$, $\tau=\lfloor n^{0.47}\rfloor$, and let $\mathcal A_{h,\tau}$ be the span of arbitrary functions of up to $h$ batches and $\tau$ additional individual rows per summand. As in the companion note [A](adaptive-batch-queries.md), $\nu_u$ places independent random permutations of the alphabet in hidden cells of 60 positions and fixes the permutation of the cell containing the true pivot to have pin $u$.

We use two host properties, simultaneous over every $u$.

- Nonzero elements of $\mathcal A_{h+3,100\tau}$ cannot vanish on the support of $\nu_u$. The proof of [A, §4] with an empty transcript gives this. The terminal budget after iteration is at most $100000^{h+3}100\tau=o(n^{0.49})$. The same constant-factor change is possible with [I, §§3–6].
- Up to $q=\lfloor\kappa n^{0.27}\rfloor$ batches together with any $O(\tau)$ further individual rows have independent uniform values under $\nu_u$. This follows from the expansion of [A, §2.1] since $O(\tau)=o(n^{0.49})$. Only the union of the named coordinates is counted.

These properties have probability $1-o(1)$ for the original random host. Assume identification on balanced words, as proved in [I, §7]. Write $k=\lfloor q/4\rfloor$, $d=2\tau$ and $m=\lfloor c n^{5/7}\rfloor$ for a fixed sufficiently small positive $c$. The alternative scale $n^{4/7}$ works as well. Except where otherwise indicated, each selected row supplies one bit testing membership in a fixed set of 30 letters. Each such bit is affine in the indicator encoding.

## 2. A masking variable with 60 values

All the following row sets are disjoint.

- Take six majorities $M_0,\ldots,M_5$, each on $2d+1$ bits. Use a separate public batch for **every** one of these rows.
- In one fresh batch take two banks of $m$ triples, denoted $(a_j,b_j,c_j)$ and $(a'_j,b'_j,c'_j)$, and eight further bits $a,b,c_*,p_*,q_*,r_*,v,w$. This fits since $6m+8<s$ eventually.
- In each of $k+1$ further batches take one entire row and encode it by a fixed bijection to $\mathbb Z_{30}\times\mathbb F_2$, obtaining $(U_j,V_j)$. These form independent masks on the formal cube.

Define the eight-bit function of [I, §9.3] and the two components of a label by
$$
 \begin{aligned}
 B &= a b c_*+a p_*+b q_*+c_* r_*+vw,\\
 R &= \sum_{j=1}^{k+1} U_j+
       \sum_{\ell=0}^4 2^\ell M_\ell+
       \sum_{j=1}^m a_j b_j c_j\pmod {30},\\
 T &= \sum_{j=1}^{k+1} V_j+ M_5+
       \sum_{j=1}^m a'_j b'_j c'_j+B\pmod 2 .
 \end{aligned}                                               \tag{1}
$$

The products in the third term of $R$ are ordinary zero-one values. In particular $R$ is an integer sum modulo 30. Choose any bijection $\psi:\mathbb Z_{30}\times\mathbb F_2\to G$ taking $(0,1)$ to $e$. Set $L=\psi(R,T)$ and $g=[L=e]$.

### 2.1. Exact independence under the cell laws

For any $k$ tested batches, at least one of the $k+1$ mask rows lies outside them. The tested batches together with the mask batches, the bank batch and the majority rows satisfy the second host property. Expose the listed coordinates except one untouched mask. No conditioning on the rest of the public array is needed. Its uniform value makes $L$ uniform on all 60 labels. It follows for every $u,\ell\in G$ that
$$
 \nu_u(L=\ell)=1/60,\qquad
 \nu_u(\,\cdot\mid L=\ell)
   \text{ is independent uniform on every set of at most }k\text{ batches}.
 \tag{2}
$$

The first equality also shows that $L$ does not predict the true pivot under any mixture of these laws. Each of the 60 labels occurs for each fixed true pin.

The probability under the **uniform balanced law** is $1/60+o(1)$. Indeed the row positions used by (1) have total size $t=O(m+d+k)=o(n)$. On these positions drawing from the balanced word is asymptotically uniform independent in total variation. To check this, at step $j$ the expected squared deviation of each remaining letter frequency from $1/60$ is $O(j/(n-j)^2)$ by the hypergeometric variance formula. Relative entropy to a uniform next letter is bounded by 60 times the sum of those squared deviations. The chain rule gives $O(t^2/(n-t)^2)=o(1)$ and Pinsker gives the claim. With independent hidden letters, the selected rows are independent uniform by the same private-cell peeling. The exact counting variant is given separately below.

### 2.2. Interaction immunity inside every true pin slice

For every $Q\in\mathcal A_{h,\tau}$, every $u$ and every $\ell$,
$$
 Q=0\text{ on }\operatorname{supp}(\nu_u)\cap\{L=\ell\}
     \quad\Longrightarrow\quad Q=0\text{ on }X .               \tag{3}
$$

Indeed $[L=\ell]Q$ uses at most $h+1$ batches and $\tau+6(2d+1)+k+1\le100\tau$ extra rows per term. The first host property makes it zero on $X$. Fix all rows other than the majority rows and fix a pair of representatives, one on each side of the balanced predicate, in each majority row. The remaining polynomial has binary degree at most $h+\tau\le d$ since each majority input has its own batch. Some setting of the six majority outcomes gives the desired label. The first five outcomes can realize every residue modulo 30, and the sixth fixes $T$.

The prescribed half of each $(2d+1)$-cube determines all degree-$d$ polynomials. For the lower half, evaluate in order of increasing support. For the upper half complement the coordinates. The product of the six halves is determining as well, by applying injectivity to each variable block in turn. Thus $Q$ is zero for all values of the majority bits. Varying the fixed rows and representatives proves (3). The argument works on either side of the binary label since each side contains an entire label class.

### 2.3. Exponential cost for sound rectangles

Apply inclusion-exclusion as in [I, §7] to the conditional laws in (2) for label $e$ and any one different label, at the same true pin. For a rectangle let $p_j$ be the uniform probability of failure in batch $j$ and $\mu=\sum p_j$. When $\mu\le k/8$, the difference from the independent answer is at most $\mu^k/k!\le(e_{\mathrm{nat}}/8)^k$, where $e_{\mathrm{nat}}=\exp(1)$. Otherwise take a subcollection with sum between $k/8$ and $k/8+1$. Its pass probability is at most $e^{-k/8}+(e_{\mathrm{nat}}/4)^k$ for large $k$. A rectangle avoiding all negatives of $g$ therefore has conditional positive mass at most $\exp(-\Omega(k))$. A cover of the new positives requires $\exp(\Omega(n^{0.27}))$ rectangles even though a single gate below loses every one of them.

## 3. One trace with opposite outcomes

Let $A=[R=0]$ and $T_0=T+B$ in binary arithmetic. Compute $A,T_0$ without using the eight reserved rows of $B$. Each intermediate wire is a function of one batch and at most $6(2d+1)+k+1$ extra rows. The circuit can be implemented with $O(m+d+k)$ ANDs. Counts use constant-size full adders reducing three equal-weight bits to two bits, then a binary sum and a comparison. The modulo-30 accumulator has constant size per update. Form the wires $A a,A b,A c_*,A v$. For fixed other rows they are affine in the eight bits. Append just the single product
$$
                  w_*=(A a)b .
$$
The final quadratic readout is
$$
             A T_0+w_*c_*+(A a)p_*+(A b)q_*+
                          (A c_*)r_*+(A v)w=g .             \tag{4}
$$
In particular no product of three observed bits is needed in the readout.

Every pre-final readout $Q$ satisfies $[g=0]Q\in\mathcal A_{h+3,100\tau}$ for large $n$. All nontrivial wires use the same fixed set of rows, and a quadratic readout may bring in at most two other raw rows per term. Soundness for $g$ thus implies vanishing on the entire formal fiber $g=0$. Fix everything except the eight bits of $B$, including the two representatives per reserved row. If $A=0$, the whole cube is negative. Otherwise one of the two fibers of $B$ is negative. Both fibers determine every quadratic in the eight bits.

For the last fact write $B=C+vw$ with $C=abc_*+ap_*+bq_*+c_*r_*$. Neither fiber of $C$ admits a nonzero affine identity. At each nonzero triple $(a,b,c_*)$ the last three coordinates lie on a plane with that triple as normal. An affine identity would have its last three coefficients proportional to all seven normals, hence zero. Its remaining part vanishes on seven triples, forcing it to vanish everywhere. Now write a quadratic in the eight bits as $Q_0+vL+wM+\delta vw$. On the target fiber $B=\beta$, points with $C=\beta$ allow $00,10,01$ in the last two bits. Thus $L,M$ vanish on that fiber of $C$, hence identically. Then $Q_0=\delta(C+\beta)$ everywhere. The cubic coefficient forces $\delta=0$, then $Q_0=0$.

Every positive for $g$ survives the prefix. Equation (4) makes its first nonempty loss total. Deleting any dependent earlier product preserves all promised values since the pre-step readout identifying the dependence vanishes on every surviving positive. On the very same host the undeleted trace has **zero loss for the actual pivot**, even after the last gate. Every post-step quadratic itself belongs to $\mathcal A_{h+3,100\tau}$, and the true negative slice determines that space. No slot compiler is used.

## 4. Conditional preservation of quadratic-phase comparison

Assume a law $\rho$ at a fixed true pin satisfying the comparison in [D] at scale $H_0=n^{5/7}$, or the earlier comparison at $H_0=n^{4/7}$, with error $\exp(-c_0H_0)$ against independent uniform rows $U$. Take $m=\lfloor cH_0\rfloor$. For $c$ small enough, each $\rho(\cdot\mid L=\ell)$ still matches every public quadratic sign under $U$ up to $\exp(-\Omega(H_0))$.

To see this, expand the new label indicator using characters of $\mathbb Z_{30}\times\mathbb F_2$. For a nontrivial character, one bank has a nonzero frequency $\theta$ in its sum of triples, with $\theta$ a multiple of $2\pi/30$ or equal to $\pi$ modulo $2\pi$. Under $U$, freeze everything except the three columns of bits in that bank, including representatives for their two halves. Multiplication by a quadratic sign does not affect the three-column difference. Three Cauchy–Schwarz steps give the bound
$$
      \left(\frac78+\frac18\cos\theta\right)^{m/8}.
$$
Indeed the signed difference of one integer triple is the product of three independent differences of fair bits, zero with probability $7/8$ and otherwise equally likely to be $1$ or $-1$. The difference of the quadratic phase vanishes.

To compare with $\rho$, a bounded complex function of $t$ public rows has an expansion into binary affine signs of coefficient one-norm at most $2^{59t/2}$. Extend it by zero to the binary cube and use Parseval and Cauchy–Schwarz. Here $t=O(m+d+k)$, so multiplication by the tested quadratic sign costs at most $2^{O(m+d+k)}e^{-c_0H_0}$. Choose $c$ accordingly. The trivial character uses the original comparison. Taking the tested quadratic zero also bounds the denominator away from zero. The laws in (2) and this comparison are distinct inputs. No simultaneous phase bound for the cell laws is asserted.

## 5. What the example rules out

On the original host, public interaction immunity, exact independence on many batches for suitable balanced subpopulations, and exponential rectangle cost all hold for a bit with a polynomial, explicit first total loss. Even the phase property survives under the stated phase hypothesis. In particular a generic implication from **these properties alone** to a lower bound cannot apply. A possible proof must distinguish the true labels, or impose a further condition not satisfied by (1).

An explicit distinction is that the true pin remains undetermined after observing all rows used in (1). They lie in one whole batch and $O(\tau)$ further individual rows. Each such assignment is possible at every true pin by §1. The constructed label is already fixed by them. This is a distinction at the level of observations. An unrestricted circuit can use all $100n^2$ rows, so this observation does not resolve its complexity.

## 6. Exact cardinalities on all balanced words, with a separate caveat

Here is a variant keeping the original host and the exact population counts. It uses simultaneous conjugation by $G$. On identifying hosts the public action on balanced inputs is free, since fixing the entire public array would fix its hidden word, and a balanced word contains every group element.

Use $2\tau$ fresh batches. In each reserve six pairs of rows. A pair succeeds if its two entries have orders three and five, respectively. Their common centralizer is trivial since the centralizers have orders three and five. Add $m$ further trials in one fresh batch. The complete finite list contains $O(m+\tau)$ rows. Success is invariant under conjugation. For each orbit of successful pairs fix its lexicographically least representative. Let $a(x)$ be the group element taking this representative to the first successful pair by conjugation. Then $a(sxs^{-1})=s a(x)$.

If no trial succeeds, use the same definition with the whole public tuple in place of a pair. This fallback is defined on balanced inputs by freeness. It is polynomial-time computable by checking 60 conjugates. For estimates on the entire formal cube, break ties arbitrarily on fallback tuples with a nontrivial stabilizer. Such tuples cannot arise from balanced words on an identifying host. The orbit argument below concerns those balanced words. Define
$$
          L_*(x)=a(x)L(a(x)^{-1}x a(x)).
$$
Conjugation on tuples acts componentwise. The canonicalized tuple does not change along an orbit. Hence $L_*(sxs^{-1})=sL_*(x)$, so every label occurs exactly once per orbit. Each class has exactly
$$
                   \frac{n!}{60((n/60)!)^{60}}
$$
balanced words. Conjugation preserves the true binary identity test, so every label also accounts for exactly $1/60$ of each of its two populations. In particular, if the total number of balanced words is $N$, each new label occurs on $N/60^2$ true positives and $59N/60^2$ true negatives. This count concerns the binary partition. Conjugation can move a specified nonidentity pin letter.

**Interaction test.** On successful inputs the anchor depends on at most one extra whole batch and $24\tau$ further rows. With that anchor fixed, conjugation just permutes each row alphabet. Multiplying $Q\in\mathcal A_{h,\tau}$ by the indicator of success and a specified label on success stays in $\mathcal A_{h+3,100\tau}$. Indeed the first five and sixth majority blocks together use $6(2d+1)$ rows, the masks use $k+1$, and the two large banks and the extra trials use two batches. The same proof as §2.2 shows that $Q$ vanishing on one new class on a true pin slice vanishes everywhere on success. To extend this to failure, fix all but the $2\tau$ six-pair units. Replace any selected units by fixed successful values. For each monomial of $Q$ at most $h+\tau<2\tau$ of these units are used, so its binary sum over all subsets of replacements is zero by pairing on an unused unit. All nonempty subsets give successful points. The empty subset therefore gives zero as well.

**Cell laws with exact batch independence.** A six-pair unit fails with probability $p_0=(13/15)^6<1/2$ under independent rows, since the single success probability is $(20/60)(24/60)=2/15$. Give it a real weight $r_j$ equal to 1 on failure and $-p_0/(1-p_0)$ on success. These weights are centered and bounded by one in absolute value. Use the density
$$
                     W=1-\prod_{j=1}^{2\tau} r_j
$$
relative to $\nu_u$. It lies between zero and two, vanishes when all six-pair units fail, and has expectation one. Even after fixing any $k$ whole batches an untouched six-pair unit remains independent of them, so the tested batch law stays uniform. All coordinates used in the argument lie within $k$ tested batches, $k+1$ mask batches, two further full batches and $O(\tau)$ individual rows. On the support of $W$, an anchor always exists among the short trials. Condition on the short trial data, the tested batches and the remaining coordinates used by (1) except one untouched mask. The density $W$ is determined by the short trials, and the anchor is already fixed on its support. Its conjugated row is still uniform. This proves (2) for $L_*$ under $W\nu_u$. The change before conditioning on the label has total variation at most $\tfrac12(2p_0)^{2\tau}$. The estimate concerns the cell law. It makes no claim about the uniform balanced population.

**Phase comparison.** Under $U$ the chance that all trials fail is at most $(13/15)^m$. The affine-sign expansion of §4 transfers this estimate to $\rho$ with an extra $2^{O(m+\tau)}e^{-c_0H_0}$ error. On success, freezing the anchor rows again leaves two banks of fair bits under $U$. The conditional phase proof of §4 applies with these extra rows and a sufficiently small $c$. The fallback has exponentially small probability on this scale.

**Scope of the exact count.** The fallback reads the full array. Its intermediate wires are outside the interaction bound used in §3. The orbit search still gives an exact polynomial solver. A first total loss would follow if the compiler assumption S in [U] holds for the relabeled promise. Its row-degree assumption A follows from the interaction test above. The unconditional explicit trace and the same-trace comparison of §3 are proved for $L$. The two versions should not be conflated.

## 7. References

- [I] [One host, one trace and two different outcomes at the final gate](batch-interactions.md), especially §§7, 9.3 and 11. The eight-bit test and the majority construction come from that note.
- [A] [Adaptive queries to whole batches before a global test](adaptive-batch-queries.md), §§2 and 4.
- [D] [Eight or nine differences for controlling losses](differences.md), §8, and [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md), §§5–6, for the conditional phase input.
- [U] [One exact loss on the original inputs](one-exact-loss.md). Only the conditional assertion at the end of §6 uses its compiler.

Run the [companion program](checks/check_relabeling.py) with `python3 -B checks/check_relabeling.py` and assertions enabled. It checks the quadratic ranks, ten majority halves, mask translations, conditioning through six frame units and the stabilizers of 480 pairs.

Run `python3 -B checks/check_relabeled_pin.py` for a second implementation. The [independent implementation](checks/check_relabeled_pin.py) verifies (4) on all 1,024 assignments of the eight bits and $A,T_0$, the quadratic ranks of 37 on fibers of sizes 136 and 120, and the distribution of the signed triple difference. It checks 735 projected masses by exact rational arithmetic, the eight free orbits of the 480 successful pairs, one fallback orbit and 216,000 mask evaluations. These checks do not prove the host estimates, the phase hypothesis or the conditional statement about the fallback trace.

The [multiscale construction](multiscale-relabeling.md) tests a larger interaction budget and the degree-dependent comparison after adaptive queries. It uses exact label probabilities under the cell laws.
