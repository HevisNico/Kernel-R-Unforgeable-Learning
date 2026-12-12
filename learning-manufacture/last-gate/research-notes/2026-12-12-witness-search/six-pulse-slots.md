# Kernel R · Six pulse slots suffice for quadratic transfer

*Supplement for independent review · 12 December 2026*

This note examines §§2–8 of [Nine slots and one exact loss](nine-slots-and-one-exact-loss.md) and gives a shorter replacement for the slot count in §§7–8. All sums below are over $\mathbb F_2$. Equation numbers in parentheses refer to that manuscript.

**Claim.** Given the independent-mask prefix of §6, **six pulse slots** suffice in Theorem 1, with the same quantifiers for extra observations. With the seven separately prescribed output coordinates of §15, the corresponding total is **thirteen**. The argument does not assert optimality for all compilers. It leaves the exclusion in (22) open.

## 1. A coefficient test

Write the mask as a list of blocks of bits. A pulse can assign an arbitrary bit string to one block, with zero elsewhere. Every slot can supply any pulse, including zero. Different slots may address the same block.

Say $H(m)$ has block degree at most $d$ if it is a sum of functions of at most $d$ blocks each. Say a function of codes has slot degree at most $k$ when it is a sum of functions of at most $k$ slots each. These definitions allow arbitrary dependence within one block or one slot.

**Lemma.** Suppose $H$ has block degree at most $d$ and

$$
H\left(\sum_{j=1}^r p(\lambda_j)\right)
$$

has slot degree at most $k$. If $r\ge\max(d,k+1)$, then $H$ has ordinary Boolean degree at most $k$ in the individual mask bits. Also, when $r\ge d$, the pullback determines $H$ uniquely among functions of block degree at most $d$.

**Proof.** In the squarefree expansion of $H$, the coefficient of a set $S$ of bits is

$$
\widehat H(S)=\bigoplus_{T\subseteq S} H(\mathbf 1_T).
$$

If $S$ touches more than $d$ blocks, this coefficient is already zero. Otherwise suppose $|S|>k$ and let $b$ count its blocks. First group the bits by block. Split groups further until there are $\max(b,k+1)$ nonempty groups. This takes at most $r$ groups. Each group still lies inside one block.

Assign one slot to each group. On the subcube indexed by $T\subseteq S$, give that slot a code for exactly the selected bits of its group. Choose its code using only that group's bits. All other slots are fixed at zero. The sum of pulses equals $\mathbf 1_T$ because the groups are disjoint, even if some slots use the same block.

Every term of slot degree at most $k$ misses an entire nonempty group. Its XOR over this subcube is zero by pairing assignments that differ in one bit of that group. Thus $\widehat H(S)=0$. For uniqueness, every setting on at most $d$ blocks is reachable with $d$ pulses, so the coefficient formula determines all possibly nonzero coefficients. ∎

**Why the count drops.** The same slots supply the mask values and vary them for the coefficient calculation. Reserving extra slots for differences at arbitrary backgrounds is unnecessary. For example, bits from six different blocks use six slots. Three bits from one block can use three separate slots on that block.

## 2. Applying the lemma twice

Fix the public input $x$ when measuring block degree. In §6 every physical product is a function of at most three blocks because the output interface of each parent depends only on that parent's own block. Raw inputs and extra observations $Z(x)$ use no blocks. Thus a linear observation has block degree at most three and a quadratic has block degree at most six.

Let $N',P'$ be a restriction satisfying the raw transfer premise. The case $N'=\varnothing$ forces $P'=\varnothing$ by the constant one. Otherwise, write a tested quadratic as in (10), now with six slots,

$$
F=Q(U)+\sum_{j=1}^{6}L_{j,\lambda_j}(U)+C(\lambda),
$$

where $U$ is the independent list including the masks and $Z$, $L_{j,0}=0$, and $C$ has slot degree at most two. Assume $F$ vanishes for all negative inputs and every code tuple.

### First application, four free slots

Compare two choices for a fixed pair of slots having the same pulse sum $m_0$. Equation (11) gives the same function of the remaining four codes for every $x\in N'$. Its slot degree is at most one. For each such $x$ the left side is the pullback of

$$
H_x(z)=L(U(x,m_0+z)).
$$

Translation preserves the block-degree bound three. Apply the lemma with $(r,d,k)=(4,3,1)$. The functions $H_x$ are affine in the individual bits and identical for all negative $x$ by uniqueness. Undo the translation. The resulting identity between $L(U)$ and a mask-only affine form transfers to all of $P'$ by the independent-mask property.

As in §8, work modulo mask-only affine forms on the two populations. Moving a pulse between slots shows that the class of $L_{j,a}$ depends only on the pulse. Comparing $p,q$ with $p+q,0$ in the same block makes that class additive there. Choose representatives $L_i$ for unit pulses. Summing over the six codes gives a main term $\sum_i m_i L_i(U)$. Each error is affine in the mask with coefficients depending on one code, hence uses at most two slots after substitution. We have (12) on both populations,

$$
F=Q'(U)+C'(\lambda).
$$

### Second application, all six slots

For $x\in N'$, the pullback of $Q'(U(x,m))$ equals $C'(\lambda)$ and has slot degree at most two. Apply the lemma with $(r,d,k)=(6,6,2)$. There is one common quadratic $q(m)$ on the whole mask space. Since every mask bit belongs to $U$, independent-prefix transfer applies to $Q'(U)+q(m)$. It vanishes on all positive inputs for every independent mask. On every code tuple $C'(\lambda)=q(\sum_j p(\lambda_j))$ by evaluating at any one negative. This proves transfer for the six-slot prefix.

Neither application chooses a wire using the restriction, the tested quadratic or $Z$. The proof uses those objects only after the prefix is fixed. With seven prescribed binary coordinates, hold their values fixed in the two applications. Their unary functions are affine in those coordinates and so can be included in $U$. The right sides of (11) and (12) are common across those settings. Uniqueness gives the same affine or quadratic correction for all settings. This gives six pulse slots plus seven direct bits.

## 3. Limits and audit findings

- Five one-block pulses cannot detect the product of six bits from six different blocks. It vanishes on every reachable mask. This obstructs the **general degree lemma** with five slots. It does not show that the specific circuit needs six.
- The five original programs matched their recorded transcripts. In the 16-point example with the extra observation $bd$, the negative and full quadratic ranks agree at 69,376 before the final product. They become 69,747 and 69,748 afterward. These are ranks for the independent-mask version.
- Equation (1) increases the polynomial budget. A trace with a total final loss at the larger budget is the conclusion of an implication. The premise at the smaller budget remains undecided. The public table arguments are nonuniform and still require independent review.
- Proposition 5 concerns a particular supplied chooser. On the true pivot its construction calls the pivot function. It gives no unconditional circuit lower bound for computing that function.

## 4. Reproducible checks

Run the [coefficient and execution checks](checks/slots/check_six.py) from this research directory. The [full compiler suite](checks/slots/README.md) also checks the five original transcripts.

~~~sh
python3 -B checks/slots/check_six.py
~~~

For each finite system the unknowns are the truth values at all masks. A constraint takes the XOR of the values in a mixed slot difference at zero. Repeated pulse directions cancel. The first two kernels have exactly the dimensions of the affine and quadratic bit polynomials. With five slots and six one-bit blocks, the kernel has one additional dimension.

| Block widths | Pulse slots | Slot degree bound | Constraint rank | Kernel dimension | Bit polynomial dimension |
|---|---:|---:|---:|---:|---:|
| 3, 2, 1 | 4 | 1 | 57 | 7 | 7 |
| 3, 1, 1, 1, 1, 1 | 6 | 2 | 219 | 37 | 37 |
| 1, 1, 1, 1, 1, 1 | 5 | 2 | 41 | 23 | 22 |

The small instance of (10) has 465 possible columns after omitting impossible pairs within a slot. The script enumerates all $5^6=15{,}625$ code tuples and finds rank 350. The default [compiler](checks/slots/compiler.py) uses nine slots. With `count=6` the decoder example matches 160 executions using 1,437 products. With the seven output coordinates prescribed, all 2,048 executions match and both graph ranks are 37. The [reference output](checks/slots/six_results.txt) records these finite checks.
