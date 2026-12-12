# Kernel R · An exact degree threshold for the seven-factor mask

*Research note for review · 12 December 2026*

This note concerns the original nine-letter host and the public tables in [Nine slots and one exact loss, sections 9 and 15–18](nine-slots-and-one-exact-loss.md). The hypothesis on the host is stated explicitly below. The argument does not require the slot compiler.

**Finding.** If the masked answer is given as an extra observation, every quadratic test using all functions of row degree at most $6k-1$ still transfers from negatives to the full formal cube, even on the prescribed cylinders. At degree $6k$ a quadratic test reads the exact answer. This strengthens the test on the eight final observations to a test including the entire low-degree space. It also distinguishes giving the masked answer from constructing it by an acyclic trace.

## 1. Setting

All polynomial operations are over $\mathbb F_2$ with Boolean reduction. A point of the formal cube $X$ specifies one $A_5$ letter at each public row. Let $\mathcal R_d$ denote the span of functions of at most $d$ rows at a time, equivalently tensor degree at most $d$ in the constant and the 59 nonidentity indicators per row. The same notation on a cylinder refers to its unfixed rows. Multiplication adds at most the two degrees.

Use disjoint identifiable balanced populations $P,N$ of public inputs for the identity and nonidentity values of the hidden pivot. Let $f$ be one on $P$ and zero on $N$, with **any** extension to $X$. Write $W^2$ for the span of pairwise products from a space $W$ containing one.

**Host hypothesis.** If $Q\in\mathcal R_{D_0}$ vanishes on $N$, it vanishes throughout $X$. Thus on a cylinder $B_0$ fixing at most $t$ rows this holds from $N\cap B_0$ to $B_0$ for degree $D_0-t$, by multiplying by the cylinder indicator. Section 9 of the linked manuscript proposes this property on typical hosts with $D_0$ of order $\sqrt n/\log n$. Here assume only $D_0-t\ge18k-1$.

**Public mask.** Use the exact construction (19)–(20) in that manuscript. The seven slots, indexed by $A,B,C,D,R,T,U$, use pairwise disjoint public row names, also disjoint across repetitions. Each slot has a four-bit payload $z_s$ equal to the XOR over its $n$ repetitions of

$$
\sum_{I,J\in\mathcal D} H_{IJ} \prod_{i\in I}\xi_i\prod_{j\in J}\zeta_j .
$$

Here $\mathcal D$ is a family of distinct $k$-subsets, the binary predicates $\xi_i,\zeta_j$ belong to separate rows, and each table entry is a four-bit vector. Each slot outputs the bit $\phi(z_s)=z_{s1}z_{s2}+z_{s3}z_{s4}$. Denote these bits by their slot names. Put

$$
p=AB+CD+RTU,\qquad b=f+p.
$$

The symbol $D$ in $CD$ denotes a slot. Use $a=2k$ for the row degree of a payload monomial. Each slot has degree at most $2a$, so $p$ has degree at most $6a$.

**Table hypothesis.** For every slot and every standard basis vector of the four-bit payload, more than $t+3a+4$ repetitions contain an entry equal to that vector. With independent uniform entries this holds with probability tending to one for fixed $k$ and $t=o(n)$. Indeed one fixed address per repetition already gives a binomial count of mean $n/16$ for each of the 28 requirements. A union bound suffices. Distinct formal row names are what matter. No independence of products on valid hidden words is used.

## 2. Threshold theorem

On every allowed cylinder, set $d=3a-1=6k-1$ and $W=\mathcal R_d+\langle b\rangle$. Then

$$
Q\in W^2,\quad Q|_{N\cap B_0}=0
\quad\Longrightarrow\quad Q|_{B_0}=0. \tag{1}
$$

In fact (1) holds for any observation agreeing with $p$ on $N$, irrespective of its values elsewhere. All raw inputs, side monomials, products computing table payloads, and wires computing the seven decoded bits as displayed above have degree at most $4k$. They are already covered by $W$.

At $d'=3a=6k$ this fails on every cylinder containing a positive point. Each monomial in $p$ has degree at most $2d'$, so splitting its rows into two sets of size at most $d'$ gives $p\in\mathcal R_{d'}^2$. Therefore $b+p=f$ is a quadratic readout. The extra observation $b$ itself is allowed at both budgets.

The degree is the largest number of public rows in **one summand**. A member of $\mathcal R_d$ can be a sum of arbitrarily many such terms.

## 3. A finite algebra lemma

On 28 independent Boolean coordinates in seven groups of four, set each capital letter equal to $\phi$ on its own group. Write $J=AB+CD$ on 16 coordinates and $H=RTU$ on the other 12. For every multilinear $L$ of degree at most two,

$$
\deg((J+H)L)\le5\quad\Longrightarrow\quad L=0. \tag{2}
$$

**Proof.** Split variables into the outer 16 and inner 12. For each nonconstant outer monomial occurring in $L$, its coefficient is affine in the inner variables. The product of $H$ with a nonzero inner affine form has degree at least six. A nonzero constant gives degree six. For a linear part, multiplying any one chosen variable by the opposite pair in its group of four and one pair in each other inner group gives a degree-seven monomial. It has a unique source because a triple in a four-bit group contains exactly one complete designated pair. Thus it cannot cancel.

The term $JL$ has inner degree at most two, so the high inner degrees just obtained cannot be cancelled by it. This excludes every nonconstant outer monomial in $L$. Now $L$ uses only inner variables. A nonzero quadratic part would give bidegree $(4,2)$ in $JL$, absent from $HL$. Hence $L$ is affine, and the same degree-six or degree-seven argument eliminates it. $\square$

The lemma holds after any translation of the 28 bits, as complementing coordinates is an invertible degree-preserving substitution. Equivalently, the matrix of multiplication by $J+H$ followed by deletion of degrees below six has rank $1+28+\binom{28}2=407$ on degree at most two.

## 4. A projection that keeps multiplication by full blocks

Take 28 disjoint blocks of $a$ Boolean variables. Write $w_j$ for the product of every variable in block $j$. For clarity, write $v_j$ for an independent formal bit representing this product. Define a **linear** projection $\pi$ on squarefree monomials by

$$
\pi(m)=\prod_{j:\,w_j\mid m} v_j .
$$

A nonempty proper subset of a block contributes one, just as an empty subset does. Two facts suffice.

- $\deg(\pi F)\le\lfloor\deg(F)/a\rfloor$.
- $\pi(G(w)F)=G(v)\pi(F)$ for any polynomial $G$ in the full block products.

For the second identity, multiplying a monomial by a full block forces that block to be complete and does not change any other block. Extend linearly. This property alone is used. The projection is generally **not** multiplicative on two arbitrary partial monomials.

## 5. Proof on the original public cube

We first show a multiplication bound on the formal cylinder. For $\ell\in\mathcal R_{3a-1}$,

$$
p\ell\in\mathcal R_{6a-1}\quad\Longrightarrow\quad\ell=0. \tag{3}
$$

Assume $\ell\ne0$ and choose a nonzero tensor monomial of maximum degree, with row support $S$ in the unfixed rows. The constant case allows $S=\varnothing$.

For each slot, choose four distinct repetitions avoiding both the fixed rows and $S$, one for each payload basis vector. This is possible by the table hypothesis, since each forbidden row can exclude at most one repetition. In each chosen repetition take an address $(I,J)$ with the required entry. Set every predicate outside $I,J$ in that repetition to zero. Within $I,J$, restrict each of the $a$ rows to a pair of letters giving both predicate values. As all address sets have the same size, only the chosen term can remain. It contributes exactly the intended basis vector times the full product of its block of $a$ Boolean variables.

Hold all other rows at arbitrary fixed values for now. Thus on this slice the 28 payload bits are exactly $w_j+c_j$ with constants determined by the other rows. Apply the projection of section 4. We obtain

$$
\pi(p\ell)=(J+H)(v+c)\,\pi(\ell),\qquad
\deg\pi(\ell)\le2,\qquad \deg\pi(p\ell)\le5 .
$$

Equation (2) forces $\pi(\ell)=0$ for every setting of the other rows. In this argument $\ell$ on the right is the restricted function. Restricting one row to two letters cannot increase its row degree.

**Why the projection cannot erase the chosen coefficient.** Leave the rows of $S$ symbolic and fix any remaining rows outside the blocks. The projection acts only inside the blocks. The coefficient originally chosen on $S$ is unchanged. Any other term contributing to that same coefficient would have to contain the same tensor factors on all rows of $S$ and at least one additional row, contrary to maximality. Hence the projected polynomial cannot vanish for every setting of $S$. This proves (3). The restrictions inside the 28 repetitions were made *after* passing to a formal identity. They need not be realizable on balanced words.

To finish (1), use $b^2=b$ to write $Q=Q_0+b\ell$ with $Q_0\in\mathcal R_{2d}$ and $\ell\in\mathcal R_d$. On $N\cap B_0$ this gives $Q_0+p\ell=0$. The latter polynomial has degree at most $6a+3a-1=18k-1$, so by the host hypothesis the identity holds everywhere on $B_0$. Now $p\ell=Q_0$ has degree at most $2d=6a-2$, and (3) forces $\ell=0$. Then $Q_0=0$ on $B_0$ too. $\square$

The order of the argument matters. It uses no assumption that one can fix the hidden coordinates, preserve transfer, and still vary the public rows independently.

## 6. What an actual producer must do

If $b$ were supplied, a single appended product $RT$ would allow the exact readout $b+AB+CD+(RT)U$. Equation (1) shows why even the large collection of low-degree observations cannot exclude this step. Giving $b$ away changes the computational problem. It is the only ingredient here for which we have provided no efficient construction.

There is a separate necessary condition on a real trace, using just the host hypothesis. Let $B_0$ contain a positive, let $D'=D_0-t$, and let $1\le j\le D'$. Starting from raw public inputs, suppose a trace of ANDs of affine combinations has a final linear span $V$ containing the masked answer on the promise. Measure the number of independent directions on **negatives alone** beyond all degree-$j$ observations by

$$
r_j=\dim\left(
\frac{(V+\mathcal R_j)|_{N\cap B_0}}{\mathcal R_j|_{N\cap B_0}}
\right).
$$

Then

$$
\boxed{(r_j+2)j>D'.} \tag{4}
$$

**Proof.** Retain each appended product that increases this quotient dimension in chronological order. Each skipped product agrees on negatives with a degree-$j$ polynomial plus a linear combination of earlier retained products. If $(r_j+2)j\le D'$, induction promotes every skipped equality to the entire cylinder.

Indeed, with $l$ retained products so far, the two operands of the next gate are sums of degree-$j$ functions and these $l$ retained wires. Their product has degree at most $(l+2)j$. To see this, treat degree-$j$ terms as base symbols and substitute the retained products backwards in reverse order. A retained wire occurs at most once per monomial by Boolean reduction, so eliminating it increases the number of factors by at most one. This includes products with shared ancestors. For a skipped gate both sides of the claimed equality now have degree at most $D'$, and transfer applies. For a retained gate keep its actual expression and continue.

Consequently the claimed linear output has formal degree at most $(r_j+1)j$ on the cylinder. Its difference from $p$ has degree at most $D'$ and vanishes on the negatives. It must vanish on the positive as well, a contradiction. $\square$

The rank condition holds on every allowed cylinder containing a positive. It uses acyclic production, while (1) treats observations as given. The bound scales as $D'/j$ and does not exclude polynomial-size traces. It does not by itself improve the gate count in the earlier notes.

## 7. Conclusion and reproducibility

This gives an exact boundary for the observation test in sections 17–18 of the source manuscript. The result is conditional on the specified raw transfer hypothesis for the host. The algebra and table restriction are independent of that probabilistic host proof. The result does not prove or disprove the existence of the acyclic prefix in equation (22), and neither inclusion nor separation of NP and P/poly follows.

Run `python3 -B checks/slots/check_threshold.py` from this research directory. The [check](checks/slots/check_threshold.py) uses the Python standard library. It computes the full finite rank in (2) over the binary field, checks the single-block projection rule through block size 12 and verifies the final readout. The [recorded output](checks/slots/threshold_results.txt) also includes the independent control below. The check does not sample a random host or establish the asymptotic host hypothesis.

## 8. A separate control on designed hosts

The same cubic expression can hide an arbitrary circuit until its last product in a different problem. This control uses **seven independent input bits**. In the nine-letter problem the seven factors are functions of the public rows, and the unknown output is the pivot itself.

Let $F$ range over formulas for which the first variable is forced and a satisfying assignment exists. Write $f(F)$ for the forced value. The [designed-host reading and self-reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/papers/image-hardness/main.tex#L2011-L2083) show why a polynomial-size circuit family for this promise is equivalent to $\mathrm{NP}\subseteq\mathrm{P/poly}$. In the forward reduction try each successive forced decision with the preceding choices pinned. When both values extend, either answer is safe. Check the completed assignment at the end. Conversely, circuits deciding satisfiability with a pin can read any forced bit.

On this promise, define $g(F,s)=f(F)p(s)$ with $s=(A,B,C,D,R,T,U)$ free. Suppose we have a polynomial-size circuit for $f$. Expose every wire of the circuit on $F$ and append $fA,fC,fU$ as products. For fixed $F$ the entire observed prefix is affine in $s$. Every quadratic readout that vanishes on the negatives of $g$ vanishes for this $F$ whenever $p(s)=0$.

**Why these zeros suffice.** A quadratic in $s$ vanishing on the zeros of $p$ must vanish everywhere. Fix $(R,T,U)\ne(1,1,1)$. The restriction vanishes whenever $AB+CD=0$. Testing the zero word, the four unit words and the pairs other than $AB,CD$ kills the constant, linear and cross terms. Testing $1111$ makes the coefficients of $AB$ and $CD$ equal. These two coefficients are constants since the total degree is at most two. The other coefficients are polynomials of degree at most two in $R,T,U$ vanishing except possibly at $111$. They vanish there too, since the indicator of that point has degree three. Finally at $R=T=U=1$, the zero condition tests $AB+CD=1$ and kills the common coefficient. Thus the 76 zeros have the same quadratic rank 29 as all 128 inputs.

Every positive consequently survives until the final gate $RT$. After it the quadratic readout

$$
(fA)B+(fC)D+(RT)(fU)=g(F,s)
$$

removes every positive. Conversely, fixing $s$ with $p(s)=1$ in a polynomial trace with an exact final readout gives a polynomial circuit for $f$. This proves an equivalence for the guarded task with an exact readout on its promise. It imposes no extra transfer condition on cylinders. The case $g=f p$ does not construct the required $b=f+p$ for the original host.
