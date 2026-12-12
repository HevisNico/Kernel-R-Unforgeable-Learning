# Kernel R · Joint tests on public rows

*Proposed proof for independent review · 12 December 2026*

## 1. The question and the result

The prefix in [Arbitrary overlaps, §8.3](arbitrary-conjunctions.md) computes
$$
                      W_j=\prod_{i=1}^j(x_i+y_i)
$$
on distinct public rows. It produces many independent directions outside every small dictionary of unary conjunctions on the actual negative promise. Does that ability let a circuit eliminate many positives?

Here each factor can be an arbitrary table on a **pair**. Within each product take disjoint pairs. Different products can use different pairings, chosen after seeing the host. For any fixed $0\le\gamma<5/7$, allow $O(n^\gamma)$ possible partners per row across the products. An XOR of $\exp(\kappa(\ln n)^2)$ products, for a sufficiently small fixed $\kappa>0$, still has negligible positive mass if it vanishes on the negatives. There is no bound on the length of a matching other than the number of row names. A quadratic readout of polynomially many such products is included. This covers the displayed prefix even at lengths beyond the raw degree bound.

Without a partner bound, §7 gives a necessary pattern of pairs at a gate whose substitution changes the final answer. The pattern counts distinct outside rows reaching the same small set of inside rows.

We combine the list contraction of [Two closures](two-closures.md) with the final private cells of [Shared products, §2](shared-products.md). The new step is how to impose equalities when a rejected test meets both a frequent row and an infrequent one. Fixing only frequent rows can leave a monomial supported entirely on them. We sample the two parts of the neighborhood at different rates. The proof uses the ordinary tensor basis on individual rows throughout.

### 1.1. The laws and the terms

Use $G=A_5$, $q=60$ and $m=100n^2$. The host samples $m$ independent uniform ordered nine-tuples of distinct positions in $[n]$. Row $E$ reports the ordered product $Y_E(z)$ of the indicated letters of $z\in G^n$. The formal cube $X=G^m$ also contains arrays without a preimage. Work over $\mathbb F_2$. Row degree counts distinct rows in the tensor basis of 1 and all indicators except one per row. Changing the omitted letters preserves upper bounds on degree, including degree outside a specified set.

Fix the pivot in advance. Use either pin law $\nu_v$ with the pivot letter set to $v$.

- All other letters are independent uniform. We also allow conditioning on eligibility, meaning an identity frequency in $[1/120,1/30]$ and generation of $G$ by the letters of frequency at least $1/54000$.
- Fix in advance a partition into full cells of 60 and a possible remainder, with the pivot in a full cell. Fix a permutation in its cell for each pin, and fix any remainder to nonidentity letters. Use independent uniform permutations of $G$ in the other cells. These words are eligible for large $n$ and balanced if $60\mid n$.

The laws on arrays are the images under $Y$. Write $U_X$ for uniform independent formal letters. Give the representation
$$
                    P=P_0+\sum_{j=1}^S M_j .                         \tag{1}
$$
The polynomial $P_0$ has row degree at most $d$. For each term specify a set of rows $W_j$ and a family $\mathcal D_j$ of $r_j$ pairwise disjoint nonempty subsets $D\subseteq W_j$ of size at most $k$. Each $D$ has one forbidden tuple $a_{jD}\in G^D$. We require
$$
 \begin{aligned}
    |W_j|&\le \tau r_j,  &\deg_{[m]\setminus W_j} M_j&\le b,\\
    y_D=a_{jD}&\ \Longrightarrow\ M_j(y)=0
                   &&(D\in\mathcal D_j,\ y\in X).
 \end{aligned}                                                       \tag{2}
$$
The outside degree bound applies to each monomial. It allows arbitrary dependence on $W_j$ subject to the zeros in (2). For $r_j=0$ the term is simply of degree at most $b$.

Join two row names if they occur together in some chosen $D$, taking the union over terms. Call this the partner graph. Only the disjoint witnesses to (2) contribute edges. There is no graph restriction on the polynomial coefficients. For instance, for a product of proper tests on disjoint sets of size at most $k$, take one rejected tuple per test and $\tau=k$. Extra factors on the same rows are free. Terms may overlap arbitrarily across the sum.

### 1.2. Transfer

**Theorem 1.** Fix an integer $k\ge1$, constants $C\ge1$, $\gamma\ge0$ and
$$
                       (k-1)\gamma<\alpha<5/7,\qquad \alpha>0 .
$$
Let $\tau\ge k$ be constant or bounded by a fixed power of $\ln n$. Put
$$
 \epsilon=\tfrac1{16}\min\{5/7-\alpha,(\alpha-(k-1)\gamma)/k\},\qquad
 d=\lceil n^\alpha\rceil,\qquad L=\lceil n^{\alpha+2\epsilon}\rceil .
$$
For constants $\eta,c,\kappa>0$ depending only on the fixed parameters, take
$$
 b=\lfloor\eta d/100\rfloor,\qquad
 S\le \exp\!\left(\frac{\kappa(\ln n)^2}{\ln(2+\tau)}\right).
$$
With probability $1-o(1)$ over the host, simultaneously for all (1)–(2) with partner graph of maximum degree at most $Cn^\gamma$, and all pins $v,w$,
$$
 \boxed{\quad \nu_v(P=1)\le e^{-L}\quad\Longrightarrow\quad
     \max\{\nu_w(P=1),U_X(P=1)\}\le e^{-cd} .\quad}                  \tag{3}
$$
All descriptions can depend on the host. For $S\le n^h$ and constant $\tau$, the premise $e^{-C_h d}$ suffices for a sufficiently large $C_h$.

Take $w=e$ and a fixed $v\ne e$ for the identity bit. The formal conclusion also controls descriptions that are specified only on one pin. The graph condition can be checked separately for each application of the theorem.

## 2. Two slopes near nine halves

We give the host argument to specify how the two earlier proofs fit together. For independent letters a free cell is a nonpivot position. In the permutation experiment it is an unfixed full cell. Write $U(A)$ for the free cells touched by row names $A$ and $B=60!$ for an upper bound on the number of equiprobable states in a free cell.

Put $s=9/2$, $R=\lfloor n^{\alpha+3\epsilon}\rfloor$. Choose $0<\eta<1/4$ small enough that
$$
                 \alpha+3\epsilon<\frac{5/2-2\eta}{7/2-2\eta}.
$$
With high probability
$$
                  |U(A)|>(s+2\eta)|A|
                      \qquad(0<|A|\le R).                           \tag{4}
$$
Indeed, for $u$ rows each slot has conditional probability $O(u/n)$ of hitting a fixed cell or one already seen. A violation takes at least $(9/2-2\eta)u$ such marks. Counting patterns and row sets costs at most
$(C' u^{7/2-2\eta}/n^{5/2-2\eta})^u$, summable to $o(1)$. Fix a host satisfying (4) for the stated experiments. Every subfamily of at most $R$ rows has a free cell visited by just one slot if nonempty. Peeling at such a slot gives independent uniform public letters on those rows before conditioning on eligibility. In a free permutation a single specified position is uniform.

For $u\in\{s,s+\eta\}$ use $C_u(A)$ for the largest maximizer by inclusion over $|J|\le R$ of
$$
                         u|J|-|U(J)\setminus U(A)|.
$$
Write $C_0(A)=C_s(A)$ and $C_+(A)=C_{s+\eta}(A)$, using the corresponding slope in the objective. All seeds have size $O_\eta(L)$ or smaller. Comparison with the empty set and (4) bound every maximizer by $9|A|/\eta$, so a fixed number of these sets fit below $R$. Supermodularity gives a largest maximizer. It contains $A$ since adjoining any missing seed row increases the score. Put $g=\lceil9/\eta\rceil$.

For either slope $u$ and $K=C_u(A)$, maximality gives
$$
         |U(J)\setminus U(K)|>u|J| \qquad
         (\varnothing\ne J,\ J\cap K=\varnothing,\ |J|+|K|\le R).      \tag{5}
$$
If $U(D)\subseteq U(K)$, then $C_u(D)\subseteq K$. Compare the maximizer for $D$ with its intersection with $K$ and apply (5). In particular each closure is monotone and idempotent on the sizes used here. Comparing $V=C_0(J\cup F)$ with $V\cap C_+(J)$ gives
$$
             |C_0(J\cup F)\setminus C_+(J)|\le 9|F|/\eta .          \tag{6}
$$
Indeed at most $9|F|$ cells outside $U(C_+(J))$ are free of charge in the comparison. The lower bound (5) at slope $s+\eta$ pays the difference. We will charge both imposed rows and the outside part of a coefficient to $F$ in (6).

### 2.1. Forcing a closure

Fix any omitted letter per row. For nonzero $Q$ of degree $O_\eta(L)$, choose an inclusion-maximal $K$ among the $C_0$-closures of supports of its nonzero monomials. We can demand that $K$ contain a prescribed set if some support closure contains it. A maximal such choice is still maximal overall.

At pin $v$ there is a binary mixed difference on cells of $U(K)$ and a background on the rest of $U(K)$ such that

1. the difference of $Q(Y)$ is one for every setting outside $U(K)$,
2. any function of rows $D$ with $|D|=O_\eta(L)$ contributing a nonzero difference satisfies $K\subseteq C_0(D)$.

A difference sums over both chosen states of every selected cell. For the empty closure use ordinary evaluation of the constant one.

To see the claim, start with all supports of closure $K$. In their union mark an unmarked row having a free cell visited at just one slot in that union. Keep only the supports containing the row. Repeat until no such row remains. Let $J$ be the final union and $T$ **all** its singleton cells. Every marked row keeps its original singleton, every cell in $T$ belongs to a marked row, and every discarded support of this class misses a cell of $T$.

Suppose $T\subseteq U(D)$ and put $J'=J\setminus C_0(D)$. Every cell of $U(J')\setminus U(C_0(D))$ occurs at least twice in $J$, both times in $J'$. Thus there are at most $9|J'|/2$ such cells. Equation (5) forces $J'=\varnothing$. A retained support now gives $K\subseteq C_0(D)$. This proves the second assertion and excludes every other closure class of $Q$ by maximality.

For the first assertion, group the retained monomials by their nonconstant indicators on the marked rows. Some coefficient on the unmarked rows is nonzero. Realize a value making it one by peeling those rows, which avoid $T$. Fix all other background states in $U(K)$. On a marked row with $j\ge1$ private slots, differences span all 59 indicator directions. Indeed in $\mathbb F_2[G]$ the augmentation ideal $\mathfrak a$ satisfies $\mathfrak a^2=\mathfrak a$ since $g\mapsto g-1\bmod\mathfrak a^2$ is additive and $G$ is generated by elements of order three. Products of $j$ slot differences with fixed invertible letters interleaved span $\mathfrak a^j=\mathfrak a$. Deleting the omitted coordinate is an isomorphism on this ideal. Private cells are independent across marked rows. Multilinearity of the nonzero tensor gives a choice of differences with value one. This is the filtering argument of [Shared products, §§2.3–2.4](shared-products.md) applied also to row sets $D$ outside the polynomial.

## 3. Imposing equalities on both sides of a test

Work first before conditioning on eligibility. For a formal anchor $y^*$ omit $y_E^*$ at row $E$. Call $D\in\mathcal D_j$ rejected when $y_D^*=a_{jD}$. Preselect $\min(r_j,L)$ witnesses of each term. Call the anchor regular if for every $r_j\ge d$ at least $\min(r_j,L)/(2q^k)$ of its preselected witnesses are rejected.

For $y^*$ from either unconditioned pin or $U_X$, the chance of irregularity is at most
$$
                          S e^{-d/(8q^k)} .                          \tag{7}
$$
Within a term the preselected sets are disjoint, involve at most $kL<R$ rows, and each hits its forbidden tuple with probability at least $q^{-k}$. Apply the lower Chernoff bound and sum over terms. Only one representation is in use at a time on the fixed host.

For $F$ a set of imposed rows write $P|_F$ for substitution of the anchor there, and $I_F=[y_F=y_F^*]$. Three facts hold on the formal cube.

- Substitution drops the monomials touching $F$ and keeps every other coefficient.
- Every nonzero monomial of $M_j$ must meet every rejected $D$. Indeed substituting the anchor on $D$ gives zero by (2). The same statement holds for surviving monomials after substitution on $F$.
- If a corner agrees with the anchor on a rejected $D$, every such monomial vanishes at the corner. Agreement of test **verdicts** would be insufficient. For $x+y$ at anchor $00$ and corner $11$ both values are zero, yet both monomials are one at the corner.

### 3.1. The step that uses the partner graph

Let $Z\subseteq H$ be sets of rows, with $|H\setminus Z|\le gL n^\epsilon$. We want to kill every term with at least $d$ rejected witnesses disjoint from $Z$ and meeting $H$. This includes witnesses crossing from $H$ to its complement. For instance, for $\prod_{i=1}^t(x_i+y_i)$ at the zero anchor and $H$ the $x$ rows, no pair lies inside $H$. The monomial $\prod_i x_i$ uses no outside row.

There is an $F'$ disjoint from $Z$, of size at most
$$
                    2(1+C)gL n^{-3\epsilon},                        \tag{8}
$$
containing a complete rejected witness of every qualifying term. Sample rows of $H\setminus Z$ independently at rate $n^{-4\epsilon}$ and their neighbors outside $H$ at rate $n^{-\gamma-4\epsilon}$, independently of the first part. The expected size is at most half of (8). Each qualifying witness has at least one row in the first part and at most $k-1$ in the second. Its chance of full selection is at least
$$
                         n^{-4k\epsilon-(k-1)\gamma}.
$$
Within each term these events are independent. The chance of missing some qualifying term is at most
$S\exp(-d n^{-4k\epsilon-(k-1)\gamma})=o(1)$ by the choice of $\epsilon$. Markov's inequality gives the simultaneous size bound with positive probability. The sample is used only for existence after the anchor is fixed.

## 4. Carrying a coefficient

Assume a regular anchor with $P(y^*)=1$. We will contradict the premise of (3) at pin $v$. The iteration keeps imposed rows $F$ and a support $A$ of some nonzero monomial of $P|_F$. Start with both empty. Define
$$
 \begin{aligned}
 Z&=C_0(A\cup F),\\
 \mathcal J(Z)&=\{j: |W_j|\le L,\quad |Z\setminus C_+(W_j)|\le d/4\},
                 \qquad N=|\mathcal J(Z)|.
 \end{aligned}
$$
Put $\theta=n^{-\epsilon}$. Take $H$ to be $Z$ together with the rows occurring in at least $\theta N$ of the candidate closures $C_+(W_j)$. Use just $Z$ if $N=0$. Counting incidences gives $|H\setminus Z|\le gL/\theta$. Call rows outside $H$ light.

Choose $F'$ by §3.1 for **all** terms of (1). Set $\widehat F=F\cup F'$. No row of $A$ is imposed, since $A$ avoids $F$ and lies in $Z$. In $P|_{\widehat F}$ keep exactly the monomials with at most $d$ light rows, obtaining $Q_0$. Form
$$
                             Q=I_{\widehat F}Q_0 .
$$
The support $A$ survives in $Q_0$. In the anchored basis
$I_{\widehat F}=\prod_{E\in\widehat F}(1+\sum_{g'\ne y_E^*}[y_E=g'])$.
Since $Q_0$ avoids the imposed rows, $A\cup\widehat F$ occurs in $Q$, with closure containing $Z$.

For any term contributing a monomial of $Q_0$, count its rejected witnesses.

1. At most $|Z|$ meet $Z$.
2. Fewer than $d$ avoid $Z$ and meet $H$, by the choice of $F'$.
3. At most $d$ lie wholly outside $H$, since each meets the monomial and they are disjoint.

Consequently, by regularity, $\min(r_j,L)\le 2q^k(|Z|+2d)$, also if $r_j<d$. The right side will be below $L$. By (2) we have
$$
               \deg Q\le 2\tau q^k(|Z|+2d)+b+|\widehat F| .         \tag{9}
$$
This includes $P_0$. Choose $K$ by §2.1 for $Q$ with $Z\subseteq K$ and put $u=|K|$. Then $u\le g\deg Q$.

### 4.1. A disagreement at the same corners

Use the background and corners from §2.1, with one common random draw outside $U(K)$ under the unconditioned pin $v$. Each corner imposes states of probability at least $B^{-9u}$ and there are at most $2^{9u}$ corners. Let $p_v$ be the unconditioned probability of $P=1$. The chance of any occurrence is at most $(2B)^{9u}p_v$.

Put $M=\lceil 10^4 q^{2k}(u+d)\rceil$. We will have $M<L$. For every term with $r_j\ge M$, select $\lceil M/(2q^k)\rceil$ rejected witnesses, available by regularity. At pin $v$ before imposing a corner the probability of missing the anchor tuple on every selected witness of this term is at most $\exp(-M/(2q^{2k}))$. Their union uses at most $kL$ rows. Conditioning on any corner and then summing gives a total failure probability at most
$$
        (2B)^{9u}\left(p_v+S\exp(-M/(2q^{2k}))\right).               \tag{10}
$$
This is below one by §5. No independence after imposing the corner is required.

Choose a common outside draw avoiding both failures. Every corner has $P=0$. At each corner every term with $r_j\ge M$ has all its anchored monomials zero, including after substitution, by §3. The matching witness need not be the same at different corners.

Now $I_{\widehat F}(P|_{\widehat F})=I_{\widehat F}P$. Its difference is zero, while that of $Q$ is one. Thus some nonzero monomial of $P|_{\widehat F}+Q_0$, multiplied by $I_{\widehat F}$, has difference one. Let $A'$ be its support before the multiplication.

- $D'=A'\setminus H$ has more than $d$ rows. The monomial cannot come from $P_0$.
- It is nonzero at some corner, so it comes from a term with $r_j<M$. Hence $|W_j|\le\tau M$ and $|A'\setminus W_j|\le b$.
- By §2.1, $Z'=C_0(A'\cup\widehat F)$ contains $K$, hence $Z$.

The indicator in this argument lets a new equality touch a cell used by a difference. It would be unjustified to require every corner to satisfy all the equalities.

### 4.2. The smaller list

Take $A',\widehat F$ as the next state. For the contributing term just found, $\tau M<L$ and
$$
       |Z'\setminus C_+(W_j)|
       \le 9\big(b+|\widehat F|\big)/\eta<d/4                        \tag{11}
$$
by (6), monotonicity and the budgets below. Thus $\mathcal J(Z')$ is nonempty. It is contained in $\mathcal J(Z)$, which rules out $N=0$ at once. Each new member contains all but at most $d/4$ of $D'$ in its larger closure. Every row of $D'$ was light. Counting these incidences gives
$$
            1\le |\mathcal J(Z')|
            \le \frac{|D'|\theta N}{|D'|-d/4}\le 2\theta N .         \tag{12}
$$
In particular we never count the individual monomials of a coefficient polynomial.

## 5. Budgets

Take
$$
 A_*=10^8 g^2 q^{3k}(1+\tau)^2,\quad
 \lambda=\frac{\epsilon^2}{16\ln A_*},\qquad
 t_*=\left\lceil 4\lambda\ln n/\epsilon\right\rceil+2 .
$$
Choose $\kappa$ so small that $\kappa/\ln(2+\tau)\le\lambda$ uniformly for $\tau\ge k$. Through $t_*$ steps the cumulative bound (8) gives
$$
                |\widehat F|=O(t_* L n^{-3\epsilon})=o(d).
$$
Hence (11) holds since $9b/\eta\le 0.09d$. Applying (9) and the bounds on $u,M,Z'$ in that order gives
$$
 \max\{2q^k(|Z|+2d),\ \deg Q,\ u,\ \tau M,\ |Z'|+d\}
                     \le A_*(|Z|+d) .
$$
For the last quantity use $|Z'|\le g(\tau M+b+|\widehat F|)$. These bounds follow successively, starting with the bound on $2q^k(|Z|+2d)$ before using regularity to bound $r_j$. From the empty initial closure every bound needed during the iteration is at most
$$
                A_*^{t_*+1}d\le A_*^4 n^{\epsilon/4}d=o(L),
$$
since $A_*$ is at most polylogarithmic. This justifies the size conditions inductively. In (10), $p_v\le 2e^{-L}$ suffices as $u=o(L)$, $\ln S=o(d)$ and $5000>9\ln(2B)$.

Finally $S(2n^{-\epsilon})^{t_*}<1$ for large $n$ by $\ln S\le\lambda(\ln n)^2$. This contradicts (12). Every regular anchor must therefore have $P=0$, and (7) proves (3). For $S\le n^h$ and constant $\tau$, take just $\lceil 2(h+1)/\epsilon\rceil+1$ steps. Then $u=O_h(d)$ and a sufficiently large $C_h$ suffices in (10). In the independent experiment eligibility fails with probability $e^{-\Omega(n)}$ by concentration of the 60 letter counts. Removing this conditioning at the premise and restoring it at the conclusion costs at most the indicated slack and a factor two respectively. This proves Theorem 1. $\square$

## 6. What this implies for traces

### 6.1. A separate description for each wire

Fix constant $\tau$ and the other parameters of Theorem 1. Consider a polynomial-size acyclic circuit of fan-in at most two with public indicators as inputs. Use the eligible promise or, on multiples of 60, the balanced promise. At each wire allow an XOR of at most
$$
                          \exp(\kappa'(\ln n)^2)
$$
terms satisfying (2) with outside degree at most $\lfloor b/2\rfloor$. A raw polynomial of that degree can count as one term with empty $W_j$. **Each wire may choose its own partner graph**, of maximum degree $Cn^\gamma$, and its own witnesses. Require agreement only on the negatives. The following holds for sufficiently small constant $\kappa'>0$.

**Corollary 2.** An exact circuit for the true pivot must have an intermediate wire with no such description on the negatives. In fact, if all intermediate wires have descriptions and the output vanishes on the negatives, it accepts at most $e^{-\Omega(d)}$ of the positive law.

To multiply two terms, take the union of their row sets and keep the witnesses of the larger set. They remain valid zeros of the product. The ratio in (2) is at most $2\tau$, the outside degree at most $b$, and no new partner edge is needed. This works even if the two witness families cross.

Model the inputs exactly and the output by zero. At each gate take the discrepancy between its description and its Boolean rule on the described parents. Each vanishes on negatives. A two-input rule is a quadratic, so its discrepancy uses at most $4(1+\exp(\kappa'(\ln n)^2))^2$ terms, with constants $2\tau$ and $3C$. Apply (3) at a common negative pin to each discrepancy and sum over gates. Except on this exceptional set, induction in circuit order identifies every described value with the true computation. The output there is zero. This proves the corollary.

The argument bounds discrepancies that can actually change the final answer as well. Start with all gates computed by their rules. In topological order replace the value of one gate at a time by its description evaluated on the public array, recomputing the rest. A change at that step requires its discrepancy to be one since the parents have already been replaced. An exact computation ending at the constant zero would require a change on every positive. This is the substitution test of [Shared products, Appendix A](shared-products.md) with a different representation class.

### 6.2. Loss with a common dictionary

Give a trace a polynomial dictionary of functions (2) with constant $\tau$, including 1 and all inputs. Here use one partner graph for the dictionary. Let $V$ be the final span of the inputs and polynomially many products of affine forms of earlier values. Let $p$ be the dimension of $V$ on the negatives modulo the dictionary span there. For a dictionary of size at most $n^h$ take
$$
                 p\le c_h\frac{\ln n}{\ln\ln n},\qquad
           \text{outside degree per entry}\le\left\lfloor\frac{b}{p+2}\right\rfloor
$$
for sufficiently small $c_h>0$. Then
$$
 \Pr_{\nu_e}[\text{some quadratic on }V\text{ zero on all negatives is one}]
                              \le e^{-\Omega(d)} .                   \tag{13}
$$
This bounds the mass of any one loss ending at the prefix. For $p=0$ one may instead allow a dictionary of size $\exp(\kappa'(\ln n)^2)$ with sufficiently small $\kappa'$.

Indeed retain chronologically just the $p$ products independent on negatives modulo the dictionary and previous retained values. Model these products by their rules and skipped products by linear representations on negatives. Test all skipped discrepancies and a basis of the sound quadratic readouts, as in [Arbitrary overlaps, §8.2](arbitrary-conjunctions.md). There are polynomially many tests since the actual trace has polynomial length. Each test vanishes on negatives.

Eliminating a retained product backwards increases the dictionary degree bound by at most one by Boolean idempotence. Thus each test uses at most $(1+n^h)^{p+2}$ terms for a polynomial dictionary. A product of at most $p+2$ entries uses their union as its row set and the witnesses of a largest member. Now $\tau$ increases to $(p+2)\tau$, the partner graph stays fixed and the outside degree is at most $b$. The count fits Theorem 1 for small $c_h$. For $p=0$ use just the square of one plus the dictionary size and constant $2\tau$. A union bound and chronological agreement give (13).

In particular a polynomial dictionary of products on disjoint pairs, with different matchings but the stated partner bound, admits free quadratic mixing. Prefixes of the $W_j$ in §1 use just one partner per row. Their high rank against unary dictionaries no longer escapes (13).

### 6.3. A cheap value still escapes the new test

The majority construction in [Shared products, §7](shared-products.md) also tests this stronger representation claim. The following argument allows the witnesses to be chosen after the proposed dependence is known. Fix $\alpha<\xi<\beta<5/7$. Take the largest odd $\ell\le n^\xi$ and form the majority $H_*$ of one nonconstant bit on each of $\ell$ distinct rows. On $n$ further distinct rows take balanced Boolean tables $y_1,\ldots,y_n$ (30 letters per value) and append $H_* y_j$.

This takes $O(n)$ gates by binary counting with carry compression. All intermediate gates for the majority use only its $\ell$ rows. Every quadratic at any prefix has row degree at most $2(\ell+1)$. Apply §2.1 using exponent $\beta$ to any nonzero such polynomial. A nonzero corner on the negative pin exists, and fixing its $O(\ell)$ cells has probability at least $B^{-O(\ell)}$ before conditioning. This exceeds the ineligibility probability. Hence no positive is lost, even on the full promise.

**Claim.** On negatives, no nonempty sum $H_* B_*$ of these flag products, with $B_*=\sum_{j\in J} y_j$ for nonempty $J$, is a sum of the form (1) at exponent $\alpha$, for a sufficiently small choice of its term constant. This gives $n$ independent directions modulo any single dictionary within those budgets.

Suppose such a representation exists. Apply (3) at exponent $\beta$ to the difference, including $H_* B_*$ in the free raw polynomial. Its degree is at most $\ell+1$. The smaller outside degree budget fits too. Use the smaller of the two allowed term constants. The representations disagree on at most $e^{-\Omega(n^\beta)}$ of $X$.

Independently fix each majority row with probability $1/8$ and every other row with probability one. Assign independent uniform letters to the fixed rows. With probability tending to one, all the following hold.

- At most $\ell/4$ majority rows are fixed.
- The two functions agree on **every** completion. For each fixed set of free rows the expected number of disagreements is at most $q^\ell e^{-\Omega(n^\beta)}=o(1)$.
- Every term with $|W_j|\ge\ell/8$ vanishes on every completion. It has at least $\ell/(8\tau)$ disjoint witnesses. Each is entirely fixed at its forbidden tuple with probability at least $(8q)^{-k}$ independently within the term. The union bound costs at most $S\exp(-\ell/(8\tau(8q)^k))=o(1)$.

Also $B_*=1$ with probability $1/2$, so choose a restriction with all these properties. Each remaining term has degree at most $\ell/8+b$, and $P_0$ has degree at most $d$. Both bounds are strictly below $\ell/4$ eventually. Restrict each free majority row to two letters giving the two bit values. With $t\le\ell/4$ fixed bits and $a$ of them one, the threshold is $(\ell+1)/2-a>\ell/4$ and is attainable. A polynomial of degree less than this threshold vanishing below it is identically zero by triangular inversion on Boolean subsets. This contradicts the threshold function. The claim follows.

Thus even a cheap trace can escape the wire condition and lose no positives. The argument does not control arbitrary subsequent products of these values, or matchings with unrestricted partner graphs. The missing step for unrestricted circuits is still a bound on detection by such traces. There is no complexity-class separation here.

## 7. A necessary pattern without the partner bound

For pairs we can say what a failure of §3.1 would require. The following conclusion has **no maximum degree assumption**. Use $k=2$ and set $\gamma=0$ only to define $\epsilon$ and the numerical budgets. Write
$$
             t=\lfloor n^{\alpha-8\epsilon}\rfloor,\qquad
             a=\lceil d/2\rceil .
$$

**Proposition 3.** Suppose (1)–(2) satisfy the size and degree budgets of Theorem 1 and $\nu_v(P=1)\le e^{-L}$. At every regular anchor accepted by $P$, there is a set $H$ of $O(n^{\alpha+3\epsilon})$ rows and $t$ distinct term indices. In each indexed term one can select $a$ rejected pairs crossing from $H$ to its complement. All $ta$ outside endpoints are distinct **across the entire selection**. The inside endpoints are distinct within each term.

**Proof.** Run the proof at this anchor with the following rule. Whenever possible, take any set $F'$ disjoint from $Z$ of size at most $4gL n^{-3\epsilon}$ containing a complete rejected witness of every term having at least $d$ rejected witnesses disjoint from $Z$ and meeting $H$. This is precisely the property used after (8). If the choice always succeeds, (12) gives the same contradiction as before. Thus we reach a step where no such set exists. The size of $H$ follows from $|Z|=o(L)$ and the incidence bound.

Fix **any** $X'\subseteq [m]\setminus H$ of size at most $\lfloor n^{2\alpha-8\epsilon}\rfloor$. Sample $H\setminus Z$ at rate $n^{-4\epsilon}$ and $X'$ at rate $n^{-\alpha+6\epsilon}$. The expected cost is at most
$$
                     gL n^{-3\epsilon}+n^{\alpha-2\epsilon} .
$$
Each of the counted witnesses that lies in $H\cup X'$ has chance at least $n^{-\alpha+2\epsilon}$ of full selection, including singletons and pairs internal to $H$. Here $\alpha\ge32\epsilon$. For every term with at least $a$ such witnesses the miss probability is at most $\exp(-a n^{-\alpha+2\epsilon})$. Independence is needed only within the term. By a union bound and Markov's inequality, a sample within the allowed cost kills all those terms simultaneously.

Since the full choice fails, some qualifying term has fewer than $a$ counted witnesses contained in $H\cup X'$. At least $d-a+1\ge a$ therefore cross to points outside $H\cup X'$. Record $a$ of those pairs and add just their outside endpoints to $X'$. Start with $X'=\varnothing$ and repeat $t$ times, using $ta\le\lfloor n^{2\alpha-8\epsilon}\rfloor$ for large $n$. An earlier term can never return since its $a$ recorded witnesses are now contained in $H\cup X'$. This proves the proposition. $\square$

### 7.1. At a gate whose substitution changes the output

Take an exact circuit of $s=n^{O(1)}$ two-input gates. Choose **any** descriptions of all intermediate wires on negatives as in §6.1, now dropping the partner restriction. As before, give the inputs their true values and the output the constant zero. For each discrepancy use the indicated expansion, always inheriting the witnesses of one largest parent term in a product. Use the term constant for $2\tau$ and take $\kappa'$ small enough to fit it.

There is a fixed gate and a fixed intermediate wire among that gate and its parents such that on at least $1/(6s)$ of the positive law both statements hold.

1. Replacing that gate in the chronological substitution of §6.1 changes the actual final answer.
2. The chosen wire description supplies at least $t/3$ of the matchings in Proposition 3 at this positive. The set $H$ and the selections may depend on the positive.

Indeed some substitution changes the answer at every positive. By (7), the union of irregularity events for the polynomially many discrepancy expressions has probability $o(1)$, also after conditioning on eligibility. At any remaining positive choose a changing gate. Its discrepancy vanishes on the negatives and is one at this anchor. Apply Proposition 3. Every selected family came from the description of the gate or of one of its two parents. An input or constant needs no pairs. Repetition of the same original family is impossible by the last step of the proof of Proposition 3, since all its forbidden tuples are inherited unchanged. Pigeonholing first among the three sources of the matchings and then among the at most $3s$ gate and wire choices proves the two statements.

In particular, for any fixed $0<\zeta<1/7$ put $\alpha=5/7-\zeta/4$. Then $\epsilon=\zeta/64$. At least $n^{10/7-\zeta}$ distinct outside names must occur at that wire for large $n$, paired into a set of size $O(n^{5/7-13\zeta/64})$. There are also $\Omega(n^\alpha)$ inside names each having $\Omega(n^{\alpha-11\epsilon})$ distinct partners. For the latter bound, if $t'$ matchings come from the wire, discard inside names of degree below $t'a/(2|H|)$. At least half the edges remain and each surviving name accounts for at most $t'$ of them. These are counts in the chosen descriptions.

### 7.2. Why counting the pairs alone is insufficient

Take $t$ matchings on the same $4q^2d$ inside rows, each using its own fresh set of $4q^2d$ outside rows. There are enough names since $2\alpha<2$. Compute each product of pair tests forbidding $(e,e)$, including its partial products. On a random positive, with probability $1-o(1)$ every matching has at least $d$ rejections by independence within a matching and a union bound. This already supplies the crossing pattern. But every quadratic on this whole trace has row degree at most $16q^2 d$. Apply §2.1 with any fixed exponent strictly between $\alpha$ and $5/7$ as in §6.3. No positive is lost. The example realizes the incidence requirement alone. It leaves open how to control a change in the final answer in the unrestricted case.

## 8. Finite checks

Run `python3 -B checks/check_joint_tests.py` from this directory. The [program](checks/check_joint_tests.py) uses Python 3.10 or later and the standard library. The [full run](checks/README.md) includes the group calculations from both source arguments.

| Component | Finite control |
| --- | --- |
| Forbidden tuples | 131,072 Boolean table and anchor pairs with arbitrary values on the allowed inputs, plus 12,800 coefficient substitutions |
| Crossing tests | 29,565 neighborhood cases on six names, including 21,180 with a crossing, and the explicit failure of using internal tests alone |
| Final private cells | 4,096 closure comparisons and 160 filtered families, 46 with unmarked rows, tested against every outside support on that example |
| Fresh partners | 973 qualifying families out of 1,024 on five outside names and 53,520 extensions by a second matching |
| Products and majority | 5,776 pairs of matchings and 433 partial assignments through eleven majority bits |

These checks exercise individual identities. They do not verify the asymptotic budgets or the passage to typical hosts. In independent review the main points to check are the use of all final private cells in §2.1, the cost of the outside neighbors in (8), and the joint charge for the coefficient and all imposed rows in (11).
