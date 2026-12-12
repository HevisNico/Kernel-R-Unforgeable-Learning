# Kernel R · Adaptive queries to whole batches before a global test

*Research argument for independent review · 12 December 2026*

## 1. Statement for the actual identity pin

The interaction bound of §§3–6 and the adaptive comparison of §10 of [I](batch-interactions.md) can be combined. A procedure may inspect **a linear number of public rows in whole batches**, choosing each query after seeing the earlier answers. Its terminal test may still use all rows. The bit of interest throughout this note is $[z_i=e]$.

Let $60\mid n$, $G=A_5$. The host consists of $100n^2$ independent uniform ordered nine-tuples of distinct positions in $[n]$. Row $E$ reports the ordered product $Y_E(z)$ of nine letters of $z\in G^n$. Put $X=G^{100n^2}$. The row basis consists of 1 and the 59 nonidentity indicators. Function spaces are over $\mathbb F_2$.

Before sampling the host, partition the row names into batches of size at most $s$. Write $\mathcal A_{a,k}$ for the linear span of arbitrary functions of at most $a$ batches and at most $k$ additional rows. Each summand may use its own batches and rows. Products add the two budgets as an upper bound. Use the parameters of [I],

$$
 s=\lfloor n^{0.73}\rfloor,\quad \tau=\lfloor n^{0.47}\rfloor,\quad
 h=\lfloor10^{-3}\ln n\rfloor,\quad r_0=\lfloor n^{0.49}\rfloor .
$$

Separately partition the **hidden positions** into cells of 60. Fix a permutation of the alphabet in the pin cell with $z_i=u$. Independently sample a uniform permutation in each other cell. Denote the public law by $\nu_u$. Every word is balanced. These are the cell laws of [I, §7]. Uniformity over the entire balanced slice is not assumed.

**Theorem.** For an absolute $\kappa>0$, with probability $1-o(1)$ over the host, the following conclusions hold simultaneously. On each path a deterministic procedure may read up to

$$
 q=\lfloor\kappa n^{0.27}\rfloor\ \text{whole batches and}\qquad
 p=\lfloor n^{0.46}\rfloor\ \text{additional individual rows}.
$$

Its leaf specifies a function $F$ of the public rows. Let $D$ be the resulting bit. All choices of procedures may depend on the sampled host and there is no bound on the number of leaves. Repeated observations of a row agree. The number of distinct rows read in whole batches is at most $qs\le\kappa n$, in addition to the individual queries.

1. If all leaves belong to $\mathcal A_{h,\tau}$, then for every pin $u$,
   $$
       \Pr_{\nu_u}(D=1)=0\quad\Longrightarrow\quad D=0
                                   \text{ on }X.              \tag{1}
   $$
2. Under the same hypothesis, for every $u,v$ and an absolute $C$,
   $$
      \Pr_{\nu_v}(D=1)\le
          (60!)^{C(hs+\tau)\ln n}\Pr_{\nu_u}(D=1).           \tag{2}
   $$
3. For leaves of row degree at most $b\le r_0/10^5$, i.e. leaves in $\mathcal A_{0,b}$, one has
   $$
     \boxed{\quad \Pr_{\nu_v}(D=1)
           \le (60!)^{C' b}\Pr_{\nu_u}(D=1) .\quad}          \tag{3}
   $$
   Here $C'$ is absolute. For $b=0$ the two transcript laws coincide.

The constant in [I, §10] is better for its individual-row model. The extra feature in (3) is that the queries can also reveal up to $\kappa n$ rows in batches **without any multiplier per answer**. Expanding every path condition as a polynomial would exceed the original interaction budget $h$. Neither the independent-slot compiler nor the quadratic phase estimate is used.

The proof below develops the closure and private-difference method of [C, §8] and [I, §4]. The new issues are controlling large connected components simultaneously over adaptive choices, making a second selection above a fixed transcript, and paying for a bounded number of original cells in (3).

## 2. Conditioning on a path

### 2.1. Expansion and large components

Let $U_0(J)$ be the set of cells touched by rows in $J$, omitting the pin cell. As in [I, §3.1], with high probability,

$$
            |U_0(J)|>6.01|J|\qquad(0<|J|\le r_0).            \tag{4}
$$

For $v$ fixed rows, the conditional probability of hitting a previously visited cell or the pin cell in any slot is at most $Cv/n$. A union bound over patterns with at least $2.99v$ defects and over row names gives $(C'n^{-0.99}v^{1.99})^v$.

Let $H$ be any union of at most $q$ batches. There are at most $n^{3q}$ choices and $|H|\le\kappa n$. We impose two simultaneous events.

**Expansion inside $H$ for larger sets.** For $J\subseteq H$ of size $v\ge r_0/2$ one has $|U_0(J)|>6.5v$. The failure bound for fixed $H$ at size $v$ is

$$
       \binom{\lfloor\kappa n\rfloor}{v}2^{9v}(Cv/n)^{2.5v}
          \le [C'\kappa(v/n)^{1.5}]^v\le 4^{-v}
$$

for sufficiently small $\kappa$. This absorbs the choices of $H$. Consequently any nonempty subfamily of $H$ augmented by at most $r_0/100$ arbitrary rows has expansion greater than $6.01$ times its size. Up to $r_0$ this is (4). Above $r_0$ the part in $H$ has more than $0.99$ of the rows and $0.99\cdot 6.5>6.01$.

**Components.** Join two rows of $H$ when they meet the same cell, including the pin cell. With probability $1-o(1)$ simultaneously for all $H$, components of at least $\lceil\ln n\rceil$ rows contain fewer than $p$ rows in total. Indeed, if their total is $m\ge p$, there is a forest of contacts on those $m$ rows with at most $m/\lceil\ln n\rceil$ roots. For fixed names and forest, expose parents before children. Each contact costs at most $C/n$ by row independence. Encoding a parent or a root symbol at each vertex gives for fixed $H$ a failure bound

$$
 \sum_{m\ge p}\binom{\lfloor\kappa n\rfloor}{m}(m+1)^m
             (C/n)^{m-m/\lceil\ln n\rceil}
       \le \sum_{m\ge p}(C''\kappa)^m .
$$

Decrease $\kappa$ to absorb $n^{3q}$ since $q\ln n=o(p)$.

Merge the cells touched by each component. Set aside the large components and the pin component, or the pin cell if isolated. Together they form the background, consisting of $O(p)$ original cells. Other blocks, including single cells, contain $O(\ln n)$ original cells each. Write $\bar U$ for incidences on these blocks outside the background.

### 2.2. Additional row queries and local repairs

Simultaneously for all $H$ we have

$$
         |\bar U(J)|>6.01|J|
   \quad(J\cap H=\varnothing,\ p\le |J|\le r_0).              \tag{5}
$$

Condition only on the rows of $H$. For $v\ge p$ and a configuration satisfying the preceding bounds, a repeat or background hit costs at most $Cv\ln n/n$ per slot. The union over names and patterns gives

$$
   (C'(\ln n)^{2.99} n^{-0.99}v^{1.99})^v\le n^{-0.01v}
$$

eventually, since $-0.99+1.99\cdot0.49=-0.0149$. Then sum over $H$. No global good event is imposed on the outside rows during exposure.

Let $A$ be the extra queried rows outside $H$, $|A|\le p$. Among sets of rows outside $H$ choose a maximum-cardinality maximizer $Z$ of

$$
     6.005|J|-|\bar U(J)\setminus\bar U(A)|,\qquad |J|\le r_0.
$$

By (5) and comparison to the empty set, $|Z|\le 1800p$. For $|Z|<p$ this is immediate. Eventually $1800p<r_0/100$. Also $A\subseteq Z$ since adding a row of $A$ gains $6.005$. Move all blocks touched by $Z$ to the background. For rows outside $C=H\cup Z$ the remaining block incidence map $U$ satisfies

$$
                  |U(J)|>6.005|J|
                    \qquad(0<|J|\le r_0/2).                \tag{6}
$$

Otherwise adjoining $J$ to $Z$ improves its score or its size at equal score. The background now consists of $O(p\ln n)$ original cells.

### 2.3. Exact transcript law

Every nonempty subfamily of $C$ has more than three times its size in cells hit in a single position by §2.1. Peeling a row at a private cell shows that its product is uniform conditionally on the other cells. The remaining rows do not see that cell. Iterating proves that the products of $C$ are independent uniform under every $\nu_u$. The argument uses fixed row names before imposing their replies.

Fix $c=Y_C$. Also fix the background permutations in any compatible way. Free blocks have independent uniform states among the permutation assignments realizing their local products. Each row of $H$ is internal to one block or the background. Every row of $Z$ lies wholly in the background. At any one position in a free block, every letter is possible. Prescribe its original 60-cell permutation first. The expansion of §2.1 leaves a private cell in every nonempty subfamily even after excluding that cell. Peel and solve in reverse order.

A particular leaf is specified by the replies to its own path. The $c$ consistent with that leaf are the same for every pin, and each has probability $60^{-|C|}$. Although $H,A,Z$ can vary by leaf, the argument applies separately to the disjoint path events. Conditional laws of the background permutations may differ between pins. All conclusions below are uniform in the compatible choices.

## 3. A second selection on top of the transcript

All statements in this section are simultaneous over the allowed $H,Z$. The remaining batches are the original batches outside $H$ with rows of $Z$ removed. We need the following two facts.

**Few repeated visits.** Any union of at most $2h$ remaining batches has defect at most $2\tau$ relative to $U$. Before moving the blocks touched by $Z$, expose at most $v\le2hs$ rows for fixed $H$ and batch names. Conditional on $H$, a repeat or a hit to the initial background costs at most $C(p+v\ln n)/n$ per slot. The failure probability for $\tau$ defects is bounded by

$$
 \left(\frac{C' v(p+v\ln n)}{n\tau}\right)^\tau
 \le (n^{-0.01+o(1)})^\tau .
$$

This absorbs the choices of $H$ and the extra batches. Removing rows does not increase defect. Moving the blocks of $Z$ to the background subtracts at most $9|Z|=o(\tau)$ distinct blocks from the incidence count.

**Reservable rows.** For any union $S$ of up to $h$ remaining batches, there exists $M\subseteq S$ with $|S\setminus M|\le3\tau$, such that the nine blocks of each row of $M$ are distinct, free and disjoint between selected rows. After merging the nine blocks of each such row, the new incidence $U'$ outside $C\cup M$ satisfies

$$
                 |U'(J)|>6.005|J|\qquad(0<|J|\le r_0/4).
                                                               \tag{7}
$$

To prove this, greedily accept rows of $S$ in name order whenever the nine blocks meet the requirements. Each rejection charges a defect. Write $M_0$ for the accepted rows and $\widetilde U$ for incidence after these temporary mergers. The new free blocks still contain $O(\ln n)$ original cells each.

For $v_1=\lceil 10^7p\rceil$ we have, simultaneously,

$$
        |\widetilde U(J)|>6.005|J| \qquad
        (J\cap (C\cup M_0)=\varnothing,\ v_1\le |J|\le r_0/2).
$$

For the probability estimate, enumerate all $H$, sets of at most $1800p$ names for $Z$ outside $H$, and extra batch choices. Condition on the rows of $H$ and those fixed names of $Z$ only. For each fixed $J$ outside $C$, on the event that it misses $M_0$, the greedy selection is unchanged if all of $J$ is omitted. The resulting partition in this omitted experiment is independent of the rows of $J$. We bound the intersection of nonselection and expansion failure by failure in the omitted experiment. This avoids conditioning the distribution of $J$ on its rejection. This bounds the joint event of being unselected and having bad expansion by the same exposure estimate as (5), at most $n^{-0.01|J|}$ after union over the names of $J$. The at most $n^{3q+5400p+3h}$ choices of the other sets are absorbed. This argument allows the actual $Z$ to depend on the outside rows.

Among sets outside $C\cup M_0$ of size at most $r_0/2$, choose a maximum-cardinality maximizer $J_*$ of $6.005|J|-|\widetilde U(J)|$. It has size less than $v_1$. Undo every temporary merger touched by $J_*$ and drop the corresponding rows from $M_0$. This removes at most $9v_1=o(\tau)$ more rows.

To verify (7), split $J$ into $J_1$ in $J_*$, $J_2$ outside $J_*\cup M_0$ and $J_3$ in $M_0\setminus M$. All blocks of $J_1\cup J_3$ have been restored and lie inside the old blocks of $\widetilde U(J_*)$. Apply (6) to their union. By maximality, a nonempty $J_2$ adds more than $6.005|J_2|$ blocks outside $\widetilde U(J_*)$. The two counts are disjoint.

For any values $y=Y_M$, the newly merged blocks have independent choices of states. Each of the nine factors of a reserved row can take every letter since the factors come from separate free blocks. Prescribe any one original position in the merged block by choosing a state of its constituent block. Adjust one of the other eight factors to meet the required product. Thus every position still has all 60 possibilities. This last assertion concerns possibility, not the conditional distribution.

## 4. Inversion and the terminal test

Here we give the version of [I, §§4–6] needed after the two selections. In particular only the rows of $M$ receive free public coordinates.

### 4.1. Recovery with a bound on dependence

Fix the transcript data $c$ and the background as in §2.3. After the second selection, consider an expansion

$$
 Q=\sum_{B,\alpha} f_{B,\alpha}(y)\prod_{E\in B}[Y_E=\alpha_E],
 \qquad B\cap(C\cup M)=\varnothing,\quad |B|\le d,
 \qquad \alpha_E\ne e .                                   \tag{8}
$$

Suppose $3600d+1<r_0/4$. For each block choose a fixed alphabet of auxiliary states, mapping it onto its feasible states at the prescribed product. This can be done by redirecting infeasible assignments to a fixed feasible state depending only on the local prescribed product. Denote the collection of these auxiliary variables by $\omega$.

**Recovery lemma.** Each coefficient in (8) is a sum of functions $g(y)Q(y,\omega^*)$ for fixed auxiliary choices $\omega^*$, with each multiplier $g$ depending on at most $16200d$ coordinates of $y$. In particular the evaluation is injective at each fixed $y$ in the outside coefficients.

For clarity, let $K(B)$ be the largest maximizer by inclusion of
$$
          6|J|-|U'(J)\setminus U'(B)|,\qquad |J|\le r_0/4
$$
among outside rows. By (7), nonempty maximizers have size less than $1800d$. Unions of two are admissible and maximize by supermodularity. Also $B\subseteq K(B)$. If $U'(B')\subseteq U'(K(B))$, then $K(B')\subseteq K(B)$. Indeed adjoining the difference to $K(B)$ costs at most as many new blocks as adjoining it to $K(B)\cap K(B')$ in the optimization for $B'$, where the gain is nonnegative. For $K=K(B)$ any disjoint nonempty family $J$ with admissible union adds more than $6|J|$ new blocks. Thus a row with at least three slots in $U'(K)$ belongs to $K$, and more than $3|J|$ of the new blocks are hit just once.

For a fixed closure $K$ take mixed binary differences in blocks of $U'(K)$, requiring that any support of size at most $d$ seeing all these difference blocks has closure containing $K$. Terms of other closures vanish unless their closure contains $K$. The tests have full column rank on the class of closure exactly $K$. Here are details of this point.

Take a nonzero combination in the class at fixed $y$ and keep its nonzero supports. Start with $I=\varnothing$. While $K(I)\ne K$, the union of the kept supports outside $K(I)$ is nonempty by the inclusion property. Some row there has three private new blocks by the preceding count. Select these blocks for differences, append the row to $I$, and keep only supports containing it. The closure strictly increases and $|I|\le d$. When $K(I)=K$, every discarded support misses a selected block. Any support seeing all selected blocks has every row of $I$ in its closure by the three-slot rule, so the test is admissible.

The kept supports contain $I$. None of their other rows meets the chosen blocks. Fix their products to give a nonzero coefficient tensor on $I$, possible by peeling at a private block and solving backwards. The threefold differences of one row's indicators span all 59 coordinates. In $\mathbb F_2[A_5]$ the augmentation ideal $J_0$ satisfies $J_0=J_0^2$, since $g\mapsto g-1\bmod J_0^2$ is additive and $A_5$ is perfect. Hence $J_0^3=J_0$ and fixed translations between factors do not affect spanning. Omitting the identity coordinate identifies this ideal with the 59-dimensional space. By independence of the selected blocks a product of differences gives a nonzero evaluation of the tensor. For the empty closure ordinary evaluation suffices.

Choose a left inverse for each diagonal class using only local prescribed products. The resulting triangular system expresses its coefficients from test values and coefficients at strictly larger closures. The matrix from $K'$ to $K\subsetneq K'$ depends only on the products in $U'(K')$. Along a chain of inclusions all these dependencies lie in the blocks of its largest closure. There are fewer than $9\cdot1800d$ such blocks, each carrying at most one coordinate of $y$. Expanding the differences into evaluations proves the lemma. The cost is zero for $d=0$.

### 4.2. Removing batches

After substituting $c$, let a formal leaf polynomial $F\in\mathcal A_{a,k}$ vanish on every remaining hidden assignment at the chosen background. Take $1\le a\le h$, $k\ge\tau$ in the range below. Assign each nonzero tensor monomial a witness of at most $a$ batches and $k$ extra rows. Group terms by the assigned batch set. Fix a group of terms $F_S$ with exactly $a$ assigned batches, and let $S$ be the union of these remaining batches. Reserve $M$ by §3.

For fixed $\omega$, $F_S(y,\omega)$ equals the sum of the other groups of terms. Each such term misses an assigned batch of $S$. Its dependence on the coordinates of $y$ in that batch involves at most $2\tau+9k$ rows. A contact through a different batch uses a repeated block in the union of at most $2h$ batches and costs one unit of defect. The extra rows touch at most $9k$ blocks. There is only one prescribed coordinate in each newly merged block.

In (8) for $F_S$, the outside degree is at most $d=k+3\tau\le4k$. By the recovery lemma each coefficient is a sum of functions each depending on at most $2\tau+9k+16200d$ coordinates in at least one of the assigned batches. In the tensor basis every monomial of that coefficient has the same property for some batch. Restoring the at most $3\tau$ unreserved rows of $S$ and charging the original $k$ extra rows, we can drop a batch from each witness and obtain

$$
             F\in\mathcal A_{a-1,100000 k}\quad\text{on }X
                    \text{ after the substitution of }c.     \tag{9}
$$

Terms with fewer than $a$ assigned batches already qualify. The argument is valid even when the sparse batch differs by monomial. Iterating costs at most
$$
       100000^h\tau\le n^{0.47+0.001\ln(100000)}=o(r_0).
$$
All recovery bounds therefore apply eventually. At the end take $M=\varnothing$ and use the same injection with (6). A nonzero formal leaf after substituting $c$ must be nonzero on the free states for **every** compatible background. This proves (1), since every formal input determines a path and an extension $c$ of its answers.

For (2), a leaf has row degree at most $hs+\tau$. As a function of independent free blocks it has degree at most $9(hs+\tau)$. Outside a maximum-support term fix all other blocks arbitrarily. Its coefficient persists, so at least one assignment on the support works. Each block contains $O(\ln n)$ original cells. Under the uniform law on feasible assignments within a free block, every feasible state has conditional mass at least $(60!)^{-O(\ln n)}$. Therefore the acceptance probability on a nonzero leaf after fixing $c$ is at least $(60!)^{-O((hs+\tau)\ln n)}$ for every background. Zero leaves contribute zero for every pin. Averaging over backgrounds and over the common law of the extended answers proves (2).

## 5. Paying for the final degree alone

For (3) we use (6) directly, without the second selection. Even a free block with many cells will cost only a constant per original cell whose state is needed.

**Local probability lemma.** Within a free block, prescribe permutations in $w$ original cells in any way compatible with the block's prescribed row products. The conditional probability of these permutations is at least $(60!)^{-901w}$.

Indeed, let $T$ be the $w$ cells. Among subfamilies $J$ of the block's rows of $H$, maximize $6|J|-|U_0(J)\setminus T|$, taking a largest maximizer. Expansion greater than $6.01$ gives $|J|\le100w$. Freeze the cells of $T\cup U_0(J)$ at one compatible completion. This costs at most $901w$ original permutations. By maximality every nonempty family of remaining rows has more than six times its size in cells outside the frozen cells. It can therefore be peeled even with the frozen data. If there are $m$ rows in the block, the chance of their remaining products is exactly $60^{-(m-|J|)}$ after this fixing. Before fixing, all prescribed products have probability $60^{-m}$. Dividing yields the asserted bound. For an isolated cell the claim is immediate.

**One difference test suffices.** At any compatible $c$ and background, suppose the formal leaf of degree $b$ after substituting $c$ is nonzero. For $b=0$ the assertion is immediate. Otherwise choose a maximal closure $K$ among its nonzero terms by inclusion, as in §4.1 with $M=\varnothing$ and $d=b$. There is a mixed difference giving one, with all terms of other closures killed. Indeed no other occurring closure can strictly contain $K$. At most $3b$ difference blocks are needed. For a constant leaf take the empty test.

To ensure this same difference equals one, we only need the values at the original cells touched by rows in $K$, at most $9|K|\le16200b$ cells. Use one choice in each fixed block and a pair of choices in each difference block from the successful test. Impose only the required original cell permutations in each state. Other rows of closure $K$ use no positions outside these cells and the frozen background. Terms of other closures still miss a whole difference block, irrespective of how all unspecified cells are filled.

For precision, in a fixed block draw one full state from its conditional law given the requested permutations. In a difference block draw a state for each of the two prescriptions, independently from its corresponding conditional law. Use the same state on all corners with the same choice in this block. Distinct blocks use independent draws. For every such sampling the corner values sum to one modulo two. Hence a uniform corner has acceptance probability at least $2^{-3b}$. For any fixed corner its law is the original conditional law restricted to a cylinder of probability at least $(60!)^{-901\cdot16200 b}$ by the local lemma. Thus the original acceptance probability is at least

$$
                 2^{-3b}(60!)^{-901\cdot16200 b}.
$$

This proves (3), for example with $C'=15\,000\,000$, after averaging as in §4.2. The constant is very large. The relevant point is the lack of a factor growing with $n$ in the exponent per degree. No equality of the hidden background distributions for different pin letters was used.

## 6. Consequences for a first total loss

A trace starts from the span of 1 and the public bits and appends products of two affine combinations of current wires. A quadratic readout in the current wires is sound if it vanishes on all negatives. A positive survives if all such readouts vanish on it. A loss is the set of positives that stop surviving at one gate.

For a fixed step, if each sound readout admits the procedure in (1) on the promise, none detects a positive and the loss is empty. The procedure may depend on the readout. Its representation need not apply to the intermediate wires. The same holds for a larger identifiable promise if the representation agrees on that promise, since the negative test includes the balanced negatives.

More generally, suppose that **each** sound readout $D_*$ has a possibly different approximating procedure $D$ with errors at most $\eta_e,\eta_u$ under $\nu_e,\nu_u$ for a fixed nonidentity $u$. Let $B$ be the multiplier in (2) or (3), as appropriate. Then

$$
             \nu_e(D_*=1)\le\eta_e+B\eta_u .
$$

Indeed $D_*=0$ on the support of $\nu_u$. At each lost point, evaluation on the space of sound readouts is a nonzero binary linear functional. A uniform sound readout consequently accepts that point with probability $1/2$. Averaging gives

$$
            \nu_e(L_j)\le2(\eta_e+B\eta_u).                 \tag{10}
$$

In particular a total loss would require some sound readout for which every such approximation has $\eta_e+B\eta_u\ge1/2$. There is also a circuit-level corollary. Suppose all wires at the step share one decision tree within the full query budgets, and each wire at each leaf belongs to the space with both terminal budgets halved and rounded down. Every quadratic readout then meets the full terminal budgets by multiplication and linearity. Thus all positives survive. Separate decision trees per wire do not automatically give this conclusion, since the union of their paths can exceed the query budget. Without a common tree, (10) still applies directly to individual sound readouts admitting the approximation.

The condition on the readout is genuinely restrictive. Even a fixed product may use one new batch per factor. Internal XORs of many such products can have incompatible paths. No argument here converts a polynomial-size trace with a total first loss into a procedure of the stated budgets. The counterexamples of [I, §§8–11] make it particularly important to require control on a sound detector for the **true** pin. The [60-way control](relabeled-pin.md) develops the relabeling obstruction.

### 6.1. Simultaneous finite lists for the restricted traces

There is a way to turn the quantitative estimate into a test with **both lists chosen before the trace**. The hypothesis here must include readouts that may accept some true negatives, because the negative list will be sampled.

Fix $u\ne e$, integers $r,k\ge1$ and $U_1=(5900n^2+r+1)^2$. Assume the host identifies balanced words as in [I, §7]. Let $B\ge1$ be a common multiplier from (2) or (3) with $\ln B=o(n)$. Both displayed choices meet this bound. This growth condition makes the distinct-sample argument below applicable. Consider all traces of length at most $r$ for which **every terminal quadratic readout** $D_*$ satisfies
$$
          \nu_e(D_*=1)\le B\nu_u(D_*=1)+1/(8k).             \tag{11}
$$
This includes traces whose readouts admit separate approximations with $\eta_e+B\eta_u\le 1/(8k)$. Suppose $r,k$ are polynomially bounded. Then there are lists $A_+$ of true positives and $A_-$ of true negatives of sizes
$$
          s_+=32kU_1,\qquad s_-=\lceil 32k B U_1\rceil       \tag{12}
$$
such that for each of these traces, fewer than $s_+/k$ positive moment vectors are outside the span of the negative list's moment vectors. Thus any $k$ such traces have a common survivor. For $b=O(\ln n)$ and the displayed multiplier in (3), both lists have polynomial size. The exponent implicit in this assertion can be very large.

**Proof.** Draw the lists independently with replacement from $\nu_e,\nu_u$. Consider a fixed readout satisfying (11). If its positive acceptance probability is at most $1/(4k)$, binomial domination and the Chernoff bound for doubling the mean show that the chance of at least $s_+/(2k)$ positive acceptances is at most $\exp(-s_+/(12k))$. Otherwise its negative probability is greater than $1/(8kB)$, and the chance of zero negative acceptances is at most $\exp(-s_-/(8kB))$. In either case the joint bad event costs at most $\exp(-8U_1/3)$.

By §4 of [Two finite lists for testing an entire trace](finite-lists.md), at most $2^{3U_1/2}$ distinct trace and readout descriptions occur. We count the actual readouts, independently of how many procedures could approximate them. A union bound makes the risk $o(1)$. Each law is uniform on $(60!)^{n/60-1}$ distinct public points. Since $\ln B=o(n)$ for both displayed multipliers, repeats have probability $o(1)$ as well.

Fix successful distinct samples. If at least $s_+/k$ positive moments were outside the negative span, a uniform quadratic vanishing on the negative list would accept half these points in expectation, contradicting the chosen samples. The common survivor follows by union over the $k$ complements. This proves the claim.

The conclusion concerns a restricted trace class. Choosing $k=r$ gives the strict fraction required by the coverage argument for that class. It does not imply the unrestricted bound on $\delta_r$. In particular, applying (10) to sound readouts alone would not justify (11) for the readouts selected after sampling negatives.

## 7. References and checks

- [I] [One host, one trace and two different outcomes at the final gate](batch-interactions.md), §§1–7 and 10–11. The proof uses its interaction inversion and distinguishes the queried batches from those in a leaf.
- [C] [Does a constant number of losses suffice?](constant-cover.md), §8, private differences and the closure argument.
- [G] [How much can one gate eliminate?](one-gate.md), §§1–4, for the one-gate functional.

Run the [companion program](checks/check_adaptive.py) with `python3 -B checks/check_adaptive.py` and assertions enabled. It tests 13,328 omissions, 109 repairs, 10,104 conditional probabilities and 5,440 coupled difference cubes. Both pins give 64 equiprobable adaptive transcripts.

Run `python3 -B checks/check_adaptive_queries.py` for a separate implementation. The [independent tests](checks/check_adaptive_queries.py) use eight nine-slot rows for the omission and repair steps. They check 11,264 omissions, 242 nontrivial repairs and 45,056 post-repair expansion cases. Separate three-letter examples enumerate 23,328 assignments over three pins, giving the same 27 adaptive transcripts at each pin, and test 9,216 samples with shared corner choices.

These finite examples exercise the conditioning and counting steps. The uniform estimates, inversion argument and application to arbitrary permitted procedures require independent mathematical review. [Polynomially many interacting batches](polynomial-batch-interaction.md) proposes a larger interaction budget using one degree cutoff.
