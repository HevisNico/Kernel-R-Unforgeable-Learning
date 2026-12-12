# Kernel R · Polynomially many interacting batches

*Research draft for independent review · 12 December 2026*

## 1. Main claim

For the true identity pin on the random nine-letter host, the proposed proof below replaces the logarithmic batch bound of [I](batch-interactions.md) and [A](adaptive-batch-queries.md) by a small power of $n$. It also allows the initial adaptive queries of [A]. The main estimate is (8). It charges the inverse in the coefficient argument only for the prescribed rows it actually touches. The proof uses a single maximum-size monomial and one degree cutoff. There is no iteration over the number of batches.

Take $60\mid n$ and $G=A_5$. A host has $100n^2$ independent rows, each a uniform ordered nine-tuple of distinct positions in $[n]$. The public value $Y_E(z)$ is the ordered product along row $E$ of a word $z\in G^n$. Put $X=G^{100n^2}$. Use the tensor basis of 1 and the 59 nonidentity indicators in each public row. A monomial's support is the set of its nonconstant rows. Each public bit is a row indicator. The indicator for the identity is the sum of 1 and the other 59 indicators. All function spaces and differences are over $\mathbb F_2$.

Partition the hidden positions into cells of 60 before sampling the host. Fix a permutation of $G$ on the cell containing the distinguished position $i$, prescribing $z_i=u$. Independently use a uniform permutation on each remaining cell. Write $\nu_u$ for the resulting public law. These words are balanced. Use $e$ for the identity. Fix a partition of public row names into batches of size at most $s=\lfloor n^{0.73}\rfloor$, also before sampling.

Use the integer parameters
$$
\begin{gathered}
 q=\lfloor\kappa n^{0.27}\rfloor,\quad p=\lfloor n^{0.46}\rfloor,\quad
 w=\lfloor n^{0.47}\rfloor,\quad D=\lfloor n^{0.49}\rfloor,\\
 d=\lfloor n^{0.492}\rfloor,\qquad R=\lfloor n^{0.495}\rfloor .
\end{gathered}                                                     \tag{1}
$$
In particular $p\ln n=o(w)$, $n^{0.48}\ln n=o(D)$, $D=o(d)$ and $d=o(R)$. These asymptotic margins are narrow.

Fix a constant $K_0\ge1$ independent of $n$. Before seeing the host, specify a family $\mathscr S$ of at most $n^p$ sets of row names, each of size at most $K_0 n^{0.74}$. Assume the family is nonempty. Let $\mathcal B$ be the span of arbitrary functions of one member of $\mathscr S$ plus at most $K_0D$ further rows. A different set and different extra rows can be used in each summand. Equivalently, every monomial of a function in $\mathcal B$ has such a covering. The coefficients, choice of summands and extra rows may depend on the sampled host.

**Theorem 1.** For sufficiently small absolute $\kappa>0$, with probability $1-o(1)$ over the host, the following holds simultaneously for all pin letters and all the indicated procedures. A deterministic procedure can adaptively query up to $q$ batches and $p$ individual rows on each path. Its leaf is any function in $\mathcal B$, possibly using the entire remaining input through a sum of terms. For its output $F$,
$$
     \boxed{\quad \nu_u(F=1)=0\quad\Longrightarrow\quad F=0
                   \text{ everywhere on }X.\quad}              \tag{2}
$$
Also, for all $u,v$ and some constant $C$ depending only on the fixed budgets,
$$
        \nu_v(F=1)\le (60!)^{C n^{0.74}\ln n}\nu_u(F=1).       \tag{3}
$$

In particular take $\mathscr S$ to consist of unions of at most $a=\lfloor n^{0.01}\rfloor$ batches. There are at most $n^{3a}$ choices. Write $\mathcal A_{a,k}$ for the span of arbitrary functions of at most $a$ batches and $k$ further rows per summand. This gives
$$
     \boxed{\quad\text{terminal space }\mathcal A_{a,D},
     \qquad a=\lfloor n^{0.01}\rfloor,\quad D=\lfloor n^{0.49}\rfloor .\quad}
                                                                  \tag{4}
$$
Any fixed constant multiples of $a,D$ work by choosing $K_0$ accordingly. The parameter $a$ counts batches in each summand of the terminal test. The adaptive queries use a separate budget. A query tree can be different for each readout. A nonzero sound readout for the true pin cannot be represented this way on the promise if it detects a positive. Section 7 only needs a local condition at one point.

The larger statement about $\mathscr S$ covers nonpartitioned, overlapping sets. It requires the family to be fixed in advance. Enumerating all size-$n^{0.74}$ subsets of the host would exceed the allowed count.

## 2. Fixing the transcript

This section gives the version of [A, §2] used below. The exponent in $R$ has changed. For a row set $J$, let $U_0(J)$ be its hidden cells, excluding the pin cell. A defect is a slot that hits the excluded background or a block previously seen in the exposure. With nine slots per row, the defect count is $9|J|$ minus the number of distinct nonbackground blocks visited.

**Global expansion.** With high probability
$$
          |U_0(J)|>6.01|J|\qquad(0<|J|\le R).
$$
For $v$ rows the conditional defect probability in a slot is at most $Cv/n$, allowing for sampling without replacement within a row. A union bound over names and slot patterns is at most
$$
       (C'n^{-0.99}v^{1.99})^v .
$$
Here $-0.99+1.99(0.495)=-0.00495$. Constants denoted by $C,C'$ below may change from line to line.

**Queried batches.** Write $H$ for a union of at most $q+1$ batches. The spare batch is useful in the companion note. There are at most $n^{3(q+1)}$ choices and $|H|\le2\kappa n$ eventually. For fixed $H$ and $v\ge R/2$ the chance that some $v$-row subset visits at most $6.5v$ cells outside the pin cell is bounded by
$$
 \binom{\lfloor2\kappa n\rfloor}{v}2^{9v}(Cv/n)^{2.5v}
             \le [C'\kappa(v/n)^{1.5}]^v \le 4^{-v}
$$
for small enough $\kappa$. This absorbs the choices of $H$. Thus every nonempty subfamily of $H$ augmented by at most $R/100$ arbitrary rows has expansion greater than $6.01$ times its size. Above $R$, more than $0.99$ of its rows lie in $H$.

**Components.** Join two rows if they meet a common original cell, including the pin cell. In every $H$, components with at least $\lceil\ln n\rceil$ rows together contain fewer than $p$ rows. In every $H\cup S$ with $S\in\mathscr S$ they together contain fewer than $w$ rows. Both statements hold with high probability. For a fixed collection of at most $3\kappa n$ names the event of at least $m_0$ rows in these components gives a forest on $m\ge m_0$ names with at most $m/\lceil\ln n\rceil$ roots. Expose parents before children. Each contact costs at most $C/n$ by row independence. Encoding a parent or a root symbol at each vertex bounds the failure probability by
$$
 \sum_{m\ge m_0}\binom{\lfloor3\kappa n\rfloor}{m}(m+1)^m
         (C/n)^{m-m/\lceil\ln n\rceil}
 \le \sum_{m\ge m_0}(C'\kappa)^m .
$$
Take $\kappa$ small and use $q\ln n=o(p)$, $p\ln n=o(w)$. The bound for $H\cup S$ holds for every subcollection by monotonicity of the number of rows in large components.

Merge the cells of each component of $H$. Set aside the pin component, or the pin cell if isolated, and all large components as background. This accounts for $O(p)$ original cells. Other blocks have $O(\ln n)$ original cells. Count their incidence by $\bar U$. Simultaneously for all $H$,
$$
     |\bar U(J)|>6.01|J|\qquad(J\cap H=\varnothing,\ p\le |J|\le R).
$$
Indeed, condition only on the rows of $H$ satisfying the preceding component bound. At size $v\ge p$ the defect probability per slot is at most $Cv\ln n/n$. The union bound over names and patterns is at most $(C'(\ln n)^{2.99} n^{-0.99}v^{1.99})^v\le n^{-0.004v}$ eventually. Sum over $H$.

**Individual queries.** For any $P_0$ of at most $p$ additional row names outside $H$, choose a maximum-cardinality maximizer $Z$ of
$$
          6.005|J|-|\bar U(J)\setminus\bar U(P_0)|,
                    \qquad J\cap H=\varnothing,\ |J|\le R .
$$
Comparison with zero gives $|Z|\le1800p$. There is room to add every missing row of $P_0$ at positive gain, so $P_0\subseteq Z$. Move blocks touched by $Z$ to the background, and put $C_0=H\cup Z$. The remaining free incidence $U$ satisfies
$$
       |U(J)|>6.005|J|\qquad
           (J\cap C_0=\varnothing,\ 0<|J|\le R/2).            \tag{5}
$$
This follows by adjoining $J$ to $Z$ and using the size tie-break. The background contains $O(p\ln n)$ original cells.

**Conditioning.** Products on $C_0$ are independent uniform for each pin. For every nonempty subfamily, more than three times its size in original cells are hit in just one slot, since the number of such cells is at least twice the expansion minus nine times the size. Peel a row at a private cell. Its product is uniform given all other cell permutations and the remaining rows ignore this cell. Iterate.

Fix $c=Y_{C_0}$ and any compatible background permutations. Free blocks are independent, with uniform states among permutations satisfying their internal constraints from $H$. Each individual position in a free block can take every letter. Prescribe its original cell first, then peel and solve in reverse, since excluding one cell still leaves private cells in every nonempty subfamily. Rows in $Z$ lie wholly in the background.

Take paths consistent with repeated queries to the same row. The transcript fixes the queried products. Since the procedure is deterministic, those products also determine which path was taken. For each path the values of $c$ consistent with that path have the same probabilities $60^{-|C_0|}$ at every pin. Row names and $Z$ can be chosen separately on each path. The path events are disjoint. We prove transfer for **each** $c$ and **every** compatible background. The conditional background laws need not agree across pins.

## 3. Reserving rows from a chosen support

After substituting $c$, let $S\in\mathscr S$. The following properties are simultaneous. The proof permits the selected subset of $S$ to depend on the entire host.

**Low defect.** Every $(S\cup S')\setminus C_0$, $S,S'\in\mathscr S$, has defect at most $2D$ relative to $U$. Before moving the blocks of $Z$, expose the at most $v\le 2K_0n^{0.74}$ rows outside $H$ with these names. Given $H$, the probability of at least $D$ defects is bounded by
$$
       \left(\frac{C v(p+v\ln n)}{nD}\right)^D
          \le (n^{-0.01+o(1)})^D .
$$
This absorbs all choices of $H,S,S'$. Removing rows cannot increase defect. Moving blocks touched by $Z$ increases defect by at most $9|Z|=o(D)$.

**A comparison partition.** We will merge the nine free blocks of each row of a set $M\subseteq S\setminus C_0$, chosen so that all $9|M|$ blocks are distinct. For any proposed outside set $T$ disjoint from $M\cup C_0$, the following exposure does not use any row of $T$.

1. Expose $H$, $Z$ and $S\setminus T$ by their names. Here the possible names of $Z$ are enumerated in advance, with at most $n^{5401p}$ choices. We do not condition on the rule that selected them.
2. Form components of $H\cup(S\setminus T)$ on original cells. Put the pin component, large components and every component or single cell touching $Z$ in the background. Include the original background of §2. Merge the remaining components separately.
3. Mark the original cells in the old free blocks of §2 touched by $(S\setminus T)\setminus C_0$. There are at most $C n^{0.74}\ln n$ marked cells.

This partition is coarser than the one formed using $M$, since $M\subseteq S\setminus T$. Its background contains $O(w+p\ln n)=O(w)$ original cells and each other block contains $O(\ln n)$. The bounds follow from the component events of §2. In probability estimates we test only the bounds on the already exposed sets. We never condition on a global event involving the still unexposed $T$. The comparison works for every eligible $M$ at once.

**Restoring expansion.** For any such merger, with incidence $\widetilde U$, one has
$$
      |\widetilde U(J)|>6.005|J|\qquad
      (J\cap(C_0\cup M)=\varnothing,\ w\le |J|\le R/2).
$$
Indeed take $T=J$ in the comparison partition. Each fine defect is a coarse defect. At size $v\ge w$ the same calculation as in §2, now requiring at least $2.995v$ defects, gives a bound at most $n^{-0.004v}$ after the union over $J$. This absorbs $n^{O(p+q)}$ choices of $H,Z,S$. We have paid no factor for the number of subsets $M$.

Given *any* $A\subseteq S\setminus C_0$, greedily select disjoint nine-block rows from $A$. Each rejection charges a defect. Write $M_0$ for the selection. With these temporary mergers choose a largest maximizer $J_*$ of $6.005|J|-|\widetilde U(J)|$ among sets outside $C_0\cup M_0$ of size at most $R/2$. It has size less than $w$. Undo every merger touched by $J_*$ and drop the corresponding rows from $M_0$. The surviving set $M$ satisfies
$$
 \begin{aligned}
      |A\setminus M|&\le2D+9w,\\
      |U'(J)|&>6.005|J|\quad
     (J\cap(C_0\cup M)=\varnothing,\ 0<|J|\le R/4),
 \end{aligned}                                                    \tag{6}
$$
where $U'$ counts free blocks after the surviving mergers. To prove the second assertion, split $J$ into its part in $J_*$, its part in $M_0\setminus M$, and the rest. The first two parts together see restored blocks inside the old $\widetilde U(J_*)$ and obey (5). By maximality the remaining part, if nonempty, adds more than $6.005$ times its size in blocks outside that set.

Prescribe $y=Y_M$ freely. The new merged blocks still have independent choices of feasible states. Every position still has every letter available. Fix a state of the constituent block containing that position, and adjust a factor from another constituent block to realize the prescribed product.

## 4. How many prescribed products can one closure touch?

This is the new counting step. Fix a repaired $M$ and use $U'$ from (6). For an outside support $B$ of size at most $d$, define $K(B)$ as the largest maximizer by inclusion of
$$
     6|I|-|U'(I)\setminus U'(B)|,\qquad
     I\cap(C_0\cup M)=\varnothing,\quad |I|\le R/4 .           \tag{7}
$$
Nonnegative score and (6) imply that any nonempty maximizer has size less than $1800d$. Unions of two maximizers are admissible and maximize by supermodularity. Thus the largest exists and contains $B$. Each block formed by a row of $M$ carries one prescribed coordinate of $y$. Let $m(K)$ count the distinct such blocks touched by $K$.

**Contact estimate.** With high probability, simultaneously for every choice above,
$$
 \boxed{\quad |B|\le d,\quad |B\setminus S'|\le K_0D
         \ \text{for some } S'\in\mathscr S
       \quad\Longrightarrow\quad m(K(B))<0.99d .\quad}        \tag{8}
$$

**Proof.** Write $J=K(B)\setminus B$, $j=|J|$. Comparing the score with that of $B$ gives
$$
                  |U'(J)\setminus U'(B)|\le 6j.
$$
Expose the names in $T=B\cup J$ last, in order $B$ followed by $J$. There are at least $3j$ defects among the slots of $J$ in the fine partition, counting hits to blocks already seen in $B$. If (8) fails, there are also at least $\lceil0.99d\rceil$ first visits in $T$ to distinct blocks carrying prescribed products. **These visits and the $3j$ defects occupy disjoint slots.**

Use the comparison partition in §3 for $T$. A first visit to a prescribed block is a hit to the marked cells. Its conditional probability is bounded by $C n^{-0.26}\ln n$ at a specified slot. A fine defect implies a coarse defect, of conditional probability at most
$$
              C(w+1800d\ln n)/n=n^{-0.508+o(1)}.
$$
A first visit in the fine partition might itself be a coarse defect. The disjoint slots selected in the fine partition still give two disjoint sets of constraints in the coarse experiment. We may union bound over all disjoint slot patterns in $2^{O(d)}$ ways. The marks, coarse partition and all probability bounds are available before $T$ is exposed. For any fixed disjoint pattern, multiply the conditional bounds in exposure order. This works even for slots in the same row. This is why the selection of $M$ incurs no entropy cost.

For fixed $S'$ the number of possible $B$ is at most
$$
 \left(\sum_{i\le d}\binom{\lceil K_0 n^{0.74}\rceil}{i}\right)
 \left(\sum_{i\le K_0D}\binom{100n^2}{i}\right)
 \le n^{(0.74-0.492)d+o(d)}.
$$
There are at most $\binom{100n^2}{j}\le n^{(2-0.492)j+o(d)}$ choices of $J$ for each $j\le1800d$. The last bound is uniform, since $j\ln(d/j)=O(d)$ as an upper bound, with zero used at $j=0$. All choices of $H,Z,S,S'$ together cost $n^{o(d)}$. Summing the probability estimates gives
$$
 \begin{aligned}
 \Pr(\text{failure on the preceding good events})
 &\le\sum_{j\le1800d}
    n^{(0.248-0.99\cdot0.26)d+(1.508-3\cdot0.508)j+o(d)}\\
 &=\sum_{j\le1800d} n^{-0.0094d-0.016j+o(d)}=o(1).
 \end{aligned}                                                    \tag{9}
$$
The estimated event includes every bad closure, even when its support and its prescribed coordinates were selected using the host. This proves (8).

The exponents also show a limit of this estimate. For set-size exponent $\beta$, cutoff exponent $\xi$ and a contact fraction $c<1$, the two entropy inequalities used here require $\beta-\xi<c(1-\beta)$ and $2-\xi<3(1-\xi)$. Together they require $\beta<3/4$. The counting argument therefore leaves the boundary case open.

## 5. Coefficient recovery with the actual contact count

Here is the precise use of the inversion argument of [I, §4] and [A, §4.1]. Fix $c$ and the background as in §2. Use a fixed auxiliary alphabet in each free block and map it onto its feasible states. One may redirect infeasible assignments to a fixed feasible state depending only on the block's local prescribed product, if any. Write $\omega$ for these choices. For
$$
     P(y,\omega)=\sum_{B,\alpha} f_{B,\alpha}(y)
                         \prod_{E\in B}[Y_E(y,\omega)=\alpha_E],
     \qquad |B|\le d,\quad \alpha_E\ne e,                     \tag{10}
$$
use outside supports disjoint from $C_0\cup M$ and satisfying the covering requirement in (8). The coefficients are arbitrary functions of $y$.

**Lemma.** Each coefficient in (10) is a sum of terms
$$
                         g(y)P(y,\omega^*)                    \tag{11}
$$
with fixed $\omega^*$ independent of $y$, where each $g$ depends on fewer than $0.99d$ prescribed coordinates. In particular evaluation is injective at fixed $y$ in the outside coefficients.

**Proof.** Write $K=K(B)$. Every nonempty disjoint $J$ with admissible union adds more than $6|J|$ blocks outside $U'(K)$, by the size tie-break in (7). Thus a row with at least three slots in $U'(K)$ lies in $K$, and more than $3|J|$ of the new blocks are hit just once. Also if $U'(B')\subseteq U'(K)$ then $K(B')\subseteq K$. Indeed, in the score for $B'$, going from $K\cap K(B')$ to $K(B')$ gives nonnegative gain. Adding the same difference to $K$ in the score for $B$ costs at most as many new blocks. Maximality proves the inclusion. All required unions fit since $3600d+1<R/4$ eventually.

Group the occurring supports by closure. For a class $K$ take mixed binary differences on blocks of $U'(K)$ with the following property. Any support of size at most $d$ seeing all difference blocks has closure containing $K$. Terms of other classes vanish unless their closure contains $K$.

To see that these tests separate the class of closure exactly $K$, fix $y$ and a nonzero formal combination in this class. Keep only its nonzero supports. Starting at $I=\varnothing$, while $K(I)\ne K$, consider the union of the kept supports outside $K(I)$. It is a nonempty subset of $K$. Some row in it has three private new blocks by the preceding count. Select these blocks for differences, append the row to $I$, and retain only supports containing it. At least one remains. The closure strictly increases and $|I|\le d$. When $K(I)=K$, every discarded support misses a selected block. Any support meeting all selected blocks has each row of $I$ in its closure by the three-slot rule, so its closure contains $K$. For the empty closure take ordinary evaluation.

In the retained terms, all selected rows have their three private blocks untouched by any other retained row. Expand on the selected rows. A nonzero formal coefficient in the other retained rows can be made one by prescribing those products. Peeling at private blocks and solving backwards makes this possible by (6). These rows avoid all difference blocks.

The threefold differences of one selected row span all 59 indicator directions. In $\mathbb F_2[G]$ the augmentation ideal $I_G$ satisfies $I_G=I_G^2$, since $g\mapsto g-1\bmod I_G^2$ is additive and $A_5$ is perfect. Hence $I_G^3=I_G$. Fixed group elements between factors preserve the span, and deleting the identity coordinate identifies the ideal with $\mathbb F_2^{59}$. Each selected slot can take all letters in its free block. Independence of the selected blocks therefore gives a product of differences detecting the nonzero tensor. This proves full column rank on the diagonal class.

Choose the left inverse on each diagonal class using only products in the blocks of $U'(K)$. The tests may include all fixed auxiliary settings and pairs of settings, so their indices need no dependence on $y$. The off-diagonal matrix from a class $K'\supsetneq K$ uses only products in $U'(K')$. Substitute successively from larger to smaller classes. Every multiplier on an individual chain depends only on the products touched by its largest closure. That closure is one of the classes **actually present** in (10). Along a chain, $K_1\subseteq K_2$ implies $U'(K_1)\subseteq U'(K_2)$, so earlier factors cannot introduce a prescribed coordinate outside the last class. No missing class needs to be introduced. By (8) it costs fewer than $0.99d$ coordinates. Expanding differences into evaluations proves (11).

## 6. One cutoff proves the theorem

Fix $c$ and the background. Suppose a formal leaf polynomial after substituting $c$ is nonzero and vanishes on all compatible free states. Choose a basis monomial of **maximum support size** $t$ with nonzero coefficient, and denote its support by $A_0$. Let $S\in\mathscr S$ cover all but at most $K_0 D$ of its rows. Reserve $M$ by (6) from $A_0\cap S$. In particular
$$
              M\subseteq A_0,\qquad |M|\ge t-(K_0+2)D-9w.
                                                                  \tag{12}
$$
Split the formal polynomial as $P_{\le d}+P_{>d}$ by the number of rows of a monomial outside $M$.

The target monomial lies in $P_{\le d}$ since $D=o(d)$. In the formal expansion of that part as in (10), the coefficient of its outside monomial has degree **exactly $|M|$** in $y$. Its basis term on all of $M$ has coefficient one by uniqueness.

On the other hand, for fixed $\omega$, a monomial of $P_{>d}$ has at most $t-d-1$ direct rows in $M$. Its other rows are covered by some $S'$ and at most $K_0D$ extra rows. A row outside $M$ can depend on a prescribed product only by touching its merged block. For rows of $S'$ each distinct such contact charges a defect in $(S\cup S')\setminus C_0$, counting the rows of $M$ first. The extra rows cost at most $9K_0D$ more contacts. Thus
$$
         \deg_y P_{>d}(y,\omega)
                   \le t-d-1+(2+9K_0)D .                       \tag{13}
$$
The zero polynomial has degree $-\infty$. Vanishing on all feasible states gives $P_{\le d}(y,\omega)=P_{>d}(y,\omega)$ for all $y,\omega$. Apply (11) to $P_{\le d}$ and use (13) on its evaluations. Every recovered coefficient has degree at most
$$
         t-d-1+(2+9K_0)D+0.99d < |M|                           \tag{14}
$$
for large $n$, by (12) and $D=o(d)$. This contradicts the target coefficient. In particular if the high part is empty, injectivity alone gives the contradiction.

We have proved the following local statement. At fixed $c$ and compatible background, any formal polynomial in the indicated class that vanishes on all feasible free states vanishes on the **entire formal cylinder** $Y_{C_0}=c$. The cylinder here is the subset of $X$ fixing these row values. For a procedure, any formal input specifies a path and an extension $c$ of its answers. Every such $c$ is possible at every pin. Applying the local statement proves (2).

To prove (3), a nonzero formal leaf at fixed $c$ is nonzero on free states at every compatible background. Its row degree is at most $K_0(n^{0.74}+D)$. Viewed on the independent free blocks of §2 it has degree at most nine times this quantity. Choose a maximum-support term in the product basis of those block states. Arbitrarily fixing all other blocks preserves a nonzero coefficient, so at least one setting on its support works. Each free block contains $O(\ln n)$ original cells, giving each feasible state mass at least $(60!)^{-O(\ln n)}$. This gives the required lower bound on nonzero conditional acceptance. Average over the possibly different backgrounds and the common probabilities of $c$ on each path. This completes the proof.

## 7. A local necessary condition for any lost positive

The next consequence is for an arbitrary acyclic trace. Let the input span consist of 1 and the public bits. Each gate appends a product of two affine combinations of current wires. A quadratic readout is sound if it vanishes on all true negatives. A positive is lost when some sound readout first accepts it.

Fix any lost positive $x$ and a gate $j$ by which it has been lost. Let $V$ be the wire span just before that gate. Choose **any** permitted $H,P_0$, take $c=x|_{C_0}$, choose **any** nonidentity pin $u$ and **any** compatible background. Write $\lambda$ for the conditional law of the remaining negative public inputs at these choices. It is well defined by §2. The point $x$ need only be in the formal cylinder. Its own hidden word need not come from the cell law.

There is a constant $C_1$ such that with $\Gamma=(60!)^{-C_1 n^{0.74}\ln n}$, the following holds for every $G_-\subseteq\operatorname{supp}\lambda$ with $\lambda(G_-)>1-\Gamma$. For integers $a_0,k_0\ge0$ with $a_0+k_0\ge1$, let
$$
   W=\mathcal A_{a_0,k_0},\qquad
   b=\dim\big((V|_{G_-}+W|_{G_-})/W|_{G_-}\big).
$$
All individual public inputs are in $W$. Write $a=\lfloor n^{0.01}\rfloor$. Then
$$
       \boxed{\quad (b+3)a_0>a
                    \quad\text{or}\quad (b+3)k_0>D .\quad}     \tag{15}
$$
In particular, even after allowing arbitrary functions of a single batch for free and taking their span, the prefix must supply more than $a-3$ independent additional directions on **every** such negative set. The trace length is unrestricted. The condition also holds for a subtrace retaining only the ancestors needed to compute a chosen detecting readout, at its final product or any later step.

**Proof.** This uses the negative-side modeling argument of [I, §2] and [T, §10]. Suppose both budgets fit. On $G_-$ traverse the prefix, retaining outputs that are independent modulo $W$ and the earlier retained outputs. There are exactly $b$. For a retained gate take its actual product rule on the modeled wires. For any skipped one use its representation on $G_-$ as a function in $W$ plus a combination of earlier retained outputs. The resulting models agree with all wires on $G_-$.

If $U_i$ is the span of $W$ and the first $i$ retained modeled products, Boolean idempotence gives
$$
          U_i^\ell\subseteq W^{i+\ell}\subseteq
                   \mathcal A_{(i+\ell)a_0,(i+\ell)k_0}.
$$
Remove the newest modeled product, which occurs at most once in a monomial, replacing it by two older factors. Iterate. Each skipped gate's discrepancy from its product rule is a member of $U_i^2$ vanishing on $G_-$. By the conditional minimum-mass argument of §6 it is zero on the whole formal cylinder. Choose $C_1$ large enough for that argument uniformly in the parameters here. All modeled wires thus agree with the trace at $x$. Append gate $j$ by its actual rule. Any detecting readout lies after modeling in $U_{b+1}^2$ and vanishes on $G_-$. The same transfer forces it to vanish at $x$, a contradiction.

### A consequence using just one detector

There is a second test with no count of unused wires. Let $D_*$ be any sound quadratic readout accepting $x$, expressed as a function of public rows by composing its circuit. Expand it on $X$ in the basis anchored at $x$, using row indicators of values other than the value at $x$. Call a support exceptional if it cannot be covered by $a$ batches and $D$ extra rows.

**No choice of $q$ batches and $p$ individual rows meets all exceptional supports of this detector.** Otherwise set those queried values to the values of $x$. Every exceptional monomial disappears, since a touched nonconstant factor is zero at its anchor. On the cylinder the remaining expression is in $\mathcal A_{a,D}$. Setting the additional rows of $Z$ to their values at $x$ preserves this membership. The expression is zero on all the corresponding negatives and one at $x$, contradicting §6. This is a necessary condition on one detected point and one readout. It applies as well to any other formal expression agreeing with that readout on the promise.

### A circuit class with different query trees for different wires

Here is a direct consequence with no rank computation. Allow one common adaptive stage querying $q$ batches and $p$ individual rows. At each of its leaves let every observed wire be an arbitrary XOR of functions computed by its own adaptive trees, each reading at most $\lfloor a/2\rfloor$ further batches and $\lfloor D/2\rfloor$ further individual rows per path. The smaller trees need not agree on the queries. Their number is unrestricted.

Expand each tree as the sum of its accepting path indicators. Each indicator is a function of its queried rows. The represented wires belong to $\mathcal A_{\lfloor a/2\rfloor,\lfloor D/2\rfloor}$ at the common leaf, even when the small trees have incompatible paths. Every quadratic readout then belongs to (4). Thus no positive can be lost. This allows different small trees per wire without taking the union of their paths. It does not allow an independent full budget $q,p$ per wire.

### What remains

These arguments avoid a hypothesis on all terminal readouts when the goal is to obstruct even a single detected point. The simultaneous sampled-list guarantee of [A, §6.1] is a different task. In that guarantee a readout may only be zero on sampled negatives, so the soundness argument above cannot simply replace its assumption.

A large rank in (15) and a large family of exceptional supports can occur in small circuits. Neither condition gives a superpolynomial lower bound on general traces. In particular there is no proof here that a proposed first total loss must violate either condition. The [multiscale example](multiscale-relabeling.md) constructs an efficiently computable alternative label that survives the strengthened transfer tests.

## 8. Review points and sources

The main checks are that the coarser partition can be formed without the tested rows, that the two sets of charged slots in (9) are disjoint, and that only closures present in (10) occur in a chain of the inverse. The strict degree gap in (14) is asymptotic. The [finite checks](checks/check_batch_extension.py) model these steps with five slots per row and, for inversion, a three-letter cyclic alphabet. They include 14,537 coarsenings in which a first visit in the fine partition is a defect in the coarser one. The 27 inverse matrices test dependence on the coordinates of the largest closure along a chain. See the [run record](checks/README.md) for reproduction instructions.

- [I] [One host, one trace and two different outcomes at the final gate](batch-interactions.md), §§2–6 and 10.
- [A] [Adaptive queries to whole batches before a global test](adaptive-batch-queries.md), especially §§2–5 and 6.1.
- [T] [One loss with polynomially many exceptions, then a second loss](two-losses.md), §10.
- [G] [How much can one gate eliminate?](one-gate.md), §§1–4.
- [M] [A multiscale counterexample to the strengthened tests](multiscale-relabeling.md).
