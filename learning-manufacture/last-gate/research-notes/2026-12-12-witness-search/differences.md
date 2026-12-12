# Kernel R · Eight or nine differences for controlling losses

*Proposed proof for independent review · 12 December 2026*

## Result

For the random host of [G] and [M], we propose the bound

$$
\boxed{\displaystyle \delta_{\lfloor c n^{5/7}\rfloor}=0.}
\tag{1}
$$

Here $c>0$ is absolute, $60\mid n$ and the host event has probability $1-o(1)$. The conclusion applies to **every prefix of every trace** within the budget. A quadratic readout vanishing on the balanced negatives then vanishes on the whole public cube. The same holds for the full promise.

Section 6 of [M] obtained the exponent $4/7$. We keep the law of [M, §5] and change the rank extraction. Two rows may have just four private variables each. Eight differences leave unwanted terms, which we group by the columns they see. For each class, either a new minor gives ten variables per pair or removing a few initial pairs reduces the class to low rank. The cost is measured in **initial pairs**. Many interfering rows can touch a single pair.

Equation (1) falls short of $r=n$. It settles neither the mass bound for polynomial traces nor $\mathrm P$ versus $\mathrm{NP}$. It concerns the first time **even one** positive can be lost, however much more expensive full recovery might be.

## 1. Model and reduction

Let $G=A_5$ and $t=100n^2$. The $t$ rows are independent uniform ordered nine-tuples of distinct positions in $[n]$. A row name is its list index. Write $E$ also for its position set and $Y_E(z)$ for the ordered product of the letters of $z$ on that row. Fix the pin $i$. Balanced words contain $n/60$ copies of every letter. The full promise of [G] contains all balanced words. For the chosen promise, $P$ requires $z_i=e$ and $N$ requires $z_i\ne e$.

The public cube is $G^t$. Its binary coordinates $x$ are the 59 nonidentity indicators per row. Unless otherwise stated spaces and ranks are over $\mathbb F_2$. Start with $V_0=\operatorname{span}(1,x)$ and append at each gate a product of two elements of the current space. Write $V^k$ for the span of products of $k$ elements. The survivors, losses and minimax value of [G] are

$$
\begin{aligned}
H(V)&=\{z\in P:\ \forall D\in V^2,\ D|_N=0\Rightarrow D(z)=0\},\\
L_j&=H(V_{j-1})\setminus H(V_j),\\
\delta_r&=\min_{\nu\in\Delta(P)}
 \max_{\text{normalized traces},\,1\le j\le r}\nu(L_j).
\end{aligned}
$$

Normalization requires each gate to increase the dimension on $N$. The proof works without normalization.

Put $B=n^{5/7}$, $L=\lfloor\lambda B\rfloor$, $R=\lfloor\alpha L\rfloor$ and $h=\lfloor\eta R\rfloor$. Choose the positive constants $\lambda,\alpha,\eta$ sufficiently small in that order. Each scale remains comparable to $B$. Write $U$ for the uniform law on the public cube with $t$ independent rows. The analytic goal is

$$
\sup_{u\in G,\;\deg Q\le2}
\left|\mathbb E_{\nu_u}(-1)^{Q(x(Y))}
      -\mathbb E_U(-1)^{Q(x(U))}\right|
\le \exp(-c_0 B).
\tag{2}
$$

The law $\nu_u$ of [M] is supported on balanced words with $z_i=u$. Section 2 recalls its construction. Sections 3–7 prove (2), and §8 deduces (1).

## 2. Correcting the balanced law

We recall [M, §5] to specify the dependency. Write $\mu_u$ for the uniform balanced law with $z_i=u$. For this construction alone label the letters by $\mathbb Z/60\mathbb Z$. Let $\chi_a$ be the characters of the product of these cyclic groups. The size $|a|$ counts nonzero row frequencies. For small enough $\lambda$, with probability $1-o(1)$ simultaneously for all 60 pin values $u$,

$$
\sum_{0<|a|\le2L} e^{|a|}\left|\mathbb E_{\mu_u}\chi_a(Y)\right|=o(1).
\tag{3}
$$

Fix $s$ names and corresponding nonzero frequencies. Among the $9s$ slots let $b$ nonpin positions occur just once. Condition on the other used positions. The remaining $b$ letters are drawn without replacement from a labeled population of size $T=n-O(s)$ whose letter distribution has $\ell^1$ distance $O(s/n)$ from uniform. Bijectivity of the product in each slot separately centers the integrand in each of these $b$ letters under the uniform law.

The conditional mean has absolute value at most $C^s(s/n)^{b/2}$. Start with independent label draws. The indicator of distinct labels is the sum over permutations of their signs times the indicator of equal labels within each cycle. Signs cancel whenever an equality class has size at least two. Normalization costs $T^b/(T)_b\le\exp(O(s^2/n))$. Each fixed point costs $O(s/n)$ on replacing its law by its difference from uniform. Separate centering permits all these replacements together. For the remaining $k$ slots the deficit $\ell$ between slots and cycles is at least $k/2$. Label equality costs $T^{-\ell}$. Successive insertion into cycles bounds the number of permutations of deficit $\ell$ by $\binom k\ell k^\ell$. The weighted sum is at most $2^k(k/T)^{k/2}$ for $k>0$ and equals one for $k=0$. Summing over choices of fixed points gives the bound.

If $v$ exposed slots repeat an earlier position or hit $i$, then $b\ge9s-2v$. A prescribed repetition pattern costs at most $(Cs/n)^v$. Summing over patterns bounds the host expectation of the absolute moment by $C^s(s/n)^{9s/2}$. After summing over frequencies and supports, the size-$s$ term in the expectation of (3) is at most

$$
\left(C\,s^{7/2}/n^{5/2}\right)^s.
$$

For small enough $\lambda$, this is dominated by $2^{-s}$ through $2L$ and each fixed term tends to zero. Summation and Markov's inequality give (3).

For frequencies of size at most $L$ put $K_{ab}=\mathbb E_{\mu_u}\overline{\chi_a(Y)}\chi_b(Y)$. In the norm $\|c\|=\sum_a e^{|a|}|c_a|$, (3) gives $\|K-I\|=o(1)$ in operator norm because $|a|-|b|\le |a-b|$. The geometric series gives a unique solution to $Kc=\mathbf e_0$ with $\|c-\mathbf e_0\|=o(1)$. Conjugation yields $c_{-a}=\overline{c_a}$. Set

$$
d\nu_u=W_u(Y)\,d\mu_u,\qquad
W_u=\sum_{|a|\le L}c_a\chi_a,\qquad \sum_a e^{|a|}|c_a|\le2.
\tag{4}
$$

The density is real, uniformly $1+o(1)$ and normalized. The equations make every set of at most $L$ public rows exactly independent and uniform under $\nu_u$.

## 3. Uniform host properties

Impose all properties below before choosing $Q$. Removing a row from consideration for a minor leaves it in the host and the phase.

### 3.1. Small configurations and position sets

Define the defect of $k$ distinct names as $9k-|\bigcup E|$. For $k=2,3,4$ the expected number of configurations with defect at least $2k$ is $O(1)$. The names have $O(n^{2k})$ choices and each prescribed repetition costs $O(1/n)$. Mark all their names. With high probability $o(h)$ names are marked. Call all other names regular. Each set of $k$ names containing a regular name has defect at most $2k-1$. The same estimate with five repetitions ensures that no pair in the host shares five positions.

In particular, for regular $E,F$ with $a$ common positions, a third row meets $E\cup F$ in at most $5-a$ positions. For $a=0$, at most one third row has five hits by the four-name bound. Any other row shares at most three positions with a regular row.

We also need that for every $W$ of $w\le100L$ positions at most $5w$ rows meet $W$ at least five times. For $w\ge5$ a union bound for failure at size $w$ is

$$
\left[\frac{en}{w}\left(C\,\frac{w^4}{n^3}\right)^5\right]^w .
\tag{5}
$$

The base increases with $w$ and is $O(n^{-3/7})$ at $100L$. The sum tends to zero.

### 3.2. Permitted deletions near frequent positions

Fix a small $\epsilon>0$. For sufficiently small $\eta$, simultaneously for every $S$ of size at most $20h$, we can remove at most $\epsilon R$ names so all remaining names are regular and have the following properties. Put

$$
p_E=|E\cap S|,\qquad E^\circ=E\setminus S,\qquad
j=|E^\circ\cap F^\circ|.
$$

Then $p_E\le4$ and for any two distinct remaining names

$$
j=2\Rightarrow p_E+p_F\le4,\qquad
j=3\Rightarrow p_E+p_F\le1.
\tag{6}
$$

When $j=1$ and $p_E=p_F=4$, **no third host row** meets four positions of $(E^\circ\setminus F^\circ)\cup(F^\circ\setminus E^\circ)$.

For the uniform proof, marked names and rows hitting $S$ five times cost $o(h)+100h$ by (5). For each bad pair type, delete the endpoints of a maximal matching, a maximal family of pairs sharing no names. For fixed $S$ the expected number of size-$\ell$ matchings with $j$ shared positions outside $S$ and at least $b$ total hits in $S$ per pair is bounded by

$$
\frac{\left(Cn^{4-j}(h/n)^b\right)^\ell}{\ell!}.
\tag{7}
$$

Choosing slots in $S$ and equalities outside $S$ pays separately for these constraints. The pairs $(j,b)=(2,5),(3,2)$ give bases $O(n^{4/7})$ and $O(n^{3/7})$ before division by the factorial.

For the last type a witness row can serve several pairs. Independently color names red or blue with equal probabilities. If a matching of size $\ell$ exists, fix it and one witness per pair before coloring. On average $\ell/8$ pairs have two red endpoints and a blue witness. Since the count lies in $[0,\ell]$, with probability at least $1/15$ at least $\ell/16$ pairs qualify.

Condition on the coloring and all blue rows. For a given red pair and fixed blue row, eight slots must hit $S$, one equality is required outside $S$, and four other private slots outside $S$ must meet the blue row. These slots are distinct from those of the equality. The probability is at most $C(h/n)^8 n^{-5}$. Sum over at most $100n^2$ blue witnesses. Disjoint red pairs remain conditionally independent. For $k=\lceil\ell/16\rceil$ the expected number of colored matchings of size $k$ is thus at most

$$
\frac{\left(C n^{4+2-5}(h/n)^8\right)^k}{k!}
\le \frac{(C n^{-9/7})^k}{k!}.
\tag{8}
$$

A factor of 15 returns to the uncolored event. For $\ell=\lceil\epsilon R/12\rceil$, (7) and (8) each give probability $\exp(-\Omega(\epsilon R\log n))$. Taking $\eta$ small permits the union over $\exp(O(h\log n))$ choices of $S$. The three matchings cost at most $6\ell$ names, leaving room for the initial deletions. The third-row guarantee also covers deleted rows.

### 3.3. The five outside positions

Here is a deterministic consequence of (5). For $|W|\le40h$, consider all rows $Z$ with exactly four slots in $W$ and their five-element sets $B_Z=Z\setminus W$. By flagging $O(h)$ such rows we can ensure that every outside position occurs in at most an absolute $D_0$ of the remaining sets $B_Z$.

Indeed, if $h$ outside positions each had more than $D_0$ incidences, their union with $W$ would meet at least five slots of more than $D_0h/5$ rows. For $D_0=2000$ this contradicts (5). Adjoin all outside positions of degree above $D_0$ to $W$. There are fewer than $h$. By (5) at most $5\cdot41h$ of the rows under consideration touch those positions. Flag them. This avoids requiring pairwise disjointness of all the $B_Z$.

## 4. From high rank to row pairs

Write the binary quadratic as a constant, unary row tables and terms $x_E^\top A_{EF}x_F$ between distinct rows, each pair counted once. Set $A_{FE}=A_{EF}^\top$. Each block is $59\times59$. The cross rank is the maximum scalar rank of a rectangle between two disjoint families of names.

A **five-position selection** consists of two families of names with five chosen positions per name, all distinct and outside $i$. Each selected name meets just its own five among these positions, and no other host row meets more than four. We seek either such a selection of cross rank $\Omega(h)$ between the two sides or a direct reduction to eight or nine differences.

### 4.1. A first pivot sequence

For cross rank at least $R$ take an invertible scalar minor of order $R$ between two disjoint families. A name may still supply several coordinates. Let $S$ contain $i$ and all positions present in more than $R/h$ distinct names of the minor. Then $|S|\le 1+18h$. Apply §3.2 with $59\epsilon<1/4$. Losing a name costs at most 59 in rank, leaving rank at least $3R/4$.

Choose a nonzero pivot, pass to the Schur complement and remove names whose residual sets meet either residual set of the pivot, including the two chosen names. This costs $O(R/h)$ per step because each position outside $S$ is infrequent among names of the minor. We can take $m=\Theta(h)$ steps with $m\le h$. In the **original** matrix the $m$ selected row coordinates and $m$ selected column coordinates give an invertible minor. Elimination on this submatrix in pivot order uses the same nonzero pivots. Deleting other indices leaves the updates on retained indices unchanged.

The $2m$ names are distinct and the residual sets of different pairs are disjoint. Keep just one scalar coordinate per name from now on in this extraction. Fix

$$
W=S\cup\bigcup_{\text{pivot names}} E,\qquad |W|\le 40h.
$$

### 4.2. A graph and two cases

On the $2m$ names join partners of the same pivot. Also join $E,F$ when a third row meets both residual sets and at least five positions of their union. There are $O(m)$ edges. By (5) on the union of residual sets only $O(m)$ third rows qualify, each meeting at most 18 names in residual positions. Delete vertices of degree above a large constant $\Delta$ at a rank cost of at most $m/4$.

Take a largest invertible minor of size $s$ whose names together form an independent set in the remaining graph. Fix a small $\xi>0$, specified in §5.3.

**Case $s\ge\xi m$.** Choose any five residual positions for each name of the minor. They are private among the chosen names. Any other row hitting at least five must touch at least three names by regularity and graph independence. There are $O(s)$ such rows by (5). Keep names independently with probability $p$. Expected rank is at least $p^2s$. The retained scalar rows are independent on all columns, and a column basis for those rows retains an expected fraction $p$. For each other host row still hitting at least five positions, delete the retained names it hits. Expected cost is $O(p^3s)$ since the row meets at most nine names and needs at least three. A deleted name meets no selected position of any other name. Small fixed $p$ therefore gives a five-position selection of rank $\Omega(h)$.

**Case $s<\xi m$.** Remove the minor's names and their neighbors. On the remaining rectangle subtract the Schur correction through that minor, of rank at most $s$, taking zero if $s=0$. Every nonzero coefficient of the corrected matrix is an edge, since otherwise the independent minor could be enlarged. Its rank is at least

$$
3m/4-2(\Delta+1)s-s\ge m/2
$$

for small enough $\xi$. Repeatedly choose a nonzero coefficient and remove both endpoints and their neighbors. Bounded degree gives $\Omega(m)$ pairs. No edge joins different pairs. Their residual sets are disjoint since original partners were adjacent. On every subfamily of these pairs the corrected scalar matrix is diagonal and invertible. Hence the original matrix has rank at least

$$
\#\{\text{pairs in the subfamily}\}-s .
\tag{9}
$$

The same holds after globally exchanging sides. The construction constants are independent of $\xi$ once the preceding rank inequality holds.

## 5. Eight or nine columns

### 5.1. Local choices on one pair in the second case

For a pair $E,F$ let $p=p_E$, $q=p_F$, $j=|E^\circ\cap F^\circ|$. The numbers of private residual positions are $9-p-j$ and $9-q-j$. After exchanging sides if necessary, the options are as follows.

| Configuration | First side | Second side |
|---|---|---|
| $j=1$, $p=q=4$ | 4 private | 4 private |
| $j=2$, $p=4$, $q=0$ | 3 private and 1 shared | 5 private and a compensating slot |
| All others | 4 private | 5 private |

For $j=0$ both counts are at least five. For $j=1$ they are $8-p,8-q$. For $j=2$, (6) gives $p+q\le4$. For $j=3$ we have $p+q\le1$. Regularity excludes $j\ge4$.

Call all chosen positions **active**, including the compensator. Columns index the free variables, 1 to 4 on the left and 5 to 8 or 9 on the right. Each pair supplies one variable per column. In the second configuration the shared and compensating positions belong to the same left column. Active position sets of different pairs are disjoint.

In that second configuration choose the compensator among the seven private residual slots of $F$ nearest in its order to the chosen shared slot. No other private residual slot of $F$ lies strictly between them. Choose five of the six remaining slots for the right variables. Under initially independent uniform letters let $x$ be the shared letter and $c$ the compensator. After fixing inactive slots the intervening letters have fixed product $t_0$. Replace coordinate $c$ according to the order by

$$
w=x t_0 c\qquad\text{or}\qquad w=c t_0 x
$$

For fixed $x$ this is a bijection. Fixing $w$ leaves $x$ uniform and independent of other free variables. Now $c$ depends only on $x$ and constants. The product on $F$ depends on its five right variables with $w$ inserted as a constant. The product on $E$ depends on its four left variables. **Use this substitution only in the nine-difference branch**, after imposing the histogram by Fourier expansion. Ten-difference extractions use the original letters.

We can ensure every third row meets at most four active positions of the pair. For raw overlap $a=|E\cap F|\ge1$ this follows from §3.1. For $a=0$ at most one third row meets five positions in their union. If it hits five available positions it touches both sides. Omit a hit on the first side, which has at least five available slots for four choices.

Two further facts matter.

- With eight columns no third row meets four active slots of the pair, by the last property of §3.2.
- With nine columns no third row meets all four left columns within the pair. Without compensation all four belong to one regular row. With compensation raw overlap is at least two, so a third row has at most three hits in the whole union.

### 5.2. Outside rows and simultaneous selection

By the table and the two orientations we can keep $\Omega(m)$ pairs of one type and orientation. Transpose the matrix if necessary. Call these the initial pairs for the remaining argument. They inherit (9).

Before selecting a subset, flag the marked rows of §3.1, all rows with at least five positions in $W$ and the rows flagged by §3.3 for this $W$. Their total number is $O(h)$. An outside row is any row other than the names of the pairs currently selected. Exclude two events.

1. An outside row meets at least five active positions.
2. A flagged outside row meets four distinct columns in the eight-column case, or the four left columns in the nine-column case.

The first event has only $O(h)$ candidate rows by (5), and the second also has $O(h)$. Either requires at least two pairs by §5.1. Keep pairs independently at a small fixed rate $p_0$, removing all participating pairs in any violation. A row meets at most nine pairs in active positions. Expected removals are $O(p_0^2h)$ against $\Omega(p_0h)$ retained pairs before deletion. Names of discarded pairs meet no active positions of the others by residual disjointness. Violations therefore cannot reappear. Some selection has $k\ge c_2h$ pairs and no violation.

### 5.3. The remaining terms

Take $\xi$ small enough to ensure $s\le k/4$ in the second case of §4.2. This is possible since $m\le h$ and $c_2$ is independent of $\xi$. Call the names of the $k$ pairs principal. Their left-right rectangle has rank at least $k-s$ even restricted to the single chosen coordinate per name.

An outside row sees at most four active positions. With eight columns call outside rows seeing four distinct columns auxiliary. With nine columns only those seeing the four left columns are auxiliary. Each auxiliary $Z$ is regular and has exactly four slots in $W$, all active in distinct columns. Its five other positions $B_Z$ lie outside $W$ and have bounded degree among auxiliaries. Assign to each auxiliary its four columns and to each principal the columns of its side, using the compensated product convention on the right.

One difference per column cancels any phase missing a column. Besides the principal left-right rectangle, the only quadratic terms that can remain fall into the following rectangles of the full interaction matrix.

- With eight columns take rectangles between auxiliaries of complementary column sets, counting each pair of classes once. Also take the two rectangles between one principal side and auxiliaries of complementary columns.
- With nine columns take just the rectangle between auxiliaries and right principals. Two outside rows together see at most eight columns. So do a left principal and an outside row.

There are at most $\binom84/2+2=37$ interfering rectangles, with no double counting. Section 6 handles them **before** taking differences.

## 6. Eliminating the interfering rectangles

This second rank extraction requires no additional randomness assumption. Use the full scalar matrices of the rectangles, with 59 coordinates per name. For a principal its group is the index of its pair among the $k$ pairs. For an auxiliary its groups are the indices of pairs whose active positions it meets. It has at most four groups.

Fix a threshold $b=\lfloor\theta h\rfloor$ with small $\theta>0$. For each rectangle in §5.3 separately start from its original matrix and repeat the following while a nonzero pivot exists, stopping after $b$ pivots.

1. Choose a nonzero coefficient and pass to the Schur complement.
2. List the groups of both names of the pivot. For every auxiliary name of that pivot also list the groups of every auxiliary whose five outside positions intersect its own.
3. Delete from the remaining rectangle all coordinates of names having a listed group.

Section 3.3 bounds the number of groups added by a constant $C_3$ per pivot. **There is no comparable bound on the number of deleted coordinates.** Distinct pivots of this rectangle have disjoint group sets and disjoint outside positions. The original minor on the pivot coordinates is invertible as in §4.1.

### 6.1. If a rectangle yields $b$ pivots

We extract a five-position selection of rank $\Omega(b)$ for the original phase without expanding other rectangles. We must be able to **pair the names of the minor again**. Keeping the same random subset of row and column indices of an arbitrary invertible minor need not retain rank proportional to the number of retained pairs.

For each name of the $b$-pivot minor take a reserve of nonpin positions private with respect to **all** other names of the minor.

- For an eight-column principal take its four active positions and the unique residual position shared with its initial partner of §5. This last position is inactive. With nine columns a principal in the rectangle is necessarily on the right. Take its five private right positions without compensation. In both cases the five slots lie in $W$. The auxiliary at the same pivot misses them because its only slots in $W$ are active in complementary columns. The other pivots use disjoint groups.
- For an auxiliary take all its slots except those met by the other name at the same pivot. At least six remain by regularity. None is $i$, since its four positions in $W$ are active and $i$ belongs to $S$. They are private with respect to other pivots as well. Outside $W$ the sets of distinct pivots are disjoint. Inside $W$ the auxiliary uses only active positions of its groups, disjoint from residual sets of the other groups. Thus no principal at another pivot can meet them.

For **any** pair consisting of one name from each side of the rectangle, one reserve has at least six positions and the other at least five, since one entire side is auxiliary. Choose two quintuples so no third row meets five positions of their union. If the names share a raw position the three-name defect bound gives this directly. Otherwise at most one third row has five hits in the two names together. If it hits the reserves five times, it touches both and we can omit a hit in the reserve of size at least six.

To preserve rank during simultaneous selection, join two of the $2b$ names when a third row touches both reserves and has at least five hits there in total. The reserves are private, so (5) on their union gives $O(b)$ edges. Remove vertices of degree above a large constant, losing at most $b/4$ in rank.

Repeat §4.2 on this graph with threshold $\xi'b$ for small $\xi'>0$. If an independent minor reaches that threshold, take any five positions in each reserve of the minor. Conflicts require at least three names and independent thinning of names gives the result. Otherwise the same Schur complement and induced matching give $\Omega(b)$ new pairs, with rank on every subset at least its size minus $\xi'b$. For each pair choose the two quintuples just guaranteed. Since the reserves are private these simultaneous choices stay private, and discarded names meet no retained positions.

The $O(b)$ other rows hitting at least five chosen positions must now meet at least two new pairs. Retaining **pairs** independently at small fixed rate $p$ leaves $\Omega(pb)$ in expectation with deletion cost $O(p^2 b)$ for conflicts. Take $\xi'$ small enough after fixing $p$. The diagonal rank bound minus the correction gives remaining rank $\Omega(b)$. This completes the case of a rectangle reaching $b$ pivots.

### 6.2. If every rectangle stops before $b$ pivots

Unite all the group lists and discard the corresponding initial pairs. At most $37C_3 b$ pairs are discarded. Choose $\theta$ to keep this at most $k/4$. The retained principal rectangle then has rank at least $k/2$ by (9).

Fix positions that became inactive. A discarded principal sees no remaining column. An auxiliary losing one of its four active positions now sees fewer than four relevant columns. With eight columns it can no longer participate in an interaction covering all columns. With nine it can no longer cover the four left columns. No new name becomes relevant since column sets only shrink. In particular every still-relevant auxiliary in a rectangle avoids all groups on that rectangle's list.

On these remaining names the **original** rectangle has rank below $b$. Each update has rank one and the final updated rectangle is zero. Restricting the updates to the surviving names expresses the original restriction as a sum of fewer than $b$ rank-one matrices. The total rank cost of the rectangles is at most $37b$.

A rectangle of rank $d$ gives a phase $(-1)^{a(x)\cdot b'(x)}$ with two vectors of $d$ linear forms. The identity

$$
(-1)^{a\cdot b'}=2^{-d}\sum_{s,t\in\mathbb F_2^d}
 (-1)^{s\cdot t+s\cdot a+t\cdot b'}
$$

expands it into products of unary signs of absolute weight $2^d$. Expand only the relevant rectangles this way. Total weight is at most $2^{37b}$. In each term one difference per column will leave only interactions between left and right principals. The final choice of $\theta$ in §7.3 absorbs this weight.

## 7. Phase comparison

### 7.1. Differences and contraction

To pass from $\mu_u$ to independent letters, start with independent uniform letters outside $i$ and $z_i=u$. Impose the 60 exact counts by Fourier expansion modulo $n+1$ on each count. The coefficients have absolute sum one and each phase is a product of unary position phases. Dividing by the probability of balance costs a polynomial factor by the multinomial formula and Stirling's estimate. Now fix unused positions and, if needed, perform the coordinate change of §5.1. Even after compensation a position phase depends on at most one free column.

For independent columns $X_1,\ldots,X_a$ and a product $F$ of phases of modulus one, repeated Cauchy–Schwarz gives

$$
|\mathbb E F|^{2^a}\le
\mathbb E\prod_{\omega\in\{0,1\}^a}
\mathcal C^{|\omega|} F(X_1^{\omega_1},\ldots,X_a^{\omega_a}),
\tag{10}
$$

where the two copies of each column are independent and $\mathcal C$ denotes conjugation. At each step bound $|\mathbb E_W\mathbb E_X F|^2$ by $\mathbb E_W|\mathbb E_X F|^2$. A factor missing a column cancels multiplicatively, contributing one.

For $j$ free slots of a group product with fixed interleaved factors, the order-$j$ difference of indicators at the $2^j$ vertices is a vector of 59 bits. Its support contains zero and spans $\mathbb F_2^{59}$. Indeed, before deleting the identity coordinate, the difference in the group algebra is a product of $j$ differences of letters with fixed elements interleaved. In $\mathbb Z[G]$ or $\mathbb F_2[G]$ the augmentation ideal $I$ satisfies $I=I^2$ because $g\mapsto g-1\bmod I^2$ is additive and $A_5$ is perfect. Thus $I^j=I$, also with constants interleaved since translations preserve $I$. In characteristic two, deleting the identity coordinate identifies $I$ with the 59 coordinates. For $j=1,4,5$ these laws form a finite family independent of $n$. Equal copies of one variable give zero with positive probability.

Let $D,E$ be mutually independent collections of independent blocks of these laws, possibly with different interleaved constants. If $A$ has scalar rank $v$, then

$$
\left|\mathbb E(-1)^{D^\top A E}\right|\le e^{-\gamma v}
\tag{11}
$$

for large enough $v$ and a uniform $\gamma>0$. Each proper affine hyperplane of a block has mass at most $\rho<1$ by the support property and finiteness. An affine system of rank $w$ on the blocks has probability at most $\rho^{w/59}$. Indeed order the blocks of columns of the system. At least $w/59$ blocks enlarge the span of earlier columns. Reveal them in reverse order. Projection modulo that earlier span imposes at least one nontrivial constraint on the current block at each such step.

On $v$ independent scalar rows of $A$, the probability of at most $\tau v$ nonzero coordinates of $AE$ is therefore at most

$$
\sum_{j\le\tau v}\binom vj\rho^{(v-j)/59},
$$

which is exponentially small for small enough $\tau>0$. Otherwise at least $\tau v/59$ blocks of $D$ occur nontrivially. Each contracts the absolute expectation by a factor at most $2\rho-1<1$, taking $\rho\ge1/2$. This proves (11).

### 7.2. Low cross rank

Recall the argument of [M]. If the cross rank is $r_0<R$, complete the diagonal blocks of the symmetric interaction matrix to obtain a symmetric matrix of rank $O(r_0)$. Take a maximum cross minor $P=A[I,J]$ of rank $r_0$. Outside its names, $A[:,J]P^{-1}A[I,:]$ agrees with all required off-diagonal blocks, since a nonzero Schur complement would enlarge the minor. Use the zero matrix at rank zero. On the remaining names the difference of this matrix from its transpose is block diagonal and has rank at most $2r_0$. Remove names of its nonzero blocks. The matrix left is symmetric. Restoring all removed or reserved names with the prescribed entries and symmetric diagonal blocks costs only $O(r_0)$ in rank since each name has 59 coordinates.

For this completion $M$, take a basis matrix $V$ for its image and a left inverse $T$ of $V$. Then $M=V(TMT^\top)V^\top$. Lift the factors to integers, preserving symmetry of the middle factor. In the integer quadratic form remove diagonal terms, which are unary since $x_j^2=x_j$. Off-diagonal terms are counted twice. Raising $\mathrm i$ to the form modulo four recovers the desired sign up to unary factors. Fourier expansion of the function of $V^\top x\bmod 4$ and restoration of the unary terms give products of unary tables valued in fourth roots of unity, with total weight at most $4^{O(R)}$.

For a product with at most $L$ nonconstant factors, the means under $\nu_u$ and $U$ coincide by (4). Otherwise the mean under $U$ is exponentially small in $L$ by independence and finiteness of the tables. For $\nu_u$ expand (4). Terms of size $|a|>L/2$ have total weight at most $2e^{-L/2}$. For every other term at least $L/2$ nonconstant tables are unchanged by the character.

Among $\lfloor L/2\rfloor$ of these names greedily choose disjoint quintuples outside $i$. At termination each unselected name has at least five slots in the union of the quintuples and $\{i\}$. By (5) there are $\Omega(L)$ quintuples. A chosen row has just four extra slots, so contacts with another quintuple give $O(L)$ pair conflicts. Unselected rows hitting at least five positions also number $O(L)$ and meet at least two quintuples since no pair shares five positions. Thinning at small fixed rate $p$ and removing participants in remaining conflicts costs $O(p^2L)$ in expectation against $\Omega(pL)$ retained. A discarded row has at most four slots outside its own quintuple. Thus $\Omega(L)$ private quintuples remain, with every other row meeting at most four chosen positions in total.

After inserting histogram phases, apply (10) with five columns. Only the differences of retained tables remain. Each can take a value other than one. Otherwise the multiplicative homomorphism mapping $\sum_g n_g g$ to $\prod_g f(g)^{n_g}$ for that table $f$ would be trivial on $I^5=I$ in $\mathbb Z[G]$, forcing $f$ constant. The difference also equals one with positive probability. Finiteness gives uniform contraction and the differences are independent. The bound is $\exp(-\Omega(L))$ even after the polynomial histogram cost. Take $\alpha$ small enough to absorb $4^{O(R)}$. This gives the low-rank part of (2).

### 7.3. High cross rank

For $U$ apply (10) with two columns formed by the disjoint families of a cross minor of order $R$, fixing other rows. First differences of indicators allow (11). The absolute mean is at most $\exp(-\Omega(R))$.

For $\nu_u$ expand (4) and impose the histogram as in §7.1. Total cost is polynomial and the extra factors are unary. Sections 4–6 give three possibilities.

1. In §4.2 a five-position selection of rank $\Omega(h)$ gives five columns on each side. An outside name sees at most four slots. After ten differences only the bilinear sign of the left and right differences remains. The blocks are independent by disjointness of positions and fixing all other letters. Equations (10)–(11) give $\exp(-\Omega(h))$.
2. In §6.1 the same ten-column argument gives $\exp(-\Omega(b))$ on the original phase, with $b=\lfloor\theta h\rfloor$. There is no rectangle expansion cost in this case.
3. In §6.2 expand the low-rank rectangles. For each term use the remaining eight or nine columns of §5, with the substitution of §5.1 if needed. Public unary factors always miss a column, including factors from the expansion. Position phases do too. Only interactions between the two principal sides survive by §5.3. The sign has the form of (11) with order-four differences on the left and order four or five on the right. Blocks are independent since each principal product depends only on its own variables after fixing the constants. The rank is at least $k/2\ge c_2h/2$. After eight or nine square roots the bound per term is $e^{-\gamma'h}$ for a constant $\gamma'>0$ independent of $\theta$.

Choose $\theta$ small enough for §6.2 and for $37\theta\log 2<\gamma'/2$. This absorbs $2^{37b}$ in the third case. The second keeps an exponent proportional to $h$ since $\theta$ is now fixed. Polynomial costs are absorbed in all three cases. As $h=\Theta(B)$ this proves (2).

## 8. Consequences and the exact limitation

Any system of binary quadratic equations, regardless of its size, has an indicator of phase weight at most one. Average the signs of all linear combinations of the equations, including their constants. Its probabilities under $\nu_u$ and $U$ therefore differ by at most $e^{-c_0 B}$.

Let $D\in V_r^2$ be a quadratic readout after $r$ gates, vanishing on balanced negatives. At each product branch on the first factor. After substituting previous choices, this is an affine test on $x$ and the product becomes affine on the branch. Thus $D=1$ is a disjoint union of at most $2^r$ quadratic systems. Choose $u\ne e$. The event is empty under $\nu_u$, giving

$$
\Pr_U[D=1]\le 2^r e^{-c_0 B}.
\tag{12}
$$

By idempotence of a bit, $(V+\langle ab\rangle)^j\subseteq V^{j+1}$ for $a,b\in V$. Hence $V_r^2\subseteq V_0^{r+2}$. If $D$ is nonzero on the public cube, expand it in the tensor basis of the constant and the 59 indicators of each row. A nonzero coefficient of maximum support, of size at most $r+2$, remains unchanged when fixing every other row. On each such fiber at least one assignment works, so

$$
\Pr_U[D=1]\ge60^{-(r+2)}.
\tag{13}
$$

For $r\le cB$ and $c\log(120)<c_0$, (12) and (13) are incompatible for large enough $n$. Thus $D$ vanishes identically. The same holds at each prefix, giving (1). The full promise includes the balanced negatives, so the conclusion extends to it.

Two further consequences describe the scope of the estimate.

- Any system of at most $c'B$ binary quadratic tests consistent on the public cube has a balanced solution for every letter prescribed at $i$, provided $2c'\log 60<c_0$. Its indicator has degree at most twice the number of tests, so the proof of (13) applies.
- If $D$ is real, nonnegative on the promise, zero on $N$ and at least one on $A\subseteq P$, subtracting the means in (2) gives $\nu_e(A)\le 2e^{-c_0 B}W_{2,\mathrm{promise}}(D)$. Here $W_{2,\mathrm{promise}}$ is the infimum of the absolute coefficient sum over representations of $D$ by quadratic phases on the entire promise.

**What remains open.** At $r=n$ the right side of (12) already exceeds one for large $n$. The test in [M, Appendix B] prevents extending complete survival to all linear budgets. The counterexample [C] rules out covering each loss at the cost proposed in [M, §7]. The relevant target is a mass bound allowing rare losses. In the version allowing exceptions one can always discard a loss already below the exception threshold.

**The counterexample also adapts to the new exponent.** Let $\mathcal C(A)$ be the minimum cost of a full cover by functions $D$ as above and $\mu=\mu_e$. Since $d\nu_e/d\mu=1+o(1)$ uniformly, (2) gives $\mathbb E_\mu D\le(2+o(1))e^{-c_0B}W_{2,\mathrm{promise}}(D)$. In [C, (3)] take $s_*=\lceil n^{8/9}\rceil$, $k_*=\lceil s_*\log s_*\rceil$ and $r_*=Ck_*$. Its bound, stated for any coefficient in that last upper estimate, gives for every constructed loss in [C]

$$
\mathcal C(L_\theta)\ \ge\
\frac{1-o(1)}{r_*\big((2+o(1))e^{-c_0 B}+e^{-\gamma k_*}\big)}
\ =\ (1-o(1))\,\frac{e^{c_0 B}}{2r_*}
\ >\ \frac{e^{c_0 B}}{2n}.
$$

Indeed $B=o(k_*)$ and $r_*=o(n)$. The full-cover threshold therefore still fails with **the same constant $c_0$ as in (2)**. Yet $\nu_e(L_\theta)\le(1+o(1))2^{-s_*}$ by [C]. This illustrates the difference between controlling mass and covering a whole loss.

The theorem of [G, §1] makes the difficulty precise. An exact trace of cost at most $r$ forces $\delta_r\ge1/r$. Conversely $\delta_r\ge\varepsilon$ gives a cover of positives by $O((1+\log|P|)/\varepsilon)$ detectors of cost $O(59t+r)$ each by applying the definition to the uniform law on still-uncovered positives. Requiring $\delta_{n^d}<n^{-d}$ for every fixed integer $d\ge1$ at infinitely many sizes for that $d$ is already equivalent to the absence of a polynomial bound on $\Pi(f)$ for the family in question. The reduction of [G] to product completion in $\mathrm{NP}$ then uses identifiability on the promise. These implications leave the estimate at $r=n^d$ open.

## References and checks

- [G] [How much can one gate eliminate?](one-gate.md), §§1–5 and 8.
- [M] [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md), §§1 and 5–7 and Appendices A–B. This supplies the correction, low-rank, difference and support arguments.
- [C] [A counterexample to the Section 7 covering lemma](cover-counterexample.md), §§4–5.

The proposed change is the high-rank extraction in §§3–6. The [independent program](checks/check_differences.py) runs with `python3 -B checks/check_differences.py` from this directory. It checks all 68 ordered layouts in §5.1, the 512 binary $3\times3$ matrices with deletions after pivoting, 432,000 compensation identities and 48 difference cubes on $A_5$, plus 16 cubes with two positions of a shared block. The [supplement](proofs/differences.md) describes the checks, fixed fibers, local rank and a prediction criterion for $r=n$. The finite computations do not certify the asymptotic estimates.
