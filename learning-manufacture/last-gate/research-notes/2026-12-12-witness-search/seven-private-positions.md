# Kernel R · Seven private positions and survival of the true pivot

*Research note for independent review · 12 December 2026*

The [follow-up on pivot survival](public-recovery-and-pivot-survival.md) replaces private positions by a construction on incidence trees. The reference labels below are local to this note.

## 1. Result and scope

**Question.** Can a parity certificate for the true pivot survive arbitrary products of wires that combine several batches of public rows? This note proposes a way past the $3/4$ exponent in the counting argument of [P, §4]. Survival against all polynomial-size circuits and the separation of P from NP remain open.

### Model and quantifiers

Let $60\mid n$ and $G=A_5$, with identity $e$. A host has $100n^2$ independent rows. Each row samples nine distinct positions in $[n]$ uniformly in order. It reveals the ordered product of the corresponding letters of a word $z\in G^n$. The bit is $[z_i=e]$ for a fixed position $i$. Balanced words contain $n/60$ copies of every letter. The formal cube $X=G^{100n^2}$ includes arrays with no preimage.

Before sampling the host, fix a partition of the positions into cells of 60, a partition of the rows into batches of size at most $n^{0.73}$ and a nonempty family $\mathcal{S}$ of at most $n^p$ sets of row names, where $p=\lfloor n^\pi\rfloor$. Every $S\in\mathcal{S}$ has at most $K_0 n^\beta$ rows, for a fixed $K_0\ge1$. For each $u\in G$, fix a permutation of the letters in the cell of $i$ with $z_i=u$. Independently permute the letters uniformly on every other cell. Write $\nu_u$ for the resulting public law.

**Proposed theorem.** Set $q=\lfloor\kappa n^{0.27}\rfloor$, $D=\lfloor n^\gamma\rfloor$ for sufficiently small absolute $\kappa>0$. Assume $0.27<\pi<\gamma$, $3/4\le\beta<1$ and choose $w_0,\xi$ satisfying

$$
  \max(\pi,4\beta-3)<w_0<\xi,\qquad
  \gamma<\xi<\min(0.495,2-2\beta).
  \tag{1}
$$

With probability $1-o(1)$ over the host, simultaneously for every $u$ and every procedure below, $\nu_u(F=1)=0$ implies $F=0$ on $X$. A procedure may adaptively query up to $q$ batches and $p$ individual rows on each path. Its leaf $F$ is an XOR of arbitrary functions, each supported on a member of $\mathcal{S}$ and up to $K_0D$ further rows. The functions, the extra rows and the choice of member may depend on the sampled host.

| Exponents | $\pi$ | $\gamma$ | $w_0$ | $\xi$ | $\beta$ | Batches per term |
|---|---:|---:|---:|---:|---:|---:|
| Earlier bound [P] | .46 | .49 | .47 | .492 | .740 | $n^{.010}$ |
| Proposal A | .46 | .49 | .47 | .491 | .753 | $n^{.023}$ |
| Proposal B | .30 | .33 | .32 | .340 | .820 | $n^{.090}$ |

For the last column take all unions of up to $n^{\beta-.73}$ batches. Their number is below $n^p$ for both proposals. Floors are implicit. These are asymptotic exponents. The bounds in (1) allow any $3/4\le\beta<5/6$ with suitable auxiliary exponents, for instance $\xi=1/3$ and $0.27<\pi<\gamma<1/3$.

> **Main idea.** Extend functions linearly from a product fiber. The first three contacts with seven private blocks incur no dependence on the prescribed product. A fourth contact forces three repeated visits in the counting argument. Section 8 applies the result to AND gates.

## 2. What three observations can determine

On a product of finite alphabets, define coordinate degree as the least $t$ allowing a sum of functions of at most $t$ coordinates each. Coefficients are in $\mathbb{F}_2$. A basis on one coordinate consists of $1$ and the indicators of all but one value. The degree is the largest support size in the resulting tensor basis.

### Lemma 1. Restricting to a product fiber

For $k\ge 2t+1$ and $y\in G$, restriction to $g_1\cdots g_k=y$ is injective on the functions of degree at most $t$ on $G^k$. It suffices that $G$ have no nonzero homomorphism to the additive group of $\mathbb{F}_2$.

**Proof.** In $\mathbb{F}_2[G]$, let $I$ be the kernel of the sum of coefficients. The map $g\mapsto g-1\bmod I^2$ is additive since $gh-1=(g-1)+(h-1)+(g-1)(h-1)$. It vanishes by hypothesis, giving $I^2=I$ and $I^k=I$. For $A_5$ the 3-cycles generate the group and have odd order. Consequently, any function of $g_1\cdots g_k$ with degree strictly below $k$ is constant. Its simultaneous differences in the $k$ factors vanish, while products of $k$ differences of letters span $I$. Indeed, a function on $G$ acts linearly on $\mathbb{F}_2[G]$ by evaluating the basis elements, and killing $I$ makes all these values equal.

Induct on $t$. The constant case is immediate. Suppose $Q$ vanishes on the fiber. Fix two adjacent entries to $a,b$ and replace them by $ah,h^{-1}b$. The sum of the two restrictions of $Q$ has degree at most $t-1$ on the $k-2$ remaining entries. Every term ignoring both positions cancels. This sum vanishes on a product fiber in the remaining entries, since the fixed factor $ab$ can be absorbed into a neighbor. As $k-2\ge 2(t-1)+1$, the sum is identically zero by induction. These moves connect every two words with the same product by pushing factors to the right. Thus $Q$ is a function of the product, hence constant, hence zero. ∎

**Larger state spaces.** Each argument may be a state $\omega_j$ in a finite set mapping onto the letter $g_j$. Restrict to a section of each surjection and apply the lemma. These sections cover the product of the state spaces. Fixed group elements interleaved in the product can also be absorbed into the letter maps.

### An extension preserving small supports

Fix seven such blocks. Write $R_y$ for restriction to the fiber and $L$ for the space of sums of functions of at most three blocks each. The lemma gives a linear operator $T_y$ from functions on the fiber to functions on the full product with

$$
 R_yT_y=\mathrm{id},\qquad T_yR_y h=h\quad(h\in L). \tag{2}
$$

Complete a basis of $R_y L$ to one of all functions on the fiber. Lift the first vectors by the inverse on $L$, and the others by arbitrary extensions. In particular $T_y$ preserves $1$. These are formal binary combinations of values. No positivity or efficient basis construction is required. Section 9 gives a direct formula for the seven blocks over $A_5$.

## 3. After the adaptive queries

Sections 3–8 give the proposed proof under (1), adapting the closure method of [P]. Set $R=\lfloor n^{.495}\rfloor$, $d=\lfloor n^\xi\rfloor$ and $w=\lfloor n^{w_0}\rfloor$. Thus $p\log n=o(w)$ and $D+w=o(d)$. Constants denoted by $C$ may change from line to line.

### Expansion in the original cells

For a row set $J$, let $U_0(J)$ be the cells visited outside the pivot cell. A defect is a slot in the excluded background or in a block already visited. There are $9|J|-|U_0(J)|$ defects. At each slot among $9v$, the conditional probability of a defect is at most $Cv/n$, including sampling without replacement inside each row. For $v\le R$, the probability that any set of $v$ rows has $|U_0(J)|\le 6.01v$ is at most

$$
 \binom{100n^2}{v}2^{9v}(Cv/n)^{2.99v}
 \le (C n^{-.99} v^{1.99})^v .
$$

The sum tends to zero since $-.99+1.99(.495)<0$. Let $H$ be a union of up to $q$ batches. There are at most $n^{3(q+1)}$ choices of $H$. For $v\ge R/2$ inside $H$, the bound with $2.5v$ defects is $(C\kappa(v/n)^{1.5})^v\le 4^{-v}$. Thus strict expansion by $6.01$ also holds on every subfamily of $H$ augmented by at most $R/100$ arbitrary rows. Above $R$, at least $99\%$ of its rows belong to $H$.

### Available blocks

Merge cells in each component of $H$, joining rows meeting a common cell. Set aside the pivot component and all components with at least $\lceil\ln n\rceil$ rows. With high probability the latter contain fewer than $p$ rows simultaneously for all $H$. If they total $m\ge p$ rows, they admit a spanning forest with at most $m/\lceil\ln n\rceil$ roots. Exposing parents before children gives the bound
$\binom{\lfloor 2\kappa n\rfloor}{m}(m+1)^m(C/n)^{m-m/\lceil\ln n\rceil}\le(C'\kappa)^m$.
Summing absorbs the choices of $H$ for small enough $\kappa$.

The background has $O(p)$ cells and the other blocks have $O(\ln n)$ cells each. Write $\bar U$ for incidence in these blocks. For $p\le v\le R$ outside $H$, condition on $H$ alone and replace $Cv/n$ by $Cv\ln n/n$ in the first estimate. The bound is at most $n^{-.004v}$ for large $n$. We get $|\bar U(J)|>6.01|J|$ simultaneously.

For the set $P_0$ of up to $p$ individual queries outside $H$, maximize
$6.005|J|-|\bar U(J)\setminus\bar U(P_0)|$ outside $H$ for $|J|\le R$, breaking ties in favor of larger sets. Comparing to zero gives $|Z|\le1800p$ for a maximizer $Z$. There is room to add every missing row of $P_0$ at positive gain, so $P_0\subseteq Z$. Move its incident blocks to the background and set $C_0=H\cup Z$. By adjoining $J$ to $Z$, the remaining incidence $U$ satisfies

$$
 |U(J)|>6.005|J| \qquad(0<|J|\le R/2,\ J\cap C_0=\varnothing). \tag{3}
$$

## 4. Keeping seven blocks per row

The products on $C_0$ are independent uniform at each pivot value. In every subfamily of $v$ rows, more than $3v$ nonpivot cells occur just once, since their number is at least $2|U_0(J)|-9v$. Peel a row with a private cell and iterate. Its product is uniform conditional on all other cells.

Fix $c=Y_{C_0}$ and any compatible background. The free blocks have independent states, uniform on permutations satisfying their internal constraints from $H$. Each position of a free block can take every letter. Prescribe its cell, peel rows at private cells avoiding that cell, then solve in reverse order. The rows of $Z$ are entirely in the background.

For each path, the queried names determine $H,P_0$. Choose $Z$ by a fixed tie-breaking rule for those names. Each $c$ extending the path answers has probability $60^{-|C_0|}$ for every pivot. The conditional background laws may differ. The proof below works for every compatible background separately.

### Component sizes after contracting $H$

For $S,S'\in\mathcal{S}$, consider the rows of $(S\cup S')\setminus H$, joining two when they meet in a block of $\bar U$. Count size in rows. For $k=2,3,4$, the number of rows belonging to components of size at least $k$ is simultaneously at most

$$
 L_k=\left\lceil n^{\max(w_0,\,k\beta-k+1)}(\ln n)^{12}\right\rceil. \tag{4}
$$

Indeed, condition on $H$. For $m\ge L_k$ rows in these components, a spanning forest has $r\le m/k$ roots. Choose the roots and then a parent for each other row. Each contact with a previously exposed parent costs at most $C\ln n/n$. For fixed $m$ the bound is

$$
 \binom{\lfloor 2K_0n^\beta\rfloor}{m}
 \sum_{r\le m/k}\binom{m}{r}m^{m-r}(C\ln n/n)^{m-r}
 \ \le\ \left(\frac{C n^{\beta-1+1/k}\ln n}{m^{1/k}}\right)^m .
$$

The base tends to zero. Summing absorbs the $n^{O(p)}$ choices. The estimate persists upon deletion of rows. In particular $L_4=o(d)$ since $4\beta-3<w_0<\xi$.

### Removing local defects

For $S$ alone, discard components of size at least four. Among the others discard any component containing a row hitting the background, repeating a block or sharing two distinct blocks with another row. Before moving $Z$, the per-row probability of either of the first two defects is at most $Cp\ln n/n$. The bound for $w$ such rows is $(Cn^\beta p\ln n/(wn))^w$. For double contacts, $w$ faulty components give $w$ disjoint pairs. The bound is $(C n^{2\beta}(\ln n)^2/n^2)^w$. Both bounds absorb the choices of $H,S$. Moving $Z$ touches at most $9|Z|$ further components through the blocks of $\bar U$.

These deletions discard $o(d)$ rows outside $C_0$. Each remaining row sees nine distinct free blocks. At most two are shared with other rows in its component. Choose seven private blocks per row. The choice remains valid for any subset of the retained rows.

> **Why count components?** Dropping every row that meets another would cost too many rows once $\beta>3/4$. Here components of two or three rows can stay in the argument. Each row still has seven private blocks for the extension in (2).

## 5. Preserving expansion and extending values

Choose a set $A\subseteq S\setminus C_0$ to reserve, even after seeing the host. The deletions in Section 4 leave $M_0\subseteq A$. Merge the blocks within each component of $M_0$. A component has at most three rows, hence at most 27 old blocks. The seven private blocks per row were chosen before this merger.

### A comparison that avoids enumerating $M_0$

To test $T$ disjoint from $C_0\cup M_0$, first expose $H,Z$ and $S\setminus T$ by name. Enumerate all possible $Z$ by their size bound without conditioning on their selection rule. On the blocks of $\bar U$, merge the components of $S\setminus(H\cup T)$. Put into the background those with at least four rows and those meeting the background or the blocks touched by $Z$. Include the blocks of $Z$ themselves. The resulting partition is coarser than the merger being tested.

This background contains $O((p+L_4+w)\ln n)$ original cells by the preceding bounds, and the remaining blocks contain $O(\ln n)$ each. Here $L_4=O(w(\ln n)^{12})$. Test these bounds only on the already exposed sets. For $w\le |T|=v\le R/2$, the conditional probability of a defect at a given slot is at most $Cv(\ln n)^{13}/n$. The estimate in Section 3 remains at most $n^{-.004v}$ with $2.995v$ required defects. It absorbs $n^{O(p)}$ choices. Every defect in the tested merger is also a defect in the coarser partition. Thus strict expansion by $6.005$ holds simultaneously in this range for every allowed merger.

### Repairing small families

For the merged incidence $\widetilde U$, maximize $6.005|J|-|\widetilde U(J)|$ outside $C_0\cup M_0$ with $|J|\le R/2$, breaking ties in favor of larger sets. The maximizer $J_*$ has fewer than $w$ rows. Undo each merged component touched by $J_*$ and drop its rows from $M_0$. This removes at most $27w$ rows. For the remaining $M$ and its merger $U'$,

$$
 |A\setminus M|=o(d),\qquad
 |U'(J)|>6.005|J| \quad(0<|J|\le R/4,\ J\cap(C_0\cup M)=\varnothing). \tag{5}
$$

Indeed the rows of $J$ inside $J_*$ or reintroduced by the deletions are on restored blocks and satisfy (3). The rest, if nonempty, add more than $6.005$ blocks per row on average outside $\widetilde U(J_*)$, by maximality and the tie-break.

### Prescribed values

For any $y=Y_M$, fix the blocks other than the seven private ones per row. The remaining constraints are independent fibers of Lemma 1. Every free position still admits every letter by adjusting another private block. Apply (2) separately to each fiber and take the tensor product, keeping the nonprivate blocks fixed. The resulting operator $\mathcal T_y$ acts component by component and preserves evaluations on compatible states. Choose each local extension using only that row's prescribed product and its local nonprivate states. In particular it ignores the products prescribed on the other rows.

## 6. One active coordinate forces three defects

For a set $T$ of rows outside $C_0\cup M$, say a row of $M$ is *active for $T$* if $T$ meets at least four of its seven private blocks from before the merger. Write $b(T)$ for the number of these rows. By (2), an extended monomial with outside support $T$ depends on $y$ only at active rows. Indeed, on each inactive fiber the operator restores the original function, even when all other blocks are fixed arbitrarily. The private extensions act on separate factors once the shared blocks are fixed. In particular, if $T$ misses an entire merged block then the extension remains constant in that block.

For clarity, let $m_T$ be a tensor monomial in the exterior rows and $h$ any function of prescribed products. For a fixed exterior state $\omega$ in the common unconstrained domain the extension takes the form

$$
  \mathcal T_y(h(y)m_T)(\omega)=h(y)\,b_{T,\omega}(y_{\mathrm{active}(T)}).
$$

This identity uses linearity at fixed $y$. It makes no claim that extension preserves products of two arbitrary functions.

If $T$ is covered by $S'\in\mathcal{S}$ and $K_0 D$ other rows, then $b(T)=o(d)$ without a bound on $|T|$. The extra rows touch at most $9K_0D$ private blocks. A row active through $S'$ alone belongs to a component of size at least four in $(S\cup S')\setminus H$, or meets a row of $S'\setminus H$ in two distinct blocks. For the small components of the union, the disjoint-pair estimate in Section 4 also applies to $S\cup S'$. Together with (4) the cost is $O(L_4+w+D)=o(d)$.

### A different bound for closures

For such a support $B$ of size at most $d$, define $K(B)$ as the largest maximizer by inclusion of

$$
 6|I|-|U'(I)\setminus U'(B)|,\qquad
 I\cap(C_0\cup M)=\varnothing,\quad |I|\le R/4 .
$$

Every maximizer has at most $1800d$ rows by (5), contains $B$, and the union of two maximizers still maximizes by supermodularity. Fix $0<c_*<1$ sufficiently close to one to have $\beta-\xi-(2-\beta-2\xi)c_*<0$. At $c_*=1$ the left side is $2\beta+\xi-2<0$. Then with high probability, simultaneously,

$$
                              b(K(B))<c_*d . \tag{6}
$$

**Proof.** Put $J=K(B)\setminus B$, $j=|J|$ and $T=B\cup J$. Expose $B$ then $J$ after the comparison in Section 5 with this $T$. Comparing scores with $B$ gives at least $3j$ defects in $J$. If $b(K(B))\ge c_*d$, select $\lceil c_*d\rceil$ active rows. Each forces at least three defects in its merged block. The private sets are disjoint, so the slots of these defects are distinct. These two counts can overlap, giving at least $3\max(j,c_*d)$ defects. Each designated slot costs at most $n^{\xi-1+o(1)}$ in the comparison.

For each selected component of $M$ of size $k\le3$, mark the first visit by $T$ to its merged block. This slot is distinct from every fine defect. Its cell belongs to blocks met by a component of at least $k$ rows of $S\setminus(H\cup T)$, since $M$ is disjoint from $T$. This list is known before exposure. For $k=1$ the cost per visit is $n^{\beta-1+o(1)}$. For $k=2,3$, (4) gives $n^{-k(1-\beta)+o(1)}$ when $k\beta-k+1\ge w_0$. Otherwise ignore those marks, accounting for $o(d)$ rows. Thus the sum of the charged component sizes is at least $c_*d-o(d)$.

## 7. Why the costs do not add along a chain

Marks may become defects in the coarser partition. Charge only the marked visit at such slots. Slot patterns and types $k$ have $2^{O(d)}$ choices. Fixing $H,Z,S,S'$ costs $n^{o(d)}$. Choosing $B$ then $J$ costs at most $n^{(\beta-\xi)d+(2-\xi)j+o(d)}$ by binomial estimates. Indeed, $B$ chooses up to $d$ rows from $K_0 n^\beta$, then $O(D)$ from $100n^2$. For $J$, bound $\binom{100n^2}{j}$ by $(100\mathrm{e}\,n^2/j)^j$ for $j>0$. The term $j\ln(d/j)$ is bounded above by $O(d)$ uniformly, and $D=o(d)$. With $\lambda=j/d$, the total base-$n$ exponent divided by $d$ is at most

$$
 \beta-\xi-(1-\beta)c_*+(2-\xi)\lambda
                 -3(1-\xi)\max(\lambda,c_*)+o(1). \tag{7}
$$

The maximum occurs at $\lambda=c_*$ as the slopes are $2-\xi$ and $2\xi-1$. It is strictly negative. Summing over $j$ proves (6). At $c_*=.999$ the two maxima before the $o(1)$ term are $-.002735$ and $-.0195$ for A and B respectively.

### Triangular inversion

At fixed $y$, consider the monomials with outside supports $B$ of size at most $d$ actually present, extended by $\mathcal T_y$. They are functions of free states unconstrained by $y$ on a common space for every $y$. Group columns by closure $K(B)$.

If $K=K(B)$, every nonempty disjoint set $L$ with admissible union adds strictly more than $6|L|$ blocks by the tie-break. A row meeting three blocks of $U'(K)$ therefore belongs to $K$. Also, $U'(B')\subseteq U'(K)$ implies $K(B')\subseteq K$. Indeed, moving from $K\cap K(B')$ to $K(B')$ for the score of $B'$ has nonnegative gain. Adding that difference to $K$ costs at most as many new blocks for the score of $B$. The tie-break gives the inclusion. All required unions fit since $3600d+1<R/4$ eventually.

For class $K$, take mixed differences on blocks of $U'(K)$ such that every support meeting all those blocks has closure containing $K$. To see why these tests separate the class at fixed $y$, start with a nonzero formal combination in this class, its nonzero supports and $I=\varnothing$. While $K(I)\ne K$, take the union of the kept supports outside $K(I)$. This nonempty union lies inside $K$. By relative expansion above, it has a row with three new private blocks since the number of blocks met just once exceeds three times the number of rows. Select them for differences, append the row to $I$ and retain only supports containing it. The closure strictly increases and $|I|\le d$.

At the end, a support hitting all chosen blocks has each row of $I$ in its closure, hence its closure contains $K$. Every discarded support misses a chosen block. Extended monomials ignore merged blocks they miss because (2) preserves constants. For the empty closure use ordinary evaluations.

> **Order of choices.** Form the classes from the low part's monomials before specializing $y$. Keep a column even when its coefficient vanishes at some $y$. The list of tests may be large, but it can be fixed for every $y$.

## 8. From the largest coefficient to a certificate

On the remaining supports the difference blocks are private to each selected row. Prescribe the other products to make a coefficient of the selected indicators nonzero. This is possible by (5), peeling a row at a private block and solving in reverse order. Those rows avoid all difference blocks. In each of the three blocks chosen per row, every letter is available at fixed $y$. Triple differences span all 59 directions by $I_G^3=I_G$ for the augmentation ideal $I_G$. They detect the coefficient on a cube of compatible states, where (2) restores the original values. This proves full column rank on the diagonal class.

Include all pairs of states and all fixed evaluations as test rows, independently of $y$. The resulting matrix is triangular by inclusion. In a column of class $K$, only coordinates active for $K$ can enter. Choose each diagonal left inverse by a fixed rule on that diagonal matrix. Under descending substitution, each term of the inverse follows a chain of nested classes. Every coordinate used is active for the largest class on that chain. By (6), each recovered coefficient is therefore a sum of extended evaluations at fixed states multiplied by functions of fewer than $c_*d$ coordinates of $y$.

### Degree contradiction

On the cylinder $Y_{C_0}=c$, assume the formal leaf is nonzero but vanishes on all states compatible with the chosen background. Take a monomial of maximum support $A_0$, $t=|A_0|$. Reserve $M$ from $A_0\cap S$ for a set covering that monomial up to $K_0D$ rows. Thus $M\subseteq A_0$ and $|M|=t-o(d)$. Split into low and high parts according as the number of rows outside $M$ is $\le d$ or $>d$.

The coefficient of the chosen outside monomial in the low part has degree $|M|$ in $y$. In the high part each term has at most $t-d-1$ direct factors from $M$ and gains $o(d)$ coordinates upon extension by Section 6. The two extended parts agree. Inverting as above bounds the degree of the coefficient by $t-d-1+o(d)+c_*d<|M|$, a contradiction. If the high part is empty, full rank suffices. Every answer $c$ is possible at every pivot value, proving the result on each path and on $X$.

We also obtain $\nu_v(F=1)\le(60!)^{O(n^\beta\ln n)}\nu_u(F=1)$. On a nonzero cylinder each leaf monomial uses at most $9K_0(n^\beta+D)$ free blocks. A maximum-support coefficient stays nonzero under any fixing of the other blocks. Each block contains $O(\ln n)$ cells, so the conditional mass is at least $(60!)^{-O(n^\beta\ln n)}$ under each background. The probabilities of the answers $c$ are common across pivots.

### Circuit consequence

After common queries, suppose each observed wire, including the inputs, is an XOR of terms reading up to $a_0$ batches and $k_0$ extra rows. After $r$ arbitrary ANDs with XOR and reuse, any quadratic readout is a sum of products of at most $r+2$ initial factors by backward substitution and $v^2=v$. If $(r+2)a_0\le n^{\beta-.73}$ and $(r+2)k_0\le D$, the theorem applies. Every readout vanishing on negatives vanishes on positives. By duality, every positive moment vector stays in the span of the negatives. For a single additional gate the factor is three.

## 9. An extension using 35 changes of four positions

Here is another proof of (2) that avoids linear elimination for $A_5$. It gives the binary extension coefficients directly on one row.

### One fourth power

Fix the state of the nine blocks of a row, seven of them private. Let $P=g_1\cdots g_9$ be its current product. To impose $Ph^4$, choose four of the seven private indices. At each chosen index $j$, replace the letter by

$$
  g'_j=g_j\,s_j h s_j^{-1},\qquad s_j=g_{j+1}\cdots g_9 .
$$

Compute every suffix on the original word. Moving each inserted factor to the right in the product gives exactly $h$. The resulting product is $Ph^4$ for every choice of four indices. For each change, choose a compatible state of the private block by a fixed rule independent of the other three choices. For $h=e$ keep the original state.

Sum the 35 evaluations modulo two. In three arbitrary private blocks, a given pattern with $j$ changes occurs $\binom{4}{4-j}$ times. For $j=0,1,2,3$ these numbers are respectively $1,4,6,4$. Only the unchanged pattern contributes. Thus every function of at most three private blocks is restored at the original state. This argument concerns the full block states even when several states give the same letter.

### Reaching every target

For a target $y$, write $P^{-1}y=h^4k^4$. Elements of odd order are fourth powers. All remaining elements of $A_5$ are double transpositions, which are products of two 3-cycles, for example $(12)(34)=(132)(134)$ under right-to-left composition. The script also enumerates all 60 quotients. Apply the construction twice, recomputing suffixes between the two steps. The second step preserves each three-block observable on each term of the first step. The local cost is at most $35^2=1225$ evaluations before cancellation. For $P=y$ take the original state directly to preserve the exact restriction.

**Why seven?** With six factors, on the fiber of product $e$,

$$
 [g_1g_2g_3=e]+[g_4g_5g_6=e]=0 .
$$

This sum is nonzero on the full cube. Degree three therefore cannot always be preserved on six positions. With seven factors, splitting them into three and four likewise shows why an extension ignoring the fourth contact is impossible in general.

> **Scope of the construction.** The linear combination applies to a local constraint with available private blocks. Changing a hidden word while holding all the public outputs fixed would require much more. The 35 evaluations do not give a polynomial inverter for the host.

## 10. What remains to be proved

### The order of the quantifiers

On the event of the theorem, fix a covered circuit and a letter $u\ne e$. Let $v(x)$ consist of the constant, inputs and observed wires, and $w(x)$ be the upper triangle of $v(x)v(x)^\top$. Every positive $x$ satisfies

$$
       w(x)\ \in\ \operatorname{span}_{\mathbb F_2}\{w(y):y\in\operatorname{supp}\nu_u\}.
$$

Indeed, a separating linear functional on these vectors would be a quadratic readout vanishing under $\nu_u$ and equal to one at $x$. One basis of negative vectors works for all positives of the fixed circuit and, by projection, for all its prefixes. The basis has at most $h(h+1)/2$ vectors when $v$ has $h$ coordinates.

This basis may depend on the circuit. In [F] both lists must be chosen *before* any trace and must resist every trace of the given budget. Moreover, the present proof controls only readouts covered by (1). A polynomial trace can leave this class. The example in [M] uses a different label and does not decide the true pivot.

**Next question.** Suppose every positive survives just before a gate $ab$. If that gate eliminates a positive, some readout $Q+abc$ detects it, with $Q$ quadratic and $a,b,c$ in the old wire space. This follows from $(V+\langle ab\rangle)^2=V^2+abV$. The proof rules out such detectors within the two regimes in Section 1. It leaves open the case in which every available detector requires larger interactions. Deriving a separation from the absence of a first total loss via [O] would also require proving the hypotheses of that reduction.

### Reproduction and review points

Run [the finite checks](checks/recovery/check_seven_positions.py) with `python3 -B checks/recovery/check_seven_positions.py` using Python 3.10 or later. Compare the [reference output](checks/recovery/seven_results.txt). The script checks all 60 group corrections on three sample rows, 6300 three-position projections, 1225 joint projections of two rows with shared blocks, the rank of $I^2$, the margins in (7) and 12000 visit orders.

Finite tests do not check the asymptotic estimates. The main review points are the conditional comparison without exposing $T$ (Section 5), charging visits by component size (Section 6) and ensuring that inverse coefficients use only the active rows of the largest class (Sections 7–8). This extension has not been formalized in Lean.

### Sources in this directory

[P](polynomial-batch-interaction.md) *Polynomially many interacting batches*, especially §§2–7, source of the closure method and the degree cutoff.

[M](multiscale-relabeling.md) *A multiscale counterexample to the strengthened tests*, §§5–6.

[F](finite-lists.md) *Two finite lists for testing an entire trace*, §§1–2 and 5.

[O](one-exact-loss.md) *One loss without exceptions on the original input*, §§2 and 8.
