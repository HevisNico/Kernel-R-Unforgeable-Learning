# Kernel R · Arbitrary overlaps in an XOR of conjunctions

*Proposed proof for independent review · 12 December 2026*

## 1. Statement

The last example in [Sharing conjunctions in overlapping trees, §6.2](shared-conjunctions.md) takes a common conjunction $M$ and multiplies it by a parity of fresh tests. In the expansion every term has its own outside row. Fixing a small set of outside rows cannot account for all of them at once.

Here we keep the terms that escape that step. We record how often each remaining row occurs in them. At the **next** step very few of those terms can meet a new small set in many rows. This gives a two-level reduction. To use it, we must preserve mixed differences already obtained at earlier steps, including when outside products still depend on the earlier choices.

Let $G=A_5$, let $e$ be the identity and fix a pivot $i$. The host has $100n^2$ independent uniform ordered nine-tuples of distinct positions. At row name $E$ the public letter $Y_E(z)$ is the ordered product along that tuple of the letters in $z\in G^n$. The formal public cube is $G^{100n^2}$. All polynomial operations below are over $\mathbb F_2$. Logarithms are natural unless indicated.

Consider
$$
      P(y)=\bigoplus_{j=1}^S M_j(y),\qquad
      M_j(y)=\prod_{E\in J_j}[y_E\in T_{j,E}].                  \tag{1}
$$
An empty conjunction is one. Intersect repeated tests on one row within a term, deleting zero terms and constant-one factors. The remaining sets $T_{j,E}$ can be any nonempty proper subsets of $G$. A row can have a different table in every term. The supports $J_j$ may overlap arbitrarily, with repetitions.

Put
$$
 d_0=\lfloor n^{0.49}\rfloor,\qquad
 S_*=\exp\left(\frac{(\ln n)^2}{2000\ln\ln n}\right).
$$

**Theorem 1.** With probability $1-o(1)$ over the host, simultaneously for all expressions (1) with $S\le S_*$ and every fixed pair of pin letters $v,w$, we have
$$
       \boxed{\quad \nu_v(P=1)\le \exp(-n^{0.50})
                  \quad\Longrightarrow\quad
                  \nu_w(P=1)\le \exp(-d_0).\quad}               \tag{2}
$$
Here $P$ is evaluated at $Y(z)$. Use either independent uniform letters off the pin or the independent cell laws of §2. The same implication holds for the independent-letter laws conditioned on eligibility. The expression can be chosen after the entire host is known.

In particular a sound test for the true bit $[z_i=e]$ has exponentially small positive mass in $d_0$. An exact XOR of conjunctions needs **more than $S_*$ terms** on the eligible promise. For $60\mid n$ the same conclusion holds on just the two balanced slices with pin $e$ and $(1\,2\,3)$. This is a superpolynomial count even for conjunctions given for free. Section 8 applies (2) to shared gates and the one-gate loss problem. It also gives a short trace with many independent values outside every small dictionary on the actual negative promise and no loss.

[Exponential sparsity](exponential-sparsity.md) gives a stronger exponential count for its restricted predicates on a subsequence of sizes. [Counting tests in conjunctions](conjunction-volume.md) applies on every host and charges test occurrences. The present argument uses the random host. It removes the laminar condition of [Sharing conjunctions](shared-conjunctions.md). It does not give a superpolynomial bound for unrestricted Boolean circuits.

### How the proof fits together

- Section 2 turns row degree into a mixed difference of hidden letters. Its inverse also recovers formal coefficients when older hidden letters still vary.
- Section 3 fixes a tree of possible restrictions. Every two levels shrink the term count, even if a single step removes nothing.
- Sections 4–5 argue backwards on this tree. If a small restriction has high formal degree, select a smaller difference and pass its variables to the child. The child retains this difference at a formal point, although it almost never occurs on actual inputs. Older differences must survive the same operation.
- Sections 6–7 pass from all small restrictions to a single polynomial valid with high probability on both pins. At the root the polynomial is identically zero.

## 2. Free cells and local inverses

Write $\nu_v$ for a product law with the pivot fixed to $v$. In the independent-letter law the other positions are singleton cells. For the second law, partition in advance into cells of 60 plus a possible remainder, with the pivot in a full cell. Fix a permutation of the 60 letters in its cell consistent with $v$. Fix the remainder to $e$. All other cells have independent uniform permutations of $G$. These are balanced words when $60\mid n$. Each free cell has at most $B=60!$ equiprobable states and its letter at any one specified position is uniform.

A word is eligible when its identity count lies in $[\lceil n/120\rceil,\lfloor n/30\rfloor]$ and the letters occurring at least $\lceil n/54000\rceil$ times generate $G$. The second law is always eligible for sufficiently large $n$. In the independent-letter law the probability of ineligibility is $\exp(-\Omega(n))$ by concentration of the 60 counts. We will have slack at both ends of (2).

Some cells will later be fixed or parameterized by binary switches. For rows $J$ let $U(J)$ denote the set of **currently free** cells visited by their slots. For a fixed value of all the switches the other slots are fixed group letters. Every visit after the first to a free cell costs one unit of defect, as does each fixed or parameterized slot.

### 2.1. Initial expansion

Put $R_0=\lfloor n^{0.493}\rfloor$. With probability tending to one for both partitions, every nonempty $J$ of at most $R_0$ row names satisfies
$$
                      |U(J)|>6.01|J| .                         \tag{3}
$$
For $a$ selected names, any specified slot incurs a defect with conditional probability at most $C a/n$. This uses the bounded cell sizes, the bounded initial number of fixed positions and sampling without replacement inside each row. Union over names and patterns of at least $2.99a$ defects costs at most
$$
         \binom{100n^2}{a}2^{9a}(Ca/n)^{2.99a}
           \le (C' a^{1.99}/n^{0.99})^a .
$$
The largest base tends to zero since $1.99\cdot0.493<0.99$. Sum this geometric bound. For singleton cells the event also holds simultaneously at all pivots. A single row visits at least eight free cells. For each fixed $a\ge2$ an extra factor $n$ is harmless. For all larger $a$ use the uniform base $O(n^{-0.00893})$ starting at a sufficiently large fixed integer. Fix a host with these properties.

### 2.2. One closure step

Here and below suppose the current free cells satisfy
$$
 |U(J)|>(\lambda+\rho)|J|\quad (0<|J|\le R),
 \qquad 6\le\lambda<6.01,\quad 0<\rho\le0.01 .
$$
Use $g=\lceil 3/\rho\rceil$. For small starting supports $A$, take the largest maximizer by inclusion among $|J|\le R$ of
$$
                      \lambda |J|-|U(J)\setminus U(A)| .
$$
Write it $C(A)$. We use this only when $30|A|/\rho<R$ uniformly over the starting supports. The empty competitor first bounds any nonempty maximizer by $9|A|/\rho$. Thus two fit together. Supermodularity of the score shows their union still maximizes. Adjoining any missing row of $A$ increases the score, so $A\subseteq C(A)$. Comparison with $A$ gives
$$
 \begin{aligned}
 |C(A)|&\le (3/\rho)|A|,\\
 |U(J)\setminus U(C(A))|&>\lambda |J|
       \quad(\varnothing\ne J,\ J\cap C(A)=\varnothing,\
                         |J|+|C(A)|\le R).
 \end{aligned}                                                    \tag{4}
$$
Indeed $(\lambda+\rho)|C(A)|<|U(C(A))|\le 9|A|+\lambda(|C(A)|-|A|)$ for nonempty closure. The second assertion follows by trying to enlarge the largest maximizer.

If $U(A')\subseteq U(C(A))$, then $C(A')\subseteq C(A)$. The gain in adding $C(A')\setminus C(A)$ to $C(A)$ is at least the gain in adding it to $C(A')\cap C(A)$ in the score for $A'$. That gain is nonnegative. Also, a row with at least three slots in $U(C(A))$ must belong to $C(A)$, by (4).

After fixing the cells of $C(A)$, the remaining rows satisfy the second expansion bound in (4), with cutoff $R-|C(A)|$. At fixed switch values, any such list of remaining rows through that cutoff has independent uniform products. In fact every sublist of size $j$ has more than $3j$ slots in free cells visited exactly once, by counting its $9j$ slots. Remove one row with such a slot. Conditional on the other cells its product is uniform by bijectivity in that slot, and the removed cell is absent from the remaining rows. Apply induction. The same argument works before the closure, including when $A$ is empty.

### 2.3. Two consequences for tensor polynomials

Use the tensor basis consisting at each row of 1 and the indicators for all but one letter. The omitted letter can be chosen separately on each row. Degree counts distinct rows. A mixed difference on $s$ cells sums a function over the $2^s$ choices of two prescribed states per cell, with every other cell fixed.

We need the following two facts from the private differences in [Constant cover, §8](constant-cover.md) and the coefficient extraction in [Batch interactions, §4](batch-interactions.md). We give the arguments to specify the dependence on earlier switches.

1. At fixed switches a nonconstant polynomial of row degree $a$, with $30a/\rho<R$, has a nonzero mixed difference on at least $\rho a$ free cells. Only cells visited by rows used in the polynomial are needed.
2. Suppose the coefficients are themselves functions of switches $x$ and the allowed row supports are in a fixed family of small supports. Write $V(x,z)$ for the value after substituting the current row functions of the free cells $z$. Every formal coefficient can be recovered as a binary sum of
   $$
                             b(x)\,V(x,z^*) ,                    \tag{5}
   $$
   where $z^*$ is fixed independently of $x$. In each summand $b$ depends only on the switches appearing in rows of **one closure of an allowed support**. This assumes ordinary pointwise row products for each fixed $x$. No claim about efficient recovery is required.

**Differences.** Group nonzero tensor terms by support. Choose an occurring closure $C$ of maximum cardinality and start with the supports of this class. Put $I=\varnothing$. Until $C(I)=C$, take the union of the remaining supports minus $C(I)$. This is a nonempty subset of $C\setminus C(I)$ by the inclusion property. By (4) it contains a row with three slots in distinct new free cells each visited once by that union. Reserve these three, add the row to $I$, and retain only supports containing it. The closure strictly increases and the chosen rows remain in every retained support.

A discarded support in the class missed the cells at its removal. A support meeting every reserved cell contains all selected rows in its closure by the three-slot property. Its closure contains $C(I)=C$, hence equals $C$ by maximality. Thus only the final family contributes. The $3|I|$ reserved cells number at least $\rho |C|\ge\rho a$. The remaining unselected rows use none of them. Prescribe their products to make a surviving coefficient of the selected-row tensor nonzero, using independence from §2.2. Fix the unused cells.

Triple differences of one selected row span all 59 directions. In the binary group algebra, with augmentation ideal $I_0$, the map $g'\mapsto g'-1\bmod I_0^2$ is additive under multiplication and zero on the generating three-cycles. Hence $I_0=I_0^2=I_0^3$. Slot differences span $I_0$, with invertible group translations between slots. Omitting any one coordinate identifies this ideal with the 59-dimensional space. The private triples can be chosen independently, giving a nonzero evaluation of the coefficient tensor.

**Coefficient recovery.** For each closure $D$ use all mixed differences with free cell set $W\subseteq U(D)$ for which every allowed support $A$ meeting all these cells satisfies $D\subseteq C(A)$. Include all choices of states and backgrounds, independently of $x$. For $D=\varnothing$ include ordinary evaluations. These tests only see closure classes containing $D$. On the diagonal class their matrix has full column rank at every $x$, by the preceding difference argument within this class. The reserved cells satisfy the required implication even for supports outside the class.

A fixed-order left inverse on the diagonal block depends only on switches occurring in rows of $D$. Matrix entries from a larger class $D'$ depend only on switches occurring in $D'$. In descending substitution each individual summand follows a nested chain of closures. All entries on it therefore use switches from the largest closure on that chain. Expanding the differences into evaluations proves (5). In particular the costs along a chain do not add.

## 3. Letting terms survive one step

The following construction uses only the host and the supports of (1). Keep the original indices of the terms through projections, even when supports become empty or coincide. A zero coefficient can be kept as well. If $S=0$ the theorem is immediate.

### 3.1. Parameters

Put $l=\ln n$ and use the even integer $T$ and the levels $0\le t\le T$ given by
$$
 \begin{aligned}
 T&=2\left\lfloor\frac{l}{100\ln l}\right\rfloor,&
 \rho&=\frac{1}{200T},&g&=600T,\\
 R_t&=\lfloor R_0/2^t\rfloor,&
 d_t&=\lfloor n^{0.49}l^{-4t}\rfloor,&L_t&=2^{24}d_t,\\
 u_t&=\lfloor\rho d_t/1000\rfloor,&
 p&=\lceil 240(T+2)\ln(32(S+1))\rceil,& D&=n^{1/5}.
 \end{aligned}                                                    \tag{6}
$$
In particular $p$ is polylogarithmic for $S\le S_*$. The smallest $d_t$ is at least $\lfloor n^{0.41}\rfloor$. The ratios $d_{t+1}/d_t$ are $(1+o(1))l^{-4}$ uniformly. The cutoffs $R_t$ are $n^{0.493-o(1)}$, so any fixed power of $l$ times $L_t$ fits below $R_t$ for large $n$. We use the expansion constant $6+2(T-t)\rho$ at level $t$.

### 3.2. The tree of possible restrictions

At the root all terms and rows are present. At a node of level $t<T$ let $s_t$ be its number of terms. Each remaining term has the proper tests of its original conjunction on its remaining row names $J_j$. Other factors will be absorbed into coefficients later. An empty node needs no children.

For **each** nonempty support of size at most $L_t$ make the following possible child. Duplicate children can be kept. Use the closure of §2.2 at weight $\lambda=6+(2(T-t)-1)\rho$ on the current rows and cells. Denote the closure of the chosen support by $K$, so $|K|\le gL_t$. Call a term heavy at this choice if $|J_j\cap K|>u_t$.

1. Start with $F=\varnothing$ outside $K$. A heavy term is still under consideration while it contains fewer than $p$ names of $F$. If a row outside $K\cup F$ belongs to more than $s_t/D$ such terms, add it to $F$. Repeat with a fixed tie-breaking rule until impossible.
2. On rows outside $K$, using free cells outside $U(K)$, take the closure $H$ of $F$ at weight $6+2(T-t-1)\rho$. Remove the rows of $K\cup H$ and all their free cells. Write $U(H)$ here for the original free cells visited by $H$, including any hits in $U(K)$.
3. Pass to the child only the heavy terms with $|J_j\cap F|<p$. Project each such support by deleting $K\cup H$.

Each chosen name adds more than $s_t/D$ incidences before terms leave consideration. Each heavy term is charged at most $p$ times, so $|F|\le pD$. By (4), $|H|\le gpD$. The two closures each spend one unit $\rho$ of expansion. All cutoff conditions hold since $|K|+|H|=o(R_t)$ and $R_{t+1}\le R_t/2$. This proves the claimed expansion at the next level. Choices of rows, cells and which terms pass are independent of all letter values, including the point chosen in §4.

**The two-level bound.** At the child every remaining row occurs in at most $s_t/D$ surviving terms. A grandchild retains only terms with more than $u_{t+1}$ rows in a set of size at most $gL_{t+1}$. Counting their incidences gives
$$
 s_{t+2}\le\frac{gL_{t+1}}{u_{t+1}+1}\,\frac{s_t}{D}
               \le n^{-1/10}s_t                                 \tag{7}
$$
for large $n$, since the prefactor before $s_t/D$ is $O(T^2)$. This is where arbitrary overlap is allowed. A shared conjunction with many different one-row extensions can leave all the extensions at the first step. They have low individual frequencies at the second step.

At level $T$ the number of terms is at most $S n^{-T/20}<1$. Indeed the logarithm is at most $l^2/(2000\ln l)-l^2/(1000\ln l)+O(l)$. Hence all such nodes are empty. The total number of node and child choices is at most $(S+1)^{T+1}$. Both the tree and all the supports used below are fixed before the probabilistic choices.

## 4. A single formal point and earlier switches

Choose a formal public array $y^*$ with the following simultaneous properties.

- In each transition, every term with at least $p$ tests on $F$ has a rejection there.
- At each node of level $t$, each term with more than $L_t$ remaining rows has at least $L_t/120$ rejections on its remaining rows.

For a uniform formal array one failure of the first kind has probability at most $\exp(-p/60)$. For the second kind use any $L_t$ rows of that term. Independent rejection probabilities are at least $1/60$. The elementary lower-tail Chernoff bound gives failure probability at most $\exp(-L_t/480)$. A union bound over at most $(S+1)^{T+2}$ tests of each kind gives existence by (6). From now on fix this single array, using its restriction to the current rows at each node. A rejection on a row means failure of the actual predicate of that particular term.

### 4.1. The invariant

Put
$$
 r=\lfloor n^{0.30}\rfloor,\quad
 a=\lfloor r/4\rfloor,\quad
 \Delta=\lfloor r/(100T)\rfloor,\quad
 q_t=a+4(T-t)\Delta,\qquad
 \epsilon_t=\exp(-10^{12}g d_t).
$$
A node of level $t$ can have $t$ blocks $x_1,\dots,x_t$ of $r$ binary variables each. Write $x$ for their tuple. Each earlier switch varies one cell between two fixed states. Some of these switches may since have been fixed to constants, retaining the unused variables. All other nonfree cells are fixed. The remaining free cells $z$ have their original independent product law. Write $Y(x,z)$ for the current outside row products. The polynomial being tested is
$$
        P_t(x,y)=\sum_{j=1}^{s_t} b_j(x) M_j(y)                 \tag{8}
$$
with arbitrary binary coefficient functions of the earlier switches. At the root $b_j=1$. At descendants these functions need not have low degree.

We impose one restriction on the earlier switches. For **every** possible $K$ at this node or below this node, its rows use at most $\Delta/2$ distinct switch variables from each earlier block. Here a row uses a switch if one of its actual slots is in the varying cell. The restriction concerns the rows of $K$, including their nonfree slots. It holds vacuously at the root.

For an integer $b$ say a polynomial in $x$ has a **joint monomial at $b$** if its unique Boolean expansion has a nonzero monomial using at least $b$ variables of **each** block. With no blocks this means the value is one. We use three elementary observations.

- Fixing some variables to constants cannot create a joint monomial at $b$ if there was none.
- If a monomial at $b$ exists and we must fix at most $j$ coordinates per block, some setting keeps a joint monomial at $b-j$. Take the coefficient of its remaining variables as a polynomial of the removed variables. It contains the original monomial on those removed variables.
- Multiplication by a function involving at most $j$ variables of each block takes absence at $b$ to absence at $b+j$. The same implication holds for a sum of such products with different multipliers. Each input monomial is deficient in some block, which may depend on the monomial.

**Induction claim.** Under the restriction on earlier switches, suppose
$$
 \Pr_z[P_t(x,Y(x,z))\text{ has a joint monomial at }a]
                         \le\epsilon_t .                        \tag{9}
$$
The event is about the entire function of $x$ on the same $z$. Then $P_t(x,y^*)$ has no joint monomial at $q_t$. In fact all coefficients after truncating at row degree strictly below $d_t$ about $y^*$ have no joint monomial at $q_t$.

The assertion is immediate at empty nodes. We prove it by backward induction. The numerical separation between $q_t$ and $q_{t+1}$ is used for fixing old switches and for the inverse in (5).

### 4.2. Selecting one new block

At a transition with $K,H$, suppose a mixed difference of interest has $h\ge\rho d_t$ free cells of $U(K)$. We can choose $r$ of them with these properties.

1. They miss $U(H)$.
2. For every current term with $|J_j\cap K|\le u_t$ and $|J_j\setminus(K\cup H)|\le u_t$, its rows use fewer than $a$ of the new switches. For terms with $|J_j\cap K|\le u_t$ and more outside rows we require this only for the rows in $K$.
3. The rows of every possible later closure $K'$ below this transition use at most $\Delta/2$ new switches.

Indeed discard at most $9gpD=o(r/T)$ cells for the first property. At least $0.9\rho d_t$ cells remain. Sample $r$ without replacement. For a fixed subset of relative size $f$ the probability of at least $j$ hits is at most $\binom rj f^j\le(\mathrm e r f/j)^j$. For property 2 the subset has size at most $18u_t$, so $f\le 0.02$. With $j=a$ the failure probability is $\exp(-\Omega(r))$. For property 3 the subset has size at most $9g L_{t+1}$, since it is defined by the actual slots of $K'$. Thus
$$
 f=O(T^2/l^4)=o(1/T).
$$
With $j=\lfloor\Delta/2\rfloor+1$ the failure probability is $\exp(-\Omega(r/T))$. Both estimates absorb the entire tree count in §3.2. If the original difference is one, there is a setting of the discarded difference cells that keeps the selected difference one, since summing over those settings gives the original difference.

## 5. The local step of the induction

Take a node satisfying (9) with $t<T$ and a possible $K$. Write $P_{t,K}(x,y_K)$ for (8) with all row names outside $K$ fixed to $y^*$. Use the tensor basis on $K$ omitting $y^*_E$ on row $E$. Set
$$
                       m_t=q_{t+1}+2\Delta .
$$

**Local claim.** Every coefficient of row degree at least $d_t$ in $P_{t,K}$ has no joint monomial in the old blocks at $m_t$.

Suppose a coefficient violates this. In each old block fix all switches touching rows in $K\cup H$. There are at most $\Delta/2+9gpD\le\Delta$ of them per block. Choose values keeping a joint monomial at $m_t-\Delta$ in that coefficient by §4.1. Denote the map setting these bits by $\pi$. We continue to write the old blocks with their original length $r$. For $t=0$ there is nothing to fix and the old monomial is the constant.

Take the coefficient of this particular old monomial in $P_{t,K}(\pi x,y_K)$. It is a row polynomial of degree at least $d_t$ and at most $|K|\le gL_t$. All old letters entering the rows in $K$ are now fixed. Section 2.3 supplies a nonzero difference on at least $\rho d_t$ cells in $U(K)$. Use §4.2 to select the new block $x_{t+1}$ and fix all remaining cells of $U(K)$ so the selected difference is one. The rows of $K$ are now functions of just the new block. In particular
$$
              P_{t,K}(\pi x,Y_K(x_{t+1}))                       \tag{10}
$$
has the chosen old monomial times the product of **all** the new bits. Indeed the full mixed difference on $r$ binary variables gives the coefficient of their product. The old monomial uses at least $q_{t+1}+\Delta$ bits per old block.

The rows in $H$ miss the new switches and no longer use varying old switches. Fix the cells of $U(H)\setminus U(K)$ so $Y_H=y^*_H$. This is possible by §2.2 after prescribing $U(K)$. The same settings work for every old and new switch assignment. All other free cells keep their product law.

### 5.1. What passes to the child

For a surviving heavy term multiply $b_j(\pi x)$ by its actual tests in $K$ and $H$. This gives the child's coefficient function in the $t+1$ blocks. Keep just the tests on the remaining rows. The heavy terms removed for having at least $p$ tests on $F$ are zero in this experiment by the first rejection property of §4.

At the formal anchor of the child the surviving expression agrees with the heavy part of (10). Every nonheavy term in (10) uses fewer than $a$ of the new switches by §4.2, since only its rows in $K$ are being varied. Hence the child's value at the formal anchor has a joint monomial at $q_{t+1}$. The restriction on earlier switches holds at the child by §4.2 and by fixing old switches. We will contradict the induction claim there.

### 5.2. The probability bound for the child

Write $z'$ for the remaining free cells. For any one setting of the new block, at most $9(|K|+|H|)$ previously free cells have been prescribed. The cost of conditioning on their states is at most $B^{9(|K|+|H|)}$. By (9), except on a set of $z'$ of probability at most
$$
                 2^r B^{9(|K|+|H|)}\epsilon_t ,                \tag{11}
$$
the original actual expression has no joint monomial at $a$ in the old blocks for **every** setting of the new block. Restriction by $\pi$ preserves this absence. Therefore it has no joint monomial at $a$ in all $t+1$ blocks. For each old monomial above threshold, its coefficient as a function of the new bits vanishes at every setting. At $t=0$ this says simply that the value is zero throughout the new cube.

Subtract the nonheavy terms. Those with at most $u_t$ rows left outside $K\cup H$ cannot contribute a joint monomial at $a$ since they use fewer than $a$ new bits. For each remaining nonheavy term take any $u_t$ of its outside rows. At any fixed setting of all blocks they have independent uniform values in $z'$ by the residual expansion. The probability that some such term is one anywhere is at most
$$
                     S\,2^{(t+1)r}\exp(-u_t/60).                \tag{12}
$$
The old coefficient functions need no degree bound for this estimate.

The sum of (11) and (12) is at most $\epsilon_{t+1}$ for sufficiently large $n$. Specifically $|K|+|H|\le g(L_t+pD)$, $pD=o(d_t)$, and $9\cdot 2^{24}\ln B<10^{12}/2$. Thus (11) is at most $\exp(-10^{12}g d_t/2)$ eventually. In (12), $\ln S+(t+1)r\ln 2=o(u_t)$, so it is at most $\exp(-u_t/120)$. Finally
$$
                 \frac{u_t}{g d_{t+1}}=\Omega(l^4/T^2)
                                   \longrightarrow\infty .
$$
Both estimates hold uniformly through all levels. This proves (9) at the child. Its anchor cannot have the monomial found in §5.1. This contradiction proves the local claim.

## 6. Returning from a local restriction to all rows

Expand $P_t(x,y)$ in the tensor basis anchored at $y^*$. Denote the terms of row degree strictly below $d_t$ together by $Q_t(x,y)$. We call a support short if it comes from a current conjunction with at most $L_t$ remaining rows. Two observations distinguish the use of the anchor here from formal truncation without a restriction.

1. Every row support in $Q_t$ is contained in a short support. A longer conjunction has at least $L_t/120>d_t$ rejections at $y^*$ by §4. Its tensor expansion must contain every rejecting row in every nonzero monomial, since the constant coordinate on that row is zero.
2. Every coefficient of $P_t$ of row degree at least $d_t$ with support contained in a short support has no joint monomial at $m_t$. For the closure $K$ of that short support, the coefficient survives unchanged on setting all outside rows to the anchor. Apply §5. Empty supports cause no difficulty since $d_t>0$.

For each longer conjunction select $\lceil L_t/120\rceil$ of its rejecting rows. At fixed $x$, their products on $z$ are independent uniform, since their number is below $R_t$. The chance of **no** common rejection by $Y(x,z)$ and $y^*$ among them is at most $\exp(-L_t/7200)$. Thus except on a set of $z$ of probability at most
$$
                         S\,2^{tr}\exp(-L_t/7200),               \tag{13}
$$
every longer conjunction has a common rejection for every $x$. At such a point it vanishes on all coordinatewise mixtures of $Y(x,z)$ and $y^*$. More precisely, every one of its nonzero anchored monomials vanishes at $Y(x,z)$. Indeed at a common rejection the unary factor has zero constant and uses indicators only for accepted labels. This statement concerns the tensor expansion of the individual conjunction before cancellations.

On this event the difference between $P_t(x,Y(x,z))$ and $Q_t(x,Y(x,z))$ can therefore be written using only high row degrees **contained in short supports**, with their full coefficients from $P_t$. For each such monomial all row factors together, with $z$ fixed, use at most $\Delta/2$ old switches per block, since the rows lie inside a single $K$. By observation 2 and §4.1 the difference has no joint monomial at $m_t+\Delta$. This holds as an identity on the whole switch cube for each good $z$.

By (9) the probability that $Q_t(x,Y(x,z))$ has a joint monomial at $m_t+\Delta$ is at most
$$
                       \epsilon_t+S\,2^{tr}\exp(-L_t/7200)
                              < B^{-9d_t}.                      \tag{14}
$$
Here $2^{24}/7200>9\ln(60!)+1$ and $\ln S+tr\ln2=o(d_t)$. Each coefficient in the old switches is a function of the independent free cells of degree at most $9d_t$. At fixed switches a raw row depends on at most nine of these cells, and forming a switch coefficient takes linear combinations of evaluations. A nonzero cell polynomial of degree at most $9d_t$ is one with probability at least $B^{-9d_t}$. Fix all variables outside a maximum monomial in the cell tensor basis. Its coefficient persists, and at least one setting on that support works. Hence (14) implies absence of the indicated monomials for **every** $z$.

Now use (5) on the row supports of $Q_t$. By observation 1 and closure inclusion, every closure used in (5) is contained in a $K$ for a short support, or is empty. The multiplier in each summand of (5) therefore uses at most $\Delta/2$ earlier switches per block. By §4.1 all formal coefficients of $Q_t$ have no joint monomial at
$$
                       m_t+2\Delta=q_t .
$$
The constant row coefficient is $P_t(x,y^*)$. This proves the induction claim. If a node has no nonempty short support, the local claim is vacuous. The same proof of (14) applies, with at most the empty row support remaining in the truncation.

## 7. The two pins

At the root there are no old blocks. Condition (9) is the small acceptance assumption on the first pin, before any conditioning on eligibility. For large $n$ we have $\exp(-n^{0.50})+\exp(-\Omega(n))\le\epsilon_0$, since $g=O(\ln n)$ and $d_0\le n^{0.49}$. The induction gives $Q_0=0$ on the whole formal cube.

On the other pin, the formal coefficients have not changed. The conclusion of the local claim at the root was that every high coefficient supported inside a short support is **zero**. Only the common rejection estimate (13) needs to be applied at the other pin. It uses the same $y^*$ and the same rows, which are uniform and independent there as well. Hence
$$
                   \nu_w(P=1)\le S\exp(-L_0/7200)
                                 \le \exp(-2d_0)
$$
under the product law for large $n$. Conditioning on eligibility costs at most a factor two eventually. This proves (2). The pin distribution used for the proof is fixed independently of the expression.

## 8. Shared circuits, quadratic readout and loss

### 8.1. The common product and arbitrary quadratic interactions

The shared product $M$ times a parity of $s$ unary tests expands into at most $s$ conjunctions, regardless of the number of literal occurrences inside $M$. A polynomial list of such products is covered. More generally give a circuit the values of any polynomial number $N$ of conjunctions, including every raw indicator and 1. The dictionary can be chosen after the host and shared without limit. No tree structure is required.

A product of any subset of the dictionary is still one conjunction or zero. Thus every binary polynomial of degree at most $b$ in the dictionary uses at most $\sum_{j=0}^b\binom Nj$ conjunctions. This is below $S_*$ for polynomial $N$ and $b=o(\ln n/\ln\ln n)$. The same conclusion holds for $b$ up to a sufficiently small constant times $\ln n/\ln\ln n$, with the constant depending on the polynomial budget.

After $k$ additional products of affine forms with full reuse, a quadratic readout has dictionary degree at most $k+2$. Indeed for a space $V$ containing 1 and $u,v\in V$,
$$
                     (V+\langle uv\rangle)^j\subseteq V^{j+1}
                     \qquad(j\ge1)
$$
by Boolean idempotence. Eliminate the products backwards as in [Parity repair, §1](parity-repair.md). Thus even a completely arbitrary quadratic readout of all dictionary entries is covered. A polynomial-size decoder with this initial dictionary needs $\Omega(\ln n/\ln\ln n)$ additional products to be exact. This concerns computations after giving away the dictionary.

### 8.2. Representations only on negatives

Here the actual gates can be arbitrary products of affine forms. Start with the raw indicators and 1, append polynomially many products, and write $V$ for the final span. Use the promise of eligible words, or all balanced words if $60\mid n$. Write $N_-$ for the negatives and $\mu_+$ for the positive law of Theorem 1 on that promise, using the cell law in the balanced case. Sound quadratic readouts vanish on $N_-$. A positive is detected if at least one such readout is one there.

For any polynomial-size dictionary $\mathcal M$ of arbitrary conjunctions including the inputs, put
$$
 k=\dim\big((V|_{N_-}+\operatorname{span}(\mathcal M|_{N_-}))
                       /\operatorname{span}(\mathcal M|_{N_-})\big).
$$
If $k=o(\ln n/\ln\ln n)$, then
$$
 \boxed{\quad\mu_+[\text{detected by some sound quadratic on }V]
                   \le\exp(-\Omega(n^{0.49})).\quad}             \tag{15}
$$
In particular this bounds the mass of any one loss ending at this prefix. Neither gate normalization nor correctness of the proposed representations on positives is assumed.

**Proof.** Retain chronologically the products independent on negatives modulo the dictionary and earlier retained values. Exactly $k$ are retained. For a skipped product choose its representation on negatives by a dictionary element of the span and earlier retained products. Model the inputs exactly, the retained products by their actual rules on the modeled operands, and the skipped products by these chosen representations. The model agrees with every gate on negatives.

For each skipped gate take the discrepancy between its modeled value and its product rule on the modeled operands. Each discrepancy is zero on negatives. Also choose a basis for the sound quadratic readouts, as formal quadratics in the original wire variables, and apply them to the model. There are polynomially many basis elements since the space of quadratics has polynomial dimension. Each resulting test vanishes on negatives too.

All those tests are quadratics in the span of the dictionary and the $k$ modeled retained products. By §8.1 each has a representation within the budget of Theorem 1. Apply (2) to each with a common prescribed negative pin and the same positive law. A union bound over the discrepancies and basis tests costs only a polynomial factor. On any positive outside the exceptional events the modeled trace agrees with the actual one by induction over the gates. All basis readouts vanish there, so all sound quadratics do. This proves (15).

The same reasoning applies if every wire has its own polynomial-size XOR of arbitrary conjunctions on negatives. Their union forms one polynomial-size dictionary. For a polynomial trace with an exact final readout, at least one wire must in fact require $\exp(\Omega((\ln n)^2/\ln\ln n))$ such terms **on negatives alone**. Indeed, if every wire had at most $S_*^{1/3}$ terms there, their union with the inputs would have at most $\operatorname{poly}(n)S_*^{1/3}$ elements. With $k=0$ all the quadratic tests of the proof would still be below $S_*$. The exact readout detects every positive, contradicting (15).

### 8.3. Testing the limit on the actual negative promise

The following control has short shared computation, high rank outside **every** small dictionary on the negatives, and no loss at any gate. To justify the rank assertion one must account for representations that use unrelated rows of the host.

**Adding a raw polynomial at the root.** Let $A$ be any formal polynomial of row degree $b$ with $9b<a$, using $a=\lfloor r/4\rfloor$ from §4.1. The proof of (2) also applies to $P+A$. More precisely, if $P=A$ on negatives, the truncation $Q_0$ of $P$ produced in the proof satisfies
$$
                          Q_0=A\quad\text{on the formal cube}.   \tag{16}
$$
This does not charge the monomials of $A$ to $S$.

Indeed keep the entire support tree and the anchor for $P$ alone. At the root start (9) with $P+A$. The additional summand has no row coefficient of degree at least $d_0$. Under every selection of new switches it has switch degree at most $9b<a$, including when all outside rows are evaluated on actual inputs. Thus it contributes no full difference in (10) and can be subtracted along with the low terms in §5.2. Only (8) for the surviving conjunctions passes to the child. In §6 apply (14) at the root to $Q_0+A$, which has row degree below $d_0$. Coefficient recovery gives (16). With the small error premise of (2), the same reasoning and the common rejection estimate give the assertion for $P+A$.

In particular, on any set of fewer than $d_0$ formal rows, fixing all other rows at $y^*$ makes $P$ and $A$ agree everywhere on those rows. This follows because every monomial removed from $P$ has at least $d_0$ nonconstant rows relative to the anchor. The fixed letters may depend on the proposed representation.

**The prefix.** Put $J=\lfloor r/100\rfloor$. On $2J$ distinct public rows choose one nonconstant bit per row, denoting the bits by $x_1,y_1,\ldots,x_J,y_J$ locally. Form
$$
                W_j=\prod_{i'=1}^j(x_{i'}+y_{i'}),\qquad 1\le j\le J.
$$
After the raw XORs this needs $J-1$ products. Every quadratic readout at every prefix has row degree at most $2J$. By §2.3 it cannot vanish on a negative pin law without vanishing on the entire formal cube. Thus no positive is lost. For the same reason the products are independent of their predecessors modulo the raw span on negatives, since their formal degrees are distinct and exceed one for $j\ge2$.

The last $\lceil J/2\rceil$ prefix values are independent modulo the span of any dictionary of at most $S_*$ conjunctions on negatives. Suppose a nonempty sum $A$ of those values with largest index $j$ had such a representation $P$ on the negatives. As $9J<a$ eventually, (16) gives agreement on the entire formal cube of the first $2j$ rows with the other rows fixed at the anchor. Here $2j<d_0$. Restrict each of these rows to two letters giving its two possible bit values. Each conjunction is a product of a function of the $x$ bits and a function of the $y$ bits.

Fix $y_j=0$ and take the difference in $x_j$. All shorter prefixes disappear. The result is $W_{j-1}$. Its matrix across the remaining $x$ and $y$ bits is the permutation matrix of bitwise complementation, of binary rank $2^{j-1}$. Each restricted conjunction still contributes rank at most one after the difference. But $2^{j-1}>S_*$ for large $n$. This contradiction proves the assertion even with all other rows available to the dictionary.

Thus the rank needed to escape (15) can be produced cheaply without detecting any positive. The control does not compute the pivot. To obtain an unrestricted lower bound one would still have to bound the losses for such high-rank traces or find a different obstruction. No class separation follows from the count in this note.

## 9. Reproduction and review points

Run `python3 -B checks/check_arbitrary_conjunctions.py` from this directory. The [checks](checks/check_arbitrary_conjunctions.py) use the local permutation operations from [parity repair](checks/check_parity_repair.py) and the alphabet from [indicator support](checks/check_indicator_support.py). The earlier [four-row closure and common rejection checks](checks/check_shared_conjunctions.py) also apply.

| Component | Finite control |
| --- | --- |
| Frequency selection | All 65,536 support families on four names, 3,000 further two-step bounds, repeated supports and the common-product example |
| Old switches | 720 triangular inverse coordinates compared with 245,760 paths, plus a failure when fresh variables enter every step |
| Smaller differences | 4,845 subsets with 3,545 admissible choices in the example |
| Conditional products | 28,800 cases, with one conditioning event working across the new switch |
| Anchored expansion | 33,328 hybrid coefficient cases on five binary rows with four old bits |
| Gate validation | 64 assignments for a two-gate example |
| Prefix control | All 255 nonempty sums through eight prefixes, with derivative ranks up to 128 |

These are finite controls. In particular they cannot validate the asymptotic induction. The main review points are the reduction in (7) across two successive choices, the requirement in §4.2 on **all future** closures, the use of one common outside setting in (11)–(12), and the inverse after (14). The proof does not depend on the conjectured slot compiler or a threshold-vote estimate. No new Lean certification is claimed.
