# Kernel R · Sharing conjunctions in overlapping trees

*Research note for independent review · 12 December 2026*

## 1. The pivot and the result

[Counting tests in conjunctions, §6](conjunction-volume.md) gives a tree of $O(n)$ gates with $\Theta(n\log n)$ test occurrences when its internal products are expanded. Can a decoder exploit all those shared values at once? Here the decoder gets every node for free. It can also use many different trees on the same host.

Let $G=A_5$, let $e$ be its identity, fix $h=(1\,2\,3)$ and fix a position $i$. The host samples $100n^2$ independent ordered nine-tuples of distinct positions in $[n]$. A row name $E$ indexes one tuple. Its answer $Y_E(z)$ is the ordered product of its letters in $z\in G^n$. The true bit is $[z_i=e]$. The formal cube $X$ allows one arbitrary letter of $G$ at every row name. All polynomial operations below are over $\mathbb F_2$.

Consider the following output on $X$,
$$
 P(y)=P_0(y)+\sum_{j=1}^S M_j(y),\qquad
 M_j(y)=\prod_{E\in J_j}[y_E\in T_{j,E}].                         \tag{1}
$$
Within a conjunction merge repeated tests by intersection. Drop zero terms and redundant tests, absorbing constants into $P_0$. Every remaining test accepts a nonempty proper subset of $G$. On a common row, different terms may use different predicates. The row degree of $P_0$ counts distinct row names per monomial in the tensor basis of 1 and the 59 nonidentity indicators. It can use every raw row.

A family of supports is **laminar** if two members are disjoint or one contains the other. The nodes of an AND tree with distinct row names at its leaves give such a family. Depth, balance, choice of output nodes and fan-out to the XOR are unrestricted. A chain of all the prefixes is included. Different trees may overlap arbitrarily.

**Theorem 1.** Fix $0<\alpha<1/2$ and let $d=\lfloor n^\alpha\rfloor$. With probability $1-o(1)$ over the host, the following bound holds simultaneously for the outputs (1). Suppose $S$ is polynomial in $n$, $P_0$ has row degree $o(d)$ and the supports are covered by $o(d/\log n)$ laminar families. All these choices may depend on the host. There are constants $C,c>0$ depending only on $\alpha$ such that
$$
 \boxed{\quad \nu_h(P=1)\le \exp(-Cd)
             \quad\Longrightarrow\quad
              \nu_e(P=1)\le \exp(-cd).\quad}                    \tag{2}
$$
Here $P$ is evaluated on $Y(z)$ and $\nu_v$ fixes $z_i=v$. The result holds for independent uniform other letters, for that law conditioned on eligibility, and for the balanced cell laws below. Section 2 gives finite parameter inequalities for the simultaneous assertion.

Consequently, no exact decoder of this kind exists on the eligible promise. The same holds on the two balanced slices when $60\mid n$. For any fixed $\beta<1/2$, one may allow $n^\beta$ trees and an additional raw polynomial of degree $n^\beta$ by choosing $\alpha$ strictly between $\max(0,\beta)$ and $1/2$. Even a list of individually sound detectors of this kind needs $\exp(\Omega(d))$ members to cover the positives. The last statement follows by a union bound under the same $\nu_e$.

Section 6 allows an initial adaptive choice of the decoder. Section 7 applies the result to [the common prediction list](prediction-lists.md) under a sign condition on the whole eligible promise.

The proof tests the output itself. A long conjunction need not reject a cyclic reference word. We instead choose a formal point $y^*$ and compare $P$ on two types of inputs. Small restrictions around $y^*$ must have low degree. Large conjunctions disappear on every coordinatewise mixture of $y^*$ with a typical input. Together these statements produce one low-degree polynomial for both pin values.

### The two product laws used in the proof

In the first law the free cells are the individual positions other than $i$, with independent uniform letters. In the second, partition the positions in advance into cells of 60 and a possible remainder. Put $i$ in a full cell and fix a permutation there with $z_i=v$. Fix the remainder to $e$. Each other cell receives an independent uniform permutation of $G$. When $60\mid n$ this gives balanced words. The cell law is supported on just a part of the full balanced slice.

Eligibility requires the identity count to be between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$, with the letters occurring at least $\lceil n/54000\rceil$ times generating $G$. The second law always meets these requirements for large $n$. In the first law the probability of ineligibility is $\exp(-\Omega(n))$ by concentration of the 60 letter counts. Thus (2) transfers to that law conditioned on eligibility, increasing $C$ and decreasing $c$ if necessary.

## 2. A local condition on the supports

Choose a constant $0<\eta<1/2$ so that $\alpha<(1-\eta)/(2-\eta)$. Use
$$
 \begin{aligned}
 g&=\lceil 3/\eta\rceil,\qquad L=2^{24}d,\qquad u=\lfloor\eta d/100\rfloor,\\
 r&=\lfloor u/240\rfloor,\qquad p=\lceil120\ln(32(S+1))\rceil.
 \end{aligned}
$$
We assume $n$ sufficiently large, $\ln(32(S+1))\le u/1000$ and $9\deg P_0<r$. In particular $p\le u$. We can use fewer restrictions on the supports than a global laminar cover.

For every support $J_j$ of size at most $L$, take its closure $K$ from §3, of size at most $gL$. Require a set $F$ of at most $u$ row names outside $K$ satisfying
$$
 |J_j\cap K|>u
 \quad\Longrightarrow\quad
 |J_j\cap F|\ge \min(p,|J_j\setminus K|)                         \tag{3}
$$
for **every** term, including those longer than $L$. Use one $F$ for each $K$, chosen before drawing $y^*$. A term wholly inside $K$ imposes no requirement. For a term meeting $K$ in more than $u$ rows, (3) includes all its outside rows if there are fewer than $p$, and at least $p$ of them otherwise.

**Theorem 2.** Under these finite parameter bounds and (3), conclusion (2) holds. This includes lists with more than polynomially many terms whenever the same bounds hold.

**Why Theorem 2 implies Theorem 1.** For one laminar family keep the sets meeting $K$ in more than $u$ names. Their distinct minimal sets are disjoint. There are at most $\lfloor |K|/(u+1)\rfloor$ of them. All supersets of one minimal set in the family form a chain. Along this chain record the first $p$ new outside row names, or all if fewer occur. Each member then satisfies (3) for the recorded names. Every retained set lies on some such chain. Repeated supports can use the same names regardless of their predicates. For $b$ families the union of the recorded names has size at most
$$
                 bp\lfloor gL/(u+1)\rfloor .
$$
For polynomial $S$ and $b=o(d/\log n)$ this is $o(d)$, eventually at most $u$. This also works if a different chain cover is available for each $K$.

## 3. Expansion, conditional independence and differences

For a family of row names $A$ let $U(A)$ be the set of free cells its slots meet. A fixed slot or a visit to a previously met free cell costs one unit of defect. This counts repeated visits within the same row. The alphabet of each free cell has size at most $B=60!$.

### 3.1. Expansion and closure

With probability $1-o(1)$ for both partitions simultaneously,
$$
             |U(A)|>(6+\eta)|A|
       \qquad(0<|A|\le R_0),\qquad R_0=10g^2L .                 \tag{4}
$$
Round $R_0$ down if necessary. For $v$ fixed rows the conditional chance of a defect at any slot is at most $C_1 v/n$, by the bounded cell size and the bounded number of fixed positions. Sum over the slots charged and the row names. The contribution for defect at least $(3-\eta)v$ is at most
$$
 \binom{100n^2}v 2^{9v}(C_1v/n)^{(3-\eta)v}
     \le (C_2 v^{2-\eta}/n^{1-\eta})^v .
$$
The largest base through $R_0$ tends to zero by the choice of $\eta$, so the sum tends to zero. For the independent-letter law (4) holds simultaneously at all pivots. A single row visits at least eight free positions for every pivot. For $v\ge2$ fixed, multiplying the displayed bound by $n$ still gives $o(1)$ since $1-2(1-\eta)<0$. For larger $v$ the base is at most $n^{-\zeta}$ for some $\zeta>0$. Sum from any fixed integer larger than $2/\zeta$ to absorb the same factor $n$. Fix a host with these properties.

For $|A|\le gL$ take the largest maximizer by inclusion among $|J|\le R_0$ of
$$
                  6|J|-|U(J)\setminus U(A)|.
$$
Write it $C(A)$. A maximizer contains $A$, since adjoining missing names of $A$ gains six each. To check room for this step, every nonempty maximizer has size below $9|A|/\eta$ by (4) and the empty competitor. Two such maximizers fit together under the cutoff. The score is supermodular, so their union also maximizes. This proves existence of the largest. Comparing its score with that of $A$ now gives
$$
 |C(A)|\le g|A|,\qquad
 |U(J)\setminus U(C(A))|>6|J|
   \quad(\varnothing\ne J,\ J\cap C(A)=\varnothing,\
                  |J|+|C(A)|\le R_0).                           \tag{5}
$$
Indeed $(6+\eta)|C(A)|<|U(C(A))|\le 9|A|+6(|C(A)|-|A|)$ for nonempty $C(A)$. The second inequality follows by trying to enlarge the largest maximizer. In particular three slots in $U(C(A))$ force a row into $C(A)$.

Also $U(B')\subseteq U(C(A))$ implies $C(B')\subseteq C(A)$ when both starting sizes are at most $gL$. Adding $C(B')\setminus C(A)$ to $C(A)$ charges no more new cells than adding it to $C(B')\cap C(A)$ in the score for $B'$. That latter gain is nonnegative. The union fits under the cutoff, proving the inclusion.

**Conditional independence.** For $K=C(A)$, fix any states on $U(K)$. Any list of at most $R_0-|K|$ outside rows now has independent uniform products. Every nonempty sublist of size $v$ meets more than $6v$ cells outside $U(K)$ by (5), so more than $3v$ of its slots are in cells visited exactly once. Remove a row with one such slot. Conditional on the other cells, the letter in that slot is uniform and the ordered product is bijective in it. The removed cell is absent from the remaining rows. Induction proves the assertion, including $K=\varnothing$.

### 3.2. A quantitative form of private differences

A mixed difference on $s$ distinct cells is the binary sum over the $2^s$ choices between two states in each, with all other states fixed.

**Lemma 3.** Any nonconstant formal polynomial $Q$ of row degree $t\le gL$ has a nonzero mixed difference in at least $\eta t$ cells at either pin. If $Q$ uses only rows in a set $K$, the difference uses only cells of $U(K)$.

Here are the details adapting [Constant cover, §§8.2–8.4](constant-cover.md). Expand $Q$ in the tensor basis. Group monomials by their row support, keeping only nonzero tables. Choose a closure $C$ of **maximum cardinality** among the occurring supports, so $|C|\ge t$. Start with the supports of closure $C$ and $I=\varnothing$. Until $C(I)=C$, take the union of the remaining supports minus $C(I)$. This is a nonempty subset of $C\setminus C(I)$ by the inclusion property. By (5) some row in that union has at least three slots in distinct cells outside $U(C(I))$ visited just once by the union. Reserve three such cells, add the row to $I$, and retain only supports containing it.

The selected rows belong to every surviving support. Each step strictly grows the closure and the process terminates. A support discarded within this class missed a reserved cell. Any support meeting all reserved cells has all selected rows in its closure by the three-slot property, hence has closure containing $C(I)=C$. Maximality forces equality. Thus only the final family can contribute to the full difference. There are $3|I|\ge3|C|/g$ reserved cells. More precisely $|C(I)|\le 3|I|/\eta$ by the score comparison, so $3|I|\ge\eta t$.

In the final family the unselected rows use none of the reserved cells. Expand in the 59 nonconstant indicators for each selected row. Some coefficient is a nonzero function of the unselected rows. Their values can be prescribed to make it nonzero by conditional independence with the empty closure. Fix all other unreserved cells. In each selected row triple differences span all 59 directions. Indeed in the binary group algebra let $I_0$ be the augmentation ideal. The map $x\mapsto x-1\bmod I_0^2$ is additive under multiplication and vanishes on the generating three-cycles. Hence $I_0=I_0^2=I_0^3$. Slot differences span $I_0$, and fixed group factors between slots preserve the ideal. Omitting the identity coordinate identifies the ideal with the 59-dimensional space. The three reserved cells per row are private among the survivors, so a product of differences gives a nonzero evaluation of the coefficient tensor. This proves the lemma.

## 4. Low degree around one common point

Assume
$$
          \nu_h(P=1)<\frac{1}{4\cdot 2^r B^{9gL}60^u}.           \tag{6}
$$
This follows from the hypothesis of (2) for sufficiently large $C$ on the unconditioned product laws. The cell law with pin $h$ also uses (6) directly.

Choose $y^*$ uniformly from the formal cube, independently of the hidden letters. For every $K$ under consideration fix its $F$ from (3). Require the following property simultaneously for all pairs $(K,j)$ with $|J_j\cap K|>u$ and $|J_j\setminus K|\ge p$. At least one of the tests of $M_j$ on $F$ must reject $y^*$. Call this the rejection condition. Its failure probability is at most
$$
                 S^2 (59/60)^p\le S^2\exp(-p/60)<1/4 .           \tag{7}
$$
There are at most $S$ choices of $K$. No independence between different terms is required.

For each such $K$ let $P_K$ be the formal polynomial obtained by fixing all rows outside $K$ to $y^*$. We claim that every point satisfying the rejection condition gives
$$
                              \deg P_K<d                         \tag{8}
$$
for all these $K$. Suppose otherwise. Under the negative pin, Lemma 3 gives a nonzero difference of $P_K$ on at least $\eta d\ge100u$ cells in $U(K)$. Remove from the available cells all those visited by $F$. This leaves at least $91u$ cells.

### 4.1. Choosing a smaller difference

Among these cells choose $r$ on which to keep the difference. For each term with $|J_j\cap K|\le u$ put $A_j=J_j\setminus(K\cup F)$. Require the chosen cells to include at least one cell outside the set
$$
 D_j=\begin{cases}
 U(J_j\cap K)\cup U(A_j),& |A_j|\le u,\\
 U(J_j\cap K),& |A_j|>u .
 \end{cases}                                                     \tag{9}
$$
The rows from $F$ already see none of the available cells. Each set $D_j$ has at most $18u$ cells. A uniform $r$-subset of the available cells fails for some term with probability at most $S(18/91)^r<1$ for large $n$. Fix a successful subset.

The full nonzero difference is a sum of the smaller differences over all settings of the discarded difference cells. Fix those settings to give a nonzero smaller difference. This includes the cells removed because they meet $F$. We have specified $2^r$ corners on $U(K)$ where the sum of the values of $P_K$ is one. The background choice matters. Keeping an arbitrary original corner for the discarded cells would not suffice.

### 4.2. Realizing the corners in one experiment

Draw the other cells, outside $U(K)$, **once for all corners**, conditional on $Y_F=y^*_F$. The conditioning event is identical at all corners since the varying cells avoid $F$. It has probability $60^{-|F|}$ by (5) and conditional independence. For any one corner the joint event fixing its states on $U(K)$ and these row values has probability at least $B^{-9gL}60^{-u}$. By (6), the probability of seeing $P=1$ at any of the corners is less than $1/4$.

For any term with more than $u$ rows outside $K\cup F$, take $u$ of those rows. Jointly with $F$ they have independent uniform values at each fixed corner before conditioning on $Y_F$. Indeed $|K|+|F|+u\le R_0$. After conditioning, the chosen $u$ values remain independent uniform. Thus the probability that any such term is one anywhere on the corners is at most
$$
                       S\,2^r\exp(-u/60)<1/4.                    \tag{10}
$$
The choices of $u$ and $r$ and the bound on $\ln(32(S+1))$ give both strict estimates. Choose a realization avoiding both events.

Compare the two mixed differences on this same set of cells.

- If $|J_j\cap K|>u$, its two evaluations agree at every corner. When the term has at least $p$ outside rows, the rejection condition kills it on both inputs. Otherwise (3) places every outside row of this term in $F$.
- If $|J_j\cap K|\le u$, the anchored term misses a selected cell by (9). When $|A_j|\le u$ the actual term misses that cell too. When $|A_j|>u$ the actual term is zero at all corners by (10).
- The raw polynomial $P_0$ contributes zero to each difference, since $9\deg P_0<r$.

We conclude that the sum of the actual outputs is one, while every actual output is zero. This proves (8).

## 5. From local degree to a common polynomial

We now choose $y^*$ to satisfy one more condition. For an input $y$, its mixtures with $y^*$ are all arrays choosing either endpoint independently at every row name. If a test of a conjunction rejects **both** letters at its row, that conjunction is zero on every mixture.

For each term with $|J_j|>L$ select $L$ of its rows. Under either pin, the selected products are independent uniform by (5) with empty closure. For an independent uniform $y^*$ the pairs of letters on those rows are independent, with probability at least $1/3600$ per row of simultaneous rejection. Thus the expected sum over the two pin laws of the probabilities of some long term having no common rejection is at most $2S\exp(-L/3600)$. Markov's inequality and (7) allow one fixed $y^*$ satisfying the rejection condition for which that sum is at most
$$
                               4S\exp(-L/3600).                  \tag{11}
$$
The averaging precedes conditioning on the rejection condition.

Expand $P$ in the tensor basis anchored at $y^*$. At row $E$ the basis is 1 and the indicators for letters other than $y_E^*$. Changing this basis preserves row degree. Let $Q$ be its truncation to degrees strictly below $d$.

For any $y$ outside the exceptional event of (11), restrict to all mixtures with $y^*$. Every term of width above $L$ vanishes there. Thus any nonzero coefficient on this Boolean cube of degree at least $d$ would have to be supported inside some $J_j$ of size at most $L$, since $\deg P_0<d$. Its support is contained in $K=C(J_j)$. But on the mixture cube its coefficient is the corresponding anchored coefficient of $P$, using the letters of $y$ at the changed rows. That coefficient survives unchanged in the restriction $P_K$, contradicting (8). Rows where the two endpoints agree give no switch. Hence $P(y)=Q(y)$, proving
$$
                   \nu_e(P\ne Q)+\nu_h(P\ne Q)
                            \le 4S\exp(-L/3600).                 \tag{12}
$$

The common rejection is essential. On two binary coordinates the indicator of $(0,0)$ vanishes at $(0,1)$ and $(1,0)$ but is one on a mixture. Endpoint vanishing alone would not justify comparing coefficients.

### Forcing $Q$ to be zero

If $Q$ is nonzero on $X$, it is nonzero under the negative pin by Lemma 3 or the constant case. The lemma only bounds the size of each support. The selected family and its unselected rows lie in a single closure of size at most $gd$.

As a function of independent free cells, $Q$ has degree at most $9d$. In the tensor basis on cells, choose a nonzero monomial of maximum degree and fix all other cells arbitrarily. Its coefficient persists. At least one setting of the remaining cells gives value one, so $\nu_h(Q=1)\ge B^{-9d}$. This contradicts (6) and (12) for sufficiently large $n$, since $2^{24}/3600>9\ln B+1$ and $\ln(32(S+1))\le u/1000$. Thus $Q=0$ on $X$, and (12) proves (2). The proof works with any two fixed pin letters.

## 6. Adaptive reads and the obstruction for more general sharing

### 6.1. Adaptive choice of the decoder

One can first read $q=o(d)$ whole raw rows adaptively. At each leaf allow a separate output satisfying the laminar assumptions of Theorem 1, with uniform budgets across the leaves. The trees, tests and coefficients may depend on the entire transcript. If the procedure is sound on negatives, its positive acceptance probability is still $\exp(-\Omega(d))$.

Indeed, the indicator of reaching a fixed leaf is one conjunction of equalities on a set $D$ of at most $q$ names. Inconsistent paths can be discarded. Multiply the leaf output by this indicator. The raw summand has degree at most $\deg P_0+q=o(d)$. Every surviving conjunction now has support $J_j\cup D$, after intersecting overlapping tests. For any required $K$, include $D\setminus K$ in $F$. When $|(J_j\cup D)\cap K|>u$ we have $|J_j\cap K|>u-q$. Use the construction of §2 on the original trees with that lower threshold. The total number of recorded names is at most
$$
          q+bp\lfloor gL/(u-q+1)\rfloor=o(d),
$$
where $b$ bounds the number of families at a leaf. The recorded names satisfy (3) for the enlarged supports. Theorem 2 applies separately to the accepting event of each path, which is sound on its own. There are at most $60^q=\exp(o(d))$ paths. Sum their probabilities. The same calculation works for negative error at most $\exp(-Cd)$ for the full procedure since the errors on any one path form a subset.

### 6.2. A necessary pattern of overlaps

In particular the complete shared tree of [the occurrence bound, §6](conjunction-volume.md) cannot produce an exact XOR decoder, even together with the other trees and raw polynomial allowed by Theorem 1. Its nodes can now touch the pivot. This conclusion uses the true pin and simultaneous variation of the products, without a gate count for the expanded trees.

For a polynomial list and $\deg P_0=o(d)$, exactness forces a set $K$ for which (3) fails. The supports meeting $K$ in more than $u$ rows and extending outside it must include more than $\lfloor u/p\rfloor$ pairwise incomparable members. Indeed if they could be partitioned into at most $\lfloor u/p\rfloor$ chains, recording $p$ outside names per chain would suffice. For completeness, on the distinct supports put an edge from the left copy of each set to the right copy of each strict superset. A maximum matching of size $m'$ on $N$ sets gives $N-m'$ chains by following the matched edges. From unmatched left vertices follow unmatched edges forward and matched edges backward. No reached right vertex is unmatched, since flipping a path would enlarge the matching. Thus there are $N-m'$ more reached left than reached right vertices. Every neighbor of a reached left vertex is reached on the right, including its mate if any. Sets reached on the left but unreached on the right therefore form an antichain of size at least $N-m'$.

Many incomparable extensions can be cheap. Take a conjunction $M$ on a common set of rows, and distinct outside names $E_1,\ldots,E_s$. For any proper unary tests $b_j$ the sum
$$
                     \sum_{j=1}^s M\, b_j(Y_{E_j})
                     =M\left(\sum_{j=1}^s b_j(Y_{E_j})\right)
$$
uses only one further product after forming $M$ when XOR is free. On a $K$ containing the core and none of these outside rows, (3) would require every outside row if the core has more than $u$ names. Even the product of a core and an affine form can therefore escape this sufficient condition. Failure of (3) gives no decoder.

The theorem concerns a final XOR and a raw low-degree summand. A general quadratic readout of the node values introduces new supports after multiplication. The test applies if those supports satisfy (3). There is no proof here that arbitrary acyclic traces have such a representation. The unrestricted polynomial circuit bound and the separation of P from NP remain open.

## 7. A common list for predictors allowed to abstain

The [common-list problem, §2](prediction-lists.md) measures improvement on all positions, with each predictor chosen after seeing the list. Here is a consequence of (2) for the eligible promise. It uses a further restriction on the predictors.

Use the size and output conventions of that note. Take a polynomial circuit budget $R\ge n^3$ and $s=\lceil C_0 n^{6/7}\rceil$ with fixed $C_0>0$. For position $i$ write $f_i=[z_i=e]-1/60$. A predictor $w$ may output zero, meaning abstention. Require
$$
          w>0\ \Longrightarrow\ z_i=e,\qquad
          w<0\ \Longrightarrow\ z_i\ne e                         \tag{13}
$$
on the entire eligible promise. Require each sign event to admit a representation from Theorem 1 or §6.1 on that promise, with uniform budgets. The size-$R$ circuit may choose the magnitude by any computation. The representations of the sign events are only needed for the probability bound.

**Corollary 4.** On the simultaneous host event for independent letters, there is a nonempty set $\mathcal L$ of distinct eligible words satisfying
$$
 |\mathcal L|=O\left(\frac ns\,\frac{R\log R}{d}\right),\qquad
 \sum_{i=1}^n\max_w\mathbb E_{\mathrm{Unif}(\mathcal L)}
          [2f_i w-w^2]\ \le\ s .                                  \tag{14}
$$

**Proof.** Let $\mu$ be the uniform law on eligible words. By (13) the positive sign event never occurs at pin $h$. By (2) it occurs with probability at most $\exp(-\Omega(d))$ conditional on pin $e$ under $\mu$. The negative sign event never occurs at pin $e$. Apply (2) with the roles of the pin letters exchanged for each of the 59 alternatives. The representations can be chosen separately for every predictor. Thus $\mu[w\ne0]\le\exp(-c_1d)$ for a uniform $c_1>0$.

Draw $m=\lceil K_1(n/s)R\ln R/d\rceil$ independent samples from $\mu$ and set $k=\lfloor ms/n\rfloor+1$. For fixed $i,w$, the probability of at least $k$ nonzero answers is at most
$$
        \binom mk \exp(-c_1dk)
        \le \exp(-c_1dk/2)
$$
eventually, since $\ln(\mathrm e m/k)=O(\log n)=o(d)$. There are at most $n\exp(O(R\ln R))$ choices of index and circuit, by specifying the gate types, two sources per gate and the fixed-point output wires. The circuit itself determines the answers. There is no need to count the sign representations. Choose $K_1$ sufficiently large. A union bound gives simultaneous success with probability tending to one. The samples are distinct with high probability since $m$ is polynomial and eligibility has probability tending to one among $60^n$ words.

Each summand in the expectation is at most $f_i^2\le1$ by completing the square and is zero on abstention. So every predictor at each position has empirical gain at most $(k-1)/m\le s/n$. This proves (14).

The saving of a factor $d$ uses (13) across the entire promise, including words outside the list. A predictor that memorizes just the list can make erroneous guesses elsewhere. The unrestricted gain in the common-list theorem allows such predictors. Neither its matching size bound nor the open existence question for unrestricted circuits is changed here.

## 8. Finite checks

Run `python3 -B checks/check_shared_conjunctions.py` from this directory. The [checks](checks/check_shared_conjunctions.py) use the local permutation operations and alphabet from [parity repair](checks/check_parity_repair.py) and [indicator support](checks/check_indicator_support.py).

| Component | Check |
| --- | --- |
| Quantitative differences | All 65,535 nonempty families of supports on a four-row example with seven distinct closures |
| Overlapping trees | 3,416 chains and 9,696 incidences with the selected sets, including unbalanced chains |
| Conditional rows | 32,400 ordered product pairs and 16 corners with one common conditioning event |
| Smaller differences | 5,106 selections, including 2,602 where fixing all discarded coordinates at zero would fail |
| Mixtures | 38,880 ternary pairs, of which 5,550 have common rejections for all long terms, and the two-coordinate failure of the endpoint test |
| Sharing control | 24 incomparable extensions and 50 core and parity cases |

These checks concern finite identities. Independent review is needed for the uniform host estimate, the common conditioning experiment in §4 and the anchored truncation in §5. No Lean certificate for this argument is claimed.
