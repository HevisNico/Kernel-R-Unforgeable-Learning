# Kernel R · Public recovery and pivot survival

*Research note for independent review · 12 December 2026*

## 1. Research summary

**Two questions from Kernel R.** Can the clauses identify a prefix that can be discarded safely? Can a quadratic detector for the true pivot be created at one product gate? The first question asks for an algorithm. The second asks for an obstruction. The distinction matters when combining information from different fields.

### Part I. Choosing a prefix from clauses

The program takes a width-three CNF, with just the four selector variables identified. In the paired adder encoding of [C] it reconstructs the integer equations after arbitrary signed renaming of all hidden variables. It needs no prime bound, variable order among hidden bits or graph. The proof in Sections 2–3 also covers trees.

A separate procedure recovers the masked example of [C, §5]. Sections 4–5 give two progressively harder tests. In all four cases the program produces a two-product trace of rank 14 and a dependence supporting deletion of index zero.

| Example | Clauses | Index | Decisive operation |
| :--- | ---: | ---: | :--- |
| Original guard | 5,272 | 15 | Exact projection on nine variables |
| Linear incidence | 31,312 | 15 | One-variable boundary |
| One biconnected block | 55,936 | 15 | Two-variable boundary |
| Signed six-dimensional cube | 290,136 | 9 | Two independent integer lifts |

For every fixed local test size, Section 6 gives a linear-size transformation of arbitrary 3-CNF on which all the implemented rules can be inconclusive. The constants in the transformation depend on the test size. No general SAT algorithm follows.

### Part II. Loss at the true pivot

Sections 7–14 propose an extension of the batch theorem of [B]. A signed integer correction on seven positions permits a tree of overlapping constraints. Charging only the rows active in that tree removes the earlier cutoff at components of three rows. Under the tradeoffs in Section 7, a single covered summand can use $n^\beta$ rows for any fixed $\beta<1$ arbitrarily close to one.

Sections 15–18 give consequences for integer moments and paired executions. One estimate uses the original fixed switch of [P]. The larger batch budget uses a different coupling. Section 19 records verification and remaining questions.

> **Status.** The finite outputs are reproducible. The asymptotic arguments are proposed proofs for independent checking. The unrestricted safe-deletion problem, the unrestricted trace bound and P versus NP remain open.

**Relation to [PR #63](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/63).** Part I uses the earlier version of [C] listed in the [source map](checks/recovery/README.md). Later work in that PR also recovers the signed cube and the original guard. Here the one- and two-variable boundary tests in §5 give additional examples. Part II studies the nine-letter pivot of PR #61. Its probability estimates do not assume that the algorithm in Part I works on arbitrary inputs.

## 2. Recovering equations after signed renaming

Let $J=j_0+2j_1+4j_2+8j_3$ with $j_0,\ldots,j_3$ numbered 1 through 4. A live index occurs in a satisfying assignment. The output set $S$ must contain all live indices. Every index outside $S$ is safe to remove. A surviving index can still be infeasible.

### Proposition 1. Recognizing the paired adder encoding

Use the exact `paired_cnf` construction of [C] on a connected simple graph with $m$ vertices, distinct odd primes $P,Q>m+15$, total charges congruent to $a$ and $b$, and $0\le b\le b+15\le m$, $a=b+j_*$, $0\le j_*\le15$. All orders of clauses and literals, and all signed permutations of variables above 4, are allowed. The flow procedure recovers the unordered moduli and the selector equation $J=j_*$ in polynomial time.

At vertex $v$ of layer $p$, the encoder uses a separate integer equation

$$
  \sum_{\mathrm{out}} Y_f+c_v+[p=Q][v=o]J+p L_v
      =\sum_{\mathrm{in}}Y_f+x_v+p R_v .
$$

The two layers share the bits $x_v$. An edge word occurs at both its endpoints in one layer. Each quotient word is local and is multiplied by summing shifted copies. Full precision is retained through addition and comparison.

### Reading the tables

Group clauses by their exact variable set and enumerate each local truth table. A signed literal represents $z$ or $1-z$. The complete half-adder tables share the two operand names. In the AND table, the output is the unique variable whose minority value occurs once in the four points. Orient its literal $c$ to be true there. Orient the operands $u,v$ to be true at that point. On the XOR scope orient the remaining literal $s$ to give $u\oplus v$. Check both tables pointwise. This certifies the integer row

$$
                         u+v-s-2c=0.
$$

A three-point table on two such carries and a fresh output certifies $c_1+c_2=c_3$ after a similar sign check. The padded equality table has four balanced points with exactly one equal or opposite pair. A parity table has no such pair. Record the signed equality and ignore its padding bit. A unit clause gives an exact constant.

Every adder output is fresh. Each operand pair is used once for the two tables. Neither operand is subsequently paired with its own sum. Indeed the operand has been consumed in that adder. Even shared source bits are reused only at different vertices with disjoint fresh outputs. The two sides of the final comparisons contain produced bits throughout, since each side adds at least two nonempty words. Equalities of unproduced bits join quotient copies. These facts give the required unique matches in this encoder.

## 3. Two cancellations and a range test

### First cancellation. From adders to vertices

Make a node for each certified row, including a sink equality or pin on a produced bit. A produced bit occurs in its defining equation and in one use or sink. For coefficients $a_i,a_j$ of that bit propagate rational row weights by

$$
                           \lambda_j=-\lambda_i a_i/a_j .
$$

Check consistency, then clear denominators in each connected component. Every designated column cancels. In general failure of any check gives no inference from this method.

Within an addition, successive positions connect through the carry. The two half adders in a full adder are joined by the intermediate sum and the carry equation. Two nonempty words start together at the low bit, and thereafter the carry continues to the end. Shifted words have explicit zero padding. Each sum feeds the next addition or the terminal comparison. The comparisons join the two sides. Hence a component is exactly one vertex in one layer.

The binary place weights, with opposite signs on opposite sides, solve all propagation equations, orienting sink equations as needed. They include a weight of absolute value 1 at the low bit. Connectedness gives uniqueness up to scale. Starting with weight 1 at any node and clearing the least common denominator therefore recovers these primitive weights up to sign.

### Second cancellation. From vertices to layers

Expand signed literals with constants, substitute pinned sources and identify signed quotient copies. Among nonselector columns those occurring at just one vertex are exactly the quotient bits. Their absolute coefficients are $p2^i$, including $p$. Their gcd recovers $p$. Each shared bit occurs at two vertices in different layers. Each edge bit occurs at two vertices of the same layer.

Group vertices by gcd. Within a group propagate weights again on the columns occurring twice. Connectivity gives a common orientation up to sign, cancelling all edge bits. Quotients vanish modulo the recovered gcd. Center all coefficients, including the constant. For a row $c+\sum a_i z_i$ the range lies in

$$
                 [c+\sum_i\min(a_i,0),\ c+\sum_i\max(a_i,0)] .
$$

Its width is at most $m+15<p$. Require exactly one multiple of $p$ in this interval and equate the expression to that multiple. Only now align the signs of the two shared vectors and subtract. Complementing a bit contributes matching offsets in the two lifts. In original coordinates the equations are $X=a$ and $X-J=b$, for $X=\sum x_v$. This gives $J=j_*$.

A word of weight $a$ extends by solving each network on a spanning tree from leaves to root. Canonical residues require quotient magnitude at most $\deg(v)+3$, which fits the encoder. On arbitrary inputs the checked row operations still yield only necessary equations. Rational propagation has polynomial bit cost since a simple path uses at most the number of nodes in factors, and clearing all denominators adds at most their bit lengths.

## 4. Removing the 5,272-clause wrapper

### Exact projection on small connected sets

Join clauses sharing at least two variables. On each component with at most $\max(9,\lfloor\log_2(N+1)\rfloor)$ variables for $N$ initial clauses, enumerate every satisfying assignment. If none exists the formula is inconsistent. Learn a literal only when it holds on every point of the component. Substitute the literals, retaining all selector assignments they require, and repeat as needed.

In `wrap` from [C] every guard is connected under this adjacency. This is a finite property of the 54 listed clauses. A linking clause shares only one variable with a given guard, and no other link shares a pair with it. Each guard has just the all-ones assignment before renaming. Thus its entire truth table can be projected locally even though the original single-literal probe fails.

Once the guards are fixed, the redundant clauses become true. For each original clause the connector has the form

$$
  (\neg t_1\vee\neg t_2\vee\neg t_3)\ \wedge\
                  \bigwedge_{r=1}^3(\ell_r\vee t_r).
$$

Check that each $t_r$ is private to the displayed clauses and is outside the selector. The existential projection is exactly $\ell_1\vee\ell_2\vee\ell_3$. A true literal permits its arm to be false and the other arms to be true. If all three literals are false, all arms must be true. Signed renaming merely reorients the arms. This recovers the original clauses up to duplicates. The pair procedure alone suffices for the wrapper on any input of three-distinct-variable clauses.

### The example and its dependence

Let $\ell_k$ be the literal of selector bit $k$ true at a target $j_*$. Use all four choices of signs in $(\ell_k,\pm x_5,\pm x_6)$ for each $k$. The resulting 16 clauses fix exactly $J=j_*$. For $j_*=15$ the original tests of [C] keep every index. The new procedure fixes $96\cdot9$ guard bits, restores 16 clauses and fixes the four selectors. The tests repeat this for all targets, with and without signed renaming.

For the unique candidate let $a,b$ be its two satisfied low-bit literals. On the 16 selectors compute $g=ab$ and $h=g j_2$. In coordinates $a,b,j_2,j_3$ the quadratic readouts add $abj_2,abj_3,abj_2j_3$ to the 11 raw quadratics. They have rank 14 and expose the four points with $a=b=1$. The row sum over $a=0$ vanishes because on that three-cube the readouts have degree at most two. The candidate is outside this dependence. The program checks the rank, all exposed points and the dependence before reporting the deletion.

## 5. When pair intersections reveal nothing

### A linear triple system

Number the 63 nonzero six-bit vectors by their integer values. Use each triple $\{x,y,x\oplus y\}$ once. Every pair lies on exactly one triple. There are $63\cdot62/6=651$ clauses. For the lexicographic representatives $x<y<x\oplus y$ use the sign masks in `make_guard(0)`. Each mask has at least one positive literal. All ones satisfy the guard. Two exhaustive branching routines independently refute the restriction $x_1=0$. Only this one forced bit is needed.

Replace each original clause by the center in Section 4 with arms $(\ell_r,t_r,\neg h_r)$, using a fresh guard with forced output $h_r$ for each arm. The example now has $16(4+3\cdot651)=31{,}312$ clauses. Two distinct clauses share at most one variable. Pinning a variable leaves a matching of binary clauses from its incident triples. Neither that probe nor the pair procedure learns a literal.

In the primal graph, variables are adjacent if they appear in a common clause. Each guard is a complete graph attached to the rest only at its output. Compute the biconnected blocks. For a block with a single boundary variable, try both pins by exhaustive branching and unit propagation. Count selector variables as boundary variables. An exhausted unsatisfiable branch rules out the pin. An unfinished branch gives no conclusion. The test recovers all 48 required pins and then the original 16 clauses.

### Removing every articulation

Connect the 3,078 variables cyclically. For each consecutive pair use fresh variables on the other six positions of an eight-point structure, putting the pair at indices 0 and 4. With indices modulo eight impose the eight clauses

$$
                     (\neg v_i,\ v_{i+1},\ v_{i+3}).
$$

All internal bits set to one work at every port assignment. The six directed differences are distinct and exclude 4. The graph of this piece is a complete graph minus a perfect matching. The union around the cycle stays connected after any one vertex is deleted. This gives 55,936 clauses and a single biconnected block. The one-variable test now fails.

Take components induced by nonselector variables occurring at most three times. For each component with two boundary variables check all four assignments to the boundary in the incident clauses. Delete those clauses only upon finding an extension in all four cases. This removes all 3,078 pieces, then the previous argument applies. The implementation uses at most $N$ search nodes per branch test. All procedures have polynomial cost, including repeated passes since each successful pass deletes clauses or fixes variables.

### A reproducible failure of the combined solver

Replace each eight-point piece by three groups $A,B,C$ of five variables. Use ports $A_0,A_1$. For $i$ modulo five and $t=0,1,2,3$ take $(A_i,B_{i+t},C_{i+2t})$, negating only the first entry at $t=0$, only the second at $t=1$ and only the third at $t=2$. All internal ones still suffice. No pair repeats and every internal variable occurs four times. The 92,872-clause instance has a single biconnected block. It has unique live index 15, yet the combined procedure keeps all 16. The threshold three is explicit in the program.

## 6. High girth defeats every fixed scope size

**Proposition 2.** Fix $k\ge4$. There is a linear-size projection-preserving translation of arbitrary 3-CNF such that every set of at most $k$ clauses has full affine span on its variables over every field. The translated formula can have minimum occurrence four, both signs at each variable, and no articulation. All procedures in Sections 2–5 can then return all 16 candidates even for a unique live selector.

### Making the incidence graph locally a forest

Begin with an unsatisfiable 3-CNF whose clause-variable incidence graph has girth greater than $2k+4$. For existence sample $20s$ independent uniform triples of distinct variables on $s$ names. For fixed length $2j$ the expected number of cycles is $O_j(1)$ by choosing $j$ names and $j$ clauses and requiring $j$ specified pairs. Delete one clause per short cycle in a realization losing fewer than $s$ clauses. Random signs give expected solution count at most $2^s(7/8)^{19s}<1$. In a minimal unsatisfiable subformula remove one clause. The remainder is satisfiable and forces every literal of that clause false. Use one complemented literal as a true output.

Use fresh copies of this guard on every binary implication of the connector from Section 4. Subdivide each implication $\neg t_r\Rightarrow\ell_r$ into a chain of $k+1$ implications on fresh intermediate bits. Pad each link by its own negated true output. The projection is exact. Guards meet the rest at one variable. Any cycle outside the guards traverses a whole chain. Short clauses can first be padded to three distinct names by taking both signs of fresh variables. Drop tautologies and reserve missing selectors.

### A redundant ring with minimum occurrence four

Use the cyclic construction of Section 5 with a different piece. Start with the incidence graph $K_{3,D_0}$, three variable nodes and any fixed $D_0\ge4$ clause nodes. Replace every vertex $v$ by $(v,a)$ for binary vectors indexed by the current edges. An edge $f=uv$ joins $(u,a)$ to $(v,a+e_f)$ for each $a$. Keep a connected component and iterate. Girth strictly increases since a shortest projected nonbacktracking cycle of the old girth would be simple and have nonzero displacement. Stop above $8k+20$.

Each part remains transitive. Lift any old automorphism by permuting edge coordinates and translating the vector to match chosen vertices. The lift then preserves their component. There is no cut vertex. A leaf biconnected block would contain noncut vertices in both parts by minimum degree, contradicting transitivity if either part had a cut vertex. Pick two variable ports more than $2k+4$ edges apart on a shortest cycle. Give each variable one negative occurrence at distinct clauses by lifting an injection from the base. Each clause retains an internal positive literal. The piece therefore extends all port assignments.

A cycle mixing pieces traverses a port-to-port path. The primal graph stays connected after one deletion. The constants, however large, are fixed for $k$. Any $k$ clauses form an incidence forest. Peel a clause with two fresh leaves. Each assignment satisfying the rest has at least three extensions on the leaf pair. These affinely span the plane over every field, so both coefficients in an affine identity vanish. Induct. This also covers any $k$-variable scope, since an incidence cycle there would use at most $k$ variables.

No pair repeats, a pin gives disjoint binary constraints, and no variable admits the bounded elimination of [C]. There is no low-occurrence piece or one-variable attachment. Individual triple tables have seven points. The flow recognizer fails and the projection tests stall. This is a limitation of these rules even with exact local affine information. ∎

## 7. A transfer statement with variable budgets

Let $G=A_5$, $60\mid n$. Each of $100n^2$ independent public rows samples nine distinct positions in $[n]$ uniformly in order. It reports the ordered product along that row of $z\in G^n$. The formal cube $X=G^{100n^2}$ includes arrays with no preimage. The true bit is $[z_i=e]$ for a fixed position $i$. Partition the hidden positions in advance into cells of 60. Fix a permutation of the letters in the pivot cell with $z_i=u$, then choose independent uniform permutations in the other cells. Denote the public law by $\nu_u$. Every word is balanced.

### Proposed Theorem 3

Fix $3/4\le\beta<1$, $0<\sigma\le1-\alpha$, and

$$
  0<\alpha<\pi<\gamma<\xi<\min(.495,\,2-2\beta),
       \qquad \pi<w_0<\xi .                                      \tag{1}
$$

Put $q=\lfloor\kappa n^\alpha\rfloor$, $p=\lfloor n^\pi\rfloor$, $D=\lfloor n^\gamma\rfloor$, $w=\lfloor n^{w_0}\rfloor$, $d=\lfloor n^\xi\rfloor$ and $R=\lfloor n^{.495}\rfloor$. Use sufficiently small absolute $\kappa>0$. Before the host is drawn, fix a partition of the row names into batches of size at most $n^\sigma$ and a nonempty family $\mathcal{S}$ of at most $n^p$ sets of at most $K_0 n^\beta$ names each, with fixed $K_0\ge1$.

With probability $1-o(1)$ over the host, the following holds simultaneously over all fields, pins and procedures. A deterministic procedure queries at most $q$ batches and $p$ individual rows adaptively per path. Each leaf is a finite sum of arbitrary field-valued functions, each on one member of $\mathcal{S}$ and up to $K_0D$ further rows. The terms and extra names can depend on the host. If its output vanishes on the support of $\nu_u$, it vanishes on $X$.

| $\sigma$ | $\alpha$ | $\pi$ | $\gamma$ | $w_0$ | $\xi$ | $\beta$ | Batches per term |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| .730 | .270 | .460 | .490 | .470 | .491 | .753 | $n^{.023}$ |
| .730 | .270 | .271 | .273 | .272 | .275 | .860 | $n^{.130}$ |
| .730 | .170 | .180 | .185 | .185 | .190 | .900 | $n^{.170}$ |
| .990 | .010 | .012 | .014 | .013 | .016 | .990 | $1$ |

For the last column take all unions of up to $n^{\beta-\sigma}$ batches. Their count fits because $0\le\beta-\sigma<\pi$. For any fixed $\beta$ in the stated interval, put $\sigma=\beta$ and take $(\alpha,\pi,\gamma,w_0,\xi)=(1,1.2,1.4,1.3,1.6)(1-\beta)$. These are asymptotic tradeoffs. The sets are declared before seeing the host. Arbitrary host-selected sets of this size are outside the statement.

> **Comparison with [B].** With the original $n^{.73}$-row batches and $n^{.49}$ extra rows, the first profile increases the per-term batch exponent from $.01$ to $.023$. Reaching $.13$ in the second profile uses fewer individual queries and fewer extra rows. The last profile changes the batch size itself.

## 8. Three observations on seven adjustable blocks

Each of nine positions in a row reads a letter from a separate block. The finite states of each block map onto $G$. Choose seven blocks to adjust. For each target $y$ and starting state we construct a signed integer combination of states of product $y$ preserving the value of every function of at most three adjusted blocks, conditional on the other two. If the starting state is feasible use its point mass.

### Two coprime masses

For $r=2,3$ every element of $A_5$ is a product of two elements of order dividing $r$. For $r=2$ reverse a 5-cycle with an even reflection, or a 3-cycle by interchanging two of its letters and the two unused letters. If $s$ reverses $g$, then $s(sg)=g$ and both factors square to the identity. Double transpositions need only one factor. For $r=3$, $(123)(345)=(12345)$ and $(132)(134)=(12)(34)$, with right-to-left composition. Relabel and allow the identity. This also works coordinatewise on $G^2$.

Let $P=g_1\cdots g_9$ and take $h^r=e$. Sum over $t\in(\mathbb Z/r)^7$ with $\sum t_j=1$. At an adjustable position insert a right factor using its original suffix $s_j$,

$$
   g'_j=g_j s_j h^{t_j}s_j^{-1},\qquad s_j=g_{j+1}\cdots g_9 .
$$

Here the seven entries of $t$ are indexed by the chosen positions. Moving all insertions to the right gives $Ph$. Use a fixed state realizing each new letter and keep the original state when unchanged. Weight this choice by

$$
   W_r(t)=\sum_{A\subseteq[7],\ |A|\le3}
                       \prod_{j\in A}(r[t_j=0]-1).
$$

On a triple $T$, the marginal is $r^6[t_T=0]$. Indeed any six coordinates are independent uniform on the slice. At fixed $t_T$ every summand meeting the complement has conditional mean zero. The remaining terms sum to $r^3[t_T=0]$, and each triple has $r^3$ completions. Each changed block depends on its own exponent alone for fixed initial state. The identity therefore holds on full block states.

Factor $P^{-1}y$ into two such corrections, recomputing suffixes between the steps. By conditioning on the first step, every three-block observable is restored with mass $r^{12}$. Combine these two signed measures using

$$
                       -168281\cdot2^{12}+1297\cdot3^{12}=1 .
$$

This defines a linear extension from functions on the prescribed fiber to functions on the original state space, valid over the integers and after reduction in every field. It preserves evaluations on the fiber. Its coefficients need not be positive.

### Why the fourth contact matters

On six adjustable positions of product $e$, the function $[g_1g_2g_3=e]-[g_4g_5g_6=e]$ vanishes and has degree three, yet it is nonzero on the full product. On seven positions the split into three and four gives the same obstruction in degree four. Thus the local three-block guarantee at seven is sharp in both parameters.

## 9. After the adaptive queries

We use [B] with $q\log n=o(p)$, $p\log n=o(w)$ and $D+w=o(d)$.

### Expansion in the original cells

For a row set $J$, let $U_0(J)$ be the cells visited outside the pivot cell. A defect is a slot in the excluded background or in a block already visited. There are $9|J|-|U_0(J)|$ defects. At each slot among $9v$, the conditional probability of a defect is at most $Cv/n$, including sampling without replacement inside each row. For $v\le R$, the probability that any set of $v$ rows has $|U_0(J)|\le 6.01v$ is at most

$$
 \binom{100n^2}{v}2^{9v}(Cv/n)^{2.99v}
 \le (C n^{-.99} v^{1.99})^v .
$$

The sum tends to zero since $-.99+1.99(.495)<0$. Let $H$ be a union of up to $q$ batches. There are at most $n^{3(q+1)}$ choices of $H$. Since $|H|\le\kappa n$, for $v\ge R/2$ inside $H$, the bound with $2.5v$ defects is $(C\kappa(v/n)^{1.5})^v\le 4^{-v}$. Thus strict expansion by $6.01$ also holds on every subfamily of $H$ augmented by at most $R/100$ arbitrary rows, by a union bound since $q\log n=o(R)$. Above $R$, at least $99\%$ of its rows belong to $H$.

### Available blocks

Merge cells in each component of $H$, joining rows meeting a common cell. Set aside the pivot component and all components with at least $\lceil\ln n\rceil$ rows. With high probability the latter contain fewer than $p$ rows simultaneously for all $H$. If they total $m\ge p$ rows, they admit a spanning forest with at most $m/\lceil\ln n\rceil$ roots. Exposing parents before children gives the bound
$\binom{\lfloor 2\kappa n\rfloor}{m}(m+1)^m(C/n)^{m-m/\lceil\ln n\rceil}\le(C'\kappa)^m$.
Summing absorbs the choices of $H$ for small enough $\kappa$.

The background has $O(p)$ cells and the other blocks have $O(\ln n)$ cells each. Write $\bar U$ for incidence in these blocks. For $p\le v\le R$ outside $H$, condition on $H$ alone and replace $Cv/n$ by $Cv\ln n/n$ in the first estimate. The bound is at most $n^{-.004v}$ for large $n$. We get $|\bar U(J)|>6.01|J|$ simultaneously.

For the set $P_0$ of up to $p$ individual queries outside $H$, maximize
$6.005|J|-|\bar U(J)\setminus\bar U(P_0)|$ outside $H$ for $|J|\le R$, breaking ties in favor of larger sets. Comparing to zero gives $|Z|\le1800p$ for a maximizer $Z$. There is room to add every missing row of $P_0$ at positive gain, so $P_0\subseteq Z$. Move its incident blocks to the background and set $C_0=H\cup Z$. By adjoining $J$ to $Z$, the remaining incidence $U$ satisfies

$$
 |U(J)|>6.005|J| \qquad(0<|J|\le R/2,\ J\cap C_0=\varnothing). \tag{2}
$$

### The conditional product space

For fixed names $H,Z$ and a fixed host satisfying the expansion event, the products on $C_0$ are independent uniform at each pivot value before conditioning on any adaptive answers. In every subfamily of $v$ rows, more than $3v$ nonpivot cells occur just once, since their number is at least $2|U_0(J)|-9v$. Peel a row with a private cell and iterate. Its product is uniform conditional on all other cells.

Fix $c=Y_{C_0}$ and any compatible background. The free blocks have independent states, uniform on permutations satisfying their internal constraints from $H$. Each position of a free block can take every letter. Prescribe its cell, peel rows at private cells avoiding that cell, then solve in reverse order. The rows of $Z$ are entirely in the background.

Choose $Z$ from queried names by a fixed rule. For a fixed path, every compatible $c$ on its cylinder has unconditional probability $60^{-|C_0|}$ at every pin. Treat each compatible background separately.

## 10. Retaining components of any fixed size

Choose an integer $L\ge4$ with $1-L(1-\beta)<w_0$. This is a fixed constant for each choice of exponents. The key change from [S] is to keep entire acyclic components even if no row has seven globally private blocks.

### Counting connected rows

Condition only on $H$ with its block-size bounds. In $S\setminus H$, $S\in\mathcal{S}$, join rows meeting a common block of $\bar U$. For $2\le k\le L$ the number of rows belonging to components of size at least $k$ is at most

$$
  L_k=\left\lceil n^{\max(w_0,\,1-k(1-\beta))}(\ln n)^{3L}\right\rceil.       \tag{3}
$$

Indeed $m\ge L_k$ such rows have a spanning forest with $r\le m/k$ roots. A child exposed after its parent meets it with probability at most $C\ln n/n$. For given $m$ the failure bound is

$$
 \binom{\lfloor K_0n^\beta\rfloor}{m}
 \sum_{r\le m/k}\binom mr m^{m-r}(C\ln n/n)^{m-r}
 \le \left(\frac{C n^{\beta-1+1/k}\ln n}{m^{1/k}}\right)^m .
$$

Here $m\ln n/n=o(1)$ and the base is $O((\ln n)^{-2})$. Summation absorbs all $n^{O(p)}$ choices of $H,S$. The bound persists under deletion of rows. In particular $L_L=o(d)$.

### Removing cycles

Discard components of size at least $L$. Among smaller components discard those containing a row hitting the background or repeating a block. Before moving $Z$, the per-row probability of either fault is at most $Cp\ln n/n$. The chance of at least $w$ such rows is at most $(C n^\beta p\ln n/(wn))^w$, enough for all choices.

Consider the bipartite graph of the remaining rows and the blocks they use, with nine edges per row. A connected cyclic component of $j<L$ rows uses at most $8j$ blocks, because its edge count is at least its vertex count. Fixed $j$ names then require at least $j$ defects. The probability is at most $(C_L\ln n/n)^j$. If there are $w$ faulty components, choose $w$ disjoint sets of names. Summing over sizes costs at most

$$
 \left(\sum_{j=1}^{L-1}(C_L n^{\beta-1}\ln n)^j\right)^w .
$$

This again beats $n^{O(p)}$. Delete all such components. Moving $Z$ touches at most $9|Z|$ further components. These deletions cost $O_L(L_L+w+p)=o(d)$ rows outside $C_0$. Every subset of what remains has a forest as its incidence graph. A block shared by many rows is allowed and is a single node of this graph.

## 11. Expansion after a host-dependent choice

Take any $A\subseteq S\setminus C_0$, even after the host is known. Let $M_0$ be the retained rows in $A$. Merge all free blocks in each incidence component of $M_0$. Each merged block contains at most $9L$ old blocks. Write $\widetilde U$ for the resulting incidence.

### Comparison without revealing the tested rows

To test $T$ disjoint from $C_0\cup M_0$, fix the names of $H,Z,S,T$. Expose $H,Z,S\setminus T$ only. Enumerate all $Z$ of size at most $1800p$ without conditioning on the rule selecting $Z$. On $\bar U$, merge the components of $S\setminus(H\cup T)$. Put into the background those with at least $L$ rows, those meeting the old background, and those touching blocks of $Z$. Include the blocks of $Z$ themselves. This partition is coarser than every allowed merger disjoint from $T$. Dropping a merged component also gives an allowed refinement.

The background has $O_L((p+L_L+w)\ln n)$ original cells. Other blocks have $O_L(\ln n)$ cells each. Check these bounds using only the exposure so far. For $v=|T|\ge w$, the conditional probability of a defect at any slot in the comparison is at most $C_Lv(\ln n)^{3L+1}/n$. Every defect in the finer partition remains a defect. We never condition on the finer partition itself.

For $w\le v\le R/2$ failure of expansion by $6.005$ needs $2.995v$ defects. Including arbitrary choices of $T$, its probability at fixed $H,Z,S$ is bounded by

$$
  \left(C_L n^{-.995}v^{1.995}(\ln n)^{3(3L+1)}\right)^v
         \le n^{-.004v}
$$

eventually. Sum over $v$ and over $n^{O(p)}$ choices of exposed names.

### Repairing smaller sets

Outside $C_0\cup M_0$ maximize $6.005|J|-|\widetilde U(J)|$ for $|J|\le R/2$, breaking ties toward larger sets. The maximizer $J_*$ has fewer than $w$ rows. Undo every merge it touches and remove the corresponding rows from $M_0$, dropping at most $9Lw$ rows. Call the remainder $M$ and the new incidence $U'$. Then

$$
 |A\setminus M|=o(d),\qquad |U'(J)|>6.005|J|
   \quad(0<|J|\le R/4,\ J\cap(C_0\cup M)=\varnothing).                \tag{4}
$$

Indeed the portion in $J_*$ or reintroduced by the deletions lies on restored blocks and satisfies (2). All those blocks were inside $\widetilde U(J_*)$ before restoration. The other rows, if any, add strictly more than $6.005$ blocks per row on average outside $\widetilde U(J_*)$ by maximality and the tie-break. Their union with $J_*$ fits the cap.

## 12. One active row costs three repeated visits

Choose a root block in each incidence tree of $M$. A row has one parent block and eight child blocks. Choose seven of the children once and for all. For any prescribed products $y=Y_M$, start at arbitrary free block states and process the rows from the root down. Apply Section 8 to the seven chosen children of each row. This is a linear combination of changes of states. Later rows never change a parent. The final combination is supported on the prescribed fiber and equals the point mass at an initially feasible state. Call the resulting extension on functions $\mathcal T_y$.

For feasibility alone one may reroot the tree at any block and keep it fixed. Hence at prescribed $y$ each original position in any merged block can still take every letter. Choices are independent across merged blocks. The actual operator uses one fixed rooting for all tests.

### Counting the coordinates of $y$ that can enter

An outside support $T$ uses rows outside $C_0\cup M$. Initially mark the old free blocks visited by its slots. Work upward. If at least four of a row's eight children are marked, call the row active and mark its parent block. Let $b(T)$ count active rows. Activity is monotone in $T$.

To check the rule, evaluate the extension in reverse order, with all earlier states temporarily fixed. For an inactive row the observation depends on at most three adjusted children, so Section 8 restores the original observation. The identity is pointwise in every other block and every already introduced parameter. No new dependence is created. For an active row dependence on its own target, its parent and its children is possible. Only the parent could be altered by earlier operations. This proves by induction that an extended outside monomial at a fixed state uses only the $y$ coordinates active for $T$. It still ignores every merged block missed by $T$.

Within a component with $a>0$ active rows there must be $4a$ distinct marked child blocks in the count, since every nonroot block has just one parent row. At most $a-1$ can be supplied solely by propagation. Each such child block has a distinct witnessing active row immediately below it. An active row of least depth cannot be a witness for an active parent row. Consequently at least $3a+1$ distinct old blocks were touched directly by $T$. These give at least $3a$ defects after merging, with one first visit left over.

### The adjusted cutoff

Call $T$ low if $|T|-b(T)\le d$ and high otherwise. A term of total degree at most $t$ with high outside support has degree strictly below $t-d$ in $y$ after extension. Its direct factors use at most $t-|T|$ prescribed rows. For a low support we will control the activity of its entire closure. This split avoids a uniform absolute bound on the activity of the high part.

> **Sharpness of the charge.** Take a chain of $a$ rows. Each row except the last has three directly marked child blocks and one further child carrying the next row. The last has four directly marked children. All $a$ rows are active with exactly $3a+1$ initial marks. Counting four fresh direct visits for every active row would overcharge this chain.

## 13. Paying for a closure only once

All supports here are outside $C_0\cup M$. Call a support covered if it lies in some $S'\in\mathcal{S}$ plus at most $K_0 D$ other rows. A covered $T$ with $v=|T|\ge2d$ has fewer than $1.5v$ defects simultaneously with high probability. Use Section 11 with $T$ unexposed. Choosing the names costs at most $n^{O(p+D)}(C n^\beta/v)^v$, since the extra $O(D)$ arbitrary names can be chosen separately and $v=O(n^\beta)$. Slot patterns cost $2^{9v}$. The base-$n$ exponent per row with $1.5v$ defects is at most

$$
  \beta-1.5+\tfrac12\log_n v+o(1)\le-1.5(1-\beta)+o(1).
$$

Thus $b(T)<v/2$ by Section 12. Every covered low support has size less than $2d$.

For $|B|\le2d$ define $K(B)$ as the largest maximizer by inclusion of

$$
     6|I|-|U'(I)\setminus U'(B)|,\qquad
       I\cap(C_0\cup M)=\varnothing,\quad |I|\le R/4 .
$$

By (4) and comparison with zero, every maximizer has at most $3600d$ rows. It contains $B$, since any missing row could be added profitably. The score is supermodular and the union of two maximizers fits the cap. Fix $0<c_*<1$ so close to one that $\beta-\xi-(2-\beta-2\xi)c_*<0$, possible by (1). We claim simultaneously for every covered low $B$ that

$$
                              b(K(B))<c_*d.                      \tag{5}
$$

Put $J=K(B)\setminus B$, $x=|B|/d$, $\lambda=|J|/d$. Expose $B$ then $J$ as $T=B\cup J$ following Section 11. Comparison with $B$ gives at least $3|J|$ defects in $J$. The low cutoff gives $b(B)\ge (|B|-d)_+$, hence at least $3d(x-1)_+$ defects in $B$. Failure of (5) also forces at least $3c_*d$ defects in the union. These counts give

$$
                 3d\max\{c_*,\,\lambda+(x-1)_+\}
$$

distinct fine defects, each costing at most $n^{\xi-1+o(1)}$ in the comparison.

In each component of $M$ containing an active row for $T$, mark the first visit by $T$. It is distinct from every fine defect. For component size $k$, the visited cell belongs to blocks met by components of size at least $k$ in the already exposed $S\setminus(H\cup T)$. By (3) the cost is at most $n^{-k(1-\beta)+o(1)}$ when $1-k(1-\beta)>w_0$, using $|S|$ for $k=1$. Smaller lists at the floor of (3) can account for only $o(d)$ active rows. The sum of charged sizes is therefore at least $c_*d-o(d)$.

### Why the events can be multiplied

The choice of $M$ may use all the rows in $T$. To bound the probability, specify the slots designated as first visits and their size classes, and a disjoint list of slots designated as defects. The event that such a witness exists implies membership in lists computed before exposing $T$ at the marked slots, and a coarse defect at each designated defect slot. These latter tests depend only on earlier slots. Bounding probabilities for every such pattern therefore requires no conditioning on success of the original selection of $M$.

## 14. From contact counts to the leading coefficient

A marked first visit can be a coarse defect. Charge only the mark there. The slot patterns and types have $2^{O_L(d)}$ possibilities. Enumerating $H,Z,S,S'$ costs $n^{o(d)}$. Choosing $B$ and $J$ by binomial bounds costs $n^{d((\beta-\xi)x+(2-\xi)\lambda+o(1))}$, using $D=o(d)$ and boundedness of $-z\ln z$ on $[0,3600]$. The total base-$n$ exponent divided by $d$ is at most

$$
  (\beta-\xi)x+(2-\xi)\lambda-(1-\beta)c_*
      -3(1-\xi)\max\{c_*,\lambda+(x-1)_+\}+o(1).
$$

For $x<1$ increase it to one. For $x>1$ move the excess to $\lambda$, increasing the expression. At $x=1$ the slopes in $\lambda$ are $2-\xi$ and $2\xi-1$, giving the maximum at $\lambda=c_*$. The strict negative bound chosen in Section 13 proves (5) after summation.

### The diagonal tests

Use the tensor basis of 1 and all nonidentity indicators in each public row. Degree counts rows in a largest nonzero monomial. Fix $y$. Group the extended low outside monomials appearing in the formal expansion by closure $K$. Keep the column list independent of $y$. For $K=K(B)$ each nonempty disjoint set with admissible union adds strictly more than six blocks per row on average. A row meeting three blocks of $U'(K)$ belongs to $K$. Also $U'(B')\subseteq U'(K)$ implies $K(B')\subseteq K$. Indeed, adding $K(B')\setminus K$ to $K$ costs at most as many new blocks as adding it to the intersection in the score for $B'$, where the gain is nonnegative. All needed unions fit since $7200d+1<R/4$ eventually.

Take a nonzero combination in a class and start with its nonzero supports and $I=\varnothing$. While $K(I)\ne K$, form the union of kept supports outside $K(I)$. It is nonempty and lies in $K$. By relative expansion more than three times its size in new blocks occur once. Choose a row with three such private blocks, select them for mixed differences, add the row to $I$, and keep only supports containing it. The closure strictly increases and $I$ stays inside a kept support.

Every support hitting all selected blocks has closure containing $K$. Discarded terms miss a selected block. Prescribe the other kept rows to make the coefficient tensor on selected indicators nonzero, peeling at private blocks by (4) and solving backwards. Those rows avoid all selected blocks. At fixed $y$ each selected position can take every letter. On compatible states the extension gives the actual value. Triple differences therefore detect the coefficient, by the algebra in Section 15. This proves full diagonal rank. For the empty closure use ordinary evaluations.

## 15. One integer representation for every modulus

### Completing the proof of Theorem 3

Over any field $F$, let $I_G$ be the augmentation ideal of $F[G]$. Modulo $I_G^2$ the map $g\mapsto g-1$ is additive. A 3-cycle is conjugate to its inverse in $A_5$, so its image is killed by 2 and by 3. Since 3-cycles generate, $I_G=I_G^2=I_G^3$. Thus products of three letter differences span all 59 directions, also with interleaved constants absorbed by translation. This justifies the triple tests of Section 14 in every characteristic.

Use tests of the indicated form with all pairs and fixed states on the common unconstrained domain. More precisely, require the combinatorial condition that each support hitting all its difference blocks has closure containing the test index. The test list is then independent of $y$. For a column of class $K$ every entry depends only on coordinates active for $K$. Choose a left inverse of each diagonal submatrix by a fixed rule on that submatrix. Substitute from larger classes down. Each summand follows a chain of inclusions. All its factors use only coordinates active for the largest class of that chain. By (5) each recovered coefficient is therefore a sum of extended evaluations at fixed states times functions of fewer than $c_*d$ coordinates of $y$.

On a formal cylinder $Y_{C_0}=c$ suppose a nonzero leaf vanishes at every compatible state. Choose a maximum support $A_0$, $t=|A_0|$, and take $A=A_0\cap S$ for its cover. Section 11 gives $M\subseteq A_0$ with $|M|=t-o(d)$. The chosen outside monomial is low. Its formal coefficient has degree $|M|$ in $y$. The extended low part is the negative of the extended high part. If the high part is present, inversion bounds that degree strictly below $t-d+c_*d<|M|$. Otherwise full column rank suffices. This contradiction proves the claim on each cylinder, hence on every path. ∎

### Integer consequence

On one such cylinder take all distinct covered tensor basis columns on the unfixed rows, including 1. The matrix of their values on a nonidentity pin has full column rank over every prime field. Its maximal minors have gcd one. By the adjugate formula and a Bézout combination, its rows generate the entire integer lattice. Thus one signed integer combination of actual negative evaluations represents any formal point simultaneously for all these columns and all moduli.

For $h$ selected binary features in their integer span, choose $r$ rationally independent negative vectors, where $r$ is their rank. The absolute value of a nonzero $r$-minor bounds their lattice index in the full row lattice by $r^{r/2}$ by injective projection onto the chosen coordinates and the determinant bound. Adding a necessary generator at least halves the index. Hence at most $r+(r/2)\log_2 r$ negatives suffice for the fixed list when $r>0$.

## 16. A square-root bound up to a logarithm

Use the original setup of [P, §§1–4]. Each free cell switches the letters $e$ and a fixed 3-cycle $u$ by $\tau$. The two pivot-cell permutations are fixed arbitrarily. Put $\partial P=P(Y(z))+P(Y(z'))$ over $\mathbb{F}_2$. Let $\mathcal H_b$ be the span of functions on at most $b$ free cells per term. For the pre-gate wire space $V$, let $k$ be the dimension of its differences modulo $\mathcal H_b$, on the full product of free cells.

**Proposed Corollary 4.** With high probability, simultaneously for $1\le b\le n^{.49}$, a gate losing even one positive requires

$$
  100b(k+3)>D_*,\qquad R_*=\lfloor c_0\sqrt n\rfloor,\quad
  D_*=\lfloor R_* /(10\ln n)\rfloor                                   \tag{6}
$$

for a sufficiently small absolute $c_0>0$. This uses the finite two-channel rank calculation of [P, §2]. The same conclusion holds when rank is measured on a subset of mass greater than $1-(60!)^{-9D_*}$.

### Use the expansion estimate twice

Put $\varepsilon=1/\ln n$. For $v\le R_*$ the failure bound for expansion by $6+\varepsilon$ is $(C n^{-1+\varepsilon}v^{2-\varepsilon})^v$. Up to $n^{1/4}$ the base is $o(1)$ uniformly. Above it the base is at most $1/2$ for small $c_0$. Take this event together with the original $6.01$ expansion up to $R$ in Section 9.

For two single-channel polynomials $P,Q$ of maximum row degree $0<t\le D_*$, the degree in cells of $P(Y)+Q(Y')$ exceeds $\varepsilon t$. Here are the details of the argument of [P] with the new constants. Use the Section 13 closure in the original cells with cap $R_*$. Comparison with $B$ gives $\varepsilon |K(B)|<3|B|$ for nonempty closure, since at most $9|B|+6(|K|-|B|)$ cells are visited. The estimate follows directly from the scores even before $B\subseteq K$ is known. Two closures fit the cap. Choose a maximal occurring closure containing the closure of a size-$t$ term. The selection in Section 14 ends with $K(I)=K$. By [P] triple differences isolate either channel, so some difference on $3|I|>\varepsilon|K|\ge\varepsilon t$ cells is nonzero. Only the other rows in the selected channel need their products fixed. The same proof at expansion $6.01$ gives degree greater than $.01t$ for $t\le n^{.492}$.

Consequently cell degree at most $b$ first gives $t\le b\ln n\le n^{.492}$ eventually, then $t\le100b$. This second application saves a logarithm. Section 18 gives the gate induction for both budgets.

### The finite two-channel step

Write $W$ for the span of letter differences outside $\{e,u\}$ in $\mathbb{F}_2[G]$. The check in [P] and the independent script here find that $(v s w,v t w)$ span $I_G\oplus I_G$ for $v,w\in W$ and every $s\ne t$. For three variable slots, if either intervening constant differs across runs, apply this result to its two neighbors. Multiplication by the last differences still spans each channel since $W s W$ spans $I_G$ for every $s$. If both intervening constants $s,t$ agree across runs, the unchanged letters span the diagonal. Varying the middle position between $e$ and an unchanged letter makes the sum of the channels span $W(st+sut)W=I_G$ by the same rank calculation. This supplies both channels. Outer translations are invertible. This argument concerns sums of single-channel polynomials.

## 17. A deterministic switch with full letter pairs

There is a different involution $\rho$ of the $60!$ cell permutations. It exchanges two letters in every state, agrees with $\tau$ except on at most $4\cdot60^3$ states and allows every ordered letter pair at each position. To realize a request $(i,a,b)$ missing from $\tau$, choose a state $s$ with $s_i=a$. Let $r$ exchange $a,b$ if different, or exchange two letters outside $\{a,e,u\}$ otherwise. The four states $s,rs,\tau s,\tau rs$ are distinct. Choose them disjoint from all earlier groups, possible since $59!>16\cdot60^3$. Pair the first two and the last two, using $r$ and $\tau r\tau$. Elsewhere keep $\tau$. Both marginal laws are uniform. The rank on this modified coupling can differ from the rank for $\tau$.

Use $\rho$ on isolated free cells. After Section 9 one can instead sample the two states of each constrained free block independently conditional on its internal answers, as in [P, §6]. Fix both backgrounds compatibly. Every position permits all of $G^2$. Let $\mathcal A_{a,k_0}$ be the binary span of functions on at most $a$ batches and $k_0$ other rows per term. Use budgets (1), $0\le\beta-\sigma<\pi$ and $a=\lfloor n^{\beta-\sigma}\rfloor$.

**Proposed Corollary 5.** Fix a cylinder through the lost point and the same transcript values on the negative side. Use compatible backgrounds on the two sides, including the lost point’s background on the positive side. Let $k$ count pre-gate differences modulo $\mathcal H_b+\partial\mathcal A_{a_0,k_0}$, using paired free blocks and full support, $b\ge1$. A loss requires

$$
       (k+3)a_0>a\qquad\text{or}\qquad
       (k+3)\max(k_0,200b)>D.                                      \tag{7}
$$

Without a transcript $200b$ can be replaced by $100b$. For the second profile of Section 7, $a_0=1$, $k_0=0$ and fixed $b$, this requires $k> \lfloor n^{.13}\rfloor-3$ eventually.

### Reflection on the paired domain

Apply Sections 8–15 to the alphabet $G^2$. The group is perfect by the same argument. The proof after conditioning needs expansion and a surjective paired letter map at each free position. When two covered polynomials in the two channels sum to a function of paired block degree $b\le D$, their formal degrees are at most $200b$. Indeed for maximum degree $t>d$, a nonconstant top term survives in the pair alphabet using separate tensor bases. The extension sends the hidden degree-$b$ function to one of $y$-degree at most $b$, by the same marking rule applied to its original blocks. Inversion now bounds the target degree by $c_*d+\max(b,t-d)<|M|$. For $t\le d$ use the Section 16 difference argument with (2) and full pairs, isolating either channel directly. With no transcript use $6.01$ expansion.

### Why the change of switch must be explicit

The original switch permits only 60 ordered pairs at any given slot, compared with 3,600 here. Even a small exceptional set can change the rank of a space of functions evaluated on the full support. Equation (7) concerns the new paired test. Applying the same batch exponent to the original switch would require an additional argument.

If the transcript is empty, both runs still change exactly two letters per free cell. The two pivot permutations may put the same negative letter at the pivot. Thus the measured changes can arise even when both answers agree.

## 18. What a first loss would require

Work over $\mathbb{F}_2$. A trace starts with 1 and the public inputs. Each product gate appends $ab$ for affine combinations of earlier wires, with free XOR and reuse. A positive is lost when a quadratic readout vanishing on all negatives first detects it.

### Proof of (6) and (7)

Assume the asserted inequalities fail. For (6) use starting space $W_0$ of row degree at most $s=100b$. For (7) take $W_0=\mathcal A_{a_0,s}$ with $s=\max(k_0,200b)$, or the stated no-transcript improvement. Traverse actual products in order. Retain a wire if its change is independent modulo the indicated free directions, earlier retained changes and the raw changes. At most $k$ products are retained. Write $W_j$ for $W_0$ enlarged by those first $j$ retained products.

Every processed wire belongs formally to $W_j$, on the cylinder if applicable. To prove this by induction, a product of $\ell$ elements of $W_j$ expands into sums of products of at most $j+\ell$ initial factors. Eliminate the latest retained gate first. Boolean idempotence allows it to appear only once in each term. Replacing it by two earlier factors increases the count by one. The induction hypothesis supplies the earlier factors.

For a skipped wire $w$, add a combination $L$ of earlier retained and raw wires, and in (7) some $R_1\in\mathcal A_{a_0,k_0}$, to obtain $P=w+L+R_1$ with change of cell degree at most $b$. Here $R_1=0$ in (6). Already $P\in W_j^2$, hence it fits the reflection budget by the assumed failure. For (6) on a restricted set the discrepancy of the change and its degree-$b$ representative has free-cell degree at most $9D_*$. A nonzero discrepancy has mass at least $(60!)^{-9D_*}$ by fixing all cells off a maximum-support term. Thus it vanishes everywhere. Reflection gives $P\in W_0$. This proves the induction for skipped wires. Retained wires enter by definition.

Count the candidate gate as one extra product. Every quadratic readout now uses at most $k+3$ initial factors. In (6) single-channel injectivity on a negative pin follows from Section 16. In (7) Theorem 3 applies on the cylinder with negative pin and compatible background. The readout must vanish at the lost point, a contradiction. ∎

### What carries across moduli

For binary wires that are XORs of covered Boolean terms, an integer representation modulo $2^\ell$ uses products of at most $\ell$ such terms. In the exact XOR expansion a product of $i$ distinct summands has coefficient $(-2)^{i-1}$, by expanding the product of their signs. Apply Section 15 when those unions fit the cover. For arbitrary odd moduli this truncation need not work. The integer representation applies directly to the covered raw columns.

## 19. Where the argument stops

### The remaining gate question

For a pre-gate span $V$ containing 1, write $V^2$ for the span of pairwise products. The exact increment is

$$
           (V+\langle ab\rangle)^2=V^2+abV .
$$

Thus a new detector at this gate has the form $Q+abc$ with $Q\in V^2$ and $a,b,c\in V$. A large change rank is only necessary. Section 7 of [P] constructs a high-rank trace without a loss. A useful next test is to bound the number of independent changes actually needed by a representation of a sound detector, allowing substitutions by functions vanishing on the promise. Any such substitution would need a proof that the production-order induction survives.

For a fixed trace within the budget, the integer or binary span guarantees can use a list chosen for that trace. The finite-list question of [F] asks for lists chosen before every trace of the given budget. The dimensions of the full covered basis may be enormous. The present argument does not give the prescribed polynomial list sizes or control arbitrary polynomial circuits. Hidden auxiliary columns in [C] have no automatic representation in this basis.

### Reproducing the finite work

Run `python3 -B checks/recovery/run_checks.py` with Python 3.10 or later and assertions enabled. It compares all four programs below and the earlier seven-position check with their reference transcripts. The solver receives only the clauses. The upstream generator and its license are included for reproducibility.

`test_public.py` checks 32 wrapped instances, 400 small CNFs against exhaustive enumeration, 16 signed trees or cycles, eight further signed graphs and three signed cubes. In the largest test 80,855 variables give 128 vertex equations, 64 shared bits, moduli 83 and 89 and coefficients $(1,2,4,8)$ with right side 9. The exposed indices are $1,5,9,13$.

`test_linear.py` checks both harder wrappers, the failure at 92,872 clauses and 1,200 pinned branch decisions against exhaustive enumeration. `check_forest.py` checks the two factorizations for all 60 corrections, 1,225 marginal entries, 47,580 two-step words, 15,000 random mark comparisons, 30 tight chains and four exponent profiles. `check_pairs.py` verifies all 1,770 separator ranks and constructs an involution modifying 424,560 states. It checks every one of the 216,000 position and pair requests.

### Source map and independent review

[C] PR 63, *Choosing a dependence from public clauses* and companion generator. [B] PR 61, *Polynomially many interacting batches*. [P] PR 61, *Paired products and a lower bound before any loss*. [F] PR 61, *Two finite lists for testing an entire trace*. [S] Earlier note, *Seven private positions and survival of the true pivot*. The [reproduction guide](checks/recovery/README.md) gives pinned links. See also the [earlier construction](seven-private-positions.md) and the [cubic identity for the chooser](choice-and-the-true-pin.md).

The priority review points are comparison without revealing $T$ in Section 11, the reverse-order extension in Section 12, disjoint charging in Sections 13–14 and the two uses of reflection in Section 16. The finite checks do not certify the asymptotic statements. No Lean formalization is claimed.
