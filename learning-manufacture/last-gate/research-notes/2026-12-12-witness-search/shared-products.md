# Kernel R · A superlinear lower bound that survives sharing of conjunctions

*Proposed proof for independent review · 12 December 2026*

## 1. What the bound counts

Fix the hidden identity bit at one position on the random nine-letter host of Kernel R. Pay one unit for each distinct binary AND gate used to build conjunctions of affine tests. The tests may take XORs of indicators from **all** public rows. Fan-out is unrestricted. XORs in the source tests and an arbitrary final quadratic in the conjunctions and raw inputs are free. Conjunctions may share arbitrary subproducts. Products of affine tests mean literal products of Boolean functions. Taking an XOR of previously computed conjunctions and feeding it to a new AND is outside this first model in general.

**Main result.** With probability $1-o(1)$ over the host, every exact circuit in this model has at least

$$
                  \boxed{\displaystyle
                  \Omega\!\left(\frac{n^{10/7}}{(\log n)^3}\right)}
                  \tag{1}
$$

distinct paid gates. For conjunctions of arbitrary affine tests, the same bound holds on the number of **distinct row names** used in the nontrivial conjunctions of a polynomial-size dictionary, even with separate free access to all rows in the quadratic readout. The proof covers all sufficiently large $n$. On multiples of 60 it needs only two exactly balanced pin slices.

[Counting tests in conjunctions](conjunction-volume.md) proves a deterministic $\Omega(n\log n)$ bound on test occurrences and gives an example where a linear number of gates supplies that many occurrences. The present argument uses the random host. It charges an independent affine direction once across the dictionary. It does not sum the lengths of overlapping expressions.

**What extends to arbitrary circuits.** A trace with a successful quadratic readout needs many independent intermediate values outside any one such dictionary, even after allowing polynomial coefficients on the negative slice only. If the dictionary has polynomial length and its tests span $O(n)$ affine directions modulo constants, then at least $\Omega(n^{3/7}/(\log n)^3)$ independent directions remain outside it for fixed coefficient degree. This applies even to a dictionary with arbitrarily many different affine tests in the same span. Moreover, an exact circuit with $O(n)$ produced ANDs would require at least one wire of exponential conjunction count in the representation of §6.4, even on negatives only. Section 6.5 gives a separate bound on the number of gates that mix earlier conjunctions. Section 7 gives a linear-size example showing why these conditions alone cannot settle unrestricted circuits.

**What the two appendices prove.** In §A.6 one gate must change the actual answer under substitution on at least $1/s$ of positives and exhibit a particular pattern of supports at every scale in a polynomial range. In §B.3, even choosing a different dictionary for every gate and every pin family, at least one intermediate value on at least one family needs joint affine rank $\Omega(n^{10/7}/(\log n)^4)$ or exceeds the polynomial budget on the number of terms. The two arguments need not identify the same gate. Both constrain alternative descriptions of actual gate values. Neither gives a superpolynomial ordinary gate count.

**Comparison with [Arbitrary overlaps](arbitrary-conjunctions.md).** That argument proves a superpolynomial term bound for arbitrary overlaps of unary row tests. Equation (1) allows each initial test to be a parity on all rows, with a different cost measure. Appendix A concerns coefficients of growing row degree, a support pattern forced at many scales, and the gate at which changing the computation affects its output. Its error bound uses a local condition on supports. Appendix B allows separate global affine dictionaries on each wire and pin. The results here do not assume the arbitrary-overlap induction.

The proof of (1) has two steps. The first is a degree bound of order $n^{5/7}/\log n$ for transfer from one pin slice to the entire public cube. The second uses a single polynomial annihilating all high-rank conjunctions at once. The proof of (1) is independent of the high-rank phase comparison in [Eight or nine differences](differences.md). No separation of complexity classes is claimed.

### The promise

Write $G=A_5$, $q=60$, $a=q-1=59$, and let $e$ denote the identity. Independently sample $m=100n^2$ ordered nine-tuples of distinct positions in $[n]$. Repeated row names in a computation refer to the same sampled row. For $z\in G^n$ the public input is $Y_H(z)$ with

$$
                Y_E(z)=z_{j_1}\cdots z_{j_9},\qquad
                f(z)=[z_i=e]
$$

at a prescribed pivot $i$. Eligibility means identity frequency in $[1/120,1/30]$ and generation of $G$ by the letters occurring with frequency at least $1/54000$. Circuits may be chosen after the whole host is fixed. Exactness means correctness on every eligible word.

Work over $\mathbb F_2$. On the formal public cube $X=G^m$ the coordinate functions $1$ and $x_{E,g}=[y_E=g]$, $g\ne e$, give a tensor basis by taking at most one nonconstant indicator per row. **Row degree** is the maximum number of rows in a nonzero basis monomial. Let $\mathcal P_d$ be the space of functions of row degree at most $d$. In particular $\mathcal P_1$ is the space of affine tests of all public indicators.

## 2. Transfer from a single pin slice

**Theorem A.** For an absolute $c>0$ put

$$
                       D=\left\lfloor c n^{5/7}/\log n\right\rfloor.
$$

With probability $1-o(1)$ over $H$, for every $u\in G$ and every $P\in\mathcal P_D$,

$$
        P(Y_H(z))=0\text{ on all eligible }z\text{ with }z_i=u
                      \quad\Longrightarrow\quad P=0\text{ on }X .
                      \tag{2}
$$

On multiples of 60 one can replace eligible words by exactly balanced words. The event precedes the choice of polynomials. Throughout, $\log$ denotes a natural logarithm unless a base is given.

The proof modifies [Constant cover, §8](constant-cover.md). Its local rule reserves three private blocks each time a row enters the selection. We allow a row to enter with a single private block. After filtering the supports, **all** final singleton blocks are used together. The repeated incidences then give the factor $9/2$ in place of $6$.

### 2.1. A typical host

Fix a partition into $\lfloor n/60\rfloor$ ordinary cells of 60 positions and a remainder of fewer than 60. Place $i$ in a full cell. Fix its permutation of the 60 letters with the specified pivot value. Fix the remainder to nonidentity letters. In every other cell independently allow all permutations of the group. These words are eligible for large $n$ and balanced if $60\mid n$.

Write $U(J)$ for the set of unfixed cells hit by a set $J$ of row names. A cell may contain multiple slots of a single row. All multiplicities below count **slots**, including repetitions within a cell. Fixed positions are never counted in $U$.

Take $r=\lfloor\lambda n^{5/7}\rfloor$ with small fixed $\lambda>0$, and choose $c$ small after $\lambda$. With probability $1-o(1)$,

$$
 \begin{aligned}
 |U(J)|&>\tfrac92 |J| &&(1\le |J|\le r),\\
 |U(J)|&>\tfrac92 |J|+9D &&(r/3\le |J|\le r).
 \end{aligned}                                                     \tag{3}
$$

Indeed, for $v$ particular rows, a slot hitting a fixed position or a previously seen cell has conditional probability at most $C v/n$, with absolute $C$, also when sampling without replacement inside each row. Count the choices of row names and of marked slots. Failure of the first inequality at size $v$ costs at most

$$
 \binom{100n^2}{v}2^{9v}(Cv/n)^{9v/2}
 \ \le\ \left(C' v^{7/2}n^{-5/2}\right)^v .
$$

Round the required number of marks up if necessary. Choose $\lambda$ so the bracket is at most $1/4$. The sum tends to zero by geometric domination and convergence at each fixed $v$. For the second inequality the extra factor is at most $n^{9D}$. Choosing $9D\log n\le r\log(4)/6$ suffices for the union bound. This proves (3).

### 2.2. Closures

For a row support $A$ of size at most $D$, take $C(A)$ to be the largest maximizer under inclusion of

$$
        \Phi_A(J)=\tfrac92 |J|-|U(J)\setminus U(A)|,\qquad |J|\le r.
$$

The empty set has score zero. Every maximizer has size $<r/3$ by the second part of (3) and $|U(A)|\le9D$. A union of two maximizers is admissible and maximizes by supermodularity. Thus the largest exists. It contains $A$ and $C(\varnothing)=\varnothing$.

We use two properties.

1. If $|B|\le D$ and $U(B)\subseteq U(C(A))$, then $C(B)\subseteq C(A)$. Adding $C(B)\setminus C(A)$ to $C(A)$ costs at most as many new cells in $\Phi_A$ as adding it to $C(A)\cap C(B)$ in $\Phi_B$. The latter gain is nonnegative. Maximality under inclusion proves the claim.
2. If $K=C(A)$, every nonempty $J$ disjoint from $K$ with $|K|+|J|\le r$ satisfies
   $$
                   |U(J)\setminus U(K)|>\tfrac92 |J| .               \tag{4}
   $$
   Otherwise $K$ could be enlarged without decreasing the score.

### 2.3. Filtering first, taking differences last

Write a nonzero $P\in\mathcal P_D$ in the tensor basis grouped by exact support. Retain the nonzero support tables. If the polynomial is constant the conclusion is immediate. Otherwise choose a nonempty closure $K$ maximal under inclusion among the closures of the supports present. Start with the family $\mathcal A$ of all present supports with closure $K$ and $I=\varnothing$.

Repeat the following step. Form $J=\bigcup_{A\in\mathcal A}A$. If a row $E\in J\setminus I$ has a slot whose unfixed cell occurs exactly once among all slots of $J$, mark $E$, add it to $I$, and retain only the supports containing $E$. Stop if there is no such row. The family stays nonempty. Initially at least one move exists by (3), since the union is nonempty and lies in $K$. A previously selected private cell stays private because the union only shrinks and the selected row stays. Every retained support contains $I$, so at most $D$ rows can be marked.

Now let $J$ denote the **final** union and let $S$ contain every unfixed cell occurring exactly once in its slots. Every cell in $S$ belongs to a marked row and every marked row has at least one such cell. Every support discarded during filtering misses a cell of $S$, namely the private cell used when it was discarded.

**Key implication.** For every support $B$ of $P$,

$$
                        S\subseteq U(B)\quad\Longrightarrow\quad C(B)=K .
                        \tag{5}
$$

Put $K'=C(B)$ and $J_0=J\setminus K'$. Each cell of $U(J_0)\setminus U(K')$ is absent from $S$, since $S\subseteq U(B)\subseteq U(K')$. Thus it appears at least twice in $J$. Neither occurrence can belong to a row of $K'$. Both lie in $J_0$. Consequently

$$
                   |U(J_0)\setminus U(K')|\le 9|J_0|/2 .
$$

Since $J\subseteq K$ and both closures have size $<r/3$, (4) forces $J_0=\varnothing$. Take any remaining support $A\subseteq J$. Property 1 gives $K=C(A)\subseteq K'$. Maximality of $K$ among the closures present gives equality. This proves (5). In particular all supports meeting every difference cell are exactly the surviving family.

### 2.4. The surviving tensor is detected

Take binary differences in every cell of $S$, using two choices of permutation in each cell. The sum over all corners is zero for a term missing any cell of $S$. Only the final family remains by (5) and the filtering argument.

Expand its sum in the nonidentity indicators of the rows of $I$, with coefficients that are functions of the rows of $J\setminus I$. Some coefficient is nonzero on the formal cube by independence of the tensor basis. Choose products for the rows of $J\setminus I$ making it one. They can all be realized without touching $S$. Indeed, (3) gives a singleton cell in every nonempty subfamily of these rows. Remove a row at such a cell and proceed recursively. Solve in reverse order by choosing a permutation of the private cell to give the required product, using bijectivity in that slot. Fix all other non-difference cells.

Each marked row now has at least one slot in its own difference cells, and none of these cells affects any other surviving row. The possible mixed differences of the row's indicator vector span $\mathbb F_2^{59}$. To see this, work in the group algebra $\mathbb F_2[G]$ with augmentation ideal $\mathfrak a$. The mixed differences span products of $j$ letter differences with fixed invertible group elements interleaved, where $j\ge1$ is the number of private slots of this row. Their span is $\mathfrak a^j$. The map $g\mapsto g-1\bmod\mathfrak a^2$ is a homomorphism to an additive abelian group. Since $A_5$ is perfect, $\mathfrak a=\mathfrak a^2$ and hence $\mathfrak a^j=\mathfrak a$. Deleting the identity coordinate identifies this ideal with the 59-dimensional space. Arbitrary two letters at a private slot are realized by two permutations of its cell.

The chosen coefficient tensor is nonzero, and the difference vectors span independently for each marked row. Some product of these vectors therefore evaluates the tensor to one. At least one corner gives $P=1$ on the prescribed slice. This proves Theorem A. $\square$

## 3. One multiplier for all high-rank conjunctions

This section is entirely on $X$. A dictionary consists of $S$ functions
$$
          M_j=\prod_{\ell} L_{j,\ell},\qquad L_{j,\ell}\in\mathcal P_1 .
$$

Discard empty or constant conjunctions and use $S$ for the remaining count. With no terms take $Q=1$. Let $r_j$ be the rank of the factors modulo constants, and let $R$ be their total rank across the dictionary modulo constants. These are ranks of coefficient vectors of the raw affine tests, after unary predicates are written using the 59 indicators. Products with inconsistent affine conditions may be discarded. A product with $r_j\le h$ has row degree at most $h$. Indeed, it is the indicator that all its factors equal one. A basis of their linear parts suffices to impose all consistent conditions. This reasoning uses binary equations, even though formal rows have 60 possible values.

### 3.1. Reducing the whole dictionary to at most $R$ independent blocks

Let $M$ be the number of row names appearing anywhere in the affine factors, excluding separate raw inputs of the final readout. A tempting shortcut is to treat $R$ independent tests as independent binary coordinates. Even two linearly independent indicators on the same row can never be one together. We use a product of two kinds of blocks instead.

**Lemma B.** There is a surjection
$$
          \pi:X\longrightarrow Z=G^{B}\times\mathbb F_2^d,\qquad
                   L=|B|+d\le\min(R,M),                           \tag{6}
$$
where $B$ is a set of whole row names. The remaining $d$ coordinates are affine functions of rows outside $B$. Every affine factor of the dictionary factors through $\pi$ as a sum of single-block functions and a constant. All ranks modulo constants are preserved. A polynomial of block degree $t$ on $Z$ pulls back to row degree at most $t$ on $X$. This is a statement about surjectivity on the **formal** cube. It says nothing about the distribution induced on $Z$ by the hidden words.

**Proof.** Write a basis of the $R$ linear parts in a matrix with $R$ rows and $a$ columns per participating public row name. The $a$ columns in a block are the possible nonzero-symbol contributions of that row to the output vector. The identity contributes zero. Let $\rho(J)$ be the column rank on a set $J$ of blocks, and let $E$ be the set of all $M$ blocks. Choose $B$ maximizing
$$
                       R-\rho(E\setminus B)-|B| .
$$
The empty choice has score zero. Write $F=E\setminus B$ and $d=\rho(F)$. Thus $|B|+d\le R$. Comparing $B$ with $B\cup K$ gives
$$
                     d-\rho(F\setminus K)\le |K|
                             \qquad(K\subseteq F).                 \tag{7}
$$
Taking $K=F$ gives $d\le |F|$.

We show that $d$ independent columns can be chosen from **different** blocks of $F$. Put $N=|F|$. Adjoin the same $N-d$ new independent dummy vectors to the choices of every block, in a direct summand. By (7), the union of the choices of any nonempty collection $J\subseteq F$ has rank at least $|J|$.

Here is the independent representatives argument. For a family of $N$ sets of vectors satisfying this rank condition, choose one independent representative per set by induction. The cases $N=0,1$ are immediate. If some nonempty proper subfamily is tight, solve it by induction. Quotient by its span. The rank condition for the other sets follows by testing their union with this subfamily before quotienting. Apply induction and lift the representatives. If no proper nonempty subfamily is tight, choose a nonzero vector from one set and quotient by its span. Each nonempty collection of remaining sets had at least one unit of slack and loses at most one unit of rank. Again induction finishes.

At most $N-d$ independent representatives are dummy and at most $d$ are real. Hence exactly $d$ real ones form a basis for the column span outside $B$. Keep the full letters on $B$ and take as binary coordinates the coordinates of the total contribution from $F$ in that basis. Each is affine on the original rows. To realize an arbitrary binary vector, use the chosen real columns, switching their distinct rows independently between the identity and the corresponding symbol, and set all other rows in $F$ to the identity. The letters on $B$ remain free. This proves surjectivity. The original matrix output is recovered by adding the whole-row contributions to the vector from $F$. All the tests are thus affine on $Z$, with their ranks preserved by surjectivity. The pullback degree follows by substitution. $\square$

### 3.2. A joint kernel with no constraint on the ratio of the two degrees

**Lemma C.** For $1\le t\le L$ and $h\ge1$, there is a nonzero $Q\in\mathcal P_t$ killing every $M_j$ of rank greater than $h$ whenever
$$
                           S e^{-th/(qL)}<1.                        \tag{8}
$$
For $R\le h$ take $Q=1$. The two parameters can be very different. In §6 we use $t$ of order $D$ while $h$ can be much smaller.

**Proof.** Work on $Z$ from (6). A whole-row block has $a_i=59$ indicator variables and a binary block has $a_i=1$. The dimension in block degree at most $t$ is
$$
              F_t(\mathbf a)=\sum_{j=0}^t e_j(\mathbf a)
$$
where $e_j$ is the elementary symmetric polynomial and $e_0=1$. On the satisfying set of a conjunction of rank above $h$, eliminate $h$ independent pivot indicators by their affine equations. If $b_i$ indicators remain at block $i$, then $\sum_i(a_i-b_i)=h$. Substitution does not raise degree. Repeated surviving factors from a block reduce to zero or one surviving indicator. The restriction rank is therefore at most $F_t(\mathbf b)$.

Deleting **one** indicator from a block decreases the current dimension by at least the fraction $t/(qL)$. Indeed let $c_i$ be the current count on that block and $E_j$ the elementary symmetric polynomial of degree $j$ in the other $L-1$ counts. Put $B'=\sum_{j=0}^{t-1} E_j$. The dimension before deletion is $(1+c_i)B'+E_t$, and the decrease is $B'$. Each term in $E_t$ is counted $t$ times by extending a term in $E_{t-1}$, so $t E_t\le a(L-t)E_{t-1}$. Thus the dimension before deletion is at most $(1+aL/t)B'\le (qL/t)B'$. Iterating yields
$$
                 F_t(\mathbf b)\le e^{-th/(qL)}F_t(\mathbf a).
$$
Sum the restriction ranks over all large conjunctions. Under (8) the map to the direct sum of these restrictions has a nonzero kernel. Pull a nonzero member back by $\pi$. Surjectivity preserves nonzeroness and the degree bound follows from Lemma B. $\square$

**Preserving a prescribed condition.** Suppose a nonzero predicate $W$ of block degree at most $j$ on $Z$ is given. One can also require $QW\ne0$ on $X$ (identifying $W$ with its pullback) if the left side of (8) is less than $q^{-j}$. To see this, take a top-degree monomial of $W$ with support $J$, $|J|\le j$. Its coefficient stays nonzero under every fixing of the other blocks. Consequently the set $W=1$ projects onto all assignments of the other blocks. Restriction to this set has rank at least the dimension of degree at most $t$ on the other blocks, at least $q^{-|J|}F_t(\mathbf a)$ by adding the omitted blocks back one by one. This rank exceeds the codimension of the joint kernel. Some member of that kernel is nonzero on $W=1$.

For example, one can protect any satisfiable conjunction of $j$ additional raw affine tests by including their linear parts in Lemma B before applying this argument. Then $L\le R+j$ and the dictionary count $S$ is unchanged. The protection works with correlated tests.

## 4. Why a nonzero multiplier suffices

For a pin value $u$ let $\Omega_u$ be the family built in §2.1, with public map $Y=Y_H$. We only use two such families $\Omega_e$ and $\Omega_v$ for a fixed $v\ne e$. The proof also works if either family is enlarged by eligible words with that pivot value.

Suppose a formal readout $P$ in the raw rows and the dictionary computes $f$ on the two families. In each monomial allow raw coefficient degree at most $A$ and at most $B$ dictionary factors. Replace every conjunction with rank greater than $h$ by zero. The resulting polynomial $P_0$ has row degree at most $A+Bh$. For a multiplier as in Lemma C the two readouts agree wherever $Q=1$.

Assume $t+A+Bh\le D$. Then $QP_0$ vanishes on the negative family and $Q(1+P_0)$ vanishes on the positive family. By Theorem A both vanish everywhere on $X$. Their sum is $Q$, a contradiction.

**The multiplier does not have to take value one at a specified reference word.** It just needs to be a nonzero function of the formal rows. Transfer on both slices validates this step, even for conjunctions accepting 59 letters and even if many conjunctions are true at the same reference input.

For a nonempty dictionary with $B\ge1$, let $L$ be the number of blocks in (6). If $L+A\le D$, even an arbitrary function of those $L$ blocks with raw polynomial coefficients of degree at most $A$ fails. Indeed every such function has block degree at most $L$ before pullback. Otherwise for $1\le t\le L$ and $t+A+Bh\le D$, exactness requires $qL\log S\ge th$. If $R\le h$ and $A+Bh\le D$, there is no need to use a multiplier at all, since the readout already has row degree at most $D$.

## 5. From rank to distinct shared gates

For an arbitrary quadratic readout use $A=B=2$, with the harmless allowance of up to two raw factors **and** two dictionary factors. Set $t=h=\lfloor D/4\rfloor$. For large $n$, $t+2+2h\le D$. Section 4 forces $L>D-2$ and then gives
$$
                     L\log(2+S)=\Omega(D^2).                       \tag{9}
$$

By (6) the same lower bound holds with either the total affine rank $R$ or the number of participating rows $M$ in place of $L$, including for global affine factors. This conclusion refers to the union of the rows used to build the dictionary, and leaves every raw row available separately in the readout.

Here is the exact gate convention for (1). Sources are arbitrary affine functions of the raw indicators. A paid gate is a binary AND of two sources, two earlier products, or one of each. Products may be used an arbitrary number of times. At the end allow every quadratic in the sources, raw inputs and produced products. For $s$ paid gates put **every** produced gate in the dictionary. Induction shows each gate is a conjunction of source tests. At most $2s$ source occurrences enter a paid gate directly. All tests in all expanded conjunctions come from these occurrences, regardless of how much unfolding would duplicate them. Consequently $S\le s$ and $R\le 2s$. By (9),
$$
                 s\log(2+s)=\Omega(n^{10/7}/(\log n)^2).
$$
For $s\le n^2$ this gives (1). Larger $s$ already satisfies it. Counting the XORs as well only increases the cost. The lower bound counts the shared binary ANDs themselves.

More generally if a costed implementation produces a dictionary of $S$ conjunctions of affine tests of joint rank $R$, (9) holds with $R$ in place of $L$ irrespective of how those conjunctions are produced. The estimate $R\le2s$ uses the specified source-and-product representation. It cannot be imposed on an arbitrary implementation from its output semantics alone.

## 6. A condition on the actual values in an unrestricted trace

Let $V$ be the span of $1$, the raw indicators and the intermediate products of a trace of arbitrary length. Each step appends the product of two elements in the preceding span. All spans below are evaluated **only on the negative family** $\Omega_v$ of §4. Fix any dictionary of affine conjunctions, which the trace need never explicitly compute. For $b\ge1$ put
$$
 \mathcal M_b=\mathcal P_b+\sum_{j=1}^S M_j\mathcal P_b,\qquad
 k=\dim((V+\mathcal M_b)/\mathcal M_b).
$$
The rank $k$ counts the intermediate directions left after allowing the entire space $\mathcal M_b$ for the comparison. A positive word survives the trace if every quadratic in the available values which vanishes on the negatives also vanishes there.

**Theorem D.** Take any nonzero formal $Q$ of row degree at most $t$ with $QM_j=0$ whenever $r_j>h$. If
$$
                         t+(k+2)(b+h)\le D,                       \tag{10}
$$
then **every** positive in $\Omega_e$ with $Q=1$ survives. There is at least one such positive. In particular exact recovery by a quadratic readout is impossible. The assertion holds simultaneously for all choices of traces, dictionaries, and multipliers on the host event of Theorem A.

**Proof.** Traverse the gates in order on the negative slice. Retain a product if its value is independent modulo $\mathcal M_b$ and the earlier retained products. The final number retained is $k$. For every skipped gate fix a representation as a member of $\mathcal M_b$ plus a linear combination of earlier retained values on the negatives.

Build a formal calculation on $X$. Model a raw input by itself. For a retained gate use its true rule with the modeled operands. For a skipped gate use its chosen representation with the terms of rank above $h$ deleted and with the modeled earlier retained values. Induction gives agreement on negatives where $Q=1$.

Every modeled wire belongs to the space formed from $\mathcal P_{b+h}$ by appending at most $k$ products. A quadratic in those wires has row degree at most $(k+2)(b+h)$. Indeed for a space $W$ containing one, with $p,p'\in W$, write $W^j$ for the span of products of at most $j$ members. Boolean idempotence gives
$$
                 (W+\langle pp'\rangle)^j\subseteq W^{j+1}.
$$
Remove the retained products in reverse order. The argument charges each retained product just once, irrespective of how often later gates use it.

At a skipped gate take the discrepancy between its modeled expression and the product of its modeled operands. This is quadratic in the modeled wires. Multiplied by $Q$, it vanishes on all negatives and has degree at most $D$ by (10). Theorem A makes it zero everywhere on $X$. Thus the modeled trace obeys **every** gate equation on $Q=1$. Acyclicity forces agreement with the actual circuit there, on positives as well. Apply exactly the same test to a sound readout. Its product with $Q$ vanishes formally and hence the readout cannot detect a positive with $Q=1$. Finally Theorem A on the positive slice ensures that some positive satisfies $Q=1$. $\square$

The chronological validation is needed because the representations were chosen on negatives only. Merely representing the final answer on that slice would prove nothing.

### 6.1. Quantitative forms

Let $p=k+2$. With $L$ as in (6), a successful solver must satisfy, for any $b\ge1$ and some absolute $c_0>0$,
$$
 p \ \ge\ c_0\min\left\{\frac{D}{b+1},
              \frac{D^2}{(L+1)\log(2+S)}\right\}.                 \tag{11}
$$
This holds with $R$ or $M$ in place of $L$, and includes the case of an empty dictionary.

If $p(b+1)\ge D/16$ the first entry suffices. Otherwise take $h=\lfloor D/(4p)\rfloor$ and $t=\lfloor D/4\rfloor$. These choices satisfy (10). If $L\ge t$, exactness and Lemma C force $qL\log(2+S)\ge th$, giving (11). If $L<t$, use the blocks jointly, paying for their entire support once. In the proof of Theorem D skip no dictionary terms and take $Q=1$. All base expressions are sums of functions of those $L$ blocks times raw polynomials of degree at most $b$. Products of arbitrarily many functions of the blocks still have degree at most $L$ after pullback. The reverse substitution shows that all discrepancies and readouts have degree at most $L+pb<D$, contradicting exactness.

Thus a polynomial dictionary with $R=O(n)$ and fixed $b$ leaves $k=\Omega(n^{3/7}/(\log n)^3)$ directions even for dense affine tests. For instance a circuit can first build any linearly many shared conjunctions, then use fully unrestricted products with XOR mixing between them. The number of additional products must be at least the rank lower bound from (11). The theorem also covers circuits interleaving those computations, whenever their actual values admit the stated comparison.

**Survival with extra conditions.** Take any satisfiable conjunction $W$ of $j$ raw affine tests on the formal cube. Add the tests in the construction of (6), so $L\le R+j$. If $1\le t\le L$, $t+j\le D$, (10) holds and $S e^{-th/(qL)}<q^{-j}$, a positive satisfying $W$ survives every sound quadratic readout of this trace. Indeed, the protected multiplier of §3.2 makes $QW$ nonzero, and transfer supplies a positive on which $QW=1$. Apply Theorem D. This statement is simultaneous over all such conditions, with a possibly different surviving positive for each.

### 6.2. A stronger conclusion for a dictionary of row tests

For single-row predicates, the proof can preserve most positives at once. In this paragraph the negative set is the full eligible negative promise, or the balanced negative slice when so specified. Merge repetitions within a conjunction. Let $M$ be the total number of distinct row names used by the dictionary. Use a cutoff $h$ on the number of nonconstant row predicates per conjunction. Take $1\le h\le D$ and $1\le t\le M$. Suppose (10) holds and
$$
                           S e^{-th/(2qM)}<1.                      \tag{12}
$$

Fix a positive $z$ on which each conjunction longer than $h$ has at least $h/(2q)$ failed tests. Take a uniform sample of $t$ of the $M$ row names. For a given long conjunction the probability of missing all its failures is at most $e^{-th/(2qM)}$. By (12) one sample hits a failure in each. Let $Q$ require the products on the sampled rows to take their observed values at $z$. Its degree is at most $t$, and $Q(z)=1$. This kills every long conjunction everywhere on the cylinder. The proof of Theorem D applies directly with the width cutoff. Formal transfer from the negative slice makes the proof valid at **any** eligible positive satisfying this hit condition.

For the full eligible promise let $Z$ be uniform given $Z_i=e$ and eligibility. Except on a set of hosts of probability $o(1)$, the whole trace then leaves a fraction at least
$$
                        1-2S e^{-h/(8q)}                          \tag{13}
$$
of these positives alive. Before conditioning on eligibility, any $h$ specified distinct rows are independent uniform given the pin, by peeling singleton cells in (3). Here each other hidden letter is independent uniform, so every private slot is uniform. At least one letter per proper test fails. For the first $h$ tests the lower tail below $h/(2q)$ costs at most $\exp(-h/(8q))$ by the multiplicative Chernoff bound. The union over conjunctions and the cost of conditioning on eligibility give (13). Under the independent law with fixed pin, all 60 letter frequencies concentrate around $1/60$, so eligibility costs a factor at most two. The same calculation works on the restricted positive family of §2.1 using independent uniform permutations of the unfixed cells.

For a polynomial dictionary on $O(n)$ rows with bounded $b$, take $h$ of order $D/(k+2)$ and $t$ of order $D$, subject to $t\le M$. If $M<t$ the small-support argument in §6.1 gives full survival whenever $M+(k+2)b\le D$. Otherwise (12) holds for $k+2$ at most a sufficiently small constant times $D^2/(n\log n)$, with the constant depending on the polynomial bound and row budget. This is a statement about the whole trace on one set of positives. There is no union bound over the number of gates.

### 6.3. Allowing a retained value to be multiplied by different coefficients

A rank count can charge many products of one shared bit with distinct flags. There is a stronger chronological measure. Choose any set of $k_*$ actual gates to retain. For every other gate, allow on the negative family an identity of the form
$$
                  w=H_0+\sum_{j\text{ earlier, retained}} H_j w_j,
                 \qquad H_j\in\mathcal M_b .                      \tag{14}
$$
This includes $H_0\in\mathcal M_b$, and the coefficients may be different at each skipped gate. Only earlier retained values occur on the right. Minimize $k_*$ over these choices. It is at most $k$. The coefficients are an allowance in the analysis and need not be produced by the circuit.

Theorem D holds for such a description under the modified budget
$$
                       t+2(k_*+1)(b+h)\le D.                     \tag{15}
$$
Indeed, after deleting the large conjunctions in the coefficients, each operand of a retained gate is a linear combination of retained bits and one, with raw coefficient degree at most $b+h$. The formal definition of a retained bit is a quadratic in previous retained bits with coefficient degree at most $2(b+h)$. The same form works for any discrepancy and for the readout. Substitute the retained definitions in reverse order. In each monomial the bit being removed occurs at most once by idempotence. The coefficient degree increases by at most $2(b+h)$ in a substitution. Thus (15) suffices for the identical transfer argument.

Equation (11) holds with $p=2(k_*+1)$. In the small-$L$ case all coefficient terms together use only those $L$ blocks plus raw degree at most $pb$, by the same reverse substitution. The test in §6.2 also works with (15).

### 6.4. An exponential requirement on a wire of any small exact circuit

Let $s\ge1$ be the number of produced ANDs in an **arbitrary** trace with a correct quadratic readout. Collect the XOR gates, writing the two inputs to each AND as a raw affine form plus a linear combination of earlier AND outputs. Let $\mathcal L$ be the span, modulo constants, of these raw parts. Its dimension is at most $2s$.

For a wire value $w$ on the negative family let $N_b(w;\mathcal L)$ be the minimum number of conjunctions needed to write it there as
$$
                  P_0+\sum_{\ell=1}^{N_b(w;\mathcal L)} P_\ell M_\ell,
                  \qquad P_\ell\in\mathcal P_b ,
$$
where the factors of every $M_\ell$ are arbitrary affine forms with linear parts in $\mathcal L$. The coefficients $P_\ell$ may use all public rows. This number is finite for every produced wire by expanding the acyclic computation. The representations need only agree on negatives, and their affine tests need not occur as gates.

For fixed $b\ge1$, put $N=\max_w N_b(w;\mathcal L)$ over the produced ANDs. Then
$$
                         s\log(2+sN)=\Omega(D^2).                  \tag{16}
$$
Indeed, unite the individual dictionaries. Their combined size is at most $sN$, their total affine rank is at most $2s$, and now $k=0$ in (11). Use $L\le2s$ in (11) to obtain (16). The negative family is essential to the interpretation. The answer itself is zero throughout it. The expensive representation has to occur in an actual intermediate value.

In particular, for $s=O(n)$ there must be a wire requiring at least
$$
                    \exp\!\left(\Omega(n^{3/7}/(\log n)^2)\right)
$$
conjunctions in **every** such representation on the negative family. If the total number of ordinary binary gates is $O(n)$, one may instead allow all affine forms on the entire collection of rows reaching the circuit, since at most $O(n)$ row names reach it and their full affine rank is $O(n)$. This latter allowance does not constrain the use of other rows in the degree-$b$ coefficients.

The restriction to $\mathcal L$ or to a rank-bounded enlargement matters. Allowing a different unrestricted subspace for every term can bring the combined rank up to order $n^2$. And (16) is a statement about alternate expressions for a wire. It does not say that the circuit has to enumerate their terms.

### 6.5. How much of the positive slice survives global affine tests?

This extension uses the simultaneous parity estimate of [Pivot certificates, §2](pivot-certificates.md). The exact gate count, mixing and rank bounds are independent of this estimate. Take $60\mid n$ and the positive distribution of §2.1, with independent uniform permutations of the unfixed cells. Call its public law $\mu$. Write $U$ for the uniform product law on $X$. The input from the repository is that, on a typical fixed host, for every affine form $L$,
$$
        \left|\mathbb E_\mu(-1)^L-\mathbb E_U(-1)^L\right|
                                \le e^{-\alpha n^{5/7}} .
$$

Suppose there are $T$ different affine factors available across the dictionary. Count each factor just once. Use $1\le h\le D$ and $t$ satisfying the budget in (10) or (15). For absolute constants $\delta,\gamma>0$, whenever
$$
                           S e^{-\delta th/T}<1,                  \tag{17}
$$
the fraction of positive words surviving the **entire** trace is at least $1-2S e^{-\gamma h}$. We may take $1\le t\le T$. If $T<t$ we can fix all the tests to their values at any desired positive and model the dictionary by constants on that cylinder. This gives full survival whenever $T+(k+2)b\le D$ or $T+2(k_*+1)b\le D$, respectively. The case $T=0$ is included by this last argument.

To prove the assertion, fix a conjunction of rank above $h$ and choose $h$ of its tests with independent linear parts. Under $U$ any specified vector of these answers has probability at most
$$
                     (1-1/q)^{h/a}=e^{-\beta h}.
$$
Order the blocks of $a=59$ indicator columns in their $h$-row coefficient matrix. At least $h/a$ row names increase the forward column span. Reveal public letters in reverse order. For each increasing name project the desired equality modulo the span of earlier blocks. At least one value of its letter is ruled out because the possible indicator vectors include zero and every unit vector. Independence and successive conditioning give the bound.

The indicator of that prescribed answer vector is the average of $2^h$ signed parities. The comparison estimate therefore gives the same upper bound plus $e^{-\alpha n^{5/7}}$ under $\mu$. Choose $0<\delta<1/2$ with $-\delta\log\delta-(1-\delta)\log(1-\delta)<\beta/2$. Summing over the Hamming ball of radius $\lfloor\delta h\rfloor$ about the all-ones vector gives a bound $2e^{-\gamma h}$ for large $n$, since $h\le D=o(n^{5/7})$.

Except on a set of mass at most $2S e^{-\gamma h}$, every conjunction of rank above $h$ has at least $\delta h$ failed tests. For each such positive separately, a uniform sample of $t$ of the $T$ tests misses those failures with probability at most $e^{-\delta th/T}$ per conjunction. By (17), fix a sample hitting all of them. The requirement that the selected affine tests take their observed values is a multiplier of degree at most $t$, equal to one at the chosen point. Apply §6 or §6.3. The multiplier can depend on the positive. The host need not depend on the circuit.

**For existence one can remove the parity estimate.** An exact decoder satisfying the stated degree budget must fail as soon as (17) holds and $S e^{-\gamma h}<1$, even on the two small families of §2.1 and for all large sizes. Indeed choose a point on the *formal* cube by the $U$ estimate alone. It has enough failed tests in every large conjunction. Sample as above. The resulting multiplier is nonzero at that formal point. Theorem A then puts a positive on its cylinder, and Theorem D gives survival. The parity comparison serves to estimate the surviving fraction.

**A concrete tradeoff for mixing.** In an arbitrary trace of $s$ produced ANDs, mark a gate as a conjunction if each operand is a raw affine form or the output of a previously marked gate. Leave other gates unrestricted. Use the marked gates as a dictionary. Let $u$ count the unmarked gates. Then $S\le s$, $T\le2s$, $b=1$ and $k\le u$, even with arbitrary reuse and interleaving. For $s\le n^{O(1)}$ an exact solver must satisfy
$$
                 u+2=\Omega\left(\min\left\{D,\,
                            \frac{D^2}{(s+1)\log(2+s)}\right\}\right).      \tag{18}
$$
This follows immediately from (11) since $L\le R\le T\le2s$. The parity estimate in this section is only needed to count surviving positives. The same lower bound applies to the number of exceptions in the more flexible chronological description of §6.3, whenever $S,R=O(s)$.

In particular for $s=O(n)$ there must be $\Omega(n^{3/7}/(\log n)^3)$ unmarked products. A computation that makes fresh XOR combinations of earlier products at every gate can have $u$ close to $s$. This is precisely where (18) loses force.

## 7. A control on the same host

It is important to ask whether a shared circuit with no access to the true bit can already meet these rank conditions. The answer is yes, even simultaneously for every dictionary in the following budget. This control uses the actual public rows and actual pin slices.

Take $\ell$ to be the largest odd integer at most $D/3$. Choose $\ell+n$ different row names. On the first $\ell$ rows take any nonconstant single-row bit $x_j$ and compute their majority $H$. On the other $n$ rows take nonconstant bits $y_j$ and append all the products
$$
                            w_j=H y_j,\quad 1\le j\le n .           \tag{19}
$$
Row names are distinct. Their hidden positions need not be disjoint.

The trace uses $O(n)$ gates. To compute majority, reduce triples of equal-weight bits to a sum bit and a carry bit, decreasing the total count by one each time. At most two bits of each weight remain. One addition and a comparison with the threshold finish in $O(\log \ell)$ more gates. All internal values of the majority have row degree at most $\ell$. All trace values have degree at most $\ell+1$. Every quadratic readout has degree at most $2(\ell+1)\le D$. By Theorem A **every positive survives the entire trace**.

**Full ordinary rank on the flags.** For every $1\le b\le\lfloor D/8\rfloor$ and every polynomial-size dictionary of joint affine rank $R=O(n)$, the flag products (19) satisfy
$$
          \dim\left( \big(\langle w_1,\ldots,w_n\rangle+
                     \mathcal M_b\big)/\mathcal M_b \right)=n      \tag{20}
$$
on the negatives, for all sufficiently large $n$ depending on the fixed rank and size budgets.

Suppose a nonzero vector $\lambda\in\mathbb F_2^n$ gives $H B_\lambda\in\mathcal M_b$ there, where $B_\lambda=\sum_j\lambda_j y_j$. This affine form is nonconstant on $X$ since the flags use distinct rows. Add it to the tests for Lemma B, so $L\le R+1$. Choose $t=h=\lceil C\sqrt{n\log n}\rceil$ with $C$ sufficiently large. If $L\ge t$, then $S e^{-th/(qL)}<1/q$. The protected version of Lemma C gives a common multiplier $Q$ killing all larger conjunctions with $Q B_\lambda\ne0$. For large $n$, $t+h+b<\ell/2$ and $t+\ell+1\le D$. Multiply the representation by $Q$, delete the large conjunctions, and apply Theorem A. This yields a formal identity
$$
                  Q H B_\lambda=Q P_\lambda,
                        \qquad \deg P_\lambda\le b+h .            \tag{21}
$$
If $L<t$, take $Q=1$ and retain all terms in the representation. They have degree at most $L+b$ together, so (21) follows again.

We claim $B_\lambda=0$ at every formal point with $Q=1$. Suppose a point has $Q=B_\lambda=1$. Fix all rows except the majority rows at this point. In each majority row keep its current symbol and another with the opposite bit. These choices give a binary cube with the original point on it. On this cube $Q P_\lambda$ has degree less than $\ell/2$ and vanishes on all inputs of weight at most $(\ell-1)/2$. It vanishes identically since a polynomial of degree at most $j$ is determined by the words of weight at most $j$, by triangular inversion of monomials. Then $Q$ vanishes on the upper half of the cube. Complementing the bits gives the same conclusion for $Q$ itself. The chosen point rules this out. We have proved $B_\lambda=0$ on $Q=1$.

This contradicts $Q B_\lambda\ne0$, proving (20). The argument chooses a separate multiplier for each proposed dependence. A single fixed multiplier could itself force a relation among the flags.

**What happens to the stronger chronological count?** All the flag products themselves are free in (14) if $H$ is retained. Nevertheless building $H$ still costs at least the order in (11) for fixed $b$, with $p=2(k_*+1)$. To prove it, repeat the chronological simulation through the gate producing $H$, choosing the budget in (15) with $D$ replaced by $\lfloor\ell/3\rfloor$. For a linear output computing $H$ the same argument applies to its expression. Each modeled gate agrees with the actual one on formal $Q=1$ by the discrepancy checks. Hence $QH$ equals a polynomial of degree at most $\lfloor\ell/3\rfloor$. Fix all nonmajority rows at any point with $Q=1$ and apply the two-half argument from (21). This is impossible. In the small-$L$ case use $Q=1$ and the same bound on joint support as in §6.3. Since $\ell=\Theta(D)$, the order of the bound is unchanged.

**The wire requirement is met too.** For the majority gate itself allow arbitrary affine tests of combined rank $R$, and raw polynomial coefficients of degree up to $\lfloor D/8\rfloor$. For a representation by $S$ terms on the negatives, take $t=h=\lfloor\ell/20\rfloor$ in Lemma C. When $L<t$ use $Q=1$ and the whole block support. Otherwise if $qL\log(2+S)<th$, Lemma C supplies a nonzero multiplier. In either case Theorem A gives the formal identity $QH=QP_0$ with $\deg P_0\le b+h$, since $t+\ell\le D$. For large $n$, $t+h+b<\ell/2$ even at $b=\lfloor D/8\rfloor$. The two-half argument from (21) contradicts this identity. Thus $R\log(2+S)=\Omega(D^2)$ even for the allowed coefficients of Theorem G below.

For $R=O(n)$ this gives the exponential term count of (16) while $H$ is produced with $O(\ell)$ gates. For polynomial $S$ it forces at least the rank in (29) if such a representation exists. The majority can be made the output of an AND with the constant one if an explicit AND wire is desired.

This is why a general lower bound needs a property linking the expensive states to detection of the true bit. The rank and wire tests can be passed by a linear-size computation during which every positive survives.

## 8. Scope, sources and checks

The shared-gate lower bound concerns products of affine tests followed by a quadratic, including a product circuit with arbitrary shared intermediate conjunctions. No argument here makes the output of a general AND of two XORs of earlier products into a conjunction of raw affine forms. That conversion would change the circuit class. The open problem remains a superpolynomial ordinary circuit lower bound for the true pivot on typical hosts.

The two main repository references for §§1–7 are [Constant cover, §8](constant-cover.md) and [Conjunction volume, §§1, 5–6](conjunction-volume.md). The validation of skipped gates follows the approach in [Exponential sparsity, §5](exponential-sparsity.md). The chronological budget in (15) permits raw and dictionary coefficients on the retained bits. Lemma B includes a proof of the linear independent representatives theorem used there. The proof of (2) above is self-contained and does not assume the proposed masking compiler. Only the fraction-of-positives estimate in §6.5 invokes the separate parity comparison.

Run the [finite checks](checks/check_shared_products.py) with `python3 -B checks/check_shared_products.py` from this directory, using Python 3.10 or later with assertions enabled. The program tests the finite combinatorial and linear-algebraic steps on small examples, including repeated cells, intersecting supports, independent representatives, the protected multiplier for global affine forms, the majority and flag argument, pinned cells, anchored mixtures, output changes, disjoint column bases and the restriction rank under permutations. These checks do not certify the asymptotic host estimates or replace independent mathematical review.

## Appendix A. A common core can carry different polynomials of all the rows

[Sharing conjunctions in overlapping trees, §§2–6](shared-conjunctions.md) uses a random formal anchor and mixtures. Its local condition can fail already for the products of one large core with many individual flags. Here each core gets its own **arbitrary polynomial coefficient on all public rows**. The degree bound comes from the one-private-cell argument of §2. We prove an error implication, so the result applies to sound detectors even when they do not have to recover every positive.

### A.1. Statement

Fix $0<\alpha<5/7$ and put $d=\lfloor n^\alpha\rfloor$. Let $\nu_v$ be either the law of §2.1 with the unfixed cells independently uniformly permuted, or the independent uniform law on the hidden letters other than the prescribed pivot $z_i=v$. In the second case one can also condition on eligibility. Use the same choice of law at both pins. In this appendix $B=60!$ bounds the size of one free cell alphabet. Choose a fixed negative pin $v\ne e$.

Consider the following Boolean output, with all sums over $\mathbb F_2$,
$$
 P=P_0+\sum_{j=1}^S H_j M_j,\qquad
 M_j=\prod_{E\in J_j}[y_E\in T_{j,E}],
 \qquad \deg P_0,\deg H_j\le b .
$$
Each test accepts a nonempty proper subset of the alphabet. Repetitions on a row have been merged, and constant conjunctions absorbed. Assume $b=o(d)$. There is no bound on the number of monomials in any coefficient. A family of supports is laminar if every two are disjoint or one contains the other.

**Theorem E.** There are constants $C,c>0$ depending only on $\alpha$. With probability $1-o(1)$ over the host, the following implication holds simultaneously for the outputs above whose supports are covered by $a_0\ge1$ laminar families with $a_0\log(2+S)=o(d)$.
$$
             \nu_v(P=1)\le e^{-Cd}
                \quad\Longrightarrow\quad
             \nu_e(P=1)\le e^{-cd}.                               \tag{22}
$$
Here and below the little-oh conditions are on the budget sequences. The host event precedes all choices of coefficients, supports, tests and budgets. For polynomial $S$, the number of families can be $o(d/\log n)$. The proof will only require a local condition on the medium extensions of each short support.

For one fixed set of budgets, any collection of sound detectors of this kind covering the positive slice must have at least $\exp(cd)$ members. There is no union bound over the descriptions of the detectors. In particular any number of extensions of the form $M\,H_j$ of a common core with different low-degree multipliers can be combined into one term. Coefficients need not be explicitly expanded, and may themselves be computed by arbitrary shared circuits of the stipulated formal degree. Theorem E permits a polynomial number of cores spread over a growing number of overlapping trees, with no total rank bound on the input rows.

### A.2. Expansion with slack and fixing a closed set

Choose $\eta>0$ small enough that $\alpha<(5/2-\eta)/(7/2-\eta)$ and $\eta<1/2$. In this appendix only, use the following constants and cutoffs.
$$
 \begin{split}
 g&=\lceil 5/\eta\rceil,\quad L_0=2^{24}d,\quad R_0=100g^3 L_0,\\
 u&=\lfloor\eta d/(1000g)\rfloor,\quad r=\lfloor u/1000\rfloor,\quad
 w=\lfloor\xi u\rfloor,\quad \xi=\frac{10^{-9}}{1+\log B}.
 \end{split}
$$
Then $w=\Theta_\alpha(d)$ with a small constant and $b+\log(2+S)=o(w)$. We keep $w$ a fixed fraction of $u$ to obtain the quantitative conclusion in §A.6. For the independent law take one free cell per nonpivot letter. For the other law use the cells in §2.1. For both structures the proof of (3) gives, with high probability,
$$
                  |U(J)|>(9/2+\eta)|J|\qquad(0<|J|\le R_0).
$$
Indeed at size $j$ the union bound is at most $(C_1 j^{7/2-\eta}/n^{5/2-\eta})^j$. The largest base tends to zero. Use the closure of §2.2 with cutoff $R_0$. For starting sets $A$ of size at most $3g L_0$, every maximizer $J$ has size at most $g|A|$. Its score is at least the score $9|A|/2$ of $A$ itself and is at most $9|A|-\eta|J|$ for a nonempty maximizer. Two such maximizers fit inside the cutoff. Thus both closure properties in §2.2 hold. Conditional on arbitrary states on $U(C(A))$, any list of up to $R_0-|C(A)|$ rows outside $C(A)$ has independent uniform answers. Apply (4) and peel a singleton cell, repeatedly. The letter at the private slot is uniform even under the permutation law.

We need a version of §2 valid **after fixing cells**. Let $F$ have size at most $w/g$, set $G_0=C(F)$, and fix any states on $U(G_0)$. Let $N$ be a polynomial on the remaining row names, of degree $t$ with $d-|G_0|\le t\le 2gL_0$. Suppose every monomial of $N$ uses at most $w+b$ rows outside a set $K$.

**Conditional difference claim.** The evaluation of $N$ has a nonzero mixed difference in at least $100u$ cells of $U(K)\setminus U(G_0)$. A nonzero mixed difference means that the sum of evaluations at the corners, for some two states of each selected cell and fixed other cells, equals one.

For an exact support $A$ now use the closure $C(F\cup A)$ and choose an occurring closure of **maximum cardinality**. Its size is at least $t$. Run the filter of §2.3 ignoring every cell in $U(G_0)$. Every closure used contains $G_0$, so (4) outside $G_0$ guarantees a move initially. Let $J$ be the final union and $D_*$ the set of all final singleton cells outside $U(G_0)$. If an occurring support $A'$ meets all of $D_*$, then every cell of $J$ outside $U(C(F\cup A'))$ occurs at least twice there. Exactly as in (5), (4) forces $J\subseteq C(F\cup A')$. The selected closure is contained in this closure and hence equal to it. Earlier discards miss a singleton. The tensor and peeling proof in §2.4 now gives a nonzero difference on $D_*$, with the originally fixed cells untouched.

Every surviving $A$ has $|A|\ge t/g-|F|$. The slot count gives
$$
 |D_*|\ge 2\eta |J|-2|U(G_0)|
        \ge 2\eta(t/g-|F|)-18|G_0| .
$$
Indeed, the singleton count is at least twice the number of distinct free cells outside $U(G_0)$ minus the total number of slots. Every singleton is on a marked row and thus met by every surviving $A$. At most $9(w+b)$ of them are outside $U(K)$. At least $100u$ remain for large $n$, since $|G_0|\le w$, $t\ge d-w$, $b=o(w)$ and $w\le 10^{-9}u$. Any chosen subset of the cells of a nonzero difference gives a nonzero difference for some fixing of the other cells, since the original sum is the sum of those smaller differences. This proves the claim.

### A.3. Protecting a coefficient while killing competing terms

For each $J_j$ of size at most $L_0$ let $K=C(J_j)$. Use the following three classes of terms for this $K$.

- Near terms have $|J_\ell\setminus K|\le w$. Include $P_0$ here.
- Medium terms have $w<|J_\ell\setminus K|\le u$. Call them heavy if $|J_\ell\cap K|>u$ and light otherwise.
- Far terms have $|J_\ell\setminus K|>u$.

Only the heavy medium terms need a combinatorial hypothesis. Define
$$
          k_0=\left\lfloor\frac{w^2}{32qg u\log(2+S)}\right\rfloor,
                 \qquad h_0=\frac{w}{8q}.
$$
Assume for each $K$ that there is **no** sequence $J_1',\ldots,J_{k_0}'$ of heavy medium supports such that
$$
                 |J_j'\setminus(K\cup J_1'\cup\cdots\cup J_{j-1}')|
                          \ge h_0\quad\text{for every }j.          \tag{23}
$$
This suffices in place of the laminar condition in Theorem E, with $\log(2+S)=o(d)$. To see why it follows there, in each laminar family the minimal distinct heavy medium supports are disjoint, and each uses more than $u$ rows of $K$. All supersets of a given minimum in the family form a chain. There are at most $|K|/(u+1)=O_\alpha(1)$ minima per family. In a chain, the members used by (23) must occur in increasing order and their total new outside rows number at most $u$. Thus each chain contributes at most $u/h_0=O(1)$ members. The total is $O_\alpha(a_0)=o(k_0)$.

Choose a uniform independent formal anchor $y^*$ on $X$. With probability $1-o(1)$, for every $K$ and every term with more than $w$ rows outside $K$, at least $w/(2q)$ outside tests fail at the anchor. Use $w$ independent trials with failure probability at least $1/q$, a lower-tail bound $e^{-w/(8q)}$, and a union bound over at most $S^2$ choices. This uses $\log(2+S)=o(w)$.

Fix an anchor with this property. For **every** $K$ and **every** set $T$ of at most $b$ further rows, there exists $F$ of size at most $w/g$ outside $K\cup T$ hitting an anchor failure of each heavy medium term. Greedily build a maximal sequence satisfying the inequalities in (23). Its length is below $k_0$. Let $V$ be the union of its outside parts. Then $|V|\le k_0u$, and every heavy medium term has fewer than $h_0$ outside rows missing from $V$. Even after removing $T$ it has at least $w/(4q)$ failures in $V\setminus T$ for large $n$. When there are such terms, sample with replacement
$$
               \left\lceil 8q k_0 u\log(2+S)/w\right\rceil
$$
times from $V\setminus T$. This many samples suffice by a union bound, since the probability of missing a particular term is at most $(2+S)^{-2}$. The sample count is at most $w/g$ for large $n$. Keep the distinct sampled names. When there are no such terms take $F=\varnothing$. This argument chooses $F$ separately for each $T$. **There is no union bound over coefficient monomials.**

### A.4. The restricted polynomial must have low degree

Assume $\nu_v(P=1)\le e^{-Cd}$ for one of the two product laws. We show for every $K,T$ above that
$$
                  \deg\!\left(P\big|_{y_{(K\cup T)^c}=y^*_{(K\cup T)^c}}\right)<d.       \tag{24}
$$
Suppose the degree is at least $d$. By the anchor property this restriction contains only the near terms, since changing at most $b$ rows outside $K$ cannot repair all those failures. Let $N_0$ be the sum of the **unrestricted** near terms.

Choose $F$ as in §A.3 and set $G_0=C(F)$. Prescribe the row answers on $G_0$ outside $K\cup T$ to equal the anchor. On the other rows in $G_0$ choose answers keeping degree at least $d-|G_0|$ in the restriction of (24). This is possible by expanding in the unfixed rows. Some coefficient of that degree or higher is a nonzero function of the fixed rows and can be made one. All the prescribed answers on $G_0$ can be realized together by peeling. Fix the realizing cell states on $U(G_0)$. The resulting polynomial $N$ from $N_0$, with only the $G_0$ rows substituted formally, has degree at least $d-|G_0|$ since the additional restriction to the anchor cannot increase degree. Its degree is at most $|K|+w+b\le2gL_0$. Each monomial uses at most $w+b$ rows outside $K$.

The conditional claim gives a nonzero difference on at least $100u$ cells inside $U(K)$ avoiding $U(G_0)$. Choose $r$ of them so that each light medium core sees fewer than half of the $r$ selected cells. For a random subset of size $r$ the probability of failure for any one such core is at most $2^r(18/100)^{r/2}$, since it sees at most $18u$ cells. The union bound works by $\log(2+S)=o(d)$. Fix the discarded difference cells and all remaining cells of $U(K)$ consistently with a nonzero smaller difference. Each light medium term contributes zero to this difference for every outside background. Its core misses at least half the cells and each coefficient monomial touches at most $9b<r/2$ cells. Every heavy medium term is zero at all corners by the fixed failures in $F$.

Now draw the cells outside $U(K)\cup U(G_0)$ once for all $2^r$ corners. The mixed sum of the near terms is nonzero as a function of these cells. Its degree there is at most $9(w+b)$ since only rows outside $K$ can change with the background. A nonzero polynomial of degree at most $s$ on independent uniform cell alphabets of size at most $B$ is one with probability at least $B^{-s}$. Fix all but a top monomial's cells, whose coefficient stays nonzero. We obtain
$$
    \Pr(\text{near sum has nonzero difference})\ \ge\ B^{-9(w+b)}\ge e^{-10^{-6}u}.
$$

At any corner a far term needs $u$ prescribed outside rows to pass their unary tests. Conditional only on the states on $U(K)$, their answers are independent uniform since $K$ is closed. Conditioning further on the fixed cells outside $U(K)$ in $U(G_0)$ costs at most $B^{9|G_0|}$. Thus the chance that some far core fires at some corner is at most
$$
                  S2^r B^{9|G_0|}e^{-u/q}\le e^{-u/100}
$$
since $r\le u/1000$, $|G_0|\le w$ and $\log(2+S)=o(u)$. The probability that the original output is one at any corner is at most
$$
                  2^r B^{9(|K|+|G_0|)}e^{-Cd}\le e^{-u/100}
$$
for $C$ sufficiently large depending only on $\alpha$. Here the states are fixed before the outside draw, and the same background is used at every corner. The two exceptional probabilities sum to less than the lower bound for a nonzero near difference. Some background therefore has a nonzero near difference, all far cores zero and all actual outputs zero. Both kinds of medium terms contribute zero to the difference. This contradiction proves (23).

### A.5. One polynomial for both pins

As in the mixture argument in the linked manuscript, choose the anchor to have a further property. For each core longer than $L_0$, inspect $L_0$ of its rows. At either pin they have independent uniform values by the empty closure. At each row, the test fails at both this value and the independently sampled anchor with probability at least $1/q^2$. The pairs are independent across the inspected rows. Averaging over the anchor and applying Markov's inequality, choose one anchor satisfying §A.3 for which the sum over the two pin laws of the probabilities that some long core has **no simultaneous failure** is at most $4S e^{-L_0/q^2}$.

Let $Q$ be the truncation of $P$ to row degrees below $d$ in the basis anchored at $y^*$, using per row the indicators of all symbols other than the anchor letter. For a public array $y$ outside the exceptional event just bounded, consider the Boolean cube of all row-by-row mixtures of $y$ and $y^*$. Every long core vanishes on the whole cube. Any nonzero coefficient of degree at least $d$ on this cube must come from some short core with a coefficient monomial on at most $b$ other rows. Its support is contained in $K\cup T$ for one of the pairs of (24). Setting the other switches to zero preserves that coefficient, which contradicts (24). Equal endpoints can be omitted. On a changing row, just one nonanchor indicator becomes the binary switch and all others become zero. Hence the truncation agrees with $P$ on this mixture cube, in particular at $y$.

It follows that $\nu_v(P\ne Q)+\nu_e(P\ne Q)\le4S e^{-L_0/q^2}$. If $Q$ is nonzero formally, the proof of §2 with the present expansion and closures makes it nonzero on the negative law. Its degree in the free cells is at most $9d$, so $\nu_v(Q=1)\ge B^{-9d}$. This contradicts the negative error bound and the mixture estimate since $2^{24}/q^2>9\log B+1$ and $\log(2+S)=o(d)$. Thus $Q=0$ on $X$ and the positive bound in (22) follows. Independent letters fail eligibility with probability $e^{-\Omega(n)}$ at either pin. Increasing $C$ and reducing $c$ transfers the conclusion to the conditioned laws. $\square$

### A.6. A gate whose substitution changes the answer

Now take an **arbitrary** acyclic Boolean circuit with $s=n^{O(1)}$ gates of fan-in at most two, exact on the two pin families. A gate can use any binary truth table. Inputs are the raw indicators and constants. Use the cell laws of §A.1. Choose any proposed formal function $W_j$ for each gate which equals its true value on the negative family. Prescribe the output model to be zero on all of $X$. For inputs take their true formal values. A copy gate can make the output a separate last gate. If gate $j$ has rule $\phi_j$ and predecessors $p,q'$, put
$$
      E_j=W_j+\phi_j(W_p,W_{q'}).                                  \tag{25}
$$
This is its discrepancy on the formal cube. It vanishes on the negatives. There is no assumption on model size or formal degree.

**Theorem F.** For **every** such choice of models there is one gate whose substitution changes the final answer on a fraction at least $1/s$ of positives. For that same gate, every expansion of $E_j$ as in §A.1 with $\log(2+S)=o(d)$ and $b=o(d)$ must exhibit (23) for some closure $K$ of a short support. In particular it contains $\Omega_\alpha(d/\log(2+S))$ supports of size $\Theta_\alpha(d)$, each meeting a common set of $O_\alpha(d)$ rows in $\Omega_\alpha(d)$ names and each adding $\Omega_\alpha(d)$ new names outside that set. Together they use at least
$$
                     \Omega_\alpha\!\left(\frac{d^2}{\log(2+S)}\right)
                                                                    \tag{26}
$$
distinct exterior rows. Only the conjunctions are charged. The coefficients have free access to all rows.

**Proof.** In topological order, clamp the first $j$ gates to their proposed values at the original input and recompute the full remaining suffix by its actual rules. At step zero the positive answer is one, and at the last step it is zero. At each positive some step changes the final answer. Choose a step causing such a change on at least $1/s$ of positives. If the substituted value equaled its gate rule on the clamped predecessors, the suffix would be identical in both experiments. Thus $E_j=1$ at every such change. In particular the gate cannot be disconnected from the output. Apply (22) with the weaker hypothesis of §A.3 to $E_j$. Its negative probability is zero and $1/s>e^{-cd}$, so (23) is necessary. A heavy medium support has more than $u$ rows in $K$, at most $|K|+u$ rows in all, and the fresh contributions in (23) have disjoint new parts. This proves (26). $\square$

**A wire adjacent to this change.** Suppose each internal gate has a proposed representation on the negatives by at most $S_0$ row conjunctions with raw coefficient degree at most $b_0$, where $b_0+1=o(d)$ and $\log(2+S_0)=o(d)$. Different wires may use unrelated dictionaries. Use those expressions as the models, with the output replaced by zero. Every binary gate rule is a quadratic in its two arguments. Expanding (25) gives at most $4(S_0+1)^2$ conjunctions, with coefficients of degree at most $2\max(1,b_0)$. A surviving support is one model support or the union of two after merging repeated predicates. Empty or zero terms do not matter.

For each member of (23) assign its contribution to one source support contributing at least half the new names. This is possible even for a union of two. Those names occur in no earlier member, so a charged source support cannot be charged again. Pigeonholing over the three incident wires gives **one wire** with $\Omega_\alpha(d/\log(2+S_0))$ different model supports of size $\Theta_\alpha(d)$, together using $\Omega_\alpha(d^2/\log(2+S_0))$ rows. The large intersection with $K$ is guaranteed for the discrepancy supports. The two parts of a union can supply its inside and outside separately.

The step in the proof is selected from the actual output changes, before testing any scale. For fixed $0<\alpha_1<\alpha_2<5/7$ use the expansion event and constants for $\alpha_2$. The same proof applies to every integer $n^{\alpha_1}\le d\le n^{\alpha_2}$ with $b_0+\log(2+S_0)=o(n^{\alpha_1})$. Thus one discrepancy must exhibit this pattern throughout the range. The incident wire and the center $K$ can change with the scale.

This conclusion concerns representations of gate values. It cannot charge the cost of a Boolean circuit by adding the sizes of those supports. A circuit can compute a function without building any of the conjunctions in one of its expansions.

## Appendix B. Separate dictionaries for every wire, including global parities

This argument applies to arbitrary circuits as in §A.6. It is independent of Theorem E. The multiplier can be made effective **on most of the formal cube** while charging the rank of the affine tests. The proof uses the identities in §§2–4 and a comparison with uniform binary coordinates proved below. It does not need a phase bound for the hidden words.

### B.1. A version of the block reduction with a probability bound

Write $U$ for the uniform product law on $X$. In Lemma B, surjectivity alone does not bound the probability of a set. For total rank $R\ge1$ put $\rho_0=1-2/q$ and
$$
             k=\left\lceil\frac{\log(4R)}{-\log\rho_0}\right\rceil .
$$
We can choose a representation of all the tests on $Z=G^{B}\times\mathbb F_2^d$ with $L=|B|+d\le kR$ and
$$
                  \Pr_U(\pi(y)\in A)\le 2\,|A|/|Z|
                                  \qquad(A\subseteq Z).           \tag{27}
$$

Use the notation of Lemma B and maximize $k(R-\rho(E\setminus B))-|B|$. Then $|B|+kd\le kR$ and $k(d-\rho(F\setminus K))\le |K|$ for every $K\subseteq F$. Use $k$ copies of the residual column span in direct sum. The choices in a block are its original columns embedded in any one of the $k$ copies, plus the same $|F|-kd$ independent dummy vectors. For any nonempty set $J$ of blocks the union rank is at least $k\rho(J)+|F|-kd\ge |J|$. The independent representatives proof of §3.1 now gives $k$ column bases of the residual space, **with distinct row names across all the bases**. One basis already gives the surjection.

Under $U$, whole rows in $B$ are uniform independent of the residual coordinate vector $V\in\mathbb F_2^d$. For a character indexed by $\lambda\in\mathbb F_2^d$, write $w_i(\lambda)$ for the number of columns of basis $i$ where $\lambda$ evaluates to one. Each counted row contributes absolute bias at most $\rho_0$ because both the identity and the counted symbol are available. All counted rows are distinct. Independence gives
$$
         \left|\mathbb E(-1)^{\lambda\cdot V}\right|
                         \le \prod_{i=1}^{k} \rho_0^{w_i(\lambda)}.
$$
Summing over $\lambda$ and applying Hölder with all exponents $k$ bounds the sum by
$$
      \prod_{i=1}^{k}
      \left(\sum_{\lambda}\rho_0^{k w_i(\lambda)}\right)^{1/k}
                  =(1+\rho_0^k)^d\le e^{1/4}<2 .
$$
Each basis gives every binary vector of answers once. Fourier inversion now gives (27) because each point probability is at most $2^{-d}$ times that sum. This also covers $d=0$.

### B.2. One-sided formal error from a true slice

Suppose a formal function $E$ vanishes on one of the two pin families and is a sum of $S$ conjunctions of affine tests with arbitrary raw coefficients of degree at most $b$, plus a polynomial of degree at most $b$. Take $b\le D/4$ and $t=h=\lfloor D/4\rfloor$. For $R=0$ or $L<t$ the function is formally zero by transfer and the joint block support bound. Otherwise
$$
            \Pr_U(E=1)\le 2 S\exp\!\left(-\frac{th}{qL}\right),
                  \qquad L\le kR.                                 \tag{28}
$$

Indeed let $\mathcal K$ be the full joint kernel of restrictions to the high-rank satisfying sets in block degree at most $t$. Write $N$ for the dimension before restriction. By §3.2 its codimension is at most $S e^{-th/(qL)}N$, even if the estimate is vacuous. For **every** $Q$ in the kernel, delete the large conjunctions to obtain $E_0$. Then $QE=QE_0$ on $X$, and $QE_0$ has degree at most $t+b+h\le D$ and vanishes on the given pin family. Thus it is zero identically by (2). The projection of $\{E=1\}$ is contained in the common zero set $A$ of the kernel on $Z$.

The restriction rank of the degree-$t$ space to $A$ is at least $N|A|/|Z|$. Choose $N$ points whose evaluations are independent, and move this set by independent uniform permutations of the alphabet of each block. Block degree is preserved under these permutations and so is evaluation independence. The expected intersection size with $A$ equals $N|A|/|Z|$. The restriction rank is at least that large. It is also at most the kernel codimension. Apply (27). The raw coefficients need not factor through $\pi$ for this reasoning.

### B.3. A consequence for every polynomial-size exact circuit

For each gate of a binary circuit and each pin separately, choose any formal expression for its value, required to be correct **only on that pin family**. The expressions for a wire need not agree away from their respective families. Use constant zero and one as the respective modeled outputs. Form discrepancies (25) separately for both systems. At each formal input at least one of the $2s$ discrepancies is one. Otherwise both systems obey all equations with the same input and give opposite answers, contradicting acyclicity.

**Theorem G.** With high probability over the host, suppose an arbitrary exact binary circuit has $s=n^{O(1)}$ gates. Suppose every gate value on each of the two families has a representation by at most $S_0=n^{O(1)}$ conjunctions of affine tests with raw polynomial coefficients of degree at most $\lfloor D/8\rfloor$. For some gate on at least one of the two families, **every** such representation of its value needs joint affine rank
$$
                  \Omega\!\left(\frac{n^{10/7}}{(\log n)^4}\right).
                                                                    \tag{29}
$$
The polynomial budgets are fixed before the assertion. If a value has no representation within the count budget it already fails that budget. This is a gate-by-gate obstruction, even with separate affine spaces for different gates.

**Proof.** Choose minimum-rank representations within budget independently for the gates and pins. The circuit has a discrepancy of formal mass at least $1/(2s)$ by the covering argument. Its expansion has at most $4(S_0+1)^2$ terms and raw coefficient degree at most $D/4$ for large $n$. The union of the affine test spaces of its three incident wires has rank $R$ at most three times the maximum chosen gate rank. The rank for the discrepancy cannot exceed this bound. Apply (28), or its weaker version with this upper bound $R$. We obtain
$$
        R\log(2+R)\log\!\big(16s(S_0+1)^2\big)=\Omega(D^2).
$$
Since $R\le59m$ and the two budgets are polynomial, (29) follows. The output models are constants, so an incident wire of high rank is an actual intermediate computation. Inputs themselves have cost zero in this comparison. $\square$

For single-row predicates, or for affine tests using a specified set of $M$ raw rows per gate, the projection to those rows is already uniform. Use $L=M$ directly without (27). The necessary number of rows for some gate on some slice is then $\Omega(n^{10/7}/(\log n)^3)$. For the row version Theorem F gives the additional structure of an actual answer change on the positive family for single-row factors, with an arbitrarily small loss in the power of $n$.

**Remaining gap.** Theorems F and G allow a choice of new descriptions for intermediate values, even if a circuit never uses these descriptions. A small circuit can already make states that require exponentially many conjunctions, as §7 shows. The change-of-answer test in Theorem F excludes changes confined to a disconnected component. We have no estimate forcing the number of ordinary gates to grow superpolynomially from the support pattern of those changes or from (29).
