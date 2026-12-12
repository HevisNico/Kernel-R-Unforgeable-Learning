# Kernel R · Quadratic certificates for hidden identities

*12 December 2026 · Research argument for independent review*

## What changes when every pair of rows may interact?

The counterexample at the end of [Predicting hidden identities from global sums](global-prediction.md) takes the parity of many products of two public bits. Here the predictor gets that function in one query. It may also use different tables on **all pairs of public rows at once**, with arbitrary overlap.

The main consequence concerns auxiliary variables. Consider a verifier for the assertion that one hidden letter is the identity. Fix a proposed certificate. Suppose the remaining test consists of any number of simultaneous quadratic equations in the public rows. Then each sound certificate covers at most an exponentially small fraction of the inputs, even when the certificate was found by unrestricted computation. The exponent is proportional to $\sqrt n$. The lower bound is $\Omega(\sqrt n)$ **bits per certificate in the worst case**. Section 6 explains why this still leaves the gate count open.

### Model and main estimate

Let $G=A_5$, $q=60$, $s=\lceil\sqrt n\rceil$, $J=[s]$. The host $C$ consists of $t=100n^2$ independent uniform ordered nine-tuples of distinct indices in $[n]$. Let $Z$ be uniform on $G^n$, $Y_e=Z_{j_1}\cdots Z_{j_9}$ for $e=(j_1,\ldots,j_9)$, and $U$ be independent uniform on $G^t$. Eligibility means identity frequency in $[1/(2q),2/q]$ and generation of $G$ by the letters of frequency at least $1/(900q)$. Ineligibility has probability $e^{-\Omega(n)}$ by concentration of the letter counts.

Fix a prime $p$ independently of $n$. All equations in one system use this same field. A quadratic test over $\mathbb F_p$ has the form
$$
 Q(y)=a+\sum_e u_e(y_e)+\sum_{e<f}v_{ef}(y_e,y_f).
$$
All tables are arbitrary and may be chosen after seeing $C$. Write $\chi_p(x)=\exp(2\pi i x/p)$.

**Main estimate.** With probability $1-o(1)$ over $C$, simultaneously for every such $Q$ and every $a_0\in G^J$,
$$
 \left|\mathbb E[\chi_p(Q(Y))\mid Z_J=a_0]
                 -\mathbb E\chi_p(Q(U))\right|\le e^{-c s}. \tag{1}
$$
The positive constant $c$ may depend on $p$. Sections 2–5 prove the estimate. The main combinatorial issue is to retain matrix rank while isolating the hidden letters on which to take differences.

## 1. Certificates, weak prediction and gate reuse

### Any number of equations, including an existential linear part

For a system $\mathcal A$ of $h$ quadratic equations $Q_j=0$, use
$$
   [\mathcal A(y)]=p^{-h}\sum_{\lambda\in\mathbb F_p^h}
                  \chi_p\left(\sum_j\lambda_j Q_j(y)\right).
$$
The sum of absolute coefficients is one, regardless of $h$. Thus (1) applies to the whole system with the same error. One may also allow arbitrarily many existential variables $x$ in $D x=Q(y)$ for a fixed matrix $D$. Membership in the column space is a system of linear combinations of the $Q_j$.

Fix $i\in J$. For each proposed certificate $v$, suppose the verifier after fixing $v$ is such a system $\mathcal A_v$, with coefficients allowed to depend arbitrarily on the host and $v$. Once both are fixed, the coefficients and any auxiliary matrix are independent of the observed word. Assume soundness on eligible words for $Z_i=1_G$. Write $\pi_v=\Pr[\mathcal A_v(U)]$. Then
$$
 e^{-\Omega(n)}
 \ \ge\ \Pr[\mathcal A_v(Y),\,Z_i\ne1_G]
 \ \ge\ (1-1/q)(\pi_v-e^{-cs}).
$$
Thus $\Pr[\mathcal A_v(Y)]\le 2e^{-cs}+e^{-\Omega(n)}$. Completeness on eligible positive inputs requires $\exp(\Omega(s))$ different certificate values, hence $\Omega(s)$ bits. Neither uniqueness of the certificate nor a time bound for producing it was assumed. Even with arbitrarily long certificates, any rule choosing a valid certificate on each eligible positive input assigns probability at most $e^{-\Omega(s)}$ to each individual value under that conditional law.

### Weak prediction with lists and internal wires

For fixed $\epsilon>0$ the prediction target is a sign vector with
$$
  \left|s^{-1}\sum_{i\in J} f_i c_i(Y)\right|\ge\epsilon,
  \qquad f_i=[Z_i=1_G]-1/q .
$$
Allow a polynomial list of vectors. Say a sign has weight at most $A$ if it agrees on eligible inputs with a finite linear combination of quadratic phases whose absolute coefficients sum to at most $A$. Define $h_i$ on the whole row cube by this expansion. Agreement with the sign is required only on eligible inputs. The bound $|h_i|\le A$ holds everywhere. Products cost at most the product of weights and conjugation preserves weight.

For an integer $k\ge1$ with $2k\log A\le cs/2$ and $A\ge1$, (1) gives
$$
 \mathbb E |h_i(U)|^{2k}\le 1+A^{2k}(e^{-\Omega(n)}+e^{-cs})\le2 .
$$
Condition on $Z_J$ and replace $Y$ by $U$ in the $2k$-th absolute moment of the score. The error is at most $A^{2k}e^{-cs}$ by expansion. Under $U$, condition on the coefficients $h_i(U)$. Hoeffding on the independent centered terms, separately on real and imaginary parts, and integration of the tail give an upper bound
$$
  (C k/s)^k\,\mathbb E\left(s^{-1}\sum_i |h_i(U)|^2\right)^k
            \le 2(C k/s)^k .
$$
Here and below $C$ in numerical estimates denotes an absolute constant. The probability of an eligible hit for one vector is at most
$$
   \epsilon^{-2k}\left[2(C k/s)^k+A^{2k}e^{-cs}\right]. \tag{2}
$$

For a polynomial list and $\log A=o(s)$, take a sufficiently large **constant** $k$ and union bound. Success tends to zero. A sufficiently small constant multiple of $s$ in place of $o(s)$ also works for a fixed list exponent. For bounded $A$, take $k=\lfloor\alpha s\rfloor$ with small fixed $\alpha>0$. The bound is exponentially small in $s$, allowing $o(s)$ arbitrary bits shared by the signs by listing every possible message.

Three consequences are useful.

- Each sign may ask $D$ adaptive quadratic questions, each returning an element of $\mathbb F_p$. Every leaf is a system of equations, so the weight is at most $p^D$. In particular $D=o(\sqrt n)$ per sign fails, even with separate trees for different signs.
- Each sign may use its own **unique** auxiliary state of $b$ bits on eligible inputs. If fixing the state makes each event “valid state and output $b$” a quadratic system for $b=0,1$, summing the two signed indicators over states gives weight at most $2^{b+1}$. This covers $b=o(\sqrt n)$. The preceding exact one-sided certificate bound allowed multiple witnesses. The signed sum here needs uniqueness or another way to normalize multiplicities.
- For the Boolean circuit consequence take $p=2$. Allow all single-row functions, XOR, constants and unrestricted fan-out. Call an AND gate *dependent* if either input has another AND gate among its ancestors. Fix just the outputs of the dependent AND gates in one sign's computation. Every wire left to evaluate formally is now a quadratic or an affine function of the row indicators. The consistency test at a fixed gate may still multiply two quadratic values. To avoid a degree-four constraint, guess **its two input bits** as well and check them separately against their quadratic expressions. The truth table is checked on guessed bits. The resulting trace is unique by acyclicity. Thus $b\le3D$ for $D$ dependent AND gates. Some output of any successful polynomial list on all eligible words must have $\Omega(\sqrt n)$ distinct dependent AND ancestors, counting itself when applicable. The number of AND gates with only affine ancestors is unrestricted.

The last conclusion permits a complete first layer of nonlinear products, including the previous counterexample, with free reuse. Section 6 measures how many independent combinations of these values have to enter subsequent multiplications.

## 2. Host facts and the estimate for one-row terms

Put $L=\lfloor\lambda n^{5/7}\rfloor$ for a small fixed $\lambda>0$. In combinatorial arguments identify a row with its set of indices, keeping distinct row names. The following events hold jointly with probability $1-o(1)$.

1. Every nonempty family of at most $L$ rows has an index outside $J$ occurring once. For $\ell$ rows, mark each slot as in $J$, a first appearance outside, or an outside repeat. In a bad pattern at least half the outside slots repeat. The first and third marks have probabilities $O(n^{-1/2})$ and $O(\ell/n)$. Taking the union over patterns and row choices gives $(K\ell^{7/2}/n^{5/2})^\ell$. The base is below $1/2$ for small $\lambda$, and each fixed term tends to zero. Peeling a row at its private index gives joint independent uniform products conditional on any $Z_J$ for every such family.
2. In any $h=2,3,4$ distinct rows the number of repeated slots, counted after the first appearance of each index, is at most $2h$. The union bound for at least $2h+1$ costs $O(n^{2h} n^{-(2h+1)})$.
3. For every set $W$ of $w\le 11L$ indices at most $5w$ rows meet it at least five times. For $w\ge1$ the failure bound is $[(en/w)(K w^4/n^3)^5]^w$ by choosing $W$ and $5w$ rows. The base tends to zero even at $11L$.
4. For **every** $B$ of size at most $20s$, all but $o(L)$ row names satisfy the following two conditions. A row $e$ meets $B$ at most twice. For every different row $f$ it satisfies $|e\cap B|+|(e\cap f)\setminus B|\le4$.

To check fact 4, use the cutoff $N=\lceil n^{3/5}\rceil=o(L)$. For fixed $B$ the mean count of rows with at least three hits is $O(\sqrt n)$, so exceeding $N$ costs $e^{-\Omega(N\log n)}$. Globally the number of pairs sharing four indices has bounded expectation, hence is below $N$ with high probability. The graph joining rows sharing at least three indices has maximum degree at most two with high probability. Given a row, each other row joins with probability $O(n^{-3})$, so the union bound for three neighbors is $O(n^2(n^2 n^{-3})^3)=o(1)$.

The remaining exceptions require two hits in $B$ and at least three shared indices outside it. A fixed ordered pair has this property with probability $O(n^{-1}n^{-3})=O(n^{-4})$. If more than a constant times $N$ names are involved, bounded degree gives $N$ vertex-disjoint such pairs. Their probability after the union over pairs is at most $K^N/N!$. Both bounds for fixed $B$ survive the union over $\exp(O(s\log n))$ choices. This proves fact 4, including for sets chosen from a test matrix.

**Single-row phases.** For any fixed modulus $M$ and any product of $M$-th roots $P(y)=\prod_e u_e(y_e)$,
$$
  \left|\mathbb E[P(Y)\mid Z_J=a_0]-\mathbb E P(U)\right|\le e^{-c_M L}. \tag{3}
$$
For clarity we include the argument. If at most $L$ factors are nonconstant, use fact 1. Otherwise greedily pack disjoint quintuples outside $J$ using $L$ nonconstant rows, one quintuple per row used. At maximality every unused row in this family has at least five hits in the packed union together with $J$, so fact 3 gives $\Omega(L)$ quintuples.

Thin them independently at rate $\theta$, a small positive constant. Each packed row has at most four extra slots that can touch another quintuple. Every other row hitting the union at least five times must touch at least two quintuples by fact 2. By fact 3 there are $O(L)$ potential conflicts, each requiring at least two retained quintuples. A conflict involving a packed row and an extra slot is counted only if that row retains its own quintuple. Delete the participants of surviving conflicts. The expected loss is $O(\theta^2L)$, leaving $\Omega(L)$ in some choice. A discarded packed row can hit at most its four extra slots. Each retained row now meets the selected indices exactly in its own five, and all other rows meet them at most four times.

**The five-variable difference.** Condition on the remaining letters. Constants interspersed among five free letters can be absorbed by translating independent uniform variables. With ten independent draws $x_{j,0},x_{j,1}$ in $G$, form
$$
 D=\sum_{b\in\{0,1\}^5}(-1)^{|b|}
       [x_{1,b_1}\cdots x_{5,b_5}]\quad\text{in }\mathbb Z[G],
$$
where $[g]$ denotes a basis element. Its values generate the augmentation ideal $I$ as an additive group. Indeed $g\mapsto[g]-[1_G]\bmod I^2$ is a homomorphism to an abelian group, hence zero by perfection. Thus $I=I^5$, and the displayed values are products of five differences generating $I^5$. Zero occurs with positive probability. Consequently the multiplicative evaluation of $D$ at any nonconstant $M$-th-root table has mean of modulus at most some $\rho_M<1$, by finiteness. Deleting the identity coordinate and reducing modulo $p$ gives a random vector whose support contains zero and spans $\mathbb F_p^{q-1}$.

Place one slot per selected row in each of five columns. Apply Cauchy–Schwarz once per column. At each step write the current column as $X$ and the rest as $W$. Apply $|\mathbb E_W\mathbb E_X F|^2\le\mathbb E_W|\mathbb E_X F|^2$. Expanding the square duplicates $X$ independently. Factors of modulus one missing $X$ cancel against their conjugates. Iterating kills every term missing a column. The absolute mean raised to $2^5$ is bounded by the product of the five-variable difference means in modulus, hence by $\rho_M^{\Omega(L)}$. The independent mean has the same exponential bound by direct factorization. This proves (3).

## 3. Low rank and the diagonal problem in characteristic two

Use $d_0=q-1$ indicators $x_e(g)=[y_e=g]$ for $g\ne1_G$. Write $x$ for their concatenation. Subtract the unary parts of each pair table to leave $x_e^\top A_{ef} x_f$. Put $A_{fe}=A_{ef}^\top$ and set diagonal blocks to zero. Define
$$
   r=\max_{E\cap F=\varnothing}\operatorname{rank}_{\mathbb F_p} A[E,F],
$$
where $E,F$ are sets of row names and the submatrix includes all their scalar coordinates. Split at $R=\lfloor\delta L\rfloor$ with small fixed $\delta>0$.

Suppose $r<R$. There is a symmetric matrix $M$ of rank $O_q(r)$ with all prescribed off-diagonal blocks. To see this choose a nonsingular scalar minor $P=A[I_0,K_0]$ of order $r$ across disjoint sets of names. Set
$$
                    N=A[:,K_0]P^{-1}A[I_0,:].
$$
For $r=0$, take the correction to be zero since there are no interactions. Outside the at most $2r$ names used by $P$, the entries of $N$ between distinct names equal those of $A$. Otherwise a nonzero Schur complement would enlarge the minor across disjoint names. There $N-N^\top$ is block diagonal of rank at most $2r$. Remove at most $2r$ further names containing its nonzero blocks. The remaining matrix is symmetric. Restoring all removed rows and columns with the prescribed off-diagonal blocks and symmetric diagonal blocks costs at most $8d_0r$ in rank.

Write $M=V D V^\top$, where the $h$ columns of $V$ are a basis of the image of $M$ and $D$ is symmetric. For a left inverse $B$ of $V$, take $D=BMB^\top$. When $p$ is odd, the pair contribution equals $x^\top Mx/2$ up to single-row functions. Its phase therefore depends, apart from unary factors, on $V^\top x$.

For $p=2$, lift $V,D$ to integers using zeros and ones and put $\widehat M=\widehat V\widehat D\widehat V^\top$. Then
$$
 x^\top\widehat Mx-\sum_j\widehat M_{jj}x_j
       \equiv 2\sum_{j<k}M_{jk}x_j x_k\pmod4 .
$$
Distinct indicators of the same row never contribute together. Thus the sign is a product of unary fourth roots and a phase of $\widehat V^\top x\bmod4$. This avoids dividing by two in $\mathbb F_2$.

Fourier expansion on these $h$ sums costs weight at most $M_0^h$, where $M_0=p$ for odd $p$ and $M_0=4$ otherwise. Each frequency is a product of single-row roots of that order. By (3), taking $\delta$ sufficiently small gives comparison error $e^{-\Omega(L)}$.

## 4. Extracting rank while isolating the letters

Assume $r\ge R$. We prove that disjoint left and right families of $O(s)$ row names can be selected so that their cross matrix has rank $\Omega(s)$, each selected row has exactly five private selected indices outside $J$, and each unselected row meets their union at most four times. Here private means among selected rows.

### 4.1. Remove heavily used indices and select pivots

Start with an invertible $R$ by $R$ scalar minor across disjoint name sets. There are at most $2R$ names involved. Put into $B$ all of $J$ and every index appearing in more than $R/s$ of those names. Then $|B|\le19s$. Delete the exceptions of fact 4, losing at most $o(R)$ scalar rows and columns since $d_0$ and $\delta$ are fixed. Write $e^\circ=e\setminus B$.

Select a nonzero entry as a pivot, take its Schur complement, then discard all remaining scalar rows and columns whose names meet either pivot row outside $B$. Each step loses at most $1+18d_0\lceil R/s\rceil$ in rank, counting the pivot and deletions. Thus we get $m=\Theta(s)$ pivot pairs, stopping once a sufficiently small fixed multiple of $s$ has been reached. Their original scalar submatrix is invertible by the successive nonzero pivots. Names in different pairs have disjoint $e^\circ$. The two names in one pair can overlap.

**Any two remaining names can be used together.** For $e,f$ take five indices in $e^\circ\setminus f$ and five in $f^\circ\setminus e$. Fact 4 permits this. We may choose them so that no third row hits five of the ten. Indeed if $a=|e\cap f|\ge2$, fact 2 on three rows already gives at most $6-a\le4$ hits. If $a\le1$, at most one third row hits $e\cup f$ five or more times by fact 2 on four rows. It hits at most $6-a$ times. Each of the two available sets has size at least $7-a$. If needed, omit up to $2-a$ of that third row's hits in total before choosing five on each side.

### 4.2. A sparse graph of conflicts

Make a graph on the $2m$ names. Join the partners of each pivot. Also join two names if a third host row meets both residual sets $e^\circ,f^\circ$ and has at least five hits in their union. There are $O(m)$ edges. Indeed fact 3 bounds the number of such third rows by $O(m)$, and each touches at most 18 names because each residual index occurs at most twice.

Delete vertices of degree above a large constant $\Delta$ until the remaining graph has degree at most $\Delta$. Choosing the cutoff large enough discards at most $m/4$ vertices, so the remaining scalar matrix has rank at least $3m/4$. We now need to allow the possibility that all its rank is concentrated on conflict edges.

Take a largest invertible submatrix $P$ whose row and column names together form an independent set. Write $h$ for its order. Its empty version has order zero. Fix a sufficiently small positive constant $\gamma$ depending only on the host bounds and $\Delta$.

**Case 1 · $h\ge\gamma m$.** Choose five arbitrary residual indices for each of the $2h$ names. Their residual sets are disjoint. Any other row hitting their union at least five times must hit at least three names. One name is excluded by fact 2, two by graph independence. There are $O(h)$ such rows by fact 3.

Retain each name independently with probability $\theta$. The expected surviving rank before deleting conflicts is at least $\theta^2 h$. Indeed, expose retained scalar rows first. They are independent. Choose a basis of columns for these rows, then each basis column survives with probability $\theta$. The expected number of names lost by discarding all participants in surviving conflicts is $O(\theta^3 h)$, since each offending row hits at most nine selected indices. A dropped selected row cannot itself cause a new conflict because the other residual sets are disjoint from it. Taking $\theta$ small leaves rank $\Omega(h)$ for some choice. This rank argument is needed because an arbitrary submatrix of an invertible matrix can have rank zero.

**Case 2 · $h<\gamma m$.** Exclude the vertices of $P$ and their neighbors on both sides, at most $2(\Delta+1)h$ names. Let $K$ denote the remaining rectangular matrix. Subtract the rank-at-most-$h$ correction through $P$ as in Section 3, using the original entries from the remaining rows and columns to $P$. If $P$ is empty use zero. Every nonzero entry of the residual must be an edge of the graph. Otherwise the Schur complement would enlarge the independent minor. Its rank is at least
$$
             3m/4-2(\Delta+1)h-h\ \ge\ m/2 .
$$
The nonzero entries therefore contain an induced matching of $\ell\ge c_\Delta m$ edges, induced in the full remaining conflict graph. In detail, at least $m/2$ entries are nonzero. After keeping one, delete entries incident with either endpoint or any neighbor of the endpoints. This costs at most $2(\Delta+1)\Delta$ entries per step. On any subset of the matching the original scalar matrix is a nonsingular diagonal matrix plus a matrix of rank at most $h$.

For each matched pair choose ten indices by Section 4.1. Different pairs have disjoint residual sets since pivot partners are adjacent. Any offending third row must hit at least two matched pairs. There are $O(\ell)$ such rows by fact 3. Thin whole pairs at a small fixed rate $\theta$, losing $O(\theta^2\ell)$ pairs in expectation to conflicts. Dropped targets can hit at most their own four extra indices. Some choice retains $c_*\ell$ pairs for a fixed $c_*>0$. Its rank is at least $c_*\ell-h$, which is $\Omega(m)$ by choosing $\gamma<c_* c_\Delta/2$ as well as satisfying the preceding rank inequality.

Both cases give the claimed selection. The full block matrix retains at least the rank of the selected scalar submatrix.

## 5. Ten differences finish the estimate

We use a simple bilinear estimate over $\mathbb F_p$. Suppose independent random blocks of dimension $d_0$ on each side of a matrix $A'$ have laws from a fixed finite family whose supports contain zero and span the block space. Write their concatenations as $D,E$. If $A'$ has rank $u$, then
$$
          \left|\mathbb E\chi_p(D^\top A'E)\right|\le e^{-\Omega(u)}. \tag{4}
$$
Every nonzero linear form on a block has character mean of modulus at most some $\rho<1$. Every proper affine hyperplane has probability at most some $\beta<1$. A rank-$v$ system of linear equations in $E$ has probability at most $\beta^{v/d_0}$. To see this, order the block columns and reveal blocks in reverse order. Whenever a block increased the forward column span, projecting modulo the earlier span imposes a nontrivial affine condition on that block. At least $v/d_0$ blocks did so, giving the bound by successive conditioning.

Take $u$ independent scalar rows of $A'$. The chance that at most $\eta u$ of the corresponding entries of $A'E$ are nonzero is at most
$$
       \sum_{j\le\eta u}\binom uj\beta^{(u-j)/d_0}\le e^{-\Omega(u)}
$$
for sufficiently small fixed $\eta>0$. On the complement at least $\eta u/d_0$ blocks have nonzero coefficient. Averaging over $D$ now proves (4).

Condition on all letters except the selected indices of Section 4. Group the five slots of each left row into five columns, and those of the right rows into five further columns. Apply Cauchy–Schwarz as in Section 2 to the ten columns. A term using an unselected row misses a column because it sees at most $4+5$ selected indices. A term using two selected rows on the same side misses the opposite columns. Unary terms disappear as well.

Only cross terms survive. Their alternating difference is exactly $D^\top A'E$, with $A'$ the selected block matrix. Each block is the five-variable difference from Section 2 reduced modulo $p$ with the identity coordinate omitted. The blocks are independent. By (4) the conditional absolute mean raised to $2^{10}$ is at most $e^{-\Omega(s)}$. The bound is uniform in the fixed letters.

For independent $U$ use the same argument with just two columns, the selected left and right row values. Each resulting block is the difference of two independent indicator vectors. Its support again contains zero and spans. This gives the same exponential scale for the independent mean. The triangle inequality and the low-rank case prove (1).

## 6. A restriction on the internal values of an arbitrary circuit

We can say more than counting gates. Work over $\mathbb F_2$, with $x=x(Y)$ the row indicators. Write the $m$ AND outputs of a Boolean circuit as $w$, in topological order. Its $2m$ AND inputs and its final output bits have the form
$$
     \text{inputs}=a+Ax+Bw,\qquad
     \text{outputs}=b+Fx+Hw .
$$
This just collects XOR gates. Each pair of rows of $B$ uses only earlier AND outputs. The vector $R(Y)=Bw(Y)$ records precisely the contributions from AND gates to later multiplications. Its length is unrestricted.

**Claim.** For every affine vector function $T(x)$, even one chosen specifically for the circuit and host,
$$
  \Pr\big[\,R(Y)=T(x(Y))\ \text{and the output list succeeds}\,\big]
       \le e^{-\Omega(s)} . \tag{5}
$$
This is a bound for one specified $T$ at a time, uniform in its choice. One can union bound over any prescribed $\exp(o(s))$ choices. Allowing a different, uncharged $T$ for each word would invalidate the conclusion.

Replace $Bw$ at the inputs by $T(x)$. Multiply the resulting affine pairs to get explicit quadratic values $\widehat w$. On $R=T(x)$ they agree with the original values. In fact the event is exactly the quadratic system $B\widehat w=T(x)$, since acyclicity gives uniqueness. The final substituted bits are quadratic, so their signs have weight one. Apply (2) with $k$ a small constant times $s$ and union over the polynomial list. For a circuit returning one exact identity bit on every eligible word, the same bound on $\Pr[R=T(x)]$ follows by splitting the consistency system according to its predicted bit and applying the soundness argument to either answer.

Consequently, if the circuit succeeds with constant probability, for every fixed affine $T$ the largest atom of $R(Y)-T(x(Y))$ conditional on success is at most $e^{-\Omega(s)}$. Apply (5) to each constant translate of $T$. In particular $\operatorname{rank}_{\mathbb F_2} B=\Omega(s)$ by taking $T=0$. Repeating the same linear combinations through many wires does not increase this rank. In fact, for at least one sign the matrix in its own ancestor circuit has rank $\Omega(s)$. Otherwise enumerate the $2^{\operatorname{rank} B}$ possible vectors $Bw$ separately for each sign. Consistency is a quadratic system, exactly one vector passes, and each substituted sign is a binary quadratic phase. Equation (2) excludes such a list when the maximum rank is $o(s)$ or a sufficiently small multiple of $s$. Also, for polynomially many gates, the chance of success with $R$ within $o(s/\log n)$ bit errors of any fixed affine guess is exponentially small, by a union over error patterns.

### Why this still falls short

There is a check on the strength of (5). For a balanced bit $b_0$ on $G$, consider the public sign
$$
       T_3(y)=(-1)^{\sum_{j=1}^m
       b_0(y_{3j-2})b_0(y_{3j-1})b_0(y_{3j})}.
$$
It takes $O(m)$ gates. Under independent $U$ its correlation with every binary quadratic phase is at most $(3/4)^{m/8}$. Take three columns according to position within a triple. Three applications of Cauchy–Schwarz eliminate the quadratic phase. The alternating difference of a triple is the product of three independent fair bit differences modulo two. Its sign has mean $1-2/8=3/4$, independently for each triple.

One triple sign has expansion weight at most three in single-row products, since it is one minus twice the indicator that all three bits equal one. By (1), the correlation on the actual image is at most
$$
                    (3/4)^{m/8}+3^m e^{-cs}.
$$
Choose $m=\lfloor c' s\rfloor$ with $c'$ small. Even on eligible inputs, correlation with each quadratic phase is exponentially small. Pairing with $T_3$ itself shows that every expansion of $T_3$ in binary quadratic phases on that promise has weight at least $\exp(\Omega(s))$. Moreover any fixed affine guess for the internal vector of a circuit computing $T_3$ exactly on the promise also has success probability at most $e^{-\Omega(s)}$. Indeed multiply its consistency-system indicator by its substituted output sign. The result has weight at most one, and its correlation with $T_3$ equals the probability of consistency up to ineligibility error.

Thus the internal restriction is necessary for the hidden prediction, yet an easy public function can satisfy it too. **Counting possible internal assignments cannot finish the argument.** A circuit can realize exponentially many assignments on different inputs with linearly many gates.

## 7. Checks and scope

Run the [independent Python checks](checks/check_quadratic_certificates.py) with NumPy and assertions enabled. These match the sample sizes of the original report with fresh inputs. Finite checks exercised the characteristic-two lift and the ordinary field calculation on 360 random block matrices, using all $3^5$ inputs per matrix. All 87,480 evaluations agreed. A separate set of 300 graph and matrix examples checked the Schur correction, the induced matching and the rank loss on subsets. A four-AND model checked the equivalence $B\widehat w=T(x)$ against direct evaluation for 409,600 input and guess combinations. These checks do not certify the asymptotic host estimates or the reductions.

The target of [A shortcut in Section 7](section-7.md) remains open for unrestricted polynomial-time prediction. If $\mathrm P=\mathrm{NP}$, a polynomial-time decider for extension with pinned letters would recover a compatible word by successive pinning. On the typical hosts in that note, an eligible word is unique. The resulting circuit could have polynomially many independent internal contributions in (5). None of the bounds here excludes that possibility, so neither $\mathrm P\ne\mathrm{NP}$ nor $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ follows.
