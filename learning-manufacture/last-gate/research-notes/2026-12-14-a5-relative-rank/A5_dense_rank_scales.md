# Dense modular votes for the image of the $A_5$ triple product map

**Necessary rank scales, a bound for products under cancellation, and a binary restriction test**

Research note for independent review · 15 December 2026

[Kernel R](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning) · [Real thresholds and modular votes](A5_joint_thresholds.md) · [AI assistance and credits](../../../../RESEARCH.md#credits)

## Results and limitations

For $3\mid n$ let $H$ be a uniformly sampled simple 4-regular host of ordered triples in the [Kernel R model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/HOST-MAP.md#L269-L281). Let $m=4n/3$ and $G=A_5$. A word $y\in G^m$ is in the image if there is a single $z\in G^n$ satisfying $y_e=z_a z_b z_c$ at every row $e=(a,b,c)$. The circuit can depend on $H$. It must be exact on all valid words. All host assertions hold with probability $1-o(1)$ as $n$ tends to infinity.

Consider a real threshold of $s$ modular gates at a fixed prime $p$. Each gate can add arbitrary $\mathbb F_p$-valued tables on individual letters and on **all pairs of letters**, then return any real function of its residue. The top threshold has arbitrary real weights. Write its real score as a sum of $T\le 1+ps$ quadratic phases by Fourier expansion, counting the intercept. Terms can have complex coefficients. The decision uses the sign of the real sum with a fixed tie rule.

The earlier bound [the threshold note, (12)](A5_joint_thresholds.md#9-shared-functions-of-pairs-below-the-modular-gates) counts the pairs used anywhere. It gives no restriction on the gate count when all pairs occur. Our principal parameter is the **cut rank of differences between the quadratic phases**. Section 1 defines it independently of the choice of base letter.

| Result | Scope |
| --- | --- |
| Theorem 1 | If the phases fall into groups of sufficiently small cut radius whose centres have pairwise linear cut distance, exact membership requires exponentially many terms. The groups, their centres and their sizes are arbitrary. Every interaction graph may be complete. |
| Corollary 2 | For polynomial size, a necessary set of cut distances meets every interval $(r,C_p(r+\log(2T))\log(1+m/(r+\log(2T)))]$ in a specified range. In particular at least $\Omega_p(\log n/\log\log n)$ distinct positive distances occur. |
| Section 4, (11) | Dense centres can admit arbitrary changes on a shared set of $E$ pairs and gate-specific perturbations of cut rank $r$. Under separation modulo those edits, $(1+E/n)(\log(2T)+r)=\Omega(n)$. |
| Theorem 5 | In the binary projection, ranks must meet every interval $(r,2r+2\log_2(2T)]$ in a specified range, even after imposing arbitrary affine constraints of small linear codimension on the projected inputs. |
| Theorem 6 | In a separate nine-letter model from the repository, the proposed voter budget for the same inverse-polynomial error bound increases to $\exp(c n^{5/7}/\log n)$. |

For a direct route through the proof, Section 2 controls cancellation inside each group. Sections 3 and 4 compare distinct groups and transfer the result to the image. Section 5 gives an independent argument for the binary projection.

The intervals in these statements describe necessary conditions. A family that fills every interval may still be easy to rule out. Section 7 gives an explicit example demonstrating that limitation. The argument does not give a superpolynomial size lower bound against all dense quadratic votes or against unrestricted circuits.

## 1. The distance and the main theorem

Use the anchored one-hot vector $X_i(y_i)\in\mathbb F_p^{59}$ with $X_i(e)=0$ and the other letters mapped to standard basis vectors. Any quadratic score exponent has a unique decomposition

$$
P(y)=b+\sum_i f_i(y_i)+\sum_{i<j} X_i^{\mathsf T} M_{ij} X_j,\qquad f_i(e)=0 .
$$

Indeed each pair matrix is the table of mixed differences at the identity. Put $M_{ji}=M_{ij}^{\mathsf T}$ and zero on the diagonal blocks. Define

$$
d(P,Q)=\max_{I\cap J=\varnothing}
\operatorname{rank}_{\mathbb F_p}\big((M(P)-M(Q))[I,J]\big), \tag{1}
$$

where a set of indices selects whole letter blocks. A change of base letter effects invertible changes of coordinates within the row and column blocks of each cut. This follows by viewing each anchored table as a bilinear form on the space of formal letter differences. The rank is invariant. The distance is subadditive and ignores arbitrary one-letter terms.

Write $\omega=\exp(2\pi i/p)$, and consider

$$
F(y)=\sum_{j=1}^T a_j\omega^{P_j(y)},\qquad h=\log(2T),\qquad
g_m(u)=u\log(1+m/u),\quad u>0.
$$

All unmarked logs are natural. We work with this actual expansion, including the zero exponent if there is an intercept. One may discard zero coefficients and combine identical phases. The identically zero score is always constant as a decision rule.

**Theorem 1.** There are constants $A_p>1$ and $\eta_p>0$ with the following property. Suppose the indices can be partitioned into classes with quadratic centres $R_b$, not necessarily among the original exponents, such that

$$
\begin{aligned}
d(P_j,R_b)&\le r &&(j\text{ in class }b),\\
d(R_b,R_c)&>A_p g_m(r+h) &&(b\ne c),\\
r+h&\le\eta_p m .
\end{aligned} \tag{2}
$$

Then the sign of $F$ cannot decide membership exactly. In fact, for equal priors on the planted law and uniform conditioned outside the image, its probability of error is at least $\exp(-C_p g_m(r+h))$ for some constant $C_p$.

Consequently, for any fixed $\beta>0$ there is $\alpha=\alpha(p,\beta)>0$ such that a cover of radius $\alpha m$ with centres at distances at least $\beta m$ forces $T>\exp(\alpha m)/2$ for exact membership. Choose $\alpha$ with $2\alpha\le\eta_p$ and $A_p g_m(2\alpha m)<\beta m$. This includes one centre, with no separation requirement. It also covers arbitrary low-rank modifications around many unrelated dense centres. For modular gate scores before Fourier expansion one must check the condition on their nonzero Fourier multiples as well as the intercept.

**Corollary 2.** Increase $A_p$ and reduce $\eta_p$ if necessary. For an exact score, for every real $r\ge0$ with $r+h\le\eta_p m$, two terms must satisfy

$$
r<d(P_i,P_j)\le A_p g_m(r+h). \tag{3}
$$

In fact choose the constants so that the upper endpoint exceeds $2r$. If the interval were empty, distance at most $r$ would be an equivalence relation by the triangle inequality. Taking one term in each equivalence class as its centre would give (2).

For $T$ polynomial in $n$, start at $r_0=h$ and take $r_{i+1}=A_p g_m(r_i+h)$ while the condition holds. The intervals are disjoint, with the left endpoints excluded. Each step multiplies $r_i$ by at most $2A_p\log(1+m)$, so there are at least $\Omega_p(\log n/\log\log n)$ such steps. The conclusion applies to every exact representation, even though its coefficients can be arbitrarily large.

## 2. Product sums with uncontrolled coefficients

Let $U$ be uniform on $A^m$ for a fixed alphabet of size $q$. Write $\|\cdot\|_2$ for its $L^2$ norm. For a finite dictionary of unit-modulus one-letter tables, normalize each table to equal one at a reference letter, absorbing the scalar into its coefficient. Write $L$ for the number of distinct normalized tables. A product term is a tensor product of these tables.

We describe the cost of expanding a sum into products of unit tables and one-letter point indicators. A **cost** is the sum of absolute coefficients, so a cost bound also bounds the supremum norm. The dictionaries used below contain only signs or roots of unity of a fixed order.

**Lemma 3.** A sum $V$ of $t$ product terms, with arbitrary complex coefficients, has an expansion of cost at most

$$
\exp\!\left(C\min\left\{g_m(\log(2t)),\,\log^2(2t)\right\}\right)\|V\|_2 . \tag{4}
$$

The expansion uses only the original dictionary, unit scalar factors and point indicators. The constant can depend on the alphabet and the dictionary. For $L=1$ the result is immediate. The second estimate is independent of the word length. Only the first estimate is needed for Theorems 1 and 6.

### 2.1 A frequent table at every node

At a node expand the next coordinate in an orthonormal basis for the uniform one-letter law. Choose the most frequent remaining table as the first vector. It has norm one and occurs in at least a $1/L$ fraction of the current summands. In the first child there are at most as many summands as before. In each other child **all occurrences of this most frequent table disappear**, by orthogonality. Each surviving summand is a scalar times a product on the remaining letters. This allows different bases at different nodes.

Every nonzero leaf has taken a nonfirst child at most

$$
D=\left\lfloor\frac{\log t}{-\log(1-1/L)}\right\rfloor
$$

times. The squared absolute values of the leaf coefficients sum to $\|V\|_2^2$ by successive Parseval identities. A first vector has cost one and any other basis vector has cost at most $q$ by expansion in point indicators and Cauchy–Schwarz. Thus a second Cauchy–Schwarz bound gives cost at most

$$
\left(\sum_{j=0}^{\min(m,D)}
 \binom mj(q-1)^j q^{2j}\right)^{1/2}\|V\|_2 . \tag{5}
$$

The binomial bound implies the first estimate in (4). In detail, for $D\le m/2$ the log of the prefactor is $O_q(D\log(1+m/D))$, with zero cost exponent at $D=0$. Otherwise it is $O_q(m)$ and $\log(2t)$ is at least a constant multiple of $m$.

### 2.2 Eliminating the ambient length

Here are details of the second bound. Let $B(t)$ denote a worst-case relative cost bound for at most $t$ summands over every length. We construct a finite bound by induction. Remove all coordinates where the normalized tables coincide, factoring out their common product at cost one. This preserves $L^2$. A zero sum needs no terms. For $t=1$ take $B(1)=1$.

Let $\zeta<1$ be the largest absolute inner product of two distinct normalized tables. For $t\ge2$ choose $k=O(\log(2t))$, $k\ge1$, so $\zeta^k\le t^{-2}$. The case $\zeta=0$ permits $k=1$. At each remaining coordinate call the most frequent table the majority table, breaking ties arbitrarily. A minority occurrence means any other table. Use the actual number of summands for $t$ at this step.

- If at most $kt$ coordinates remain, (5) already gives $\exp(O(\log^2(2t)))$.
- Suppose some coordinate has at least $t/(2k)$ minority occurrences. The second most frequent table has at least $t/(2kL)$ occurrences. Extend the two most frequent tables to a basis. Since the dictionary is finite we can use bounded basis vectors and dual norms uniformly in this step. In every child at least one of the two tables disappears. Thus the relative cost is at most $C_0 B(\lfloor t-t/(2kL)\rfloor)$, where $C_0$ includes the cost of all basis vectors and dual norms.
- In the remaining case there are more than $kt$ coordinates and each has fewer than $t/(2k)$ minority occurrences. Some term is in the minority at $k$ or more coordinates because each remaining coordinate has at least one minority occurrence. Choose $k$ such coordinates. More than half the terms agree on the majority product $u$ on this block. The chosen dissenter has product $v$ with $|\langle u,v\rangle|\le t^{-2}$.

In the last case use $u,v$ and an orthonormal basis of their joint orthogonal complement as a basis of the block. The two dual vectors of $u,v$ have norms $(1-|\langle u,v\rangle|^2)^{-1/2}\le1+2t^{-4}$. The coefficient of $u$ loses the dissenter. Every other coefficient loses more than half of the summands. Bounding their $L^2$ norms by the dual norms times $\|V\|_2$ and expanding each complement vector in at most $q^k$ point indicators at total cost at most $q^k$ gives the relative bound

$$
(1+2t^{-4})B(t-1)+t^{C_1}B(\lfloor t/2\rfloor). \tag{6}
$$

For completeness the increasing majorant $B(t)=\exp(C_2\log^2(2t))$ closes all three cases when $C_2$ is large enough. In the second case the decrease in $\log^2(2t)$ is bounded below by a positive constant, since $k=O(\log(2t))$. In (6) the relative contribution of the first term is at most $(1+2t^{-4})\exp(-C_2\log(2t)/t)$, leaving at least $c/t$ for all large $t$ when $C_2\ge 1$. The second term divided by $B(t)$ is at most $t^{C_1}\exp(-C_2(2\log 2\log(2t)-\log^2 2))$. Increase $C_2$ for this term and the finitely many small values. This proves (4).


## 3. From cut distance to well-conditioned groups

Write $\|W\|_{\mathcal Q}$ for the infimum of the absolute coefficient sums of exact expansions into $p$th-root quadratic phases. It dominates the supremum norm, is submultiplicative and is invariant under conjugation. A product of point indicators has cost at most one by Fourier expansion of the individual constraints. An exponent of degree two means a sum of arbitrary tables on at most two letters, equivalently a quadratic polynomial in one-hot bits.

We use two deterministic inputs from [Random group-product local functions fool quadratic tests](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/main.tex). We spell out the specializations as they also explain why the unary estimate applies.

**Near a centre.** Suppose $d(P,R)\le r$. Take the auxiliary graph to be empty in [the Schur structure lemma and its two characteristic cases](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/main.tex#L1405-L1604). Its spread rank is then bounded by $r$. For odd $p$, $P-R$ is a one-letter sum plus $O_p(r)$ products of one-letter sums. Fourier expansion of the residue function of those sums writes $\omega^{P-R}$ as a sum of at most $\exp(C_p r)$ products of one-letter $p$th roots of unity.

For $p=2$, [the characteristic-two reduction in that paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/main.tex#L1524-L1540) gives a product of one-letter fourth roots of unity times a function of $O(r)$ binary linear forms. Walsh expansion now gives at most $\exp(C r)$ products of fourth roots. The fourth roots are relevant even for the complete graph on binary letters. The quadratic exponent $\binom{\sum_i x_i}2$ has cut rank one for at least two letters. Its sign can require exponentially many ordinary Walsh characters because the polar matrix has full rank for even length.

For clarity, any product of fourth roots on letters costs at most two in $\|\cdot\|_{\mathcal Q}$ at $p=2$. Write its exponent modulo four as $\sum_i(2b_i+a_i)$ for bits $a_i,b_i$ depending on their respective letter. With $w=\sum_i a_i$ as an integer,

$$
i^w=(-1)^{\binom w2} i^{w\bmod 2}.
$$

The first factor is a binary quadratic phase. The second is a linear combination of one and $(-1)^w$ of absolute coefficient sum $\sqrt2$. This conversion takes place **once for an entire product**, even when point indicators on other coordinates are present.

For a class of terms at distance at most $r$ from $R_b$, write its contribution $F_b=\omega^{R_b}V_b$. By the preceding expansions, $V_b$ is a sum of at most $T\exp(C_p r)$ products. Lemma 3 therefore gives an expansion of $V_b$ into bounded products of one-letter functions of cost at most

$$
B\|V_b\|_2,\qquad B=\exp(C'_p g_m(r+h)).
$$

In particular $\|F_b\|_{\mathcal Q}\le 2B\|F_b\|_2$. We use the product expansion itself when comparing different classes, before converting fourth roots back to quadratic phases.

**Far from a centre.** By [cut decoupling, Lemma R](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/main.tex#L1184-L1223), for any product of one-letter functions $|u_i|\le1$,

$$
\left|\mathbb E_U \omega^{R_b-R_c}\prod_i u_i\right|
   \le \sqrt2\exp(-\kappa_p d(R_b,R_c)). \tag{7}
$$

To apply that lemma choose a maximizing cut, fix all other coordinates and absorb all within-side terms and unary factors into the two side functions. The bound is uniform in the fixing. In particular it holds for products of a term from $V_b$ and a conjugated term from $V_c$.

If the separation in (2) holds with sufficiently large $A_p$, then

$$
|\langle F_b,F_c\rangle_U|\le \sqrt2 B^2 e^{-\kappa_p d(R_b,R_c)}
      \|F_b\|_2\|F_c\|_2
   \le (2T)^{-1}\|F_b\|_2\|F_c\|_2 .
$$

Indeed $r+h\le\eta_p m$ implies $g_m(r+h)\ge h$ for small enough $\eta_p$. There are at most $T$ nonempty classes. Summing cross terms thus gives

$$
\sum_b\|F_b\|_2^2\le2\|F\|_2^2,\qquad
\|F\|_{\mathcal Q}\le 2\sqrt{2T}\, B\|F\|_2 . \tag{8}
$$

This estimate controls cancellation inside each class by a new expansion, and cancellation between classes by the actual $L^2$ norms of the class contributions. The original weights do not enter.

## 4. Passing to the image and testing the range

The [main quadratic test theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/main.tex#L159-L190) applies to $A_5$ for every fixed prime. Let $\mu_+$ be the law of the image of a uniform seed. Let $\mu_-$ be uniform conditioned on lying outside the image. Summing the $p$ residue gaps with their roots of unity bounds the discrepancy on phases. The uniform mass of the image is at most $60^{n-m}=60^{-n/3}$. Absorbing constants in the exponent, for some $\lambda_p>0$,

$$
|\mathbb E_{\mu_\pm} W-\mathbb E_U W|\le \epsilon\|W\|_{\mathcal Q},
\qquad \epsilon=e^{-\lambda_p n}. \tag{9}
$$

Here is the transfer argument used in [the threshold note, Section 8.2](A5_joint_thresholds.md#82-from-a-score-bound-to-errors-of-a-real-threshold). For a real score normalized by $\|F\|_2=1$ suppose $\|F\|_{\mathcal Q}\le D$. Give the two classes equal priors and labels $b=\pm1$, and denote the error event by $E$. We have

$$
|\mathbb E bF|\le\epsilon D,\qquad
\mathbb E F^2\ge1-\epsilon D^2,\qquad
2D\Pr(E)\ge \mathbb E|F|-\mathbb E bF\ge(1-2\epsilon D^2)/D.
$$

The last step uses $|F|\le D$ and the pointwise identity $|F|-bF=2|F|\mathbf1_E$, valid also at ties. A zero score gives a constant decision. With $D=2\sqrt{2T}\,B$, (8) and $g_m(\eta m)=\eta m\log(1+1/\eta)$ permit choosing $\eta_p$ so that $\epsilon D^2\le1/4$. Thus $\Pr(E)\ge1/(4D^2)$, proving Theorem 1.

### A dense family with low-rank perturbations

Choose distinct quadratic centres by drawing their off-diagonal entries independently and uniformly over $\mathbb F_p$. Include the zero centre if needed. One balanced cut already has rank $\Omega(m)$ for all nonzero pairwise differences with high probability for up to $\exp(c m)$ random centres. Indeed an $a$ by $b$ matrix of rank at most $k$ has a factorization through $k$ dimensions, giving probability at most $p^{k(a+b)-ab}$ under uniform entries. Take $a=59\lfloor m/2\rfloor$, $b=59\lceil m/2\rceil$ and $k=\lfloor a/4\rfloor$. The failure probability is $\exp(-\Omega(m^2))$ for each pair. The same proof allows every nonzero scalar multiple of each centre, since differences of distinct multiples of one centre are again uniform.

For any centre, a gate can add any unary tables and up to $\alpha m$ products of arbitrary global linear forms in the one-hot bits. A product of two linear forms adds at most two to the cut distance. Each gate can choose its own perturbations **after** the host and the centres are known. With sufficiently small fixed $\alpha$, Theorem 1 forces exponentially many gates. The rank hypothesis here is deterministic once the centres are fixed. Random choice is just one way to produce examples.

### A second tradeoff combining dense and sparse terms

Suppose each gate has an exponent with an arbitrary part on a shared set of $E$ pairs, plus a quadratic part of cut distance at most $r$ from the zero exponent. For fixed **odd** prime $p$, the near-centre expansion replaces every gate by at most $p\exp(O_p(r))$ phases using only the shared pairs and unary terms. Applying the phase-sum form of [the threshold note, Lemma 7 and Section 9.2](A5_joint_thresholds.md#91-a-change-of-basis-with-overlapping-supports) gives the necessary condition

$$
(1+E/n)(\log(2+s)+r)=\Omega_p(n). \tag{10}
$$

At $p=2$ the same conclusion follows if the extra quadratic part is explicitly a sum of at most $r$ products of binary linear forms and arbitrary unary terms, by expanding the $2r$ bits. For the general cut-rank hypothesis at $p=2$, the fourth roots cannot be converted prematurely if the shared support is to stay small. The next paragraph details the modification.

Apply the proof of that restriction lemma to sign products on the shared pairs times unary fourth roots. A phase ratio is $i^P$ with $P$ a sum of unary and pair tables modulo four. Its nonzero anchored components, its neighbourhoods and the one-letter witness argument used there are unchanged. The proof of the witness probability uses only additive inclusion-exclusion, valid modulo four. The local dictionary is still finite. At the final step, factoring out one surviving phase leaves products in the Fourier basis on at most $\delta m$ letters per term. Expand each such product into point indicators, exactly as there. The single factored phase now costs at most two in the unrestricted binary quadratic phase norm by the identity above. This absolute factor is absorbed by reducing the exponent budget of the restriction lemma. The conditioning step of Section 9.2 still uses binary quadratic tests, so (10) holds also at $p=2$.

Unlike (2), this last deduction uses the restriction argument from the threshold note. It leaves the case $E=\Theta(n^2)$ with no extra structure unconstrained.


### Dense centres with a shared set of freely editable pairs

The same restriction can work across several dense centres. This refinement permits both gate-specific low-rank perturbations and arbitrary changes on a common set of pairs. It requires separation **after** accounting for the editable pairs.

Let $\mathcal E$ be a set of $E$ pairs. Let $\mathcal S$ be the vector space of exponents supported on $\mathcal E$ and arbitrary singletons. Write
$$
d_{\mathcal E}(P,Q)=\min_{S\in\mathcal S}d(P-Q-S,0).
$$

**Proposition.** Suppose that every exponent in the Fourier expansion, including any intercept, can be written
$$
P_j=R_{b(j)}+S_j+L_j,\qquad
S_j\in\mathcal S,\quad d(L_j,0)\le r.
$$

Assume $d_{\mathcal E}(R_b,R_c)\ge\beta m$ for distinct centres with a fixed $\beta>0$. Then exact membership requires
$$
(1+E/n)(\log(2T)+r)=\Omega_{p,\beta}(n). \tag{11}
$$
This specializes to (10) with one centre.

**Proof.** Expand all the $L_j$ as in Section 3, obtaining at most $t=T\exp(O_p(r))$ terms after summing over the groups. After factoring out each centre, the residual phases have interactions only on $\mathcal E$. At $p=2$ the unary factors may be fourth roots. Write $K=1+E/m$. We claim that if $K\log(2t)\le c_\xi m$, a **single** restriction of at most $\xi m$ letters ensures that every residual sum $V_b$ has an expansion on the free letters into phases supported on the surviving editable pairs and unary roots, with cost at most $e^{\xi m}\|V_b\|_2$. Here and for the rest of the proof we use uniform norms after restriction. At $p=2$ we keep the fourth roots in the unary factors until after the cross terms have been estimated.

To verify this simultaneous form of [the restriction lemma](A5_joint_thresholds.md#91-a-change-of-basis-with-overlapping-supports), apply its choice of high-degree pins, witness word, isolated coordinates and bases to the **union of all residual lists**, omitting the centre phases. The construction uses only the list of phases and its support graph. It does not use any coefficients. Every pair separated in this construction is also separated within its own group. For each group separately, expand on the selected coordinates in exactly those bases. The dual norm estimate now applies to the actual sum in that group. At each basis index, factor out one surviving residual phase. The remaining Fourier products involve at most $\delta m$ letters per term by the same support argument. Their expansion into point indicators, and then into unary characters, introduces no new pair. Neither do the selected basis functions. The factored phase uses only surviving editable pairs. This proves the claimed support and cost. Point indicators at $p=2$ use signs, which preserve the fourth-root unary dictionary.

Let $B$ be the set of fixed indices. Deleting their rows and columns loses at most $59|B|$ in a cut rank, since the two sides of the cut are disjoint. Thus any two terms in different group expansions, after the centres have been restored, differ by a phase with cut rank at least $\beta m-59|B|$ in its binary or prime-field pair part. Indeed any editable difference on the remaining indices extends by zero to an element of $\mathcal S$. Fixing the removed coordinates contributes only unary terms and constants to the other pair tables. The auxiliary unary fourth roots at $p=2$ do not enter the cut rank and are absorbed into the factors in (7).

By (7), the normalized overlap of two group contributions is at most
$$
\sqrt2\exp(2\xi m-\kappa_p(\beta-59\xi)m).
$$
Choose $\xi$ small compared with $\beta$ and the host discrepancy exponent, and then choose $c_\xi$ small enough that this is at most $1/(2T)$. The argument of (8) bounds the restricted score's full quadratic norm by $2\sqrt{2T}e^{\xi m}$ times its uniform norm, now converting any fourth roots.

Finally each of the two laws in (9) gives the pin event probability within $\epsilon$ of $60^{-|B|}$ because its indicator has cost one. Multiplying that indicator by any phase still has cost at most one. After conditioning, the phase discrepancy is at most $4\epsilon\,60^{|B|}$ as soon as $\epsilon\le60^{-|B|}/2$. On decreasing $\xi,c_\xi$ if necessary, both classes survive and the transfer inequality excludes an exact score. This proves (11).

**A test after arbitrary edits.** For every fixed $\beta>0$ there is $c_\beta>0$ such that an exact score must have two terms with
$$
r<d_{\mathcal E}(P_i,P_j)\le\beta m
$$
whenever $K(\log(2T)+r)\le c_\beta m$. This holds for every choice of $\mathcal E$. Indeed the quotient distance is subadditive because $\mathcal S$ is linear. Reduce $c_\beta$ to make $2r<\beta m$. If the interval were empty, distance at most $r$ in the quotient would be an equivalence relation. Choosing one representative per class gives exactly the forbidden decomposition of the proposition. This also shows that when $E=O(n)$ and $T$ is polynomial, deleting the freedom to distinguish edits on those pairs still leaves differences of linear cut rank.

**A uniform example.** The random centres above have the required separation simultaneously for all choices of at most $\delta m^2$ editable pairs, with a sufficiently small fixed $\delta>0$. For a fixed balanced cut and a fixed modification the same uniform matrix estimate applies. A bound on the number of modifications on at most $\delta m^2$ pairs is
$$
\sum_{\ell\le\delta m^2}\binom{\binom m2}{\ell}p^{59^2\ell}
    \le \exp\big(O_p(\delta\log(1/\delta))m^2\big)
$$
for small fixed $\delta$ and large $m$. Unary terms are irrelevant. A union bound leaves failure probability $\exp(-\Omega_p(m^2))$ for up to $\exp(O(m))$ independent centres and their nonzero scalar multiples, with the zero centre included. In particular with these centres, polynomially many gates and bounded $r$ require $\Omega_p(n^2/\log n)$ editable pairs. If there are more than $\delta m^2$ of them this count already holds. The bound concerns changes relative to the centres, even when the centres themselves use all pairs.


## 5. A binary test surviving every small affine restriction

For signs of quadratic binary polynomials one can retain much sharper constants after a particular literal projection. This test is complementary to (3). It concerns matrices in the **projected variables**. The cut distance on the original letters is not being identified with the polar rank below.

Use the [word-program projection and its modular corollary](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/main.tex#L1064-L1148) in the repository. With high probability there is a projection from $N$ binary variables onto the input letters, each letter depending on at most one bit, that turns image membership into

$$
f(x)=[\,|x|\equiv0\bmod3\,],\qquad
N=n^{(\log_6 2)/2-o(1)} .
$$

Indeed $A_5$ has an element of order three. Under this projection every parity of arbitrary one-letter and pair tables becomes a quadratic polynomial on $\mathbb F_2^N$. Its real two-value output is an affine function of the sign of that polynomial. Include the intercept as a constant phase. Thus a real threshold of $s$ such parities gives a score with at most $T=s+1$ quadratic signs. Here $T$ may also refer to the number in any particular expansion after projection.

Write $B_Q$ for the matrix of the polar form
$Q(u+v)+Q(u)+Q(v)+Q(0)$.
For a real sum of quadratic signs on a binary vector space, let $\Lambda$ be the infimum of absolute coefficient sums over such representations.

**Lemma 4.** Let $V$ be any affine subspace of the $N$-cube of codimension $b$. Inside $V$ use uniform measure on each of the two classes $f=1$ and $f=0$ separately. For $\rho=(2+\sqrt3)/4<1$ and $2^b\rho^{N/2}\le1/12$, both classes occur and their expectations on each quadratic sign differ from uniform on $V$ by at most $8\cdot 2^b\rho^{N/2}$.

**Proof.** Write $\theta=\exp(2\pi i/3)$ and $S(x)=(-1)^{Q(x)}$ on the whole cube. For $a=1,2$ compare two independent points $x,x+h$ under uniform measure. For each fixed $h$, the derivative $Q(x+h)+Q(x)$ is affine in $x$. At every position where $h_i=1$ the magnitude of the one-bit average of the resulting factor is at most $\max(|\cos(2\pi/3)|,|\sin(2\pi/3)|)=\sqrt3/2$. Consequently

$$
\left|\mathbb E_x S(x)\theta^{a|x|}\right|^2
\le \mathbb E_h(\sqrt3/2)^{|h|}=\rho^N .
$$

Any quadratic on $V$ extends to the ambient space using affine coordinates. The indicator of $V$ is an average of signed linear characters of total coefficient norm one. These characters preserve the quadratic sign class when multiplied into $S$. Dividing by $2^{-b}$ gives the bound $u=2^b\rho^{N/2}$ on the corresponding mixed expectations on $V$.

The identity $f=(1+\theta^{|x|}+\theta^{2|x|})/3$ gives $|\mathbb E_V f-1/3|\le2u/3$ and $|\mathbb E_V Sf-\mathbb E_V S/3|\le2u/3$. In particular both class probabilities are at least $1/4$. The covariance is at most $4u/3$, giving the stated bound after division by either class probability.

**Theorem 5.** Let the restricted score decide $f$ exactly on $V$. Put $h_2=\log_2(2T)$ and $\sigma=-\tfrac12\log_2\rho>0$. Whenever $r\ge0$ and

$$
b+r+h_2+5\le \sigma N, \tag{12}
$$

there must be two restricted terms whose difference has polar rank in

$$
\boxed{\qquad (r,\ 2r+2h_2]\ .\qquad} \tag{13}
$$

The quantifier includes affine subspaces chosen after seeing all the gates, with arbitrary changes of basis on the remaining variables. Numerically $\sigma\approx0.0500157$. For example, for polynomial $T$ and sufficiently large $N$, one may simultaneously allow $b\le N/50$ and every $0\le r\le N/50$. These fractions refer to the $N$ projected bits, which are fewer than the original $n$ seed letters.

**Proof.** For a quadratic sign of polar rank $d$, every Walsh coefficient has magnitude zero or $2^{-d/2}$. Indeed its squared magnitude is a derivative average. Averaging over the base point kills every direction outside the radical of the polar form. On that radical the remaining sign is a character, with average zero or one. Parseval then gives exactly $2^d$ nonzero coefficients.

Suppose (13) is empty. Polar rank of differences is subadditive, so distance at most $r$ defines classes. Select one representative exponent per class. For class $j$ of size $t_j$ write the score contribution as $F_j=(-1)^{Q_j}U_j$. Each Walsh support of $U_j$ is contained in the union of at most $t_j$ supports of size at most $2^r$. Its coefficient sum is bounded by $2^{r/2}\sqrt{t_j}\|F_j\|_2$.

The normalized overlap of two such contributions is at most

$$
2^{r-d/2}\sqrt{t_i t_j}
\le \sqrt{t_i t_j}/(2T),
$$

where $d>2r+2h_2$ is the polar rank between representatives. Sum over the off-diagonal pairs using $(\sum_j\sqrt{t_j}\|F_j\|_2)^2\le T\sum_j\|F_j\|_2^2$. This gives $\sum_j\|F_j\|_2^2\le2\|F\|_2^2$ and hence

$$
\Lambda(F)\le \sqrt{2T\,2^r}\,\|F\|_2 .
$$

The transfer inequality of Section 4 with $\epsilon=8\cdot2^{b-\sigma N}$ now forces a positive probability of error, since $\epsilon(2T\,2^r)\le1/4$ under (12). The zero score also fails. This proves (13).

**Consequences.** For polynomial $T$, even after restricting to codimension at most $\sigma N/2$, there are $\Omega(\log N)$ distinct positive polar ranks among the differences. Start at zero and iterate $r\mapsto 2r+2h_2$. Taking the first interval on successive subspaces gives a more concrete certificate.

Choose two terms with restricted positive polar rank at most $2h_2$. Restrict further along the radical of their difference at cost at most $2h_2$ in codimension. This makes their difference affine. At most one further affine constraint makes it constant. Combine the two terms into a single term, allowing cancellation. Repeat as long as (12) holds at $r=0$, keeping the original $T$ as an upper bound. An exact polynomial-size score would allow at least $\Omega(N/\log(2T))$ successive such eliminations before the rank test can run out of budget. Every chosen difference is nonzero as a polar form on the current subspace, where all previously chosen forms vanish. Thus the original polar matrices must span dimension $\Omega(N/\log(2T))$ over $\mathbb F_2$. This gives a necessary dimension estimate for the projected quadratic score.

There is also a sparsity consequence in **every** affine coordinate system of the projected space. If the quadratic parts on $V$ use a union of $E'$ pairs in that coordinate system, the restriction argument of [the threshold note, Lemma 7](A5_joint_thresholds.md#91-a-change-of-basis-with-overlapping-supports) with two-letter alphabet applies. For $b\le\sigma N/2$ it yields

$$
(1+E'/N)\log(2T)=\Omega(N). \tag{14}
$$

Indeed that argument fixes at most $\xi (N-b)$ additional coordinates and gives norm at most $e^{\xi(N-b)}$ times the uniform $L^2$ norm if the left side is small enough. These fixes are affine constraints in the original binary variables. Lemma 4 continues to apply if $\xi>0$ is small enough to absorb both the codimension increase and the squared norm cost. This contradicts exactness by Section 4. In particular a simultaneous change of linear coordinates making all the matrices sparse would suffice to disqualify a family, even if the original matrices were dense.

## 6. A separate application to the nine-letter model

The experiment here is the one in [A real threshold of arbitrary one-hot parities, Sections 1–2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/threshold-votes.md#1-statement). There are $m=100n^2$ independent ordered nine-tuples. Public letters are the products of the hidden letters along the tuples. The two labels prescribe identity or nonidentity at a hidden pivot, with equal priors and with the eligibility condition of that note. A nonidentity value may be prescribed in advance. The score is a sum of $T$ products of arbitrary sign tables, including any intercept. This is a different experiment from membership on the regular triple host.

**Theorem 6.** Under the product estimate of [Section 2 of that note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/threshold-votes.md#2-two-facts-about-the-host), with high probability simultaneously for the pivots and votes, for some constant $c>0$,

$$
T\le \exp\left(c\,\frac{n^{5/7}}{\log n}\right)
\quad\Longrightarrow\quad
\Pr[\mathrm{error}]\ge\frac1{64T^8}. \tag{15}
$$

The earlier proof gives $\exp(n^\gamma)$ for any fixed $\gamma<5/14$. The gain in (15) comes from applying (5) directly to the whole score. The dependence on $m$ in (5) matters here.

**Proof.** The product estimate gives discrepancy at most $\exp(-c_0 n^{5/7})$ on all products of one-letter signs, including after eligibility conditioning upon decreasing $c_0$. The failure of eligibility before conditioning has probability $\exp(-\Omega(n))$. Each point indicator is the half-sum of the constant one and a sign, so (5) gives a sign-product expansion of any real score normalized to $\|F\|_2=1$ with cost

$$
D\le\exp\left(C\log(2T)\log(1+m/\log(2T))\right).
$$

For sufficiently small $c$ the discrepancy times $D^4$ is at most $1/4$, and the discrepancy times $D$ is at most $1/(8T^4)$. Here the real orthonormal bases can be chosen throughout. Products of signs stay in the same class. Use the [uniform fourth moment bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/threshold-votes.md#4-a-score-cannot-put-all-its-mass-on-a-tiny-set) $\mathbb E_U F^4\le T^8$ proved there by binary restrictions and noise. The first, second and fourth moment comparisons give

$$
|\mathbb E bF|\le1/(8T^4),\qquad
3/4\le\mathbb E F^2\le5/4,\qquad
\mathbb E F^4\le2T^8 .
$$

Hölder gives $\mathbb E |F|>9/(20T^4)$, and
$2\sqrt{\Pr(E)\mathbb E F^2}\ge\mathbb E |F|-\mathbb E bF$ gives (15). The zero score is immediate. The quantitative conclusion is a lower bound on error, which may be small. It does not assert near-random guessing.


## 7. A family that fills every binary rank interval

Let $N=2k$ and put

$$
u_j=x_{2j-1}+\sum_{i>2j}x_i,\qquad
v_j=x_{2j}+\sum_{i>2j}x_i,\qquad
P_t=\sum_{j=1}^t u_j v_j,\quad 0\le t\le k
$$

over $\mathbb F_2$. The transformation is upper triangular and invertible. In the $x$ coordinates $P_k$ has every pair interaction. Indeed each product supplies the within-pair edge and all edges from that pair to later variables. The square of the remaining sum supplies only unary terms. In the $u,v$ coordinates the entire family uses just $k$ disjoint pairs. Thus (14) rules out this family for exact representation, despite complete pair support in the first coordinates.

Nevertheless, on **every** affine restriction of codimension $b$ the polar rank of $P_k$ is at least $N-2b$, since restriction of both arguments can lower rank by at most $2b$. The ranks start at zero and change by at most two at each step. They are even. Consequently the differences from $P_0$ reach every even rank up to $N-2b$ rounded down to an even integer. In particular every required interval (13) is occupied for this list. One cannot prove the full lower bound by demanding an empty interval of these lengths for every polynomial list.

One can also append every quadratic monomial $x_i x_j$. The polar forms then span all alternating forms, and this remains true on every affine subspace by extension of bilinear forms. In any coordinate system on that subspace the union of pair supports is therefore complete. The enlarged list meets both the interval and support requirements. This observation concerns the limitations of **tests on the list alone**. It supplies no choice of weights deciding the target. An argument using the particular score or its class labels might give additional restrictions.

## 8. Verification and dependencies

The companion script [check_dense_rank_scales.py](check_dense_rank_scales.py) uses Python 3.10 or later with the standard library and assertions enabled. It tests the adaptive expansion with exact rational arithmetic, the block dual estimate, the fourth-root conversion, polar ranks and Walsh support sizes, the binary derivative bound, the grouped norm estimate and the example above. It does not test the asymptotic host statements.

A run on Python 3.12 gave the following counts.

| Test | Count |
| --- | ---: |
| Reconstructed values of unary product sums, including exact cancellations | 1,815 |
| Dual norm checks on two nearly orthogonal block vectors | 160 |
| Fourth-root identities | 4,097 |
| Quadratic Walsh spectra and mixed expectations on four bits | 1,024 |
| Grouped real scores on sixteen bits | 625 |
| Subspaces of codimension at most two on six bits | 715 |
| Rank-loss checks after edits and pins on eight bits | 3,552 |

Theorems 1 and 5 use the indicated results in the repository's [quadratic test paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/quadratic-tests/README.md) and [image paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/README.md) respectively. The additional sparse tradeoffs (10), (11) and (14) use the restriction argument of the threshold note. Theorem 6 uses the product and fourth moment estimates in the nine-letter note. In particular the independent-row application makes no change to the regular-host model in Theorem 1.

There is a related rank-versus-coefficient question for stabilizer states. The code-clustering and projection methods in [Improved bounds on stabilizer extent and Clifford rank](https://arxiv.org/abs/2610.06819) address general stabilizer decompositions. Our short expansions in Lemma 3 assume tensors from a fixed finite dictionary of one-letter factors. We use them only after a rank reduction or directly on one-letter products. We obtain no dimension-free estimate of the form (4) for arbitrary sums of unrestricted quadratic phases.

All arguments here are submitted for independent review. No priority claim is made.
