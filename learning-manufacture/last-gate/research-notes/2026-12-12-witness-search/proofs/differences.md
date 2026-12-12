# Fixed products, local rank and prediction lists

**Proof notes for [Eight or nine differences for controlling losses](../differences.md) · 12 December 2026**

## Assessment

Part I examines the proposed bound

$$
\delta_{\lfloor c n^{5/7}\rfloor}=0
$$

on the stated random hosts for both promises. The argument gives a stronger pointwise conclusion. Every positive survives every prefix in this range. The second extraction in §§5–6 is the substantive advance over the [previous $2/3$ proposal](loss-and-masking.md). It allows many outside rows to see four active positions. The proof pays for groups of positions that have to be discarded and for the rank of the interactions that remain.

**At $r=n$ the target is $\delta_n<1/n$.** Exact survival already fails below $n$ on these hosts. The sublinear construction in Part II of the [earlier cover supplement](cover-counterexample.md) gives $\delta_{\lceil C n^{7/8}\rceil}\ge e^{-O(n^{7/8})}/\lceil C n^{7/8}\rceil>0$ if that proposed argument is accepted. Even without that supplement, the [cover counterexample](../cover-counterexample.md) gives actual losses in $o(n)$ gates. A positive lower bound on the minimax value is stronger than existence of a loss for one trace.

Combining the two proposed estimates puts the first budget $r_0$ with $\delta_{r_0}>0$ in the range

$$
\lfloor c n^{5/7}\rfloor< r_0\le \lceil C n^{7/8}\rceil .
$$

This interval concerns positivity alone. The linear budget is the first integer-exponent case of the original question. A proof there alone would still leave $d\ge2$. The loss-to-circuit equivalence requires the strict inequality at $n^d$ for each fixed positive integer $d$ at infinitely many sizes for that $d$.

The review separates the original argument from the extensions.

- **Part I** checks the new extraction and the constants in the original proof.
- **Part II** gives a conditional version after fixing products on a linear family of disjoint rows. This permits an arbitrary number of gates using those products and a further $\Omega(n^{5/7})$ gates with unrestricted inputs.
- **Part III** gives a sufficient bound at $r=n$ for traces whose intermediate values on negatives are covered with high probability by a list of predictions. The prediction events may overlap.
- **Part IV** gives two tests of the limits of this approach. In the tagged counterexample the choice of which products to reveal can change the negative prediction error from almost one to exponentially small. Other simple traces still defeat the list condition.

These are paper arguments with finite checks. The unrestricted $r=n$ case and the separation of complexity classes remain open.

## I. Audit of the main note

The numbering in this part refers to [Eight or nine differences](../differences.md). Write $G=A_5$, $t=100n^2$, $B=n^{5/7}$, $L=\lfloor\lambda B\rfloor$, $R=\lfloor\alpha L\rfloor$ and $h=\lfloor\eta R\rfloor$. The pin position $i$ is fixed. Each row has nine distinct positions and its public symbol is their ordered product. On either promise a positive has identity at the pin. A balanced word has $n/60$ occurrences of every letter.

The current binary space $V$ contains the constant, the public indicators and the produced AND outputs. A positive survives if every member of $V^2$ vanishing on the negatives vanishes there. The loss of a step is the set leaving the survivors. The law in $\delta_r$ is chosen before maximizing over normalized traces and individual steps through $r$ gates.

### 1. Balanced law and host estimates

The moment argument in §2 works because a slot appearing once is separately centered after integrating a fresh uniform letter, even when its row has other positions in common with the support. The permutation expansion counts distinct population labels. Each fixed point costs $O(s/n)$ by centering, and the other slots have cycle deficit at least half their number. The normalization $e^{O(s^2/n)}$ is absorbed in $C^s$. After averaging over repeat patterns and frequencies one obtains the stated bound $(C s^{7/2}/n^{5/2})^s$. A sufficiently small fixed $\lambda$ and dominated summation justify (3). The weighted column norm of the Gram error is bounded by the same sum because $|a|-|b|\le |a-b|$. Conjugate symmetry, the zero-frequency equation and the inverse series give a real, normalized density uniformly $1+o(1)$.

For the host estimates the important quantifier is uniformity before choosing the quadratic. Marking every name of a tuple with defect at least $2k$ has bounded expected cost for $k=2,3,4$. A tuple containing even one regular name therefore has defect at most $2k-1$. In particular the third row is allowed to be marked. The base of (5) is bounded by $C w^{19}/n^{14}=O(n^{-3/7})$ for $w\le100L$.

The two bases in (7) have powers $4/7$ and $3/7$ of $n$. At $\ell=\lceil\epsilon R/12\rceil$, the factorial contributes a leading term $(5/7)\ell\log n$ in the logarithm. This leaves an exponent of order $-\epsilon R\log n$, sufficient for the choice of $S$ once $\eta$ is small enough.

The coloring argument in (8) handles repeated use of the same witness. Fix a matching and its witnesses before coloring. If $X$ counts red pairs with a blue witness, then $\mathbb E X=\ell/8$ and $0\le X\le\ell$, so $\Pr(X\ge\ell/16)\ge1/15$. After fixing all blue rows, a red pair costs at most $C(h/n)^8 n^{-5}$ per witness. The eight hits, one outside equality and four further hits use disjoint specified slots apart from the two endpoints of the equality. Summing over the witness and the two red names costs $O(n^6)$. Thus the base is $O(n^{-9/7})$, and disjoint red pairs may be counted independently. The matching tail again covers all choices of $S$.

In §3.3, $h$ exterior positions of degree above 2,000 would give more than $400h$ distinct rows meeting five positions of a set of size at most $41h$. The cap is $205h$. Adjoining all high-degree exterior positions therefore flags only $O(h)$ rows. This bounds the number of exterior neighbors of a surviving auxiliary while allowing many auxiliaries through the same active position.

### 2. First extraction and the compensation

The initial heavy set contains at most $1+18h$ positions. Dropping $\epsilon R$ names costs at most $59\epsilon R$ scalar rank. Each Schur pivot and the subsequent removal of intersecting residuals cost $O(R/h)$. The pivot submatrix in the original matrix is invertible. Removing other indices leaves the updates on the eventual pivot indices unchanged.

The graph in §4.2 has $O(m)$ edges by (5) and the residual multiplicity bound of two. In the large independent minor the expected retained rank is at least $p^2s$, while the expected loss to conflicts is $O(p^3s)$. This uses independent choices of row and column names. In the other branch the Schur correction has rank at most $s$, and any nonzero entry outside the graph would extend the independent minor. Removing its names and neighbors costs at most $2(\Delta+1)s$. Hence the induced matching has linear size and the diagonal-minus-rank bound (9) holds on **every** submatching. This hereditary property is what licenses the later choice of type, orientation and surviving pairs.

The ordered possibilities for $(j,p_E,p_F)$ in §5.1 have counts $25,25,15,3$ at $j=0,1,2,3$. There are 65 ordinary nine-column cases, two compensated orientations and one eight-column case. In the compensated case the smaller pool has three private positions and the other has seven. Choose the compensator nearest to the chosen shared slot among the second row's private residuals. The intervening product $t_0$ is fixed, since no other free slot lies between them. The inverse formulas are

$$
c=t_0^{-1}x^{-1}w\quad\text{when }w=xt_0c,
\qquad
c=wx^{-1}t_0^{-1}\quad\text{when }w=ct_0x.
$$

At fixed $x$, uniform $c$ makes $w$ uniform. After fixing $w$, the left row still sees four uniform variables and the right row only its five right variables. The compensator is private to the right row. A third row may use the common column through either letter, but the raw defect bound limits it to three hits in this pair. Histogram inversion must precede this substitution. The ten-column branch uses the original letters.

For disjoint rows, the only possible five-hit third row meets both sides by regularity. At least one of its hits on the left can be omitted. For the eight-column pair the special matching bound (8) excludes four hits altogether. These facts ensure that each violation in §5.2 needs at least two retained pairs. There are $O(h)$ candidate rows for each kind of violation, even though the number of unflagged four-hit rows can be much larger.

### 3. Second extraction and rank accounting

At eight columns, the complementary four-subsets give $\binom84/2=35$ unordered pairs of outside classes. The two principal-to-auxiliary rectangles are additional. At nine columns only the right principal side and auxiliaries seeing all four left columns matter. A row outside the principal family can meet only four active places, so two such rows cannot cover nine columns. All these assertions use the actual variable dependence of the compensated right product.

Each auxiliary has exactly four active places in $W$ and five places outside $W$. Every auxiliary touches at most four original pairs. Its five outside positions have at most $5D_0$ incident auxiliary names counted with multiplicity. For example $C_3=8+40D_0$ bounds the number of new groups listed per pivot, allowing for two auxiliary endpoints. Charging this number to the **original pairs** is valid even when deleting all names of those groups removes a large number of scalar coordinates.

If a rectangle supplies $b$ pivots, a principal at eight columns can use its inactive shared position as its fifth reserve slot. Its original partner is absent because the relevant rectangle has an auxiliary side. The same-pivot auxiliary sees only complementary active slots inside $W$. At nine columns the principal is on the right and its five private right slots suffice. For an auxiliary remove its intersections with the other pivot endpoint. At least six slots remain. They avoid the pin, the other pivots' groups and their exterior slots. This proves privacy against **all** names of that pivot minor. In particular it survives re-pairing.

For any cross pair of reserves one side has at least six slots. When there is one potential five-hit offender, it must touch that side as well. This gives a valid choice of two quintuples for each newly matched pair. The repeated independent-minor or induced-matching argument is justified on the original pivot minor. Its graph has $O(b)$ edges by (5). In the matched case an outside conflict requires two pairs, so small constant retention and then a small enough independent-minor cutoff preserve $\Omega(b)$ rank. No expansion of the other rectangles occurs in this branch.

If all rectangles stop early, discard the union of their lists. In every rectangle the survivors form a submatrix of the terminal unpivoted indices. On those indices the original matrix is the sum of the restricted rank-one updates, since the terminal matrix is zero. Its rank is therefore below $b$. Summing over rectangles gives at most $37b$. The masks of lost auxiliaries only shrink when pairs are frozen. No new covering interaction is created. For the principal minor (9) gives at least $k-k/4-s\ge k/2$. Expanding the other interactions **before** the column differences costs at most $2^{37b}$, by the binary Fourier identity in §6.2.

### 4. Constants and consequences

The order of choices is consistent. Choose $\lambda$ for the moment estimate and $\alpha$ for the low-rank expansion. With a fixed sufficiently small $\epsilon$, choose $\eta$ for the uniform matching estimates. After graph trimming, the small-independent-minor branch gives a matching of size at least a constant times $m$, uniformly for all sufficiently small $\xi$. Thus $c_2$ can be fixed before shrinking $\xi$. The exponent $\gamma'$ of the principal term after up to nine square roots depends on $c_2$ and the finite block laws. It is independent of $\theta$. Choose $37C_3\theta<c_2/4$ and $37\theta\log 2<\gamma'/2$. The ten-column branch with $b=\lfloor\theta h\rfloor$ keeps a positive constant in its exponent.

The low-rank part uses the integral augmentation ideal for fourth roots. The high-rank part uses the binary ideal for the 59 indicator coordinates. Both satisfy $I=I^2$ by perfection. The support includes zero and spans the whole binary block for each difference order in use. In the affine-system estimate, at least $w/59$ blocks increase the column span of a rank-$w$ system. Revealing in reverse order gives the claimed product of contraction factors. This proves the bilinear estimate after discarding the exponentially unlikely case with too few active coordinates.

With (2), a sound readout after $r$ gates has independent public mass at most $2^r e^{-c_0 B}$. A nonzero anchored coefficient of maximum row support gives mass at least $60^{-(r+2)}$. Their coexistence requires

$$
r\log120+2\log60\ge c_0 B.
$$

Thus every $c<c_0/\log120$ works eventually in (1). At $r=n$ the first upper bound is vacuous. The counterexample comparison in §8 preserves $c_0$ since $B=o(n^{8/9}\log n)$, the density correction is multiplicative for nonnegative functions, and the counterexample budget is $o(n)$.

One editorial correction is needed for Markdown. Use double dollar delimiters for the multiline display at lines 377–382, and keep the final greater-than sign on the preceding line to avoid a block quotation. The inequality itself has the correct direction.

## II. Proposed extension after fixing a linear family of public rows

### 1. Statement

There are absolute constants $a,c_*,b_*>0$ such that, with high probability, the host contains a family $\mathcal B$ of at least $a n$ disjoint rows avoiding the pin, with the following simultaneous property. Take **any** $F\subseteq\mathcal B$, prescribed products $y\in G^F$ and pin value $u$. Let $\mu_{u,y}$ be uniform on balanced words with $z_i=u$ and $Y_F=y$. All these sets are nonempty. There exists a probability law $\nu_{u,y}$ on that fiber with density uniformly $1+o(1)$ relative to $\mu_{u,y}$ such that, for every binary quadratic sign $\phi$ on the remaining public symbols,

$$
\left|\mathbb E_{\nu_{u,y}}\phi-\mathbb E_{U_F}\phi\right|
\le e^{-c_* B},
\qquad B=n^{5/7}.
\tag{A}
$$

Here $U_F$ makes the remaining public symbols independent uniform and keeps $Y_F=y$. The same constants work for all $F,y,u$. This is a proposed extension of the original comparison and of the fixed-row argument in §2 of *Loss and Masking*.

For a trace of any length $r$, let $V_0,V_r$ refer to the raw and final wire spaces, and let $N_{u,y}$ be the balanced words in the fiber with $u\ne e$. Define the extra rank

$$
q_{u,y}=\dim(V_r|_{N_{u,y}})-\dim(V_0|_{N_{u,y}}).
$$

If $q_{u,y}\le b_* B$ for even one such $u$, **every positive with $Y_F=y$ survives this entire trace**, on either promise. In particular one may compute arbitrary functions of $Y_F$, use these as coefficients of other wires, and add up to $\lfloor b_* B\rfloor$ unrestricted gates. The total gate count may equal $n$ or exceed it.

### 2. Selecting the family without assuming independence

Take a pool of $n$ specified row names. Keep a pool row if it avoids $i$, is disjoint from every other pool row and meets every row outside the pool in at most one position. Let $\mathcal B$ consist of all kept rows.

The probability that a random row hits a specified nine-set at least twice is $d_0/n^2+O(n^{-3})$, with $d_0=\binom92(9)_2=2592$. Its probability of any hit is $81/n+O(n^{-2})$. Independence gives a limiting probability $p=\exp(-81-100d_0)>0$ for keeping a prescribed pool name. For two disjoint specified nine-sets a random outside row hits each at least twice with probability $O(n^{-4})$. Avoiding both sets in one pool draw has probability $1-162/n+O(n^{-2})$. Two specified pool names are disjoint and avoid the pin with probability $1-O(n^{-1})$. Consequently the joint retention probability is $p^2+o(1)$. The variance of the count is $o(n^2)$ and its ratio to $n$ tends in probability to $p$. One can take $a=p/2$. This constant is extremely small. The assertion is asymptotic.

Contract the positions of every row in $F$ to a block and leave every other hidden position a singleton. An outside row now uses nine **distinct** blocks, since it meets any retained row at most once. At least $n/2$ raw singleton positions remain with high probability, simultaneously for all $F$, by the same count estimate.

The contracted host depends on the sampled rows. The following exposure argument is essential. For any specified set $T$ of names required to be outside $F$, hide their rows. In the remaining pool form the family of all rows avoiding the pin and disjoint from every other remaining pool row. Ignore all restrictions involving rows outside the pool. Contract this larger family and denote the resulting partition by $\mathcal P_{-T}$. It depends only on the unhidden rows. For every allowed $F$ disjoint from $T$, each block contracted by $F$ is also contracted by $\mathcal P_{-T}$. Hence the latter partition is coarser, its blocks have size at most nine, and the pin is a singleton.

Under this coarsening, equality of blocks and membership in the blocks of specified representatives persist. We count **specified raw slots** satisfying these positive constraints, dropping any distinctness or exclusion conditions that could be lost under coarsening. Conditional on $\mathcal P_{-T}$ and the unhidden rows, the rows in $T$ are fresh independent ordered samples. This gives bounds for the existence of a bad witness for *any* admissible $F$ without paying for the number of such subsets.

### 3. Uniform host properties after contraction

Apply the exposure rule to the witnesses in §3 of the manuscript.

- For the small tuples hide all names of the tuple. A repeated block costs $O(1/n)$ for bounded tuple size. The expected number of tuples bad for at least one $F$ is $O(1)$. Mark all their names. The five-overlap exclusion follows in the same way.
- For (5) hide the specified $5w$ names. Choose $w$ distinct raw representatives of the proposed blocks. Their enlarged union contains at most $9w$ positions. Each hidden row must have five prescribed slots there, at cost $O((w/n)^5)$. This gives (5) with a changed absolute constant.
- For (7) hide the endpoints of the proposed matching. The slots of the required shared blocks are separate from those required to hit the representative set for $S$. Test the former for equality in the enlarged partition, the latter for membership in at most $9|S|$ positions. This gives the same powers in (7).
- For (8) choose a bad matching, its witnessing subset $F$, a representative set for $S$ and witnesses before coloring. As in Part I, with probability at least $1/15$ a submatching of the required size has red endpoints and blue witnesses. For a fixed proposed red submatching hide only its endpoints. All blue rows are exposed. A blue row meets blocks containing at most 81 raw positions in $\mathcal P_{-T}$. In the original partition the four private hits, the two equality slots and the eight slots in $S$ are distinct slots of the two red rows. Impose those same slot constraints in the enlarged partition. The bound is still $C(h/n)^8 n^{-5}$ per blue witness. Summing over witnesses and matchings gives (8). No conditioning on global membership of the red names in the final family is used.

The representatives cost at most $\exp(O(h\log n))$ choices for $S$. The remaining conclusions in §3, including the exterior degree bound, are deterministic. This proves the required simultaneous host event with possibly smaller constants.

### 4. Correcting balance on all fibers

Start with independent random blocks. A contracted block is uniform on the nine-letter tuples with the prescribed ordered product. A singleton is uniform except at the fixed pin. Every coordinate of a contracted block is uniform. More strongly any eight coordinates are independent uniform, since the omitted one is uniquely determined. A complete block is one independent variable even when different public rows read different coordinates of it.

The probability of exact balance in this starting law is at least $c n^{-59/2}$ uniformly in $F,y,u$. Indeed the contribution of the contracted blocks to each count has the correct mean and variance $O(n)$ by independence and bounded size. With probability at least $1/2$ all 60 counts differ from their means by at most $C\sqrt n$ for a fixed sufficiently large $C$. The remaining independent singletons, excluding the pin, number at least $n/2-1$. Stirling's formula gives the stated uniform multinomial lower bound for filling the residual counts. Conditioning on balance produces exactly $\mu_{u,y}$, since the starting law is uniform on its constraints.

For the Gram estimate use Fourier inversion in the 59 independent histogram coordinates with the identity phase set to one. Write $v\in[-\pi,\pi]^{59}$ for the angles. The characteristic function of an unused uniform singleton satisfies

$$
\left|\frac{1+\sum_{j=1}^{59} e^{\mathrm i v_j}}{60}\right|
\le e^{-c\|v\|_2^2}.
$$

Squaring the modulus and retaining only pairs involving the identity gives this estimate via $1-\cos t\ge2t^2/\pi^2$ on the interval. For a support of $s\le 2L$ outside rows there are still $\Omega(n)$ unused uniform singletons.

Let $b$ count nonpin blocks encountered in exactly one slot of the support. The character product is separately centered in each such block since it uses just one of its uniform letters. Inserting the histogram phases, replace the phase of each of these $b$ blocks by that phase minus one. Every term omitted integrates to zero in a centered block. Each difference costs at most $9\|v\|_2$. After the balance normalization the absolute character mean is at most

$$
C n^{59/2}\int_{[-\pi,\pi]^{59}} e^{-c n\|v\|_2^2}(9\|v\|_2)^b\,dv
\le C_1^s(s/n)^{b/2}.
\tag{B}
$$

For the last inequality bound $r^b e^{-cnr^2/2}$ by its maximum $(b/(ecn))^{b/2}$ for $b>0$, then integrate the remaining Gaussian. For $b=0$ use the trivial bound one. Everything is uniform in the prescribed products.

For the specified support $T$, let $v_T$ count repeats or pin hits under $\mathcal P_{-T}$. Then $b\ge 9s-2v_T$ for every admissible $F$ disjoint from $T$. A specified pattern of $v_T$ events costs at most $(Cs/n)^{v_T}$ conditional on the exposed rows. Use (B) with exponent $\max(0,9s-2v_T)/2$. The repeat probability restores at least the missing power of $s/n$. Summing over patterns bounds the expected **supremum** of a single character mean over the allowed $F,y,u$ by $C_2^s(s/n)^{9s/2}$. Summing these bounds over supports and frequencies controls the supremum of the weighted sum in (3). The same small-$\lambda$ and inverse-series argument gives the law on every fiber. In particular the density error is uniform, and every set of at most $L$ outside symbols is exactly independent uniform under its corrected law.

### 5. The column argument with blocks

In the two rank extractions, replace “position” by “block”. Every outside row has nine distinct blocks and the host estimates just proved apply. A selected free variable can be an entire contracted block. A principal product uses a uniform coordinate of that block. Different private blocks are independent. A histogram phase for a block is a single factor of that variable, including the phases for all nine constituent letters.

There is one point requiring a change to the original compensation. The two rows can read different letters of a shared block $X$. Call them $x_E(X)$ and $x_F(X)$. Here $E,F$ label the two principal rows locally, and the set of frozen row names stays fixed. In the compensating block make the letter $c$ read by $F$ a free uniform coordinate. In a nine-letter block this is done by taking seven other coordinates as independent parameters and solving for the last, unused letter. Freeze the seven parameters. For a singleton no extra parameters are needed. Use $x_F(X)$ in the formula for $w$ from Part I. At fixed $X$ the map $c\mapsto w$ is bijective. Upon fixing $w$, $X$ keeps its original law. The whole compensating block now depends only on $X$ and constants.

The left row sees its own uniform $x_E(X)$, the right row has a fixed segment $w$, and any outside row using the compensator sees at most the common left column through it. The two letters of the common block need not agree. The reserve argument for the ten-column branch is performed before the change of variables, exactly as in the manuscript. Thus the same differences, independent block contractions and low-rank expansion establish (A).

### 6. Consequence for arbitrary-length traces

Fix $y$ and a nonidentity $u$. On $N_{u,y}$ delete each gate dependent on the previous span, replacing it by a linear combination there. There are exactly $q_{u,y}$ independent steps. By (A) and the support argument of Part I, for a sufficiently small $b_*>0$ a readout of any reduced prefix of at most $b_* B$ products vanishing on $N_{u,y}$ vanishes on the **whole public fiber** $Y_F=y$.

Inductively each deleted gate agrees with its replacement on that whole fiber. At the deletion step apply the last sentence to the product plus its replacement in the current reduced quadratic readout. Independent gates are simply appended. At the end any globally sound readout vanishes throughout the public fiber. The same applies to every prefix. This proves the rank assertion of Part II.1.

A useful exact corollary for the uniform balanced positive law $\mu_e$ is

$$
\mu_e(P\setminus H(V_r))
\le \Pr_{y\sim (Y_F)_*\mu_e}\left[\min_{u\ne e}q_{u,y}>b_* B\right].
\tag{C}
$$

This holds for every trace, regardless of length. There is no estimate here showing that the right side is small for unrestricted traces.

## III. A sufficient condition at $r=n$ using overlapping predictions

### 1. Predicting states on negatives

For each fiber choose one nonidentity pin $u=u(y)$. Consider a trace with $r$ produced bits $w(x)$. On this fiber, take a list of $M\ge2$ fixed candidate vectors $g_1(x),\ldots,g_M(x)$ for **all** the bits of $w(x)$. Each candidate is the vector of affine outputs of a circuit using at most $p$ AND gates on the remaining public symbols. Its size in XORs is unrestricted. A list can depend on the host, trace and $y$. It is fixed before sampling the remaining hidden letters. A single candidate may be repeated.

Let $E_j=[g_j(x)=w(x)]$, $J=[\sum_j E_j=0]$ and let $\tau_y=\mathbb E_{\mu_{u,y}}J$ be the probability of missing the whole list on balanced negatives of this pin. Average these errors using the **positive** fiber weights,

$$
\bar\tau=\sum_y \mu_e(Y_F=y)\,\tau_y.
$$

Put $\varepsilon=e^{-c_* B}$ as in (A). For every positive integer $d$, the following bound holds for the entire accumulated loss,

$$
\mu_e(P\setminus H(V_r))
\le (1+o(1))\left(
\bar\tau+4e^{-2d/\sqrt M}
+2\varepsilon(15\cdot2^p)^d
+4M2^p\varepsilon\right).
\tag{D}
$$

The uniform $o(1)$ comes only from the multiplicative density comparison on each fiber. No additive density error is charged at the $1/n$ scale.

### 2. Why (D) holds

On a public fiber let $W$ be the least absolute coefficient sum over expansions in binary quadratic signs on its full remaining row cube. This norm is subadditive and submultiplicative because signs multiply by adding the polynomials. Any simultaneous system of quadratic equations has weight at most one by averaging the signs of its linear combinations.

Branching on the first input of each of the $p$ candidate gates gives at most $2^p$ disjoint affine cells. Within one cell all proposed values are affine. Check every gate equation of the original trace with its previous values replaced by the corresponding proposed entries. The equations are quadratic, and acyclicity makes them necessary and sufficient for exact consistency. A final quadratic readout $D$ of the original trace is also quadratic after this substitution. Therefore

$$
W(E_j)\le2^p,\qquad W(E_j[D=1])\le2^p.
\tag{E}
$$

No factor exponential in $r$ occurs here. The cost depends on the proposal, even when there are many equations.

To transfer the probability of missing every candidate, let $t=M^{-1}\sum_j E_j$. Use the Chebyshev polynomials $T_0=1$, $T_1=x$, $T_{d+1}=2x T_d-T_{d-1}$. Define

$$
Z=\frac{M+1-2Mt}{M-1},\qquad
P_d=\frac{T_d(Z)}{T_d((M+1)/(M-1))}.
$$

If no proposal matches, $P_d=1$. At every nonzero number of matches $Z\in[-1,1]$, so $|T_d(Z)|\le1$ by the cosine identity. The denominator is at least $e^{2d/\sqrt M}/2$ by the hyperbolic cosine identity and

$$
\operatorname{arcosh}((M+1)/(M-1))
=\log\frac{\sqrt M+1}{\sqrt M-1}\ge 2/\sqrt M .
$$

Thus $\|J-P_d\|_\infty\le2e^{-2d/\sqrt M}$. By (E), $W(Z)\le7\cdot2^p$. The recurrence gives $W(P_d)\le(15\cdot2^p)^d$ since the denominator is at least one. Comparing the two corrected pin laws through $U_F$ in (A) gives

$$
\mathbb E_{\nu_{e,y}} J
\le\mathbb E_{\nu_{u,y}} J
+4e^{-2d/\sqrt M}+2\varepsilon(15\cdot2^p)^d.
\tag{F}
$$

For the matched part, take a uniformly random member of the binary space of final quadratic readouts vanishing on all negatives of the chosen promise. At each lost point at least one such readout is one. Evaluation is a nonzero functional, hence exactly half the readouts detect that point. The final space contains all earlier readouts. For each fixed readout $D$, the event $E_j[D=1]$ is empty under $\nu_{u,y}$. By (A) and (E) its probability under $\nu_{e,y}$ is at most $2\varepsilon 2^p$. Sum over $j$, average over the readout and multiply by two. This bounds all lost and matched positives on the fiber by $4M2^p\varepsilon$. Combining with (F), using the positive and negative density comparisons only for nonnegative probabilities, and averaging over $y$ proves (D).

### 3. A concrete linear-budget case

Take $r=n$, $M=n$, $p=0$, and $d=\lfloor c_* B/(2\log15)\rfloor$. For any such trace,

$$
\mu_e(P\setminus H(V_n))
\le(1+o(1))\bar\tau+e^{-\Omega(n^{3/14})}.
\tag{G}
$$

In particular, $\bar\tau\le1/(2n)$ gives a strict bound below $1/n$ at every step for large $n$. The lists can overlap arbitrarily. The exponent is $5/7-1/2=3/14$. More generally, for polynomial $M$, the error terms other than $\bar\tau$ decay faster than every inverse polynomial if $(1+p)\sqrt M\log n=o(B)$, by choosing $d=\lfloor c_* B/(2\log(15\cdot2^p))\rfloor$.

The choice of the positive law $\mu_e$ is common to all traces. If the hypothesis on $\bar\tau$ were universal, (G) would imply the desired minimax inequality at $n$. It is a restricted result. Part IV shows why that hypothesis cannot be imposed on arbitrary traces without further changes.

## IV. Stress tests of the linear-budget criterion

### 1. Revealing or hiding the selector in the same example

Use the construction of *A counterexample to the Section 7 covering lemma* with $s_*=\lceil n^{8/9}\rceil$, $k_*=\lceil s_*\log s_*\rceil$, $r_*=Ck_*=o(n)$. Its fixed block $S_*$ contains the pin. Remove from $\mathcal B$ the rows touching $S_*$. This removes at most $s_*$ names by disjointness. Choose its $19k_*$ selector and guess rows $F_0$ from the remaining linear family. This fits asymptotically. The internal verification property on $S_*$ holds simultaneously by the original estimate. The zero-selector side is protected by Part II with $F=F_0$.

For a tag $\theta$, the rare event $A_\theta$ is that the tag equals $\theta$ and the six-bit letter guesses match the block. The ordinary positive law conditioned on this event is $\rho_\theta$. The trace is sound and accepts $1-o(1)$ of this conditional law. Normalization preserves losses, so the complete trace loses $1-o(1)$ of it. One step loses at least $(1-o(1))/r_*$. Meanwhile its entire positive loss set has ordinary mass at most $(1+o(1))2^{-s_*}$.

**Reveal $F_0$.** On every fiber with the wrong tag, all produced values of the original circuit are constant, since every raw verification input is masked. The retained gates of the normalized circuit have the same negative values as before normalization. Thus a single constant vector per such fiber predicts the entire state on negatives. Guess arbitrarily on the other fibers. The negatively measured error with positive fiber weights is at most $(1+o(1))2^{-s_*}$.

**Hide $F_0$.** Fix instead any $F\subseteq\mathcal B$ disjoint from $F_0$ whose rows also avoid $S_*$. This can still be a linear family. On each $Y_F=y$ the conditional comparison of the counterexample remains valid, uniformly in $y$. Indeed the free letters for active selector groups are outside the fixed blocks and $S_*$. In the product law of Part II.4 the histogram normalization still costs only a polynomial factor. The same 19 column differences give

$$
\mu_{e,y}(A_\theta)=2^{-7s_*}(1+O(e^{-\gamma k_*})),\qquad
\sup_\phi\left|\mathbb E_{\rho_{\theta,y}}\phi-
\mathbb E_{\mu_{e,y}}\phi\right|\le e^{-\gamma k_*},
\tag{H}
$$

where $\rho_{\theta,y}=\mu_{e,y}(\,\cdot\mid A_\theta)$ and $\phi$ ranges over quadratic signs. Here $\gamma>0$ may be decreased. The nonzero character terms of the tag-and-guess equality contribute at most $2^{7s_*}n^{O(1)}(1-2^{-18})^{k_*/(4\cdot2^{19})}$ after dividing out the leading coefficient. This proves both estimates. The first implies that the fiber weights under $\rho_\theta$ and $\mu_e$ differ by a uniform multiplicative $1+O(e^{-\gamma k_*})$.

For $M=n,p=0$ use the same polynomial $P_d$ as in (G). Equation (H) transfers the missing-list probability from $\mu_{e,y}$ to $\rho_{\theta,y}$ at cost at most

$$
4e^{-2d/\sqrt n}+15^d e^{-\gamma k_*}
=e^{-\Omega(n^{3/14})}
$$

since $B=o(k_*)$. For the matched part, transfer each $E_j[D=1]$ from $\mu_{e,y}$ at cost at most $e^{-\gamma k_*}$. Its ordinary probability was at most $(1+o(1))2\varepsilon$ by (A). Apply the same random-readout argument. Thus the bound in (G) holds with $\rho_\theta$ on the left and the original $\bar\tau$ on the right, with the same order of error.

Consequently any list of $n$ affine predictions per such fiber for the entire normalized trace has $\bar\tau\ge1-o(1)$. For the prefix through the selected loss it has $\bar\tau\ge(1-o(1))/r_*$. The same trace has exponentially small ordinary loss. This test identifies a genuine dependence on **which** products the predictor is allowed to see.

### 2. A limitation even when every retained product is known

Choose $n$ disjoint pairs of outside row **names** from the complement of the full family $\mathcal B$. For each pair append the product of two fair row bits, where a fair bit is any table on $G$ taking the value one 30 times. Such a bit is affine in the row indicators. All $n$ gates can be computed without using previous products.

Under $U_{\mathcal B}$ the probability that a fixed affine vector of predictions matches the whole output vector is at most $(3/4)^n$. Expand equality by the $2^n$ binary characters. In a term of Hamming weight $j$ the predicted sign is a product of unary signs. Each active pair contributes at most $1/2$ in absolute value. Indeed, condition each unary sign on its fair bit. The two conditional means on either side lie in $[-1,1]$. The largest absolute average of $(-1)^{ab}u_a v_b$ occurs at endpoint signs and is $1/2$. Distinct pairs are independent. Averaging $2^{-j}$ over the characters gives $(3/4)^n$.

Consistency is a single quadratic system, so its corrected negative probability is at most $(3/4)^n+\varepsilon$ by (A). This argument holds on each fiber even if the prediction changes with the fiber. A list of $n$ affine predictions has vanishing success on these negatives. The same conclusion holds after revealing any subset of $\mathcal B$. Even the extra negative rank is $n$, since any nonzero binary combination of the products plus an affine form has independent absolute sign bias at most $1/2$, and hence cannot be zero on the negatives by (A).

These gates can be placed in a prefix of a longer computation. They do not prove a large loss. They show that a general proof cannot demand prediction of every intermediate wire, including wires irrelevant to eventual detection. A useful next question is whether a **particular sound detector catching substantial mass** admits a much cheaper description on the negatives after discarding irrelevant states. Any candidate answer must also survive the tagged example above.

## V. Finite checks and scope

Run `python3 -B checks/check_differences.py` from the [research directory](../README.md) with assertions enabled. The [independent program](../checks/check_differences.py) uses the Python standard library. See the [run record](../checks/README.md) for the environment and results.

- The local enumeration gives all 68 ordered feasibility patterns and counts 37 and one possible extra rectangles in the two layouts.
- The Schur check starts at each of the 512 binary matrices of order three. It takes every possible nonzero pivot and every row and column deletion afterwards. It checks invertibility on the original pivot coordinates and the bound on restricted correction rank at every visit. The Fourier identity is checked for all inputs through dimension five.
- The group calculation constructs $A_5$ by permutations. Both compensation orders are checked on all $2\cdot60^3$ triples. There are 48 seeded difference cubes for the three original layouts and 16 more where the two rows read different coordinates of the shared block. In each case the complete sum must equal the isolated contraction even in the presence of nuisance factors missing a column. This tests the cancellation after unary expansion.
- A binary model with a tag and five free bits tests local negative rank. The positive in each fiber is one corner. A readout isolating this corner must have degree five, so local extra rank two suffices for survival and three can cause loss. This model checks the logic of rank reduction.
- Exact arithmetic checks the approximation polynomial on 1,920 grid values. A binary fixed-block example compares 64 signed balanced counts with convolution of independent block polynomials. All 1,024 affine vector proposals for two disjoint binary products are tested, together with 4,096 substitutions in a triangular trace.

The finite checks do not prove the uniform host estimates, the comparison on all fibers or the unrestricted minimax inequality. The extensions in Parts II–IV require independent mathematical review.


### Recorded output

~~~text
Local types 68 [('compensated', 2), ('eight', 1), ('ordinary', 65)] rectangles [37, 1]
Binary matrices 512, pivot histories 81152 terminal 64657
Bilinear Fourier identities 1365
Ordered compensations 432000
64 cubes, corners [('compensated', 8192), ('eight', 4096), ('ordinary', 8192), ('two ports', 8192)] nonzero [('compensated', 6), ('eight', 7), ('ordinary', 8), ('two ports', 10)]
Local rank cases 1200 protected by rank 625 sharp cost 3
Chebyshev grid tests 1920
Fixed block, pin and character cases 64
Affine lists, individual predictions 1024 best mass 9/16 substitution checks 4096
~~~
