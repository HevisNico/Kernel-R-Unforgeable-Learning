# Linear outputs, unions of classes and the cost of one missing gate

**Proof notes for [The cost of producing intermediate states](../state-production.md)**

Rigidity constrains the actual low-cost producer and decoder used on the whole row cube. Minimization on a promise alone does not determine the behavior of another implementation off that promise.

Part I checks the argument and its assumptions. Part II proposes three extensions for review.

| Question | Result of the additional argument |
|---|---|
| Which linear outputs can one circuit recover on a union of classes? | For a binary matrix $P$, the answer depends on whether $P\ell$ is constant across the labels. If it is constant, the exact cost is the number of nonzero columns of $PA$. Otherwise the cost exceeds $M$. |
| What does equality in the cubic dimension bound force? | On every feasible leaf of an optimal producer, after the binary restriction, the final constraints reduce to one affine equation per active triple. |
| What happens with one fewer production gate? | On one fixed class, under the fair identity-bit prior of §2, the optimal probability of exact vector recovery with $m-1$ production gates is $7/8$ up to exponentially small error. |

Part III records finite checks of specific algebraic steps.

## I. Scope and proof details

Write $E$ for eligibility, $K=n^{4/7}$, $s=\lceil\sqrt n\rceil$, $M=\lfloor\kappa K\rfloor$ and $20\kappa<c$, with $c$ from (2). The host is fixed once the high-probability properties hold. The row cube is $G^t$ with $G=A_5$. All circuit calculations are binary.

### 1. Production cost and its domain

Let $a$ be the minimum number of nonterminal ANDs, and $b$ the minimum production cost of a state admitting a quadratic decoder. The cycle in (1) is

$$
\Pi(f)\le a\le b\le \Pi(f).
$$

- Every AND with a path to another AND can be kept together with its affine inputs. All the contributions $Bw$ are then available by XOR, including the case of canceling paths.
- Attaching a quadratic decoder to a producer adds only terminal products. All new nonterminal gates must come from the producer.
- A producer for $R_D=Bw$ allows the original AND inputs to be reconstructed as affine expressions. Their pairwise products and the original output sums supply the decoder on the same promise.

The $N+2p$ one-output bound follows after substituting all affine state outputs in terms of the $p$ product bits. A quadratic on $N+p$ bits needs at most one product per first variable. The vector version counts the common producer only once. Polynomial-size affine maps compile into polynomially many binary XORs. This is a nonuniform equivalence.

**Scope of rigidity.** If only $\Pi(f|_{\mathcal C})$ is bounded, a different implementation can be changed outside $\mathcal C$ at arbitrary expense. If the bound applies to $\mu(R_D)$ only on the eligible promise, the redesigned implementation agrees there, but its values on other row arrays need not be the original circuit's.

### 2. Conditional comparison, transcripts and advice

For a fixed branch, the first input of the next AND is affine in the original indicators. Fixing it makes the gate output zero or the other affine input. Induction gives at most $2^p$ leaves. Each leaf is an intersection of affine equations with the row cube. The row cube itself need not be an affine space.

For a fixed output or adaptive transcript, all answer equations are fixed along that path. The conjunction on one leaf has quadratic phase weight at most one by binary character orthogonality. The leaves are disjoint. Thus each atom has discrepancy at most $2^p e^{-cK}$, and the total variation bound in (3) is valid, even with a spare factor of two for positive output length.

Let $\nu_n=\max_a\Pr(E^c\mid Z_J=a)$. The pinned $s=o(n)$ positions perturb each expected letter count by at most $s$. Concentration of the other counts, with a union over the 60 letters, gives $\nu_n=e^{-\Omega(n)}$ as an upper bound. Conditioning a law on $E$ changes it by at most the excluded mass in total variation. Uniformity in $a$ allows averaging under any prior on the block with independent uniform letters outside it.

The score bound uses independent centered summands with range length one after freezing the reference signs. The stated Hoeffding exponent follows. For exact recovery of even one bit, the two opposite fixed blocks must give almost point masses at opposite outputs. Both cannot be close to the same reference distribution.

**Message length in §2.** The $1/2+o(1)$ bound uses $2^{s-1}$ possible messages. These are input-dependent messages. With all unpadded strings of length at most $s-1$ there are $2^s-1$ possibilities. The pointwise conclusion still holds since

$$
(2^s-1)(2^{-s}+e^{-\Omega(K)})=1-2^{-s}+o(2^{-s})<\Pr(E).
$$

The stronger half-success bound should be stated for fixed length. Sending $F$ itself assumes the typical-host uniqueness property when the sender sees only the public data.

### 3. Classes, rigidity and price of the label

In the two versions let $r=s$ or $r=1$, using the corresponding rows of $A$. The balanced bits of independent public rows are independent fair bits. Three differences annihilate all quadratic phases and leave mean $3/4$ per active cubic. Three squarings explain the eighth root in (4). The factor $3^m$ is valid. In fact the branch argument gives quadratic phase weight at most $2^m$ for each sign of a linear combination of $H$, by multiplying the cell indicator by the quadratic sign on that cell.

The division by the mass of one label costs $O(2^r)$, which is absorbed because $r\le s=o(K)$. Imposing eligibility after selecting a class also costs at most $O(2^r\nu_n)$. No independence between the label and eligibility is required.

For the rigidity comparison in §3, the witness block $a$ can depend on $v$. All estimates are uniform. With the original constants, the logarithm of the larger error term after multiplication by $60^{M+2}$ is at most

$$
-cK+\kappa K\big(\ln 60+\ln 2+\tfrac12\ln 3\big)+o(K).
$$

The parenthesis is below $5.34$, so the stated margin $20\kappa<c$ suffices. A maximal block monomial of the anchored indicator expansion survives every fixing outside its support. A nonzero discrepancy of degree at most $M+2$ therefore has independent mass at least $60^{-(M+2)}$. This makes the passage from small probability to equality everywhere valid.

The dimension proof also works in characteristic two. The determinant gives the polar trilinear form of each cubic. The identity on triples of basis vectors extends by trilinearity to the rational function field. One should extend this form, without assuming that arbitrary Boolean polynomial identities extend to larger fields. Part II gives details including equality.

XOR subadditivity applies to $L=F+H$ and $F=L+H$. Hence $|\Pi(L)-\Pi(F)|\le m$ on the same full promise. The stated multiplicative bounds follow. The class example rules out deriving an $\omega(K)$ lower bound for **all** promises from comparison at this scale with an unspecified positive constant. Other properties specific to the full input distribution could still matter.

### 4. Code construction and appendix

The message basis in §5 consists of $d$ vectors linearly independent over $\mathbb F_2$ in the polynomial space. This space has binary dimension $hN/2\ge d$. The constant polynomial one maps to the all-ones vector. Minimality of $h$ gives $h2^h=O(d)$. At each greedy inner-code step at most $2^h e^{-h}<1$ of all candidates are excluded. The polynomial evaluation distance and inner distance yield relative distance at least $(1/2)(2h/(8h))=1/8$. Tensoring multiplies the relative distances, retaining independent rows preserves the lower bound, and repetition preserves relative distance.

The repeated copies can be XORed before contraction along eight axes. The work is $O(m+l^9)$ and $4/7-9/16=1/112>0$. Thus the linear-size claim holds asymptotically. The small exponent gap and large constants give no practical size threshold.

The appendix uses the [refinement of the quadratic comparison](quadratic-certificates.md). The $4/7$ calculation uses the freedom to lose a small constant fraction of the initial rank. The relevant checks are as follows.

- Fix $\lambda,\delta$, then $\nu$, then $\eta$. Three hits of a row in $B$ have expected total count $O(n^2(H_0/n)^3)=O(\eta^3 n^{5/7})$. For mean at most $N_0/4$ the tail at $N_0$ is bounded by $(\mathrm e/4)^{N_0}$. This absorbs all $\exp(O(H_0\log n))$ choices.
- The remaining ordered-pair probability is $O(n^{-27/7})$. The $O(n^4)$ choices yield the factor $O(n^{1/7})$. For a matching, count disjoint pairs before imposing the maximum-degree event. The factorial in the denominator yields $\exp(-\Omega(N_0\log n))$.
- On the degree-two event, endpoints of a maximal matching of size below $N_0$ and their neighbors account for at most $6N_0$ names. The three-hit names and the pairs sharing four indices add at most $N_0+2N_0$. Taking $9\cdot59\nu<1/4$ suffices for the scalar rank loss.
- Each pivot costs $O(R/H_0)$ rank. Stopping at a small constant times $H_0$ leaves the residual union inside $11L_0$. The independent-minor thinning and the induced matching then lose only constant factors. The modulus-four lift still uses the diagonal of the integer lift. The ten Cauchy–Schwarz steps only change constants.

These checks use the earlier single-row, extraction and bilinear arguments. The appendix is a valid modification of that proof with those dependencies in place.

### 5. Complexity consequence

A polynomial-size decision circuit for completion with pins can be used polynomially many times in sequence, trying at most 60 values at each position. The resulting circuit recovers a compatible word on the promise. Typical-host uniqueness then gives the intended $F$ and $L$. A superpolynomial production lower bound on the full promise would contradict the asserted nonuniform containment. No such lower bound is established here. In particular, the class construction does not settle P versus NP.

## II. Further deductions proposed for independent review

Keep the manuscript's constants and either label length $r$. Write $u_j(y)$ for the product of the three balanced bits in triple $j$, $H=Au$, and $L=F+H$. In the one-bit version $A$ consists of its first row. Fix a binary matrix $P$ with $r$ columns. It specifies which linear combinations of the identity bits must be recovered. Set

$$
B=PA,\qquad I=\{j:B_{*,j}\ne0\},\qquad d=|I|.
$$

Here $d$ counts active triples, independently of the code dimension in §5 of the manuscript. For a nonempty label set $S\subseteq\mathbb F_2^r$ put $\mathcal C_S=\{E,\ L\in S\}$.

### A. Transfer of a whole class to independent rows

Use the fair prior of §2 on the hidden block. The pinned letters are independent, each equally likely to be the identity or one fixed nonidentity. All remaining letters are independent uniform group elements. Thus $F$ is uniform before conditioning on eligibility or the label. Write $\Pr_*$ for this law and $\Pr_U$ for the independent public rows.

Fix **one** actual producer and decoder $D$ of cost $p\le M$ and any function $g$ of $F$ with the same output type as $D$. Define

$$
\Delta=2^r\left(\nu_n+2^{p+m}e^{-cK}\right).
$$

For every label $\ell$,

$$
\left|2^r\Pr_*[E,L=\ell,D(Y)=g(F)]
-\Pr_U[D(U)=g(H(U)+\ell)]\right|\le\Delta. \tag{A}
$$

The label-mass estimate is $|2^r\Pr_*[E,L=\ell]-1|\le\Delta$. Subtraction therefore gives the analogue of (A) for a failure event with upper bound $2\Delta$.

**Proof.** Fix $F=f$. The two output conditions become $H=f+\ell$ and $D=g(f)$. A joint producer for $H,D$ costs at most $m+p$, so this atom has weight at most $2^{m+p}$. The label atom alone has weight at most $2^m$. Averaging over the possible fixed hidden blocks is allowed by (2). Imposing eligibility costs at most $\nu_n$. Sum over $f$ after multiplying the fair-prior expression by $2^r$. In the independent experiment exactly one $f=H(U)+\ell$ survives. This proves (A) and the label-mass estimate.

Consequently, the conditional success probability differs from the independent experiment by at most $2\Delta/(1-\Delta)$. The same conditional bound applies to failure. With the allowed constants even $2\Delta<60^{-(M+2)}$ eventually.

If $D$ is exactly correct throughout a class, (A) and the label-mass estimate give independent failure probability at most $2\Delta$. Each coordinate of $g(H+\ell)$ has block degree at most $3r$, by writing the Boolean function $g$ in multilinear form. Since $3r=o(K)$ and $p\le M$, the discrepancy has degree at most $M+2$ eventually. The support bound in the manuscript yields the stronger rigidity statement

$$
D(y)=g(H(y)+\ell)\quad\text{for every } y\in G^t. \tag{B}
$$

This holds even for nonlinear $g$. Exact correctness on the whole class was used to obtain zero error under the fair prior. The conclusion (B) has no remaining distributional qualification.

### B. Exact cost on arbitrary unions for linear outputs

For all sufficiently large $n$ on the hosts in question,

$$
\boxed{
\begin{aligned}
\Pi(PF\mid\mathcal C_S)&=d &&\text{if }P\ell\text{ is constant on }S,\\
\Pi(PF\mid\mathcal C_S)&>M &&\text{otherwise.}
\end{aligned}}
\tag{C}
$$

If two labels give different $P\ell$, (B) would force two different outputs at every point of the same row cube. If $P\ell=w_0$ on $S$, the decoder $Bu+w_0$ works. It uses one nonterminal product for each active triple. For $d=0$ the output is constant on the promise and the cost is zero.

To prove the matching lower bound when $d>0$, suppose a producer used $p<d$ ANDs. Apply (B) to one class. Fix all rows outside the $d$ active triples. In each active row choose representatives for the two values of the balanced bit. Restricting to these choices gives a binary cube with $3d$ coordinates. Every row function is now affine. A nonempty leaf has an affine direction space $W$ of dimension at least $3d-p$.

On that leaf every coordinate of $Bu+w_0$ would be quadratic. Its third differences must vanish. Writing subscripts for three-coordinate blocks gives the vector identity

$$
\sum_{j\in I} B_{*,j}\det(v_j,w_j,z_j)=0
\quad\text{for }v,w,z\in W. \tag{D}
$$

This vector step matters. For example, with columns $(1,0),(1,1),(0,1)$, every nonzero binary row combination uses only two triples. Together the outputs require all three.

Extend scalars to a rational function field in two disjoint sets of indeterminates. Contract the outputs in (D) with a generic coefficient vector. Each active column receives a nonzero scalar coefficient since it is a nonzero binary vector. Take $v$ to be a generic linear combination of a basis of $W$. Every block on which $W$ projects nontrivially then has $v_j\ne0$.

If there are $a$ such blocks, fixing $v$ gives an alternating form on $3a$ coordinates of rank $2a$, with radical spanned by the $a$ separate block copies of $v_j$. The extended space $W$ is totally isotropic. Its image in the nondegenerate quotient has dimension at most $a$, and its intersection with the radical has dimension at most $a$. Therefore

$$
3d-p\le\dim W\le2a\le2d.
$$

This contradicts $p<d$. The extension is legitimate because (D) holds on all basis triples before scalar extension. This proves (C).

For one class and a nonzero binary row $\lambda^\top$, (C) gives the exact cost $\operatorname{wt}(\lambda^\top A)$. For the whole vector and for the first output the active set contains every triple, recovering $m$ in the manuscript.

### C. Structure of the optimal leaves

In the equality case $p=d$, each nonempty leaf has $\dim W=2d$ and $a=d$. The dimension bound above is tight in both terms. Hence the extended $W$ contains the entire radical. In particular it contains the vector supported on block $j$ with value $v_j$ for every $j$.

Let $w_1,\ldots,w_{2d}$ be an original binary basis and $v=\sum_i t_i w_i$. For the projection $\pi_j$ keeping only block $j$, the inclusion $\pi_jv\in W$ over the extension implies $\pi_jw_i\in W$ over the binary field for each $i$. To see this, apply any binary linear functional annihilating $W$ and compare coefficients of the independent $t_i$. Thus $W$ is the direct sum of its block projections.

A three-dimensional projection would contain a full coordinate block. Three vectors supported on that block would contradict (D), since its column is nonzero. All projections have dimension at most two and their dimensions sum to $2d$. Each therefore has dimension two.

After the binary restriction, each feasible final leaf is a Cartesian product of affine planes in the active triples. Equivalently, its equations can be reduced to one nontrivial affine constraint per triple. This concerns the final cell. Individual branch queries may mix triples. Each leaf has $2^{2d}$ points, so the partition has exactly $2^d$ nonempty leaves.

### D. Sharp error with one fewer production gate

Take $d>0$ and fix a label $\ell$. Under the **fair identity-bit prior** of §2 the optimum over actual decoders with at most $d-1$ production gates obeys

$$
\left|\max_D\Pr_*[D(Y)=PF\mid E,L=\ell]-\frac78\right|
\le e^{-\Omega(K)}. \tag{E}
$$

To see this, first work under independent public rows. In every binary restriction used above and on every feasible branch, $\dim W>2d$. If all the target coordinates were quadratic on the leaf, (D) would give a contradiction. At least one coordinate of the discrepancy thus has degree exactly three in affine coordinates of the leaf. The coordinate may depend on the leaf. A nonzero binary polynomial of degree three has support fraction at least $2^{-3}$, by fixing all variables outside a maximal monomial. The vector therefore fails on at least one eighth of each leaf.

The binary restrictions give a uniform-row bound because $b$ is balanced. Independently for each active row choose one uniform representative of each bit value and then a fair bit to select the row. This produces a uniform group element. Independently choose uniform values for all remaining rows. Averaging over the representatives and remaining rows gives failure probability at least $1/8$ under $U$.

For equality, omit any single active triple in the decoder $Bu+w_0$ with $w_0=P\ell$. The output is wrong exactly when all three of the omitted bits equal one, which has probability $1/8$ under $U$. Its column is nonzero. This uses $d-1$ production gates. Applying (A) to both bounds gives (E). For $P$ the identity, $d=m$.

**Why the prior matters.** Under uniform group letters the first identity bit is one with probability $1/60$. In the two-class version a constant zero predictor has success $59/60+O(e^{-\Omega(K)})$ in each class, by the conditional label estimate. Thus (E) cannot be asserted under that prior. A weaker lower bound on failure still follows for $p<m$ in the two-class version. The two independent-row error masses at $H=0$ and $H=1$ sum to at least $1/8$. Before dividing by the label mass, each receives its corresponding hidden-bit probability, at least $1/60$, up to exponentially small comparison and eligibility errors. Dividing by $1/2+O(e^{-\Omega(K)})$ gives failure at least $1/240-e^{-\Omega(K)}$.

### E. Best average success on a union of classes

For $S\ne\varnothing$ define $n_w=|\{\ell\in S:P\ell=w\}|$. Under the same fair prior, for the full budget $M$,

$$
\left|\max_D\Pr_*[D(Y)=PF\mid\mathcal C_S]
-\frac{\max_w n_w}{|S|}\right|\le e^{-\Omega(K)}. \tag{F}
$$

Sum the unnormalized estimates in (A) over $S$ and divide by the sum of the label masses. The error stays at most $2\Delta/(1-\Delta)$ because the same factor $|S|$ multiplies the error allowance and the reference mass. For a fixed $U$, the value $D(U)+PH(U)$ can match $P\ell$ for at most $\max_w n_w$ labels. A decoder $PH+w_0$ attaining the most frequent value uses at most $m$ production gates. For the entire vector this gives $1/|S|$ up to the stated error. For two distinct full labels, one circuit therefore succeeds on at most half of their fair-prior mixture, up to that error, even if it is never exactly correct on either whole class.

These deductions use the conditional comparison and the particular class construction. The constants in the errors need not agree with the manuscript's constants. None of the deductions changes the polynomial order of the full-promise lower bound.

## III. Reproducible finite checks

The random examples below may differ from the original experiments.

| Step | Scope | Result |
|---|---|---|
| Third differences above the dimension limit | All binary subspaces of dimension $2m+1$ for $m=1,2,3$ | None of the 1, 63 and 43,435 subspaces passed the vanishing test. |
| Equality classification | All binary subspaces of dimension $2m$ for the same $m$ | Exactly 7, 49 and 343 passed, each a product of planes. The three-triple vector example also passed the classification check. |
| Correlation on six bits | Every quadratic up to constant sign, using a Walsh transform | Maximum absolute correlation $36/64$ over 2,097,152 choices. |
| Affine branches | 100 five-AND producers, seven input bits, four terminal ANDs and three outputs | All 12,800 producer/input pairs agreed with symbolic execution across 2,844 nonempty leaves. |
| Code | Binary dimension four over a polynomial construction using $\mathbb F_4$, then two tensor factors | Minimum distances 16 of 64 and 256 of 4,096. All 32 repeated encodings agreed with direct multiplication. |
| One fewer gate | Every affine cut on six bits, allowing an independent quadratic on each half | Maximum success $56/64$ over the paired halves. |
| Unions and linear maps | Four maps and 15 nonempty label sets in the independent model | All 60 examples attain the predicted majority fraction. Omitting one active triple gives $7/8$. |

The finite program does not sample the asymptotic host distribution, verify the earlier reductions by machine, or prove the general statements in Part II. The subspace enumeration uses canonical reduced row echelon bases. The checks for quadratic correlation and for the one-gate relaxation use different calculations.

See the [Python check](../checks/check_state_production.py) and [reproduction guide](../checks/README.md) for the finite experiments.
