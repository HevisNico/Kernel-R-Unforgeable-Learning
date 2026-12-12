# Parity repair, disjoint supports and lists fixed in advance

**Proof notes for [What survives one more gate?](../parity-repair.md)**

Part I checks the exact lower bound and the adaptive tradeoff. Parts II and III propose additional deductions for review. Part IV records the finite checks.

The key limitation can be made quantitative. On either class, one more gate can destroy at least

$$
\binom{2a-1}{a-1}
$$

pairwise disjoint parity certificates simultaneously. Just before that gate, every quadratic readout must fail on at least $511\binom{2a-1}{a-1}$ eligible words of that class. A readout can nevertheless have exponentially small fractional error there. Counting surviving certificates, even disjoint ones, cannot justify a one-gate induction.

## I. Audit of the manuscript

The host consists of ordered products of nine distinct hidden positions in $A_5$. A typical host has $100n^2$ independent uniform rows. Write $a=\lceil n/120\rceil$, $k=\lceil n/54000\rceil$ and $f=[z_i=e]$. Eligibility requires between $a$ and $\lfloor n/30\rfloor$ identities and generation by the letters occurring at least $k$ times. The linear bound under review is

$$
\Pi(f)\ge\left\lceil\frac{n-a-2k+1}{9}\right\rceil-2.
$$

Here $V_0$ contains constants and the span of the public row indicators. Each paid gate appends the product of two available functions to the span. $V^2$ denotes the span of products of at most two available functions. A certificate sums every member of $V^2$ to zero and $f$ to one, modulo two.

### 1. Production cost and repair

All vector spaces in the argument consist of binary functions on a specified finite promise. The constant belongs to every $V_j$. A product of two affine expressions in the original indicators and existing states costs one produced AND when added to the state. A quadratic final readout requires only terminal products. This gives the stated model with sharing.

The upper-triangular entries of $vv^\top$ span $V^2$, even with linearly dependent coordinates in $v$. Failure of membership is equivalent to a linear functional annihilating the moments and evaluating to one on the target. Expressing the augmented target column in a column basis gives a certificate on at most $1+d(d+1)/2$ words. This reduction can be done **inside the support of any given certificate**, a fact used in Part II.

For $w=uv$, idempotence reduces any positive power of $w$ to $w$. Thus $(V+\langle w\rangle)^2=V^2+wV$ and $(V+\langle w\rangle)^j\subseteq V^{j+1}$. Iteration proves (4), regardless of fan-out. In particular, (3) is a necessary and sufficient condition for the loss of all old witnesses when a witness existed before the gate.

A useful formulation for repair is to take a basis $c_1,\ldots,c_d$ of $V$ and record

$$
\sigma_w(S)=\left(\sum_{z\in S}w(z)c_j(z)\right)_{j=1}^d.
$$

Before the gate the witness set is an affine space over $\mathbb F_2$, hence its image under $\sigma_w$ is affine too. A repair exists exactly when this image contains zero. If it misses zero, some linear functional is one throughout the image. Its coefficients give $c\in V$ with $f+wc\in V^2$. The actual values of the new moments are what matter for this test.

### 2. Interpolation and the deterministic lower bound

At weight $s>0$, summing Pascal's identity modulo two gives $A_r(x)=\binom{s-1}{r}\bmod 2$. At zero its value is one. When $\deg P<M-r$, every monomial of $A_rP$ omits a variable. Its sum over the binary cube therefore vanishes. The strict inequality is essential. For a monomial of degree $M-r$, its complementary degree-$r$ monomial in $A_r$ supplies the full product with coefficient one.

At the two origins, multiplication of every hidden letter by $h$ on the right preserves all public products because all baseline letters commute and $h^9=e$. The pin changes from $e$ to $h$. Both identity counts are $a$, and the fixed nonidentity letters can include the right pin. Replacements never create identities. At weight at least $k$ a frequent order-three element and the frequent five-cycle generate $A_5$. All row tables have degree at most nine on either switch cube, including tables for rows that intersect other rows.

Taking $M=n-a-k$ and $r=k-1$ gives $M-r=n-a-2k+1$. The ceiling in (1) is correct. Its leading coefficient is $13387/121500\simeq0.11018107$. This argument proves a public degree lower bound first and then applies (4). It requires no assumption about a typical host.

For the local lower bound, the coefficients of a degree-$R$ discrepancy in the indicator basis anchored at the center are determined by evaluations on its radius-$R$ ball. The discrepancy would then vanish everywhere, contradicting the same collision. For the upper bound one can choose the rows for the largest permitted radius first. The number of excluded tail positions stays below $16n/900+O(1)$, giving a uniform conditional acceptance probability above $1/2$ eventually. At most $R$ disjoint tails are corrupted. A majority of $2R+1$ votes therefore suffices.

### 3. Fixed witnesses and arbitrary prefixes

When public inputs determine the answer, canceling duplicate public inputs preserves the target parity. A product of at most $p+2$ indicators can be realized using at most $p$ produced gates and a quadratic readout. Therefore one certificate for every trace must annihilate all those products. Repeated halving on differing indicators isolates one surviving public input using at most $\lfloor\log_2 s\rfloor$ affine tests. This gives (6).

In (6a) the enlarged initial space contains $V_0$ since $j\ge1$. The replay never needs a missing wire. Each omitted value is already in the available span and can be synthesized by XOR. Each retained gate increases dimension by one. The final dimension difference is exactly $r_j(V)$. Charging degree $j$ for each initial factor proves $j(r_j+t+2)\ge D$ on the promise. Summing the resulting bounds over thresholds gives the claimed degree sum. A high-degree direction contributes at multiple thresholds, so summing those charges is insufficient for a gate lower bound of order $D\log D$.

### 4. Classes and supplied states

The simultaneous size conditions hold for all sufficiently large $n$. The unused fraction in the greedy matching stays bounded below by a positive constant, although the probability of selecting nine unused indices can be very small. With the stated quadratic number of trials this suffices asymptotically.

Direct multiplication checks the permutation convention. Writing each selected factor as $u^{-j}g_j u^{j+1}$ and each unselected one as $u^{-j}e u^{j+1}$ leaves the selected subproduct times $u^9$. The three lists of replacement letters have 6, 3 and 3 distinct elements, respectively. All are five-cycles generating the required group with $h$. The first list distinguishes the empty selection and the involution lists give exactly the claimed parity.

The $m$ pair products reduce the number of factors to multiply in $U$ from $B-2$ to $B-2-m$. Thus $m+(B-2-m-1)=B-3$ produced gates suffice before the displayed next gate. The products contributing to $H$ can be terminal. The lower bound uses $M-r=9B$, hence excludes $p\le B-3$. The two sides of the construction have opposite pin values and the same label. The reserve of $6(k-1)$ extra switches is sufficient by the pigeonhole principle. The coefficient of $B$ is $8849/81000\simeq0.10924691$.

For the residual claims, the supplied information must be constant on the two constructed cubes with the same value at both origins. The two involution patterns keep the flags fixed. Parity in the ninth slot also freezes each raw main product at the cost of one switch per row. The outside public rows still have degree at most nine, even when their selectors are linearly dependent. An arbitrary prefix need not be constant on either construction. Adding the two costs as a universal lower bound would lose that hypothesis.

The class probabilities use $\Pr[D_j=1]=1/30$ and independent selected rows conditional on the pinned block. Each summand of $H$ is one with probability $1/1800$. The stated sign mean follows. In the optional comparison the probabilities of nonzero differences are $\alpha,\alpha,1/2$, giving $1-\alpha^2$ before the eighth root. The optional paragraph depends on the earlier quadratic comparison. The exact gate bounds do not.

### 5. Adaptive preprocessing and information cost

The baseline path can pass through inputs outside the promise. Total definitions of the probes and the stated budgets on that path are essential. Repeated raw reads may be discarded for freezing. At a free position with $v\ge1$ distinct incident rows, retention has probability $3^{1-v}\ge1-v/3$. Summing gives loss at most $3t$ in expectation. The choice can also be made by conditional expectation.

Conjugation uses the preceding **baseline** product. After moving baseline letters to the right, every surviving insertion in row $I$ is a power of the same involution $h^{c_I}d h^{-c_I}$. A single parity equation suffices per row. The free variables in row reduction ensure that a parameter vector of weight $w$ changes at least $w$ actual positions. This last property would require justification for an arbitrary parametrization of the nullspace.

For the remaining probes, the product of the selected answer indicators has degree at most $b_0$ on the public cube. Whenever it is one, induction down the path is valid because the raw replies are already fixed. With $M=n-a-k-4t$ and $r=6(k-1)$, the resulting inequality is (8). At $t=\lfloor n/5\rfloor$ and $b_0=0$ the coefficient is $10343/486000\simeq0.02128189$.

For the $O(n)$ upper bound, the first-slot ratios force a common multiplier except on at most $2\varepsilon n$ positions. At slot two the two failures of agreement cost at most $2\varepsilon$, and the three multiplier exceptions cost at most $6\varepsilon$. The frequency product $1/(54000\cdot120)$ exceeds $8\varepsilon$. Thus a noncentral multiplier is impossible and the center is trivial. The extra four rows per leading index are independent in their tails conditional on the leading indices. The proposed series has a geometric majorant since $\mathrm e\,9^4\delta^3<1$. The first-stage constant $c_*$ is very large. The proof gives an information bound with unrestricted decoding.

### 6. The quantifiers

The sufficient condition is correct. Polynomial-size circuits deciding eligible extension with pins can be composed over $n$ positions with at most 60 tests per position. Uniqueness gives the hidden answer. The host can be hardwired and its encoding length is polynomial in $n$. This would contradict the asserted lower bound for all polynomial exponents.

The manuscript proves the linear range. It leaves open whether every sufficiently long trace still has a witness on a suitable host. The next two parts quantify obstacles to proving this by counting or by preparing witnesses in advance.

## II. Further deductions proposed for independent review

### A. How many errors does interpolation force?

Consider either of the two switch cubes in a collision construction. Let $Q$ denote the actual chosen readout. At one of the two origins it is wrong, since its public values coincide while the required bits differ. On that side form

$$
W(x)=A_r(x)\big(Q(Y(x))+f(x)\big).
$$

For the adaptive result include the additional factor $E(Y(x))$ selecting the baseline path. Put $b_0=0$ when there is no such factor. Then $W(0)=1$ and its degree is at most $r+9(b_0+p+2)$. Define the positive slack

$$
g=M-r-9(b_0+p+2)>0.
$$

A nonzero multilinear binary polynomial of degree at most $M-g$ is one on at least $2^g$ inputs. Indeed, fix all coordinates outside a largest monomial. Its coefficient survives each fixing, so the remaining polynomial is nonzero somewhere. All points other than the origin in the support of $W$ have weight greater than $r$, because $A_r$ kills weights one through $r$. They are eligible and force the prescribed adaptive path when applicable.

In these constructions each independent switch is visible at a distinct hidden position. Thus the map on each side is injective, including the row-reduced construction in §6. There are at least

$$
\boxed{2^g-1\ \text{distinct eligible hidden words on which the readout fails}.}
$$

For the full bound $g=n-a-2k+1-9(p+2)$. For the adaptive case $g=n-a-7k+6-4t-9(b_0+p+2)$. When $t$ is an upper bound, use the smaller dimension allowed by that budget. Distinct hidden words also give distinct public inputs on hosts with unique eligible completions.

For a fixed trace, the minimum number of errors of a readout in $V^2$ equals the minimum number of words meeting every certificate. The error set of each readout meets every witness by odd parity. Conversely, deleting a set meeting every witness leaves a domain without a certificate, so duality gives a readout correct there. The error estimate therefore also quantifies resilience under deletions.

### B. Exponentially many disjoint certificates disappear at one gate

Fix a class $\Omega_\ell$ and keep the selected rows of §4 fixed. Choose one reserve $R$ of $2a$ positions outside the main rows covering $J$ and the auxiliary slots. Fix the $r$ spare positions outside $R$ and the main rows. Within $R$, let $A$ be any $a$-subset containing $i$ exactly when $\ell=0$. On the left place $e$ on $A$ and $h^2$ on $R\setminus A$. Use the manuscript's other baseline letters and switches unchanged. On the right apply the common shift by $h$.

Every such allocation works. All auxiliary products remain in $C_3$ and the pin values are unchanged. The left words have identity set exactly $A$, and the right words have identity set exactly $R\setminus A$. No switch creates or removes an identity. Distinct allocations have disjoint left sides and disjoint right sides. A left and a right side cannot meet because their pin values are opposite. The number of allocations is

$$
N_a=\binom{2a-1}{a-1}=2^{n/60+O(\log n)}.
$$

For $p\le B-3$, interpolation gives one common certificate per allocation, with pairwise disjoint supports. For any **fixed** trace, each can separately be compressed by the column-basis argument without losing disjointness. Part II.A also applies to every allocation, with $M=9B+r$. Hence every such decoder makes at least

$$
\boxed{N_a\left(2^{9(B-p-2)}-1\right)}
$$

errors on eligible words in this class. At $p=B-3$ the factor in parentheses is $2^9-1=511$.

Now use the specific prefix in §4. Every old certificate $S$ satisfies

$$
\sum_{z\in S} U(z) D_{B-1}(z)D_B(z)=1
$$

because $1+H+\ell$ is already in $V^2$. When $w=UD_{B-1}$ is appended, this is the new moment against $D_B$. It is one on every old witness. The same coordinate separates the entire affine image of certificates from zero. This proves that exponentially many disjoint witnesses can vanish in a single step.

**Why this can coexist with excellent prediction.** On $\Omega_\ell$, the readout $1+H+\ell$ uses at most $m$ produced gates and is wrong exactly when $P=1$. The unconditional probability of this event under independent uniform letters is $30^{-B}$. Conditional on eligibility and class membership its probability is at most $(2+o(1))30^{-B}$. The same upper bound holds after fixing $Z_J$. An exact lower bound can therefore be driven by errors on an exponentially small fraction of a class.

### C. More switches for the specified residual problems

The residual constructions in §5 have spare capacity. Since $m=o(n)$ and $k=\lceil n/54000\rceil$, eventually $9m+1\le k$. Use the baseline with the left pin equal to $e$. Place every auxiliary slot and the pin among the $a$ left identities outside the main rows. Reserve another $a$ copies of $h^2$ there. All main rows start at $h$ on the left and $h^2$ on the right.

On each side freeze just its $a$ identities and $k$ copies of one nonidentity baseline letter. On the left take the $k$ copies from the $h^2$ reserve. On the right take them from the $h$ positions including the pin and every auxiliary slot. Thus all auxiliary products are fixed at $e$ on both sides. No main slot is frozen.

Use the involution pattern on every main row on both sides. At every remaining free position outside the main rows, switch to any one of the **three** five-cycles for that side's main pattern. The palette has size at most three on each cube separately. More than $3(k-1)$ active parameters guarantee one frequent five-cycle. The frozen order-three letter guarantees generation. The pin and identity count stay fixed.

- With the main flags and auxiliary products supplied, the main flags are always one and all $n-a-k$ switches remain independent.
- With all main and auxiliary raw products supplied, impose even parity in each main row. This leaves $n-a-k-B$ independent switches. The ninth selector is linear and at least as many letters change as there are active parameters.

The two resulting lower bounds on **additional** production cost are

$$
\begin{aligned}
p_{\mathrm{flags}}&\ge \left\lceil\frac{n-a-4k+3}{9}\right\rceil-2,\\
p_{\mathrm{raw}}&\ge \left\lceil\frac{n-a-4k+3-B}{9}\right\rceil-2.
\end{aligned}
$$

Their leading coefficients are approximately $0.11017695$ and $0.09803841$. The original coefficients were $0.10924691$ and $0.09710837$. These refinements use the specified information and the asymptotic size condition on $m$. They offer no justification for summing the costs of two independently chosen circuits.

## III. A bound on lists fixed before the trace

The order of the quantifiers in §7 suggests an intermediate question. Instead of one predetermined witness, allow an arbitrary list prepared in advance. How large must the list be to contain a valid certificate for every trace up to a given budget?

Assume that the public input determines $f$ on the promise. In each candidate cancel equal public inputs in pairs. A candidate of odd target parity then has a nonempty reduced support. Every moment in (2) depends only on this support. Denote by $q$ an upper bound on its size, and by $L_*$ the number of candidates in the list. We may assume all candidates have odd target parity. All constructions below may be appended after an arbitrary fixed prefix since $V_0$ remains available.

### A. A short argument using affine tests

Take $q\ge2$ and let $R=\lceil\log_2 q\rceil+1$. Choose $R$ independent uniform binary affine forms in the original public indicators. Form all their successive prefix products. This costs $R-2$ produced ANDs because the last product can be left to the quadratic readout. Every prefix product belongs to the final moment space.

For a fixed reduced support of size $s\ge1$, use the prefix of length $j=\lceil\log_2 s\rceil+1$. Its number $X$ of surviving points has mean $\mu=s2^{-j}\in(1/4,1/2]$. Evaluations of a random affine form on any two distinct binary inputs are independent. Hence

$$
\Pr[X=1]\ge\mathbb E X-\mathbb E[X(X-1)]
\ge\mu-\mu^2\ge3/16.
$$

One surviving point violates a moment. Using $h$ independent chains, each candidate survives with probability at most $(13/16)^h$. A union bound gives the necessary condition

$$
\boxed{L_*\ge (16/13)^h}
$$

for any list covering every extension of length at most $h(R-2)$. The simple estimate is useful for $q\ge3$. When $q\le2$, even affine tests suffice. The trace is allowed to depend on the proposed list.

### B. A single shared prefix that rules out small supports

The next construction uses the free quadratic readout and reuses the same produced bits many times. Let $k_0$ be a power of two greater than $2n\log_2 60$, chosen as small as possible. There is a binary linear hash $a$ of the public indicators into $k_0$ bits that is injective on the public image. A random linear map has collision probability $2^{-k_0}$ per pair and the number of pairs is at most $60^{2n}$. The hash uses XORs only.

Identify its values with a field $K$ of $2^{k_0}$ elements. Let $b\ge8$ be a power of two. Produce the binary coordinates of

$$
1,a,a^2,\ldots,a^{b-1}.
$$

Write $W$ for their binary span. The production cost is at most $Cbn\log_2(n+2)$ for an absolute constant $C$. A self-contained multiplication argument follows below.

On any $s\le b$ distinct inputs, restrictions of $W$ contain every binary function. In fact a polynomial over $K$ of degree at most $s-1$ can take arbitrary prescribed values on $s$ distinct hash values by interpolation. Taking a binary coordinate after multiplying by constants uses only binary linear combinations of the stored bits. Choose the field basis to contain one and take its coordinate to realize binary values.

There is a stronger statement for $W^2$. Raising a field element to the power $b$ is binary linear because $b$ is a power of two. For $0\le i,j<b$ the coordinates of

$$
a^{i+bj}=a^i(a^j)^b
$$

are quadratic in the stored bits. Thus $W^2$ includes all coordinates of powers through $b^2-1$. Interpolation again isolates a single point on every set of size at most $b^2$. **Every certificate surviving this one prefix has more than $b^2$ distinct public inputs after cancellation.** No knowledge of the target function beyond its being determined by the public input is required.

**Cost of field multiplication.** A field of dimension $k_0$ can be built by successive quadratic extensions starting at $\mathbb F_2$. On each finite field the additive map $x\mapsto x^2+x$ has kernel of size two. Choose $c$ outside its image. Then $X^2+X+c$ has no root and gives the next quadratic extension.

For large $k_0$ choose $l$ to be the smallest power of two at least $\log_2(2k_0)$. The tower contains a subfield $K_0$ of binary dimension $l$ and $[K:K_0]=u=k_0/l$. A generator of the last quadratic step has degree $u$ over $K_0$. Otherwise its degree would be a proper divisor of the power of two $u$, hence divide $u/2$. A finite field of size $2^z$ satisfies $x^{2^z}=x$ by the order of its multiplicative group. The generator would then solve $X^{2^{k_0/2}}=X$ and lie in the preceding field, which already supplies all roots of that polynomial. This contradicts the choice of generator.

Use this power basis to represent two factors by polynomials of degree below $u$. Evaluate them at $2u-1$ distinct points of $K_0$, multiply pointwise, interpolate and reduce. There are enough points since $2^l\ge2k_0$. Evaluation, interpolation, changes of basis and reduction are binary linear maps. Each pointwise product needs at most $l^2$ binary ANDs by direct expansion. The total is at most $(2u-1)l^2=O(k_0\log k_0)$ per field multiplication. Counting every such gate as produced is conservative.

### C. Many different certificates are necessary even with a common prefix

Suppose $q\ge b$ and put $R=\lceil\log_2(8q/b)\rceil$. After the prefix in III.B take $h$ independent chains, each using $R$ independent uniform functions from $W$. Produce their successive products, including the last one. This costs $h(R-1)$ additional ANDs. The final moment space contains the product of **each** prefix in **each** chain with **every** element of $W$.

Fix one candidate with reduced size $s>b$. For a single chain take $j=\lceil\log_2(8s/b)\rceil$ and let $X$ count its points surviving the first $j$ factors. The point indicators are $b$-wise independent. Indeed the restriction of $W$ to any $b$ points is onto, and a uniform element of a finite linear space has uniform image under an onto linear map. The independent factors preserve this independence across those points. Their marginal survival probability is $2^{-j}$ and

$$
b/16<\mu=s2^{-j}\le b/8.
$$

When $1\le X\le b$, a function in $W$ can isolate one of the survivors. Its product with the chain prefix violates the moment condition, at no further production cost.

To bound the other cases, the first $b$ factorial moments of $X$ agree with those of an independent binomial variable of mean $\mu$. In particular

$$
T_b=\mathbb E\binom Xb=\binom sb 2^{-jb}\le(\mathrm e/8)^b.
$$

The upper tail $\Pr[X>b]$ is at most $T_b$. For the empty event the even inclusion-exclusion sum through $b$ is an upper bound, and the odd sum through $b-1$ a lower bound. These follow pointwise from the alternating binomial identity. Both sums match those for the independent variable and differ by $T_b$. Hence $\Pr[X=0]\le e^{-\mu}+T_b$. The chance of survival of the candidate is at most

$$
e^{-b/16}+2(\mathrm e/8)^b\le e^{-b/32}\quad(b\ge8).
$$

Smaller supports have already been excluded. By independence of the chains and a union bound, a list covering every trace of the displayed budget must satisfy

$$
\boxed{\ln L_*\ge hb/32,\qquad
\text{budget }\ Cbn\log_2(n+2)+h(R-1).}
$$

For example, consider a polynomial gate budget $p$ with $p/(n\log n)\to\infty$ and a polynomial support cap $q$. On the manuscript's hosts one may use the cap $1+(1+5900n^2+p)(2+5900n^2+p)/2$ from duality. Spend at most half the budget on a power of two $b=\Theta(p/(n\log n))$ and the remaining budget on $h=\Omega(p/\log n)$ chains. If a covering list exists, then

$$
\ln L_* = \Omega\left(\frac{p^2}{n(\log n)^2}\right).
$$

If the support cap is already at most $b^2$, III.B rules out such a list directly. Without a polynomial support cap one can always take $q=60^n$. In the same range of polynomial budgets $R=O(n)$ then gives $\ln L_*=\Omega(p^2/(n^2\log n))$. The argument also allows a preassigned prefix by using the indicated budget for the extension alone.

**Scope.** This is a lower bound on the number of candidates in a list prepared in advance. It gives no lower bound on the time needed to construct a suitable witness after seeing the trace. An algorithm may have many possible outputs. The calculation does not establish that a certificate exists for every trace. That existence statement is precisely what remains open in §7.

## IV. Reproducible finite checks

The independent Python program uses fresh instances, including small controls for the additional deductions.

| Component | Independent result |
|---|---|
| Group identities | Verified all three patterns over 1,536 switch selections, all 19,683 baseline row pairs, the five-cycle palettes and generation. |
| Interpolation | Checked all 88,560 admissible triples of switch count, cutoff and monomial size through 80 switches. The first excluded degree failed as expected in all 3,240 boundary cases. |
| One-gate repair | In 3,000 truth-table trials, 1,181 were already solved, 819 lost every certificate and 1,000 retained a certificate. In the last group the symmetric difference had zero old moments and even target parity. |
| Prefix inequality | Checked (6a) in 11,520 combinations of trace, prefix and degree threshold, including restrictions to subsets of the Boolean cube. |
| Adaptive freezing | Verified 4,096 assignments on 64 pairs of overlapping seven-row systems with $n=60$, including 128 origins. Every tested nonorigin retained its pin, was eligible and preserved every frozen product. |
| Shared tree | Counted 2,401 admissible pairs of tree size and number of initial pairs. |
| Error counting | Checked 66,196 reserve allocations over small sizes and all 2,048 affine discrepancies equal to one at the origin on 11 switches with cutoff one. The minimum surviving count off the origin was 511. |
| Supplied information | Checked the two refined dimension counts in 10 parameter combinations. |
| Candidate lists | Checked affine isolation on all 255 nonempty subsets of an eight-point cube, 256 extension-field products, 12,870 eight-point restriction ranks, 2,516 and 65,535 support tests in the field examples, and 992 numerical thinning bounds. |

The tests exercise algebraic steps and small constructions. They do not prove the host asymptotics, the general list bounds or the optional quadratic comparison. In particular, the test producing the number 511 checks the binary support lemma separately from the group construction.

See the [Python check](../checks/check_parity_repair.py) and [reproduction guide](../checks/README.md) for the finite experiments.
