# Kernel R · What survives one more gate?

*12 December 2026 · Research note for independent review*

## Main results

For the **exact** hidden identity bit, the number of intermediate AND gates on the full eligible promise satisfies

$$
\boxed{\displaystyle
 \Pi(f)\ \ge\ \left\lceil
 \frac{n-\lceil n/120\rceil-2\lceil n/54000\rceil+1}{9}
 \right\rceil-2 .}
\tag{1}
$$

This is about $0.11018n$ up to rounding. It holds for every host of ordered nine-letter products, even if the host is known to the circuit. The argument gives a common parity certificate supported entirely on eligible words. It uses no distributional comparison. The earlier weak-prediction problem has a different error requirement.

**Adaptive preprocessing.** Even after $\lfloor n/5\rfloor$ adaptively selected raw products and unlimited computation on those replies, the residual cost of exact recovery is at least $0.02128n-O(1)$ produced ANDs. The residual circuit still has every public row. Section 6 gives the tradeoff and proves that some $O(n)$ rows determine the whole eligible word on a typical host when computation is unrestricted.

There is also a sharp test of the proposed induction by one more gate. On a typical host we partition the original promise into two nearly equally likely classes. The table gives the costs on this **same host**. Section 4 defines $B$, approximately $0.109247n$.

| Domain and available information | Required production cost |
|---|---:|
| Either class, with its label fixed | Exactly $B-2$ |
| Full promise, after giving away all states of the displayed class decoder | At least $B-2$ additional gates |
| Full promise, after giving away arbitrary preprocessing of all raw rows used by that decoder | At least $\lceil 8B/9\rceil-2$ additional gates |

On either class there is a specific gate that kills every parity certificate at once. On the full promise a fresh certificate survives the same gate. The residual bounds concern specified information. An optimal circuit for the full problem is free to compute different states. Adding the first two lines as a lower bound for all circuits would be unjustified.

## 1. The model and the exact repair criterion

Let $G=A_5$, with identity $e$. A public host $C$ specifies ordered rows of nine distinct positions. For a hidden word $z\in G^n$, write $Y_I(z)=z_{i_1}\cdots z_{i_9}$ and $f(z)=[z_i=e]$ for one fixed index $i$. Put

$$
 a=\lceil n/120\rceil,\qquad k=\lceil n/54000\rceil.
$$

A word is eligible when its identity count lies in $[a,\lfloor n/30\rfloor]$ and the letters occurring at least $k$ times generate $G$. All claims are for sufficiently large $n$. Statements about typical hosts use $100n^2$ independent uniformly sampled rows. The deterministic arguments apply whenever the specified disjoint rows exist.

Work over $\mathbb F_2$. Let $x$ contain the 59 nonidentity indicators for each product. Constants, XORs and fan-out are free, so every unary row function is available. Starting with $v_0=(1,x)$ and $V_0$ the linear span of its coordinate functions, append

$$
 w_{j+1}=u_j b_j,\qquad u_j,b_j\in V_j,\qquad
 v_{j+1}=(v_j,w_{j+1}),\qquad V_{j+1}=V_j+\langle w_{j+1}\rangle .
$$

Write $V^d$ for the span of products of at most $d$ members of $V$. Production cost $\Pi(f)$ is the least $p$ with $f\in V_p^2$ on the specified promise. Thus a quadratic readout is free, and a shared AND feeding later multiplications is paid for once. Any circuit with $p$ such nonterminal ANDs has this form by collecting the affine wires. Conversely an appended quadratic readout uses only terminal ANDs. If no decoder exists, the cost is infinite.

**Duality.** For a fixed trace a certificate is a set $S$ of words on the promise satisfying

$$
 \sum_{z\in S}v_p(z)v_p(z)^\top=0,\qquad
 \sum_{z\in S}f(z)=1. \tag{2}
$$

It exists precisely when $f\notin V_p^2$, by finite-dimensional linear duality. If $v_p$ has $d$ coordinates, a certificate can then be reduced to at most $1+d(d+1)/2$ words. Express the target column $(0,1)$ in a basis of the columns consisting of the upper triangular moments and the last bit $f$.

For the next gate $w=uv$, Boolean idempotence gives

$$
 (V+\langle w\rangle)^2=V^2+wV .
$$

If a certificate existed before the gate, **every** certificate disappears exactly when

$$
                       f=Q+uvc,\qquad Q\in V^2,\quad c\in V. \tag{3}
$$

When a new certificate exists, its symmetric difference with the old one is a correction with zero old moments and even $f$-parity. This allows removal as well as addition of words.

The same calculation gives $(V+\langle w\rangle)^j\subseteq V^{j+1}$ for $j\ge1$. Consequently

$$
 V_p^2\subseteq V_0^{p+2}. \tag{4}
$$

This bound permits arbitrary sharing. On a binary parameter cube where each hidden letter selects between two fixed values by an affine bit, the public row functions have binary degree at most nine. On this cube every function in $V_p^2$ has a representative of degree at most $9(p+2)$. We evaluate the actual defining expressions outside the promise. Correctness is required only on the promise.

## 2. Turning an inadmissible collision into an eligible certificate

**Interpolation.** On $M$ binary switches and for $0\le r<M$, put

$$
 A_r(x)=\sum_{J\subseteq[M],\ |J|\le r}\prod_{j\in J}x_j.
$$

It equals one at zero. At a positive weight $s$ it equals $\binom{s-1}{r}\bmod 2$ by Pascal's identity, hence vanishes for $1\le s\le r$. For any binary polynomial $P$ of degree less than $M-r$, the sum of $A_r P$ over the cube is zero. Every monomial misses a switch, so its occurrences pair off. We have proved

$$
 P(0)=\sum_{|x|>r}\left(\binom{|x|-1}{r}\bmod 2\right)P(x). \tag{5}
$$

Suppose two maps from this cube to hidden words have the same public products at zero. Suppose also that on each map the target is constant, with opposite values on the two maps, and that every point of weight greater than $r$ is eligible. If each hidden letter is selected by an affine switch, (5) applied on both sides gives (2) whenever $9(p+2)<M-r$. Use all terms of odd coefficient on the two sides, cancelling duplicates. The two public evaluations at zero cancel. The two target evaluations sum to one. The two words at switch value zero never enter the certificate.

**Proof of (1).** Fix $h=(1\,2\,3)$. Choose $z$ with $a$ identities including the pin $i$, another $a$ letters $h^2$, and the remaining letters $h$. Set $z'_j=z_jh$ for every $j$. Within the cyclic subgroup $C_3=\langle h\rangle$ all factors commute, and $h^9=e$. Therefore $Y(z)=Y(z')$ on every row, while $f(z)=1$ and $f(z')=0$. Both words are ineligible.

On each side separately, keep all $a$ identities and $k$ copies of one nonidentity letter of $C_3$. On the second side keep $i$ among those $k$ copies of $h$. Give each of the $M=n-a-k$ other positions its own switch, which replaces its letter by $g=(1\,2\,3\,4\,5)$. At weight at least $k$ the identity count is still $a$, and the frequent letters generate $A_5$. Indeed the retained order-three element and $g$ generate $A_5$, as also checked by the finite enumeration below.

Use (5) with $r=k-1$. The same set of words works for every trace satisfying $9(p+2)<n-a-2k+1$. The same interpolation applies to every polynomial in the public indicators of degree below

$$
          D=\left\lceil(n-a-2k+1)/9\right\rceil .
$$

Thus the public degree of $f$ on the eligible promise is at least $D$, which gives (1) by (4).

**What the proof measures.** It uses a collision outside the promise and the requirement of exact correctness on the whole promise. The argument works for every ordering of the indices inside each row. It cannot by itself attribute the cost to noncommutativity or to average-case discovery.

### A local check

Let a Hamming ball of radius $R\ge1$ around any specified word consist entirely of eligible words. Then $\Pi(f)\ge\lceil(R+1)/9\rceil-2$ even on this ball. Any member of $V_0^{p+2}$ has hidden block degree at most $9(p+2)$, since each factor uses at most nine positions before taking linear combinations. A decoder of hidden block degree at most $R$ on the entire hidden cube, correct on the ball, would agree with $f$ everywhere. In the expansion anchored at the center, coefficients on each support of size at most $R$ are determined by evaluations changing only that support. All coefficients of the discrepancy would therefore vanish. This contradicts the collision above.

On a typical host, for $R\le n/900$ the cost on such a ball is also $O(R)$. Select $2R+1$ rows beginning with $i$ with mutually disjoint eight-letter tails. With high probability at least $50n$ rows begin with $i$, and until the selection is complete each fresh tail avoids the used indices with probability at least $1/2$. A binomial tail bound suffices. Undo the known center's tail product in each selected row and test for identity. At most $R$ votes are wrong. Majority costs $O(R)$ binary gates by reducing triples of equal-weight bits to a sum bit and a carry, then adding and comparing the remaining two binary numbers. The center is fixed for this local problem.

## 3. Why a fixed certificate cannot prove the desired separation

Suppose the public products determine $f$ on the promise. A single set $S$ working for **every** producer of budget $p$ must annihilate all public monomials of degree at most $p+2$. Each such monomial can be produced separately with the last product left to the quadratic readout. By (4) this condition also suffices.

Cancel duplicate public inputs in $S$ in pairs. The target parity stays odd. If $s$ distinct inputs remain, isolate one of them by repeatedly splitting the current set on a differing indicator and retaining the smaller nonempty side. The product of at most $\lfloor\log_2 s\rfloor$ affine tests selects exactly one point of the set. Hence

$$
              2^{p+3}\le s\le 60^n . \tag{6}
$$

Together with (1), this gives a linear scale for the largest budget that admits one common certificate on hosts with a well-defined answer. In contrast, (2) allows a different polynomial-support certificate for each polynomial-size trace. This difference in quantifiers is necessary.

### What must an arbitrary prefix have produced?

The common certificate still gives a restriction on **each** trace after any number of steps. Keep the full eligible promise and the degree lower bound $D$ from Section 2. At a prefix with space $V$, measure

$$
 r_j(V)=\dim V-\dim(V\cap V_0^j),\qquad j\ge1 .
$$

This counts independent directions after removing every linear combination that has public degree at most $j$ on the promise. If the computation succeeds after $t$ further produced ANDs, then simultaneously for every $j$,

$$
                 r_j(V)+t+2\ \ge\ \lceil D/j\rceil . \tag{6a}
$$

To prove this, make $V\cap V_0^j$ available from the start, even if its linear combinations refer to future gates of the prefix. Replay the prefix in its original order, skipping a gate whenever its value lies in the span already available. Every retained gate increases dimension by one. Exactly $r_j(V)$ gates remain because the initial and final spaces of this replay are $V\cap V_0^j$ and $V$. Append the $t$ further gates. By (4) the resulting output has a representation of public degree at most $j(r_j(V)+t+2)$, proving (6a). This is a degree argument, so the extra initial functions incur their degree even though the replay provides them for free.

For the completed trace take any basis $g_1,\ldots,g_s$ modulo $V_0$, represented by functions in $V$. Let $d_i$ be the least public degree of $g_i$ on the promise. At least $r_j(V)$ of the $d_i$ exceed $j$. Consequently, with natural logarithms,

$$
 \sum_{i=1}^s(d_i-1)\ \ge\ \sum_{j=1}^{\lfloor D/2\rfloor}
                   (\lceil D/j\rceil-2)\ \ge\ D\log D-O(D).
$$

This measures the **sum of the degrees of the basis functions**. A single direction may count at many thresholds, so it gives no superlinear gate count. On the classes below a balanced product tree realizes $O(B\log B)$ total degree with $O(B)$ gates, since the total number of leaves below gates on each level is at most $B$.

## 4. A gate that closes each class exactly

Set

$$
 r=6(k-1),\qquad B=\left\lfloor\frac{n-2a-r}{9}\right\rfloor.
$$

Let $J$ have $\lceil\sqrt n\rceil$ indices and contain $i$. Choose $B$ main rows and $m$ auxiliary rows $R_j$, all mutually disjoint and avoiding $J$, where $m=\lfloor\gamma n^{4/7}\rfloor$ for any sufficiently small fixed $\gamma>0$. We only need $2m\le B-2$ and $9m+|J|\le 2a$ for the algebra. A greedy scan succeeds with high probability. Until completion a fixed positive fraction of indices is unused and outside $J$, so each independent trial has probability bounded below by a positive constant. The number of trials is $100n^2$.

### Two patterns on a row

Compose permutations right to left. Use

$$
 A=(1\,2\,3\,4\,5),\quad B_0=(1\,2\,3\,5\,4),\quad
 C_0=(1\,2\,4\,5\,3),\quad d=(1\,4)(3\,5).
$$

The two lists of nine group elements are

$$
 \mathcal A=(A,A,A,A,B_0,B_0,B_0,B_0,C_0),\qquad
 \mathcal D=(d,d,d,d,d,d,d,d,d).
$$

For a row with baseline $u\in\{h,h^2\}$, number slots $j=0,\ldots,8$. For a list $(g_j)$, replace $u$ at slot $j$ by $u^{-j}g_j u^{j+1}$ when its switch is one. The row product telescopes to the ordered subproduct of the selected $g_j$, since $u^9=e$.

- For $u=h$ and list $\mathcal A$, the product belongs to $\{e,d\}$ exactly for the empty selection.
- For either baseline and list $\mathcal D$, the product is $d$ to the parity of the switches.
- The raw replacement letters are all five-cycles. There are six distinct ones in the first case and three for each baseline in the second. Each generates $A_5$ together with $h$.

For the first assertion the two order-five subgroups intersect trivially. Writing $K=\langle A\rangle\langle B_0\rangle$, direct multiplication gives $|K|=25$, $e\notin KC_0$ and $d\notin K\cup KC_0$. An empty selection of the last slot leaves exponents from zero to four. Their product equals the identity only when both are zero. The [independent check](checks/check_parity_repair.py) verifies these finite identities, all replacement letters and all $512$ selections for each of the three patterns.

### The two classes

Write $D_j=[Y_j\in\{e,d\}]$ for the main rows. Take any balanced bit $b:G\to\mathbb F_2$ vanishing on $C_3$. Define

$$
 P=\prod_{j=1}^B D_j,\qquad
 H=\sum_{j=1}^m D_{2j-1}D_{2j} b(Y_{R_j}),\qquad
 T=1+P+H,\qquad L=f+T .
$$

Class $\Omega_\ell$ consists of the eligible words with $L=\ell$. This partition uses the hidden answer. Its label is never assumed available for the full problem.

On either class $T+\ell$ is correct. Form the first $m$ pair products and reuse them when multiplying the first $B-2$ flags into $U=\prod_{j\le B-2}D_j$. This takes exactly $B-3$ produced ANDs in total. The products for $H$ can be terminal. With the next produced AND $w=UD_{B-1}$ the remaining product $wD_B$ is terminal. Thus $\Pi(f\mid\Omega_\ell)\le B-2$.

**Matching lower bound.** Outside the main rows reserve $a$ baseline identities and $a$ baseline letters $h^2$, covering $J$ and all auxiliary row slots together. Put $i$ among the identities for $\ell=0$ and among the $h^2$ letters for $\ell=1$. Use $h$ everywhere else. This is the left baseline. Obtain the right one by multiplying every letter on the right by $h$. Again the public baselines coincide. The left target is $1+\ell$ and the right target is $\ell$.

Use one switch at each main slot, with list $\mathcal A$ on the left and $\mathcal D$ on the right. Add $r$ extra switches on spare $h$ positions on the left and their corresponding $h^2$ positions on the right. Each extra switch uses one of that side's existing raw replacement letters. The number of switches is $M=9B+r$.

Whenever more than $r$ switches are active, at least one lies in a main row. On either side at least one replacement letter occurs $k$ times by the pigeonhole principle. The fixed letters include $a$ identities and $a$ copies of a nonidentity member of $C_3$. Both words are eligible. On both sides $H=0$ because the auxiliary rows stayed in $C_3$. On the left $P=0$, on the right $P=1$. Both words therefore belong to $\Omega_\ell$.

Now (5) gives a certificate on that class for every trace with $9(p+2)<9B$. Therefore

$$
                       \boxed{\Pi(f\mid\Omega_\ell)=B-2.} \tag{7}
$$

At the displayed $B-3$ gate prefix, $1+H+\ell$ is quadratic in the available values. The obstruction (3) takes the form

$$
                 f=(1+H+\ell)+U D_{B-1}D_B .
$$

Every certificate on the class is lost at that next gate. The two classes use the same producer. The labels control only the final constant.

## 5. What can be charged after those states are available?

Define the residual cost by adjoining any supplied functions to $V_0$ and counting only the newly produced ANDs. We prove two full-promise lower bounds.

**All the class decoder's states.** Even supply arbitrary functions of the $B$ flags and the auxiliary raw products. Use the same two baselines with $\ell=0$, but now use list $\mathcal D$ on **both** sides. Use the $r$ spare switches with replacements from the new respective lists. On the entire pair of cubes, including both origins, every flag is one and all auxiliary products are fixed and common. Thus all the supplied functions are constants there. Every point of weight greater than $r$ is eligible by the same count. The targets are opposite. Applying (5) afresh with $M=9B+r$ forces at least $B-2$ newly produced ANDs.

**All the raw rows read by the decoder.** Supply arbitrary functions of those $B+m$ raw row values. In each main row give the first eight slots independent switches and put their XOR in the ninth. All main products are now identically $e$. All supplied values are again constant. The ninth selector is affine, so the hidden degree bound of nine per public row still holds, including rows outside the selected matching. With $M=8B+r$ independent switches, more than $r$ active switches still give more than $r$ replacements. Formula (5) forces at least $\lceil8B/9\rceil-2$ newly produced ANDs.

**How the repair crosses the partition.** Once $T$ is in the quadratic readout space, any full-promise certificate must have $\sum_S L=1$, since $f=T+L$. Its total cardinality is even by the constant moment. It must therefore contain an odd number of words from each class. The new construction does precisely this. An individual class has lost every certificate, while the combined promise has retained one.

These residual bounds allow arbitrarily large preprocessing within the indicated information. They do not cover a different producer using unrestricted functions of all the remaining rows. For an arbitrary prefix of length $B-2$, (1) alone guarantees at least $D-B$ additional gates. Formula (6a) can charge more when the prefix contributes few independent high-degree values.

### Size of the classes and scope of the comparison

For independent uniform hidden letters, even given $Z_J$, all selected rows are independent uniform group elements because they are disjoint and avoid $J$. Then

$$
 \Pr[P=1]=30^{-B},\qquad
 \mathbb E(-1)^H=(1-1/900)^m .
$$

Consequently each class has conditional probability $1/2+O(e^{-c_1m})$ for a fixed $c_1>0$, including after eligibility is imposed. The failure probability of eligibility is $e^{-\Omega(n)}$ by concentration of the letter counts. The term $P$ that drives the sharp degree obstruction changes the prescribed class decoder on an exponentially rare event.

**Optional comparison with the earlier quadratic estimate.** This paragraph alone assumes estimate (2) of [The cost of producing intermediate states](state-production.md). That estimate compares every public quadratic sign under $Y\mid Z_J$ with its expectation under independent uniform rows, with error $e^{-c n^{4/7}}$. Under that assumption the two classes retain the same order of comparison for small enough $\gamma$.

Indeed, under independent rows the absolute correlation of $(-1)^H$ with any quadratic sign is at most $(1-\alpha^2)^{m/8}$, where $\alpha=2(1/30)(29/30)$. Arrange the three rows of each summand in three columns, condition on all other rows, and apply Cauchy–Schwarz once per column, duplicating that column independently. The third difference kills every quadratic term. In each summand the three binary differences are independently one with probabilities $\alpha,\alpha,1/2$. This gives the bound after the eighth root. Each cubic sign is one minus twice a product of three unary indicators. Expanding each indicator into its constant and unary sign costs total absolute coefficient weight one. Thus the product of the $m$ cubic signs has expansion weight at most $3^m$. Multiplication by a quadratic sign preserves the phase class. Transfer costs at most $3^m e^{-c n^{4/7}}$. The extra product $P$ changes the expectation by at most $2\cdot30^{-B}$. Finally expand the class indicator as $(1+(-1)^{L+\ell})/2$ and divide by its probability, bounded away from zero. The preceding gate lower bounds and equality (7) are independent of this optional estimate.

## 6. An arbitrary adaptive preprocessing stage

The following tradeoff removes the disjointness assumption from the lower bound. On any host allow a deterministic preprocessor to read $t$ raw row values and interleave other probes. At any node an additional probe may return any answer whose individual answer indicators have public degree at most $d_j$ on the **whole public row cube**. For example, a global XOR of arbitrary unary row predicates has cost $d_j=1$. The sum of the $d_j$ along any path is at most $b_0$. The choice of each probe may depend on the entire previous transcript. All computation on the transcript is free.

At each leaf allow a different producer of length at most $p$, followed by its own quadratic decoder. This stage can still use **every** original public row. Exact success implies

$$
          \boxed{4t+9(b_0+p+2)\ \ge\ n-a-7k+6.} \tag{8}
$$

In particular, after $\lfloor n/5\rfloor$ adaptive raw reads alone, at least $0.02128n-O(1)$ new production gates are necessary. If a reader is specified only on the promise, fill unreachable branches arbitrarily and enforce the stated budgets on every path. The probe degree condition concerns the actual total test used at each node.

### Keeping an ordered family of overlapping products fixed

Follow the path taken by the common public baseline of Section 2. Freeze the raw rows on this path. Work on one side at a time, keeping the same $a+k$ fixed positions as in Section 2. Write the baseline letter at position $j$ as $h^{s_j}$. Each of the $n-a-k$ free positions has $s_j\in\{1,2\}$.

Discard repeated reads of the same row for the freezing argument. For each distinct frozen row $I$ choose a color $c_I$ independently and uniformly modulo three. Let $p_{Ij}$ be the exponent sum of the baseline letters preceding $j$ in that row. Keep position $j$ if all its incidences prescribe the same value

$$
                    b_j=c_I-p_{Ij}\pmod 3 .
$$

A position of incidence zero is kept with $b_j=0$. A position of incidence $v\ge1$ is kept with probability $3^{1-v}$. In all cases this probability is at least $1-v/3$. The sum of the incidences is at most $9t$. Thus some choice keeps at least $n-a-k-3t$ positions.

At a kept position with switch $x_j$, change the letter to

$$
       (h^{b_j}d h^{-b_j})^{x_j}\, h^{s_j}.
$$

Move the baseline letters to the right in each frozen product. The inserted factors are conjugated by the preceding **baseline** product. By the choice of color they all become powers of the same involution $h^{c_I}d h^{-c_I}$ on that row. The original product is preserved by the single equation $\sum_{j\in I}x_j=0$ over the kept positions. The order of the factors is fully accounted for by $p_{Ij}$.

The homogeneous system costs at most $t$ dimensions. Put $M=n-a-k-4t$. If $M\le6(k-1)$, (8) already follows. Otherwise retain $M$ independent parameters on each side, using free variables of the system as coordinates and setting any surplus free variables to zero. Each parameter appears directly at a kept position and all other switches are linear in the parameters. The two sides can use different coordinates.

Every changed letter is one of at most six five-cycles, from the two possible $s_j$ and three $b_j$. These are exactly the types covered by the two $\mathcal D$ patterns in Section 4. Thus a parameter vector of weight greater than $r=6(k-1)$ gives an eligible word with the prescribed target. The two cubes have all the required raw products fixed.

### Keeping the other probes on the chosen path

Let $E(Y)$ be the product of the answer indicators for the other probes on the baseline path. Its public degree is at most $b_0$ and its value is one at both origins. On either cube, $E=1$ forces that whole path by induction, since its raw answers are fixed. Let $Q$ denote the actual leaf decoder as a function of public rows, extended to every input.

The polynomial $E(Y)(Q(Y)+f)$ vanishes at every switch vector of weight greater than $r$. Its degree on either cube is at most $9(b_0+p+2)$. If this is less than $M-r$, interpolation (5) forces it to vanish at both origins. The public input there is identical and the two answers are opposite. This contradiction proves (8). Equivalently, one can retain in (5) only the words that satisfy $E=1$ to obtain a parity certificate on the chosen leaf.

For a set of individual nonidentity indicators fixed before the input is known, [Indicator support, §3](indicator-support.md) gives another tradeoff. It allows arbitrary preprocessing of $n$ such bits and retains a linear production bound.

### Why the number of raw reads alone stops at linear order

With high probability some $O(n)$ rows of the given host determine each eligible word uniquely. Computation on those rows is unrestricted in this upper bound. Here is a proof to separate the information cost from production.

Fix $\delta=1/1000$ and $\varepsilon=10^{-10}$. Suppose $z$ is eligible and a word $z'$ disagrees with it in product on at most an $\varepsilon$ fraction of all ordered nine-tuples. Compare two tuples having the same tail and different random first indices $i,j$, sampling all ten positions without repetition. Except with probability $2\varepsilon$, the ratios of products agree. Thus $s_i=z_i^{-1}z'_i$ and $s_j=z_j^{-1}z'_j$ are equal with probability at least $1-2\varepsilon$. Some value $s$ occurs on at least this fraction of positions, since the agreement probability is at most the largest frequency.

Repeat with $i,j$ in the second slot and a common random leading index. With probability at least $1-8\varepsilon$ the products agree on both tuples and the three relevant positions all have multiplier $s$. The ratios now imply that $s$ commutes with $z_i z_j^{-1}$. If $s\ne e$, some frequent generator fails to commute with it because the center of $A_5$ is trivial. The event that $z_i$ is that generator and $z_j=e$ has probability at least $1/(54000\cdot120)>8\varepsilon$, a contradiction. Hence $s=e$ and the words differ at fewer than $\delta n$ positions.

Take the first $\lceil c_* n\rceil$ sampled rows with $c_*\varepsilon>2\log 60+1$. A union bound over $60^{2n}$ pairs ensures that any pair agreeing on them, with one eligible, differs at fewer than $\delta n$ positions. The constant here is large, and this is asymptotic. From the remaining independent rows take four rows beginning with each index, possible with high probability. Conditional on the leading indices their tails are independent. If the set $S$ of actual differences is nonempty, any row beginning in $S$ with its tail outside $S$ distinguishes the words. The probability of a missed set is bounded by

$$
 \sum_{s=1}^{\lfloor\delta n\rfloor}
 \binom ns\left(\frac{8s}{n-1}\right)^{4s}=o(1).
$$

Indeed the summands are at most $[e\,9^4(s/n)^3]^s$, with a uniform geometric majorant and each fixed term tending to zero. Thus linear raw reads suffice with an unrestricted decoder, for example by enumerating the words. This also establishes the uniqueness needed below on typical hosts.

## 7. The remaining quantifier

To prove $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ by this route, for every fixed positive integer $d$ it would suffice to find infinitely many $n$ and a host of $100n^2$ rows at each such $n$ with unique eligible completions such that

$$
  \forall\ \text{production traces of length }\le n^d,
  \qquad \exists\ S\ \text{satisfying (2) for that trace}.
$$

The choice of $S$ must be allowed to depend on the trace. By (6), choosing it before seeing the trace fails already at a linear budget. The one-gate criterion is exact, but asserting it can always be repaired up to arbitrary polynomial budgets would assume the desired lower bound.

To see why the stated quantifier suffices, the language asking for an eligible completion of the products with prescribed letters has a polynomially verifiable witness. If $\mathrm{NP}\subseteq\mathrm{P/poly}$, try up to 60 possible values at each successive position using decision circuits for that language. The host encoding has polynomial length. A polynomial-size circuit recovers the word on the unique promise and hence the bit. It also has polynomial production cost. This contradicts the stated quantifier. Conversely, polynomial production with polynomially many public indicators can be compiled to polynomial-size circuits by expanding affine maps and the final quadratic.

The proofs above give a linear bound for the full exact problem and a matching order for the common-certificate method. The adaptive statement for every polynomial remains open. A proof of the quantified statement would also give $\mathrm{P}\ne\mathrm{NP}$ because $\mathrm{P}\subseteq\mathrm{P/poly}$. Neither separation follows from the present results.

### Reproducibility

Run `python3 -B checks/check_parity_repair.py` from the directory containing this note, with assertions enabled. This independent implementation uses fresh test cases. The script checks the permutations and generation, all three nine-slot patterns, the $3^9$ baseline row pairs, interpolation on every monomial size through 80 switches, the one-gate span identity on 3,000 binary truth-table examples, 11,520 checks of (6a), 4,096 overlapping-row tests for the construction in Section 6 and the product-tree accounting. These are finite component checks. They do not verify the asymptotic statements or the earlier comparison estimate.
