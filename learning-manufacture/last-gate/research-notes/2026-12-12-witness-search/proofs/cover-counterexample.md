# A smaller test for the cover obstruction and an exact finite cost

**Proof notes for [the counterexample to the universal cover condition](../cover-counterexample.md)**

Under the comparison in [Loss and masking](../loss-and-masking.md), the pointwise cover condition fails already at $d=1$ with the same comparison constant. This refutes the sufficient hypothesis in §7 of that note. The implication from that hypothesis to a circuit lower bound remains valid. The comparison estimate and the proposed [short-budget extension](loss-and-masking.md) are compatible with the example.

Two further results are proposed for review.

- **A smaller circuit.** Part II reduces the counterexample budget from $O(n^{8/9}\log n)$ to $O(n^{7/8})$ and gives a family of exponentially many disjoint losses at that scale. It also constructs a sound test of positive mass at least $e^{-O(n^{7/8})}$ for every law chosen in advance, with the test allowed to depend on that law.
- **An exact finite optimum.** For both ten-bit losses in Appendix B the minimum unrestricted cover weight is $7/6$. The original lower bound $64/63$ is valid.

The positive-mass guarantee for an arbitrary law is exponentially small. It does not settle the inverse-polynomial minimax question or separate complexity classes. These are mathematical arguments and finite checks, without formal proof certification.

## I. Proof details for the original construction

### 1. Which law controls which quantity

Take $60\mid n$ and a host of $100n^2$ independent uniform ordered nine-tuples of distinct positions. Balanced words contain $n/60$ of each letter. The larger promise requires between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ identities, and the letters occurring at least $\lceil n/54000\rceil$ times must generate $A_5$. Each public symbol is an ordered product in $A_5$, encoded by 59 nonidentity indicators. On either promise, $P$ has identity at the pin $i$ and $N$ has a nonidentity there. A trace builds the binary span $V$ of the constant, public bits, and successive products of two current linear combinations. The survivors $H(V)$ are the positives missed by every readout in $V^2$ vanishing on $N$. Here $V^2$ is the span of pairwise wire products. A loss is the set leaving $H(V)$ at one gate. ANDs are counted, while affine maps and fan-out are free. A normalized gate increases the rank on $N$. The game value $\delta_r$ minimizes over laws $\pi$ on $P$ the largest $\pi$-mass of a single loss through $r$ normalized gates, over all traces.

For real functions let $W$ denote the infimum of total absolute coefficient weight over expansions in public binary quadratic signs, with equality required everywhere on the promise. A sound cover of $L$ is zero on $N$, nonnegative on $P$ and at least one on $L$. The infimum over these covers is denoted by $\mathcal C(L)$.

The ordinary law $\mu$ is uniform on balanced positives. The comparison laws $\nu_+,\nu_-$ control the cost of any sound nonnegative function under $\mu$. The law $\rho_\theta$ concentrates on the event that the circuit's guess and tag happen to be correct. It is used only to test a proposed cover. The law in the minimax game is chosen before the trace and has no obligation to coincide with $\rho_\theta$.

Let $K=n^{4/7}$. If $d\nu_+/d\mu\ge1-\epsilon_n$ with $\epsilon_n=o(1)$ and the comparison gap for every phase is at most $2e^{-c_1K}$, then

$$
(1-\epsilon_n)\mathbb E_\mu D
\le \mathbb E_{\nu_+}D-\mathbb E_{\nu_-}D
\le 2e^{-c_1K}W(D).
$$

The first step uses both nonnegativity and soundness. Thus one may take $B_n=2e^{-c_1K}/(1-\epsilon_n)$ in (2). The density error is multiplicative here. This preserves $c_1$ exactly. The pointwise proposal in the earlier §7 was $\mathcal C(L)<e^{c_1K}/(2n^d)$ for every loss through $n^d$ gates.

### 2. Identification of a rich candidate

Set $s=\lceil n^{8/9}\rceil$ and $k=\lceil s\log s\rceil$, using natural logarithms. Fix a block $S$ of size $s$ containing the pin. An assignment is rich if every letter occurs at least $s/120$ times there. The expected number of rows internal to $S$ is $(100+o(1))s^9/n^7=(100+o(1))n$. Binomial concentration gives the required $k=o(n)$ rows. Conditional on the inclusion indicators, their locations are independent and uniform inside the block.

For assignments $a,b$, put $h_j=a_j^{-1}b_j$. If the disagreement probability for a random ordered row is at most $\eta$, comparing two rows with the same last eight positions gives $\Pr(h_j=h_l)\ge1-2\eta$. For sampling without replacement the equality probability is at most the largest empirical frequency. Let $h$ have that frequency.

For rows differing in the second position, agreement of both products and the common value $h$ at the leader and the two varying positions have joint probability at least $1-8\eta$. The ratio of the two products cancels the common tail. Cancelling the leader gives

$$
a_j a_l^{-1}=h(a_j a_l^{-1})h^{-1}.
$$

If $h\ne e$, its centralizer omits some group element. Richness gives probability at least $1/120^2>8\cdot10^{-6}$ of drawing that element and the identity in this order. Hence $h=e$ and the Hamming distance is at most $2\eta s$ for $\eta=10^{-6}$. Only the candidate must be rich. This asymmetry makes the verifier sound even when the real word restricted to the block is arbitrary.

For distant pairs $60^{2s}e^{-\eta k}=o(1)$. For a difference set of size $l\le s/1000$, the probability of exactly one hit is at least $8l/s$ eventually. The sum over such sets is bounded by the geometric series with ratio $s e^{-8k/s}\le s^{-7}$. One hit distinguishes every assignment pair with that difference set. The cost of the $k$ checks and $O(s\log s)$ counting gates fits the budget.

Richness under $\mu$ follows from the independent-letter lower tail, followed by conditioning on the histogram of a fixed alphabet. The latter costs a polynomial factor. The fixed pin changes a count by at most one.

### 3. Conditioning on a rare correct guess

Take $19k$ disjoint public rows avoiding $S$. Group them into $k$ lists of 19. Let $U_j$ be the product of 19 bits in list $j$, using a table with 30 ones on the group. A binary matrix $M$ maps $U$ to an $s$-bit tag $T$ and a $6s$-bit guess $G$. Write $E(z_S)$ for the concatenation of distinct six-bit letter codes. Put

$$
A_\theta=\{T=\theta,\ G=E(z_S)\},\qquad
\rho_\theta=\mu(\,\cdot\mid A_\theta).
$$

For a fixed code matrix satisfying the distance requirement and a nonzero frequency $\lambda$, the sign $(-1)^{\lambda^\top M U}$ uses at least $k/4$ active groups. The independent random matrix estimate $2^{7s}e^{-k/8}=o(1)$ proves the required existence. Its use of large XOR maps is permitted by the stated gate model.

The character contributed by the hidden target $E(z_S)$ can be absorbed into the bounded function $F$ of the block. The independent free letters for the 19 columns lie outside $S$, so $F$ is fixed after exposing the other letters. One may take its absolute value at that point. Each individual quadratic phase factor touches at most 18 hidden sites and misses a column. The phases for the histogram touch one site each. In the successive Cauchy–Schwarz steps these unit factors cancel.

The two copies of a free letter give independent fair bits after multiplication by the fixed surrounding group elements and application of the balanced bit table. The sign of a product of 19 fair differences has mean $1-2^{-18}$. Disjoint groups give the bound in the manuscript. With

$$
a_0=\frac{-\log(1-2^{-18})}{4\cdot2^{19}}>0,
$$

each nonzero frequency contributes at most $n^{O(1)}e^{-a_0 k}$ after conditioning on balance. Histogram inversion modulo $n+1$ is exact and the absolute coefficients sum to one. Factoring out the main term $2^{-7s}$ leaves a relative error bounded by

$$
\varepsilon_n=2^{7s}n^{O(1)}e^{-a_0 k}.
$$

Since $s=o(k)$ this is exponentially small in $k$. Dividing by the event probability costs at most $2\varepsilon_n/(1-\varepsilon_n)$ in the conditional expectation difference for any test of absolute value at most one of the specified form. The same calculation with only the tag gives its marginal law. The bound is deterministic once the disjoint rows and code are fixed, so no union bound over $Q,F,\theta$ or over covers is needed. The numerical constant $a_0$ is tiny. These estimates are asymptotic.

### 4. Fiber protection, normalization and disjointness

The key point in Appendix A is that the outside names are counted before selecting the disjoint rows. For $h\le4$ names, $u$ raw repeats including pin hits and $j\ge1$ distinct candidate blocks causing $v$ additional mergers, the total expected witness count is

$$
O\left(n^{2h-u-v}(k/n)^j\right).
$$

Even the equality case $u+v=2h$ tends to zero because $k=o(n)$. This is a simplification of the linear-family version of the argument. For a pair of rows the unavailable slots on a side are bounded by the defect plus at most one for a double block confined to that side. When there is such a merger, the defect is at most three. Without mergers it is at most four. The three- and four-row bounds leave at most one potential five-hit offender, whose excess hits can be omitted.

Compensating inside a retained row preserves its ordered product by solving for one other letter. Reversing the choices on fresh positions preserves the entire histogram. Four positions lie in at most two host rows with high probability. Consequently only constantly many auxiliary positions must be excluded at each step on account of rows already touching four switch supports. All prescribed letters use $O(k)=o(n)$ sites. The remaining counts can be filled identically at every corner. The ten differences isolate the desired interaction. The augmentation ideal satisfies $I=I^2=I^5$ over $\mathbb F_2[A_5]$, so the differences span all 59 coordinates on each side. The unary case then removes the remaining dependence on outside public symbols.

The circuit computes $w=[T=\theta]$ and uses $G$ as a proposed assignment on $S$. It checks the letter codes, richness, identity at the pin, and agreement with the internal tests. Every internal raw indicator is first multiplied by $w$, as is the final answer. The selector, code and verification together cost at most $R=Ck$ ANDs. On $A_\theta$ the word is correct by definition. Under $\rho_\theta$ it is also rich with probability $1-o(1)$ by taking $F$ to be the richness indicator. Soundness follows from identification of the candidate whenever the test passes with $w=1$.

On a fiber with selector $w=0$, the guess, tag and selector wires are constant, every masked raw input is zero and all verification wires are constant. The unrestricted original public inputs are still in $V$. Readouts therefore restrict to public quadratics on this fiber, which is exactly the situation handled by Appendix A. Every positive there survives every prefix.

When $ab=c$ on $N$ with $c\in V$, the old quadratic $ab+c$ is zero on $N$ and on all old survivors. The new coordinate is redundant on these sets. Substituting $c$ in future gates preserves the survivor sequence by induction, with repeated sets removed. Earlier lost points cannot return. It is enough that previously accepted positives are covered by the losses. The shortened trace need not reproduce its former output on already eliminated points.

Thus, for each tag, the losses cover a set of $\rho_\theta$-mass $1-o(1)$, lie inside that tag and start from $H(V_0)=P$. One loss has conditional mass at least $(1-o(1))/R$. The disjointness is across the different tag-specific traces. The lower bound on ordinary mass uses only $L_\theta\cap A_\theta$, while the upper bound uses the whole tag. Thus $(1-o(1))2^{-7s}/R\le\mu(L_\theta)\le(1+o(1))2^{-s}$.

### 5. Why even covers crossing the mask fail

For each phase the change in mean under $\rho_\theta$ is at most $e^{-\gamma k}$ for a fixed $\gamma>0$. By linearity and the triangle inequality the change for any expansion of $D$ is at most that error times its absolute coefficient sum. Taking the infimum gives (6). For every admissible cover, (6) and (2) give

$$
\frac{1-o(1)}R
\le \rho_\theta(L_\theta)
\le \mathbb E_{\rho_\theta}D
\le \big(B_n+e^{-\gamma k}\big)W(D).
$$

The second inequality holds regardless of how far $D$ extends beyond the tag. A sign expansion has to agree on the negatives as well as the positives for the final estimate. Taking the infimum and inserting the specific coefficient in Part I.1, the ratio to the threshold proposed at $r=n^d$ is at least

$$
(1-o(1))\frac{n^d}{R}\longrightarrow\infty
\qquad(d\ge1).
$$

Here $K=o(k)$ and $R=o(n)$. This checks the strict comparison at the same constant. The identical reasoning applies conditionally to any replacement exponent $K'$ and constant $c'$ giving a gap $2e^{-c'K'}$ with $K'=o(k)$, including the proposed $K'=n^{2/3}$.

The shorter version without tags suffices to refute the pointwise condition. The tags supply the further conclusion that all of the selected losses are small under $\mu$ and pairwise disjoint. They do not turn the circuit-dependent conditional law into a minimax lower bound of order $1/R$.

## II. A proposed $O(n^{7/8})$ construction

### 1. Statement

In this part reset the block size to $s=\lceil A n^{7/8}\rceil$, where $A$ is a sufficiently large absolute constant. The same host model admits the following with probability $1-o(1)$, on either promise. Write $R=\lceil C s\rceil$ for a sufficiently large absolute constant $C$.

1. For every probability law $\pi$ on $P$ there is a sound conjunction of $O(s)$ prescribed public row values of $\pi$-mass at least $e^{-c_0s}$, with $c_0$ absolute. Consequently $\delta_R\ge e^{-c_0 s}/R$.
2. There are $2^s$ pairwise disjoint single losses $L_\theta$ through $R$ gates, on possibly different normalized traces, satisfying

$$
\frac{(1-o(1))2^{-7s}}{R}\le\mu(L_\theta)\le(1+o(1))2^{-s},
\qquad
\mathcal C(L_\theta)\ge\frac{1-o(1)}{R B_n}.
$$

The latter bound holds for **every** coefficient $B_n$ valid in $\mathbb E_\mu D\le B_n W(D)$ for all nonnegative sound $D$. It includes the best such coefficient. One can choose the losses independently of the numerical value of $B_n$.

The idea is to verify the eight letters following the pin in one particular public row. At this scale a block can have unobserved positions. We only need a large set of positions on which all assignments agreeing with a suitable candidate must coincide.

### 2. Preparing the host

Partition the positions other than $i$ into $q=\lfloor(n-1)/s\rfloor$ disjoint blocks of size $s$, ignoring the remainder. Thus $q\to\infty$. Use three independent batches of the host, for instance $30n^2$ rows for internal tests, $30n^2$ for a row starting at $i$, and the remaining $40n^2$ for the disjoint selector rows. Row choices are made from the host without any hidden letters.

Take the fixed constants

$$
a=\frac{1}{61\cdot108000},\qquad
\eta=\frac{a^2}{16},\qquad
\tau=10^{-3}.
$$

Call an assignment on a union $U$ of at most 61 whole blocks suitable if the identity and every letter of some generating set have frequency at least $a$ there. For such an assignment the two ratio comparisons from Part I.2 still work. Any nonidentity multiplier fails to commute with some generator, and the probability of drawing this generator and the identity is at least $a^2>8\eta$. Thus disagreement at most $\eta$ implies Hamming distance at most $2\eta |U|<\tau s$.

Fix $C_1$ so that $C_1\eta>2\log60+2$ and $8\tau C_1>\log2+2$. For each nonempty union $U$ of at most 61 blocks use the first $m_U=\lceil C_1|U|\rceil$ internal tests in the first batch. For $u=|U|$ their expected available count is

$$
30n^2\frac{(u)_9}{(n)_9}
=(30+o(1))u\frac{u^8}{n^7}\ge (30+o(1))A^8u.
$$

Choose $A$ after $C_1$ so this exceeds twice the requirement for large $n$. The binomial tail is $e^{-\Omega(u)}$. Conditional on the inclusion indicators the first $m_U$ internal rows are independent uniform rows of $U$. The chance of any suitable assignment and another assignment at distance at least $\tau s$ agreeing on all of them is at most $60^{2u}e^{-\eta m_U}$. The number of unions is $O(q^{61})$, polynomial in $n$. A union bound gives the distance guarantee simultaneously. The samples for overlapping unions may be dependent.

### 3. Recoverable positions inside each block

For a single block $B$ and its $m_B$ tests, call $D\subseteq B$ a stopping set if no test has exactly one position in $D$. Any difference set of two assignments agreeing on the tested products is a stopping set, by bijectivity of a product in one slot.

For $\tau s\le |D|\le 2\tau s$, the chance of exactly one hit by a random test is at least $8|D|/s\ge8\tau$ eventually. The probability of any stopping set in this interval is at most $2^s e^{-8\tau m_B}=e^{-\Omega(s)}$. This holds for all blocks simultaneously with high probability.

Stopping sets are closed under union. If a row hit a union at exactly one site, any member set containing that site would also receive exactly one hit. Let $J_B$ be the union of **all** stopping sets of size below $\tau s$. Then $|J_B|<\tau s$. Otherwise the first partial union reaching $\tau s$ would have size below $2\tau s$ and lie in the forbidden interval. Put $B^*=B\setminus J_B$.

If a suitable candidate on a union $U$ containing $B$ agrees with the real assignment on the public tests for $U$ **and** for $B$, it agrees with the real assignment at every position of $B^*$. Indeed its total discrepancy on $U$ is below $\tau s$, and the part in $B$ is a stopping set for the block tests. Testing both lists matters when $U$ is larger than $B$.

Now use the independent second batch. The conditional probability for one row to start at $i$ and have its eight remaining positions in a common $B^*$ is

$$
\frac{1}{n}\sum_B\frac{(|B^*|)_8}{(n-1)_8}
\ge c\frac{q s^8}{n^9}.
$$

The expected count is $\Omega(qs^8/n^7)=\Omega(q)$, and the probability of no such row is at most $e^{-\Omega(q)}$. Fix one successful row $E_0=(i,j_1,\ldots,j_8)$ and its block $B_0$. Trying many blocks is important because one prescribed block would give only a constant expected number at this scale. The sets $B^*$ can be defined by exhaustive search. Their computation is part of the permitted nonuniform choice of the host-dependent circuit. Only the chosen row and test lists enter the circuit.

### 4. A sound conjunction for every positive law

Fix a union $U$ containing $B_0$ and a suitable assignment $b$ on $U$. Require the test products for $U$ and $B_0$ to have their values under $b$. Also require

$$
Y_{E_0}=b_{j_1}b_{j_2}\cdots b_{j_8}.
$$

Any passing word agrees with $b$ at these eight sites. Cancelling the ordered tail gives $z_i=e$. This is sound even against an unrestricted assignment with a different pin.

Every positive is covered by some such conjunction. Each required frequent letter of the larger promise, including the identity, occurs at least $n/54000$ times globally. After ignoring the pin and fewer than $s$ leftover sites it still occurs at least $n/108000$ times for sufficiently large $n$. For each of these at most 60 letters choose one block with frequency at least $1/108000$. Their union with $B_0$ has at most 61 blocks and the real assignment is suitable there. Balanced positives satisfy the same condition.

There are at most $O(q^{61})60^{61s}\le e^{c_0s}$ candidate conjunctions, for example with $c_0=61\log60+2$ eventually. Thus any probability law $\pi$ on $P$ assigns at least $e^{-c_0s}$ to one test. Each equality to a fixed row symbol is an affine predicate in its indicators, including equality to the identity. The conjunction of $O(s)$ such predicates costs $O(s)$ ANDs and has weight at most one by the character expansion of a system of affine equations.

Since $H(V_0)=P$, some normalized step loses $\pi$-mass at least $e^{-c_0s}/R$. The test is chosen **after** $\pi$. Minimizing yields the first assertion. This argument also gives two bounds that are useful independently.

- Every valid coefficient $B_n$ for $\mu$ is at least $e^{-c_0s}$, by taking $\pi=\mu$.
- For any positive and negative probability laws, their maximum expectation gap over public signs is at least $e^{-c_0s}$. In fact affine signs suffice, by expanding the same conjunction chosen for the positive law.

The second bound limits how fast uniform comparison over this class can decay on these hosts. It gives no polynomial lower bound on $\delta_R$. The earlier $n^{6/7}$ seed construction has a better mass exponent at a larger, linear gate budget. The new guarantee applies already at a sublinear budget.

### 5. Turning the smaller test into the tagged counterexample

Use only $B_0$ for the guessed assignment, with the original richness threshold $1/120$. Such an assignment is suitable. The verifier checks the encoding, richness, the $m_{B_0}$ internal products and the single ordered-tail equality at $E_0$. Full identification inside $B_0$ is unnecessary. A correct guess of a rich block for a balanced positive passes, and every passing word has pin $e$.

Counting occurrences costs $O(s)$ ANDs on this fixed alphabet. Form a balanced binary tree of additions for each letter, padding to a power of two if needed. Level $j$ uses $O(s/2^j)$ additions of $O(j)$ bits at constant cost per bit, so the total is $O(s\sum_{j\ge1}j/2^j)=O(s)$. The final comparisons use $O(\log s)$ gates.

Let $k=\lceil C_2s\rceil$ for a sufficiently large **constant** $C_2$. In the reserved third batch take the first $40k$ candidates and select $19k$ disjoint rows avoiding $B_0$ and the pin. The selection and fiber proof in Appendix A apply since $k=o(n)$ and $B_0$ was chosen from other batches. For the merger estimates one counts all outside names in the original host unconditionally, including names used by the earlier batches. The event holds for every disjoint choice from the candidate pool. Only the availability of rows avoiding the chosen block uses independence of the third batch.

Use the same code, with $s$ tag bits and $6s$ bits for the block. The calculation of Part I.3 still works with $k$ a constant multiple of $s$. Choose $C_2$ with

$$
C_2/8>7\log2+1,\qquad
a_0 C_2>7\log2+c_0+2 .
$$

The first inequality gives a suitable code. The second makes the conditional phase error $o(e^{-c_0s})$ even after the histogram cost and the character sum. By Part II.4 the error is $o(B_n)$ for every valid coefficient. Under the conditional law, richness of $B_0$ still has probability $1-o(1)$ because its indicator is allowed as $F$.

Mask all raw verification inputs, **including those of $E_0$**, and the final output by the selector. The cost is $O(s)$. The fiber argument protects every positive of the other tags. The same normalization, averaging and cost argument as in Part I gives the second assertion. The choice of $C_2$ is very large but fixed independently of $n$ and of the unknown optimal comparison coefficient. The new family uses the smaller block size in its tag count and probability estimates as well as in its gate budget.

This gives a direct incompatibility with a universal cost threshold $1/(r B_n)$ for any $r/R\to\infty$. It also localizes the first possible positive minimax loss. Subject to the previously proposed short-budget theorem it occurs above a small multiple of $n^{2/3}$ and by a large multiple of $n^{7/8}$. This interval concerns **nonzero** loss. The target $1/r$ is much larger than the lower bound obtained here.

## III. What allowing exceptions changes

Let $\sigma$ be a fixed positive law and $B>0$ satisfy $\mathbb E_\sigma D\le B W(D)$ for every nonnegative sound $D$. For any loss $L$ one has the exact identity

$$
\inf_{E\subseteq L}\big(\sigma(E)+B\mathcal C(L\setminus E)\big)=\sigma(L).
$$

For every $E$ the cover bound gives $B\mathcal C(L\setminus E)\ge\sigma(L\setminus E)$. Taking $E=L$ and the zero cover gives equality. The identity distinguishes the useful two-budget sufficient condition of §5 from an unrestricted optimization over exceptions. A proof using exceptions still needs an independent reason that the exceptional part is small.

For the submitted family there is a quantitative tradeoff. Write $p_\theta=\mu(A_\theta)$ and let $E\subseteq L_\theta$. The same witness law gives

$$
\mathcal C(L_\theta\setminus E)\ge
\frac{\max\{0,\ \rho_\theta(L_\theta)-\mu(E)/p_\theta\}}
{B_n+e^{-\gamma k}}.
$$

Indeed $\rho_\theta(E)\le\mu(E)/p_\theta$. An exception of size $o(2^{-7s}/R)$ under $\mu$ preserves the leading lower bound. On the other hand, the whole loss has mass at most $(1+o(1))2^{-s}$. For any fixed $d$ the manuscript's allowance $1/(2n^d)$ under $\nu_+$ can absorb it in full. The same observations apply to Part II with its own block size and error.

Thus a meaningful next target is to bound the mass of losses that remain expensive **after** a prescribed amount of trimming. These examples cannot decide whether such a bound holds for every long trace.

## IV. Exact cost in the ten-bit model

Let $x=(x_0,\ldots,x_5)$, $y=x_6$ and

$$
g(x)=x_0x_3+x_1x_4+x_2x_5+x_0x_1x_2,\qquad f=y+g(x)
$$

over $\mathbb F_2$. The positive class is $f=1$. The last three bits give a selector $w$ that is their product or its complement. In either case the loss is the whole set $\{f=1,w=1\}$. This follows also from the exact prefix checks below.

### Upper bound

For $v\in\mathbb F_2^3$ let $p_v$ be the indicator of $(x_0,x_1,x_2)=v$. Its cubic term is $x_0x_1x_2$. Thus $f+p_v$ is quadratic for every $v$. At any input exactly one of these eight signs is flipped relative to $(-1)^f$. As a real indicator,

$$
\mathbf1_{f=1}=\frac12-\frac1{12}\sum_{v\in\mathbb F_2^3}(-1)^{f+p_v}.
$$

This cover ignores the selector and has weight at most $1/2+8/12=7/6$.

### Lower bound

Fix the last three bits at any value giving $w=1$. Every cover now dominates one on the entire seven-bit positive class and vanishes on the negative class. Restriction cannot raise the degree or the absolute coefficient sum of any phase expansion. Use the functional

$$
\Lambda(D)=\mathbb E_{f=1}D-\frac17\mathbb E_{f=0}D
$$

with uniform class averages. It is at least one on a cover. The required dual estimate is $|\Lambda(\phi)|\le6/7$ for every quadratic sign.

Write its polynomial as $q(x)+y\ell(x)$ with $q$ quadratic and $\ell$ affine. Define two signed averages on uniform six-bit inputs,

$$
A=\mathbb E[\mathbf1_{\ell=0}(-1)^q],\qquad
B=\mathbb E[\mathbf1_{\ell=1}(-1)^{q+g}].
$$

Then the two class means are $A-B$ and $A+B$, so $7\Lambda(\phi)=6A-8B$.

A nonconstant binary polynomial of degree at most $d$ has absolute sign bias at most $1-2^{1-d}$ on a full cube. To see it, keep a nonconstant monomial of maximal degree, fix all other coordinates and observe that the restricted polynomial takes both values. The same argument applies after parameterizing an affine slice.

- If $\ell=0$ identically, $|6A|\le6$. If $\ell=1$ identically, $q+g$ retains its cubic term and $|8B|\le8\cdot3/4=6$.
- Suppose $\ell$ is nonconstant. If $q$ is nonconstant on $\ell=0$, then $|A|\le1/4$ and $|B|\le1/2$, giving $|6A-8B|\le11/2$.
- Otherwise $q$ is constant on $\ell=0$. The function $q+g$ must be nonconstant on $\ell=1$. If both restrictions were constant, adding the appropriate affine function of $\ell$ to $q$ would make $q=g\ell$ everywhere. This would give a nonzero quadratic vanishing on the class $f=0$ via $q+y\ell$, contradicting the full rank 29 verified below. Hence $|B|\le3/8$ and $|6A-8B|\le3+3=6$.

The small rank fact also has a direct proof. If $g\ell$ were quadratic for nonconstant $\ell$, its quartic coefficients first force the linear part of $\ell$ to involve only $x_0,x_1,x_2$. For any nonzero coefficient at $x_j$ among those three, choose $h\in\{0,1,2\}$ different from $j$. The cubic monomial $x_jx_hx_{h+3}$ in $g\ell$ has that same nonzero coefficient and cannot cancel. For $\ell=1$ the original cubic remains. This proves independence on $f=0$, and translating $y$ by one proves it on $f=1$.

It follows that $1\le (6/7)W(D)$ for every cover. Together with the upper bound this gives

$$
\boxed{\mathcal C(\{f=1,w=1\})=7/6}
$$

for both selectors. The lower bound allows arbitrary extra covered positives, as in the main problem.

## V. Finite verification and reproducibility

The [independent program](../checks/check_cover_counterexample.py) uses the following explicit conventions for the small code and the two-cubic experiment.

- The code has seven output bits and fourteen input bits with the columns listed in the program. The program checks the 127 nonzero frequencies, all 16,384 inputs, and all 16,384 tag-and-guess equality pairs. The exact output character means were also checked under independent inputs of success probability $2^{-19}$. This short code illustrates the identity. Its parameters do not demonstrate asymptotic mixing.
- The two-cubic example uses a uniform six-bit $X$, an independent fair target bit $Y$ and the condition $Y=X_0X_1X_2+X_3X_4X_5$. The gap for the sign of $Y+Q(X)$ is the absolute correlation of the cubic sign with $(-1)^Q$. Its maximum over all $2^{21}$ quadratics up to global sign is $9/16$. Conditioning on a fixed value of the cubic alone would be a different experiment.
- The ten-bit check forms truth tables as integers and eliminates the binary columns restricted to the negative class. A basis of the resulting null relations gives every lost positive by taking the union of their supports. Each of the six produced products increases the negative rank by one. The first five lose no points. The sixth loses exactly 64 or 448, depending on the selector.
- The cover checks verify the two class ranks, the eight-term quadratic expansion and its pointwise values, and the obstruction for all 126 nonconstant affine multipliers. The analytic dual argument supplies the exact lower bound.
- The stopping-set check enumerates all 1,024 three-uniform hypergraphs on five vertices and verifies the union argument at a small cutoff. This is a local check of the deterministic step only.



See the [independent Python checks](../checks/check_cover_counterexample.py) and [reproduction guide](../checks/README.md) for the finite experiments.
