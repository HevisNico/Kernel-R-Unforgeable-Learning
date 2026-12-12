# Kernel R | Choosing the initial letters after seeing the host

**Research supplement to *Checking the last implication in Kernel R* · 12 December 2026**

## Main result

The audit gives a way to reconstruct a word after supplying $b=\lceil n^{6/7}\rceil$ prescribed letters. We can save a factor of $\log n$ in the number of letters to guess by inspecting the row indices first. The resulting exact search algorithm takes

$$
\boxed{\quad 60^{\,O(n^{6/7}/\log n)}\operatorname{poly}(n)\quad} \tag{1}
$$

on the same typical ordered nine-letter host, for **every** valid public word. Its schedule is independent of every product value. The running time is still superpolynomial for the exhaustive implementation.

The second result identifies the scope of the improvement. The number of initial letters is optimal up to constants for propagation. This remains true if a step is allowed to deduce a new letter by arbitrary reasoning with up to $c n^{5/7}$ raw rows and all already known letters, for a sufficiently small absolute $c>0$. The proof constructs a small set beyond which even a local exclusion of one candidate value is impossible.

| Timing of the choice of initial positions | Sufficient for single-row propagation | Necessary even for the local deductions of Section 3 |
|---|---:|---:|
| A prescribed set independent of the random host | $O(n^{6/7})$ | $\Omega(n^{6/7})$ |
| Positions chosen after the entire host is known | $O(n^{6/7}/\log n)$ | $\Omega(n^{6/7}/\log n)$ |

The first lower bound concerns each set fixed before the draw. The second holds simultaneously for all sets on the same host. Neither counts how many initial assignments an unrestricted solver must actually examine.

Sections 5 and 6 give two further consequences. The equal classes in the audit can be made larger. Also, a real polynomial threshold test of linear degree can fail on the residual bit and on an explicitly polynomial-time control bit for exactly the same reason.

**Status.** These are paper arguments submitted for independent review. Appendix A gives independent finite checks. No external refereeing or Lean formalisation is claimed. This note does not prove a separation of complexity classes.

## 1. The setting and the implication under review

Let $G=A_5$, $q=60$. Draw $100n^2$ independent ordered nine-tuples of distinct positions in $[n]$. Repeated rows across the list are allowed. The ordered host is $C$, and the public input is

$$
Y_I(z)=z_{i_1}\cdots z_{i_9},\qquad z\in G^n.
$$

Natural logarithms are used unless the base is indicated. All high-probability statements refer to $n\to\infty$.

The original identity experiment samples either an identity position or a nonidentity position with equal prior probabilities. Eligibility requires an identity frequency in $[1/(2q),2/q]$ and generation of $G$ by letters appearing at least $n/(900q)$ times. The control in the audit holds the host, the public map and the identity question fixed. It changes the hidden law. The local laws used in the moment argument persist, yet inversion on the zero class is polynomial-time. The critical qualification is that this class occupies only $60^{-b}$ of the cube.

The fixed-bit construction in [One fixed bit when the order is public](one-fixed-bit.md) has a different scope. Its verifier is deliberately encoded in repeated rows and balanced tables. It yields no hardness transfer to this independent raw host. Here we retain the original independent draw and obtain (1) without an assumption about circuit lower bounds.

### 1.1. Uniqueness where it is needed

For any two words differing on at least $1/(4n)$ of the possible ordered rows, the chance of agreement on all sampled rows is at most $\exp(-25n)$. A union bound over $q^{2n}$ pairs gives a vanishing failure probability.

For two words agreeing on the sample, fix distinct $i,j$ and choose a random common context for inserting $i$ or $j$ in the first position. Each marginal is uniform under an event of probability at least $1/(2n)$, imposing that index and excluding the other. The two conditional disagreement probabilities add to less than one. There is a common context where both rows agree between the words. Cancelling the common tail in the ratio of the two products gives

$$
w_iw_j^{-1}=z_i z_j^{-1}.
$$

Thus $w_i=z_i d$ for all $i$ and one $d$. Repeat the argument in the second position. The common first letter conjugates the ratio, so $d$ commutes with every $z_i z_j^{-1}$. On an eligible word the identity occurs and the letters generate $A_5$. Its centre is trivial, hence $d=e$. This proves uniqueness simultaneously for every eligible input, including against ineligible competitors.

Existence of a compatible word needs no uniqueness assumption. The algorithm below always checks its proposed word on the whole public input.

## 2. Upper bound by choosing a seed in each useful component

Call the letters supplied by guessing **seeds**. If all but one letter in a row are known, the missing letter is determined. For a product in the form $y=Lz_iR$ the solution is $L^{-1}yR^{-1}$. We can plan such operations using just the index lists.

A more efficient choice of seeds uses rows with **two** unknowns. Keep rows whose first two positions are outside the current known set and whose final seven positions are inside it. Each gives an edge between its first two indices. If the known tail product is $P$, the equation is $z_u z_v=yP^{-1}$. Either endpoint determines the other. One seed per connected component therefore suffices, even if the group is noncommutative.

The component idea is related to the multistage construction of [Feige, Krivelevich and Reichman, *Contagious Sets in Random Graphs*](https://arxiv.org/abs/1602.01751). Our edge probabilities and the lower bound for deductions using several rows are derived below for the ordered hypergraph.

### 2.1. The schedule

Put $b=\lceil n^{6/7}\rceil$, $J=\lceil\log_2\log_2 n\rceil$, and $s_j=\lceil b/2^j\rceil$. Start with an arbitrary $s_J$ seeds. For $j=J,J-1,\dots,1$, take a fresh batch of $\lfloor n^2/2^j\rfloor$ rows. At the beginning of that stage exactly $s_j$ positions are scheduled to be known. Build the graph above just once for this stage. Use large components first until exactly $s_{j-1}$ positions have been scheduled. On the final component take a connected prefix of a breadth-first traversal. Unused vertices remain available for later stages.

A spanning tree records the row to use for each discovery. All choices, including the seed in each component, can be made deterministically from the indices, using the least available index for ties. The stages consume fewer than $n^2$ rows. A disjoint batch of $n^2$ rows is reserved to complete the scan from $b$ known positions. The control construction later uses two additional disjoint batches.

### 2.2. There are enough large components

Condition on all earlier stages. Write $s=s_j$, $v=n-s$, and $(u)_k=u(u-1)\cdots(u-k+1)$. A fresh row is useful with probability

$$
p_j=\frac{(n-s)_2(s)_7}{(n)_9}
\ge \frac14(s/n)^7
\ge \frac{2^{-7j}}{4n}
$$

for all large $n$, uniformly in the stages. Indeed $s_J\to\infty$ and $s_0=o(n)$. Given usefulness, the endpoints are uniform ordered distinct vertices among the $v$ vertices. The number of useful rows has mean at least $n2^{-8j}/8$. Conditional on this count, the endpoints are independent.

For the proof only, couple the useful edges to a prefix of a common independent edge sequence whose length is Poisson with mean $\lambda_j=n2^{-8j}/32$. With failure probability $\exp(-\Omega(n2^{-8j}))$ this prefix is contained in the actual edge sequence. This follows by comparing both counts to $2\lambda_j$ with binomial and Poisson tail bounds. Poisson splitting gives independent unordered edge indicators with probability

$$
1-\exp\left(-\frac{2\lambda_j}{v(v-1)}\right)
\ge \frac{2^{-8j}}{32n}.
$$

For integers

$$
\ell_j=1+\left\lfloor\frac{\log_2 n}{224(j+1)}\right\rfloor
$$

try $\lfloor n/(4\ell_j)\rfloor$ disjoint path explorations. Start each at an unused vertex. Query edges from its endpoint to unused vertices, follow one available edge and continue until the path has $\ell_j$ vertices or cannot continue. Retire all visited vertices, also on failure. At least $n/2$ vertices are available during this experiment for large $n$. An edge queried from the current endpoint to an unused vertex has never been exposed, since all earlier sources are retired or earlier vertices of the current path. Each extension thus succeeds conditionally with probability at least $2^{-8j}/128\ge 2^{-8(j+1)}$.

A complete path has conditional probability at least $n^{-1/28}$. The success count stochastically dominates a binomial variable with the corresponding number of trials and this success probability, by sequential coupling. Except with probability $\exp(-\Omega(n^{27/28}/\log n))$, successful disjoint paths cover $\Omega(n^{27/28})$ vertices. This is more than $b$. They need not be separate components. It follows that at least $b$ vertices lie in components of size at least $\ell_j$.

The latter property is monotone under adding edges, so it transfers from the Poisson prefix to the actual batch. The smallest $n2^{-8j}$ is $\Omega(n/(\log n)^8)$, sufficient for a union over the $J$ stages. The algorithm only has to sort components of the actual graph.

### 2.3. Seed count and completion

The number of supplied letters through the graph stages is at most

$$
s_J+\sum_{j=1}^J\left\lceil\frac{s_{j-1}-s_j}{\ell_j}\right\rceil
=O\left(\frac{b}{\log n}\right).
$$

Indeed $1/\ell_j\le224(j+1)/\log_2 n$, the increment is at most $b/2^j+1$, and $\sum_{j\ge1}(j+1)2^{-j}$ converges.

The final fresh scan is the one in Section 2 of the [original audit](last-implication.md). At $s$ known positions the next row succeeds with probability

$$
p_s=\frac{n-s}{n}\frac{(s)_8}{(n-1)_8}.
$$

An infinite fresh stream gives independent geometric waiting times because their conditional laws depend only on $s$. For $b\le s\le n/2$ one has $p_s\ge(s/n)^8/4$ for large $n$. For $s>n/2$ use $p_s\ge c_1(n-s)/n$ with an absolute $c_1>0$. Summing their means and variances gives

$$
\mathbb E T\le(4/7+o(1))n^2,\qquad
\operatorname{Var} T=O(n^{22/7}).
$$

The first estimate follows from $4n^8\sum_{s\ge b}s^{-8}$ plus $O(n\log n)$, the second from $16n^{16}\sum_{s\ge b}s^{-16}$ plus $O(n^2)$. The scan therefore finishes within its $n^2$ rows with failure probability $O(n^{-6/7})$.

After this planning step, enumerate assignments to the chosen seeds. For each assignment replay the recorded deductions and verify all rows. For an eligible word the unique successful candidate is the original word. For any valid input at least one candidate succeeds. On an unsuccessful planning event, detected from the indices alone, one can fall back to exhaustive search over all positions. The bound (1) applies on a single high-probability host event for all inputs. This event includes the additional graph-stage conditions. We do not assert the same runtime for every exceptional host that happens to pass only the original audit's checks or for the expectation under an expensive fallback.


## 3. A matching lower bound for local deductions

A single-row propagation schedule is one way of using the seeds. We now allow a substantially stronger deduction at each step. A step may inspect a set of up to $D$ actual rows, combine their values in any way, and use every previously obtained hidden letter. For an exact deduction, the claimed value must follow from those row equations and those known letters alone. Different steps can use overlapping row sets. The order of the deductions and the choice of rows need not be fixed in advance.

The argument covers arbitrary local certificates of a value. It even rules out exclusions of individual candidate values outside a small set. A general program can maintain joint relations from more than $D$ rows, obtain global information about the input, or use a premise not implied by the chosen local equations. Those operations are outside the claim.

### 3.1. The structural statement

Fix

$$
\alpha=10^{-6},\qquad H=\alpha n^{6/7},\qquad
t_0=\lfloor H/\ln n\rfloor,\qquad D=\lfloor\alpha^2 n^{5/7}\rfloor .
$$

The constants are conservative and the theorem is asymptotic. A vertex is **private outside $K$** in a row family if it is outside $K$ and appears just once in that family. Ignore rows wholly inside $K$.

**Lemma.** With probability $1-\exp(-\Omega(H))$, simultaneously for every $S\subseteq[n]$ with $|S|\le t_0$, there exists $K\supseteq S$, $|K|\le H$, such that every nonempty family of at most $D$ rows meeting $[n]\setminus K$ individually has at least two private vertices outside $K$.

For a prescribed $S$ independent of the host the same conclusion holds for $|S|\le H/4$. The larger allowance for a prescribed set comes from omitting a union bound.

### 3.2. Growing a set until it has the property

Start at $K=S$. If the property fails, take a violating family of at most $D$ rows, each with a vertex outside $K$. Form its bipartite incidence graph on the rows and all vertices outside $K$ that they use. Choose one connected component. Call its rows a batch and grant **all** its outside vertices for free by adding them to $K$. Each batch adds at least one vertex. Since the entire family has at most one private outside vertex, the chosen component does as well. A used row becomes internal and can never be used again.

If the process accumulates at least $H/20$ rows, stop at the first such time. The total number $R$ of used rows then satisfies

$$
H/20\le R\le H/20+D\le H/12
$$

for all sufficiently large $n$. At most $|S|+9R\le H$ vertex names are in use. We will rule out every such history with high probability. If the threshold is never reached the closure stops with the desired property and size.

### 3.3. Counting histories without paying for chronological order

The following accounting is the key step. Each newly granted vertex is owned by the unique batch at which it first appears outside the known set. Within that batch use one canonical slot as its representative, by row index and position. Every other appearance in that batch points to this representative. In a later batch its appearances point to the earlier owner, or to an initial seed if applicable.

For a batch of $r$ rows let $v$ be the number of newly granted vertices, $L'$ their total number of occurrences within the batch, and $\kappa=L'-v$. Connectivity implies $L'\ge r+v-1$. Having at most one private outside vertex implies $L'\ge 2v-1$. Set

$$
j=\kappa-r+1\ge0,\qquad g=2\kappa+1-L'\ge0.
$$

In particular

$$
9r-L'=7r+1-2j+g. \tag{2}
$$

To count descriptions, temporarily label the batches $1,\ldots,p$ without requiring the labels to be chronological. Within each batch list its row positions in increasing order of their indices in $C$. Use three slot types, namely a fresh representative, a repeat of such a representative, or a reference to a seed or an earlier owner. For an upper bound we allow old references to point to any representative in any batch, even if the implied precedence constraints are impossible. There are at most $H$ options per old reference. There are at most $9r$ options per fresh repeat. A fresh representative receives an actual name in $[n]$. Only representatives own names. Thus all pointers in a valid description specify the row entries without any further choice of time order.

For a prescribed seed set and a fixed ordered list of batch sizes the total number of ways to choose their distinct row positions is at most $(100n^2)^R/\prod r!$. The probability of prescribed entries on these rows is $(n)_9^{-R}$ if every row is injective, and zero otherwise. Invalid descriptions can be dropped.

For a batch of size $r$, the contribution including its share of row choices, maximized over admissible $L',v$ and summed over slot patterns by a crude bound, is at most

$$
\begin{aligned}
&3^{9r}\frac{(100n^2)^r}{r!(n)_9^r}
       (9r)^\kappa n^v H^{9r-L'}\\
&\qquad\le C_*^r n^{2r-\kappa} r^{\kappa-r}(H/n)^{9r-L'}\\
&\qquad= (C_*\alpha^7)^r\frac{H}{r}
 \left(\frac{r}{\alpha^2 n^{5/7}}\right)^j
 \left(\frac Hn\right)^g
 \le (C_*\alpha^7)^r H . \tag{3}
\end{aligned}
$$

Here $C_*=10^{16}$ suffices since $(n)_9\ge n^9/2$ eventually, $r!\ge(r/\mathrm e)^r$, $\kappa\le9r$, and $200\mathrm e\,3^9 9^9<10^{16}$. The equality uses (2). The bound on $r$ is precisely where the deduction width enters.

**Why division by $p!$ is justified.** If a history with $p$ batches exists, its ownership pointers and actual row sets describe a collection with $p!$ different labellings. Its batches have disjoint, nonempty sets of distinct row indices. Relabelling the batches and their pointers preserves all entries and gives distinct counted objects. We count over all ordered size lists and allow arbitrary directions of old pointers. We never multiply by a further number of linear extensions of a partial order. The expected number of labelled objects divided by $p!$ therefore bounds the probability that such a history exists.

For fixed $R,p$ there are at most $2^R$ ordered compositions of $R$. Summing (3) and using $\sum_p H^p/p!=\mathrm e^H$ gives a failure probability at most

$$
n^{t_0}\mathrm e^H
\sum_{R\ge H/20}(2C_*\alpha^7)^R
=\exp(-\Omega(H)). \tag{4}
$$

Indeed $2C_*\alpha^7<\mathrm e^{-50}$ and $n^{t_0}\le\mathrm e^H$. It suffices to union over seed sets of exactly $t_0$ positions since a smaller set can be padded before applying the lemma. For a prescribed set of size at most $H/4$ drop $n^{t_0}$, retaining $|S|+9R\le H$. This proves the structural lemma. $\square$

### 3.4. Why the structural statement prevents a deduction

Fix $S,K$ from the lemma and any $i\notin K$. Grant the entire assignment on $K$. From any family of at most $D$ external rows, remove a row using a private outside vertex other than $i$. There is always such a vertex. Repeat to exhaustion.

Fix $z_i$ to **any** of its 60 values. Starting from the actual word, solve the rows in reverse removal order by adjusting the chosen private vertex of each row. Group cancellation gives a unique required value at that slot. It does not alter any row already solved because that vertex was private when removed. Internal rows are unchanged. This produces a word meeting all the selected tests with the desired $z_i$.

On the uniform cube there is an exact distributional version. Conditional on $Z_K$ and $Z_i$, the selected external products are jointly independent uniform. To see it, keep all nonpivot letters fixed and apply the reverse solution to any prescribed product vector. The pivots are distinct, and the map between their values and the requested products is bijective. For an adaptive reader, a fixed transcript commits it to specific rows, with repeated queries redundant. Consequently the transcript is independent of $Z_i$ given $Z_K$ for a fixed decision rule using only this information.

For the eligible-word promise the deterministic exclusion argument also holds for every word with all letter frequencies between $3/(4q)$ and $5/(4q)$. One can change at most $9D+1=o(n)$ positions in the reverse solution. For sufficiently large $n$ every resulting word remains eligible. The stronger frequency condition holds with probability $1-\exp(-\Omega(n))$ under uniform words. Exact transcript independence is asserted before conditioning on eligibility.

Suppose a procedure could recover all letters by the allowed local deductions from $S$. At the first deduction of a vertex outside $K$, all previous letters lie in $K$. Granting even the entire $K$ cannot justify this deduction. This is a contradiction. Combined with Section 2, this proves the two orders of seed complexity claimed at the start.

There is a distinction between the locations of the seeds and an extra information channel. The structural statement covers every seed set, even a set chosen after seeing the host. A deduction that uses the *reason* a seed set was selected from the observed values as an additional constraint need not follow from the seed letters and the selected rows. That is a different model.

## 4. A consequence for a single global polynomial threshold test

Let the input variables be the one-hot coordinates $[Y_I=g]$. A real polynomial threshold test outputs a bit from the sign of a real polynomial in these variables, with a fixed rule for zero. Degree counts distinct row coordinates per monomial after simplifying products on one row. The threshold may mix all public rows. Arbitrary dependence of coefficients on the host and the supplied $K$-letters is allowed.

**Claim.** For an $i$ outside the set $K$ of Section 3 and $4d\le D$, a degree-$d$ threshold predicting $[Z_i=e]$ has uniform-word error at least

$$
\frac{14^{-2d}}{4q^2}. \tag{5}
$$

The same bound with $8q^2$ in the denominator holds on eligible words for all sufficiently large $n$. In particular, even exact prediction on eligible words needs degree $\Omega(n^{5/7})$ in this model.

*Proof.* Fix $Z_K$ and replace internal products by constants. For $\psi=[Z_i=e]-1/q$, Section 3 gives $\mathbb E[\psi P]=0$ for every such polynomial $P$. The second and fourth moments of $P$ coincide with those of the same polynomial on independent uniform external products because at most $4d$ rows occur in each expanded monomial.

We use the following elementary fourth-moment estimate on the independent product space.

$$
\|P\|_4^2\le14^d\|P\|_2^2.
$$

On a single uniform 60-letter coordinate write a function as $a+g$ with $g$ centred and $\mathbb E g^2=s^2$. The bounds $\|g\|_\infty\le\sqrt q\,s$ and $4|a|\sqrt q\,s^3\le 2a^2s^2+2qs^4$ give

$$
\mathbb E(a+g)^4\le a^4+8a^2s^2+3qs^4\le(a^2+14s^2)^2.
$$

Expand in an orthonormal basis on the last coordinate. The constant coefficient has degree at most $d$ on the other coordinates, the nonconstant coefficients degree at most $d-1$. Take the $L^2$ triangle inequality for the sum of squares in the last display and induct on the number of coordinates. Orthogonality gives the estimate.

Normalize $\|P\|_2=1$ unless it is zero, in which case a constant prediction already has sufficient error. Interpolation gives $\mathbb E|P|\ge1/\|P\|_4^2\ge14^{-d}$. Since $|\psi|\ge1/q$, the negative part of $\psi P$ has expectation at least $14^{-d}/(2q)$ by zero mean. It is supported on prediction errors. Cauchy–Schwarz proves (5). The ineligible mass for any fixed $K$-assignment is $\exp(-\Omega(n))$ since $|K|=o(n)$ and all outside letters are independent. This is negligible relative to (5). $\square$

**Connection to the fixed pair of the earlier note.** With high probability there exists such a $K$ containing 1 and excluding 2. To see this, start at $\{1\}$ and select uniformly among the admissible $K$ when they exist. The host law and selection rule are invariant under permutations fixing 1. Thus the probability that 2 belongs to the selected set is at most $H/(n-1)$ conditional on existence. This proves the existence assertion with high probability, without requiring an efficient method to find $K$. Given $Z_K$, the bit $[(Z_2Z_1^{-1})(1)<(Z_2Z_1^{-1})(2)]$ is balanced in $Z_2$. The same proof with its centred sign gives the bound (5) for this predetermined pair. A predictor using no seed information is a special case.


## 5. Larger easy classes on the same host

Let $S=S(C)$ now be the actual seed set of Section 2, $a=|S|$. With high probability

$$
a=\Theta(n^{6/7}/\log n)
$$

by the upper bound and the lower bound for single-row propagation. Use two fresh batches, independent of the schedule. The first provides $r=\lfloor n/100\rfloor$ disjoint nine-letter rows avoiding $S$, by greedily taking qualifying rows. They can also avoid the original block $B=\{1,\ldots,b\}$. At any step only $o(n)+9r$ positions are forbidden, so a fresh row qualifies with probability bounded below by a positive constant. A batch of $n^2$ rows suffices with high probability.

As in the audit, encode elements by a fixed bijection $\iota:G\to\mathbb Z/60\mathbb Z$, taking $e$ to zero. Denote by $u$ the vector of the $r$ encoded public products. The second fresh batch supplies an $a\times r$ matrix $A$ by taking the first index minus one on each row, rejecting values at least $60\lfloor n/60\rfloor$, then reducing modulo 60. The required $ar=o(n^2)$ successful draws exist with high probability. Conditional on $S$ and on enough accepted draws, the coefficients are independent uniform residues.

Let $L=\lfloor n/1000\rfloor$. With high probability deletion of any $L$ columns leaves a surjective linear map onto $(\mathbb Z/60\mathbb Z)^a$. Indeed a nonzero row combination over $\mathbb F_p$, $p=2,3,5$, has independent entries, each nonzero with probability at least $1/2$. The probability of support at most $r/4$ is at most $\exp(-r/8)$. Union over the combinations costs at most $3\cdot5^a\exp(-r/8)=o(1)$. An invertible minor modulo 2 has odd determinant and works modulo 4. Solve separately modulo 4, 3 and 5, then use the Chinese remainder theorem.

Form the new residual and its easy control

$$
R_S(z)=\iota(z_S)-Au,\qquad T_S(y)=-Au. \tag{6}
$$

The products are still in $A_5$. The linear operations occur only on encoded outputs.

### 5.1. Exact class sizes and local laws

For each label $\lambda$, draw all outside letters independently and set $\iota(z_S)=\lambda+Au$. Each outside assignment extends in exactly one way. This gives $60^a$ equal classes of $60^{n-a}$ words. On any given class the schedule recovers the full word in polynomial time using the label. The zero class needs no additional input. A common verification procedure rejects wrong candidates, including candidates for which the reconstructed word fails a public row.

Fixing at most $L$ outside letters touches at most $L$ of the disjoint product rows. Condition also on the remaining letters of these touched rows. The untouched products remain independent uniform, and the surviving columns map onto the whole label space. Thus all the seed letters together are independent uniform even conditional on the specified outside letters, on every class. A set of $s$ public products and $j$ hidden letters therefore has exactly its uniform-cube law whenever $9s+j\le L$. This is an equality before conditioning on eligibility.

The label fraction $60^{-a}$ is larger than the original $60^{-b}$ by the factor $60^{b-a}$. It still tends to zero faster than any reciprocal polynomial. The existence of these promises supplies no polynomial-size cover of the cube.

### 5.2. Checking the restricted-reader argument

For completeness the estimates of page 5 of the [original audit](last-implication.md) can be carried over directly. Partition the indices in advance into blocks $J'$ of size between $n^{2/3}/2$ and $2n^{2/3}$. For a fixed block the chance of some $s$ rows with no private index outside it is at most

$$
\left[\frac{C_1 n^2}{s}\max\{n^{-1/3},\sqrt{s/n}\}^{9}\right]^s. \tag{7}
$$

To see this, expose the $9s$ positions, marking each as inside the block, a first outside occurrence, or an outside repeat. Inside positions cost at most $O(n^{-1/3})$ each. Among outside occurrences at least half must be repeats, each costing $O(s/n)$. Sum over the marks and the choice of rows. For $s\le n^{1/3}$ the bracket is $O(n^{-1}/s)$. For $n^{1/3}<s\le n^{2/3}$ it is $O(s^{7/2}n^{-5/2})=O(n^{-1/6})$. The sum over sizes and the $O(n^{1/3})$ blocks vanishes. Peeling implies uniform products independent of $Z_{J'}$ in the uniform model. The same joint law holds on every class by $11n^{2/3}\le L$ eventually.

Freeze a setting of the common bits. Write $c_i\in\{-1,1\}$ for the output for index $i$, and put $d_0=\lfloor n^{1/8}\rfloor$, $\ell=\lfloor n^{13/24}/(1024q^2)\rfloor$. Expanding adaptive leaves shows that the $2\ell$-th moment of

$$
\frac1{|J'|}\sum_{i\in J'}c_i\big([Z_i=e]-1/q\big)
$$

matches the model with the public rows independent of the hidden tests in the block. Each term uses at most $2\ell d_0\le n^{2/3}$ distinct rows. In the independent model, condition on all the public values. Hoeffding integration bounds the probability after moment comparison at threshold $h_0=n^{-1/16}/(4q)$ by

$$
2\left(\frac{2\ell}{|J'|h_0^2}\right)^\ell\le2\cdot16^{-\ell}.
$$

Apply the same argument to the constant answers. Union over the blocks and the at most $2^\ell$ common messages. For any one fixed reader, the exceptional probability is $\exp(-\Omega(n^{13/24}))$. A reader may depend on the host and class. This union does not cover all possible reader programs at once.

For identity frequency $f$ and success advantage $\Delta$ in the fair identity/nonidentity experiment, the exact identity is

$$
n^{-1}\sum_i c_i([Z_i=e]-1/q)
=4f(1-f)\Delta+(f-1/q)n^{-1}\sum_i c_i.
$$

On eligible words $4f(1-f)\ge1/q$. The two block bounds imply $|\Delta|\le2q h_0$. Eligibility itself has probability $1-\exp(-\Omega(n))$ on each class because the $n-a$ outside letters are independent. This verifies why the moment comparison must precede conditioning on eligibility.

### 5.3. What an improved search would have to do

On eligible words the original residual $R_B$ and the new $R_S$ are polynomial-time interconvertible given $C,y$ on the joint good-host event. Each label recovers its seed assignment and hence the whole word. One then computes the other label. If both constructions are wanted, keep the first three original batches for the original residual, use disjoint later batches for the new schedule and its matrix, and verify against the same full host.

A polynomially generated list of polynomially many candidates for either residual, guaranteed to include the true label, would give a polynomial-time inverter. Conversely an inverter outputs a singleton list. The reduction in the [original audit](last-implication.md) from $\mathrm P=\mathrm{NP}$ to inversion by successive pins is sound. A proof that every deterministic polynomial-time algorithm fails somewhere on the promise would suffice for $\mathrm P\ne\mathrm{NP}$. Equations (1)–(5) give no such universal failure.

## 6. The easy control survives a stronger test

Keep the original uniform cube. For every $I$ of size at most $L$,

$$
(Z_I,R_S(Z))\ \overset{\mathrm{law}}=\ (Z_I,T_S(Y))
\overset{\mathrm{law}}=\ (Z_I,U_a)
$$

where $U_a$ is a uniform independent vector of $a$ residues. The first target has this law by the equal classes and their marginals. The second has it by the same column-deletion argument. These are distributional identities. The difference of the two targets on the same input is $\iota(Z_S)$.

**Adaptive transcripts.** A fixed protocol using at most $L/9$ public reads is independent of either target, by applying the equality to every possible path. If it receives $m_0$ arbitrary common bits first and takes at most $d_1$ further reads per residue with $9ad_1\le L$, the probability of getting the whole vector right is at most

$$
\min\{1,2^{m_0}60^{-a}\}.
$$

Freeze the message, apply transcript independence, then union over all messages. The allowable number of reads per residue is now of order $n^{1/7}\log n$. The numerical lower bound on message length also scales with the new, shorter $a$.

**Real polynomial thresholds on all rows.** Choose any balanced bit of one residue, for example its parity, and encode the two possible outcomes by $-1,+1$. Write $F$ for this sign of either $R_S$ or $T_S$. A polynomial $P$ of public degree $d$ becomes a function of degree at most $9d$ in the independent hidden letters, meaning a sum of functions on sets of at most $9d$ coordinates. For $9d\le L$ we have $\mathbb E[FP]=0$ by the equality of local laws. Applying the fourth-moment proof of Section 4 directly on the hidden product space gives

$$
\Pr[\operatorname{sign}P\ne F]\ \ge\ \frac{14^{-18d}}4 . \tag{8}
$$

For example, for $d\le10^{-5}n$ the error remains at least $14^{-18d}/8$ on eligible inputs for all sufficiently large $n$. Indeed the chance that some letter occurs fewer than $n/(2q)$ times or the identity occurs more than $2n/q$ times is at most $(q+1)\exp(-n/(8q))$ by binomial concentration. This is smaller than half the right side of (8) in the stated range.

Yet the easy bit is computable by reading only the $r$ seed products, evaluating the chosen linear combination modulo 60 and taking its parity. In fact the parity of that combination is an XOR of selected parity bits of the encoded products. Thus even a linear threshold-degree lower bound, allowing all rows in the polynomial, holds for a target with a direct polynomial-time implementation. It cannot alone justify a lower bound against general algorithms.

## 7. The remaining distinction

An algorithm given the values of the seed letters can use the schedule to recover the rest. The structural lemma constrains a strategy that learns additional letters from bounded collections of row equations. A program that computes a joint relation involving many still unknown letters may never expose an individual letter until its last step. The proof of Section 3 assigns no cost to such a relation.

A concrete next question is whether the $a$ seed values can be narrowed to a polynomial list by solving the consistency equations of the *unused* rows. For each fixed seed assignment the schedule defines every letter by a straight-line computation. Substituting these into the unused rows gives an explicit system on $a=\Theta(n^{6/7}/\log n)$ group variables, with a shared evaluation circuit of polynomial size. On eligible input this system has exactly one solution. This is a smaller exact search problem. Its solutions have not been found in polynomial time by the arguments here.

### Sources and dependencies

- *Checking the last implication in Kernel R*, [eight-page audit](last-implication.md) dated 12 December 2026. Pages 2–4 provide the original scan, the public coefficient construction and the class partition. Pages 5–7 supply the restricted-reader test, the control on uniform inputs and the uniform implication.
- [Kernel-R-Unforgeable-Learning, HOST-MAP, §1.12](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/63f51208eb159e5841681ace4d7bd3bc97cd8050/learning-manufacture/last-gate/HOST-MAP.md), for the product-map setting. This supplement uses the nine-letter model specified by the audit.
- U. Feige, M. Krivelevich and D. Reichman, [*Contagious Sets in Random Graphs*](https://arxiv.org/abs/1602.01751), especially the iterative use of large components in Section 2. N. Morrison and J. A. Noel, [*A Sharp Threshold for Bootstrap Percolation in a Random Hypergraph*](https://arxiv.org/abs/1806.02903), for the hypergraph update rule and the random-initial-set context. The calculations in Sections 2–4 above are included in full. No claim of literature priority is made.


## Appendix A. Independent finite checks

The [original audit](last-implication.md) reports finite tests. This [independent implementation](checks/check_initial_letters.py) uses its own matrix, words and random stream. It checks the geometric expectations, the exponents in (3), all $\binom{32}{3}\cdot3=14{,}880$ erasure/rank pairs of one freshly generated matrix, 1,500 complete group round trips and 600 scalar conditional tables. It also exercises the component stage of Section 2.

For numerical visibility the last experiment allocates $\lfloor80n^2/2^j\rfloor$ rows per stage and selects largest components first, allowing singleton components. This still fits inside the original $100n^2$ budget alongside the other batches. It samples the useful graph through its exact binomial count and conditional endpoint law, then samples the seven known indices and orientation of the retained tree edges. The simulation verifies the recovered $b$-letter prefix. It does not generate all $100n^2$ physical rows. The seed choices in this experiment depend on the sampled index graph alone. These three single draws make no statistical claim about the limiting improvement.

| $n$ | Original $b$ | Seed letters used | Additional letters obtained from pair edges | Exact $\mathbb E T/n^2$ for the final scan |
|---:|---:|---:|---:|---:|
| 1,000 | 373 | 248 | 125 | 0.2724668 |
| 10,000 | 2,683 | 1,601 | 1,082 | 0.2116443 |
| 100,000 | 19,307 | 10,978 | 8,329 | 0.1852455 |

The rank and group checks use a separate small designed instance. They do not test high-probability statements about the asymptotic host. Run the script with assertions enabled. The recorded environment used Python 3.12 and NumPy 2.3.5.
