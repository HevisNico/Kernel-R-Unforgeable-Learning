# How many histories can one short description accept?

[General circuits](README.md) · [Proof for wire restrictions](wires.md) · [Original cover argument](../../rate.md)

Fix a group of order $q\ge2$ and constants $1<a<k$ with $k$ an integer. A host has $u$ hidden letters and $v=\lfloor u^a\rfloor$ ordered products of $k$ distinct letters. The $v$ unordered supports are distinct. A typical host is uniform over these lists. Write $F_H$ for the product map. Use Hamming distance in public letters, $1\le D\le v$, $D/v\to\varepsilon$ and $0\le\varepsilon<\alpha=1-1/q$. Put $K=k/a$.

A function $A:G^v\to\{0,1\}$ is sound for $H$ if every word it accepts is at distance **less** than $D$ from the image. Let

$$
p_H(A)=\Pr_{Z\ {\rm uniform\ on}\ G^u}[A(F_H(Z))=1].
$$

This weights histories equally. In particular a public word with many lifts counts with its full multiplicity.

## The estimate

Use bits for entropies and logarithms. Write $d_2(x\Vert y)$ for binary relative entropy, with the usual continuous endpoint conventions. Define the following continuous, nondecreasing function on $[0,1]$.

$$
J_\varepsilon(r)=
\begin{cases}
0 & r\le\varepsilon/\alpha,\\
r\,d_2(\varepsilon/r\Vert\alpha) & r>\varepsilon/\alpha.
\end{cases}
$$

On the second interval its derivative is $\log_2((1-\varepsilon/r)/(1-\alpha))>0$.

**Claim for review.** Fix before the host draw a family of at most $2^{(\sigma+o(1))v\log_2 v}$ functions, with $0\le\sigma\le K$. With probability tending to one, every sound member satisfies

$$
-\frac{\log_2 p_H(A)}u
\ \ge\
\frac1k J_\varepsilon(1-\sigma/K)-o(1).
$$

For any prescribed $e=o(v)$ the event includes **all** simple hosts within $e$ row replacements of the draw. A zero success probability gives an infinite left side. For each fixed positive slack the proof gives exception probability $2^{-\Omega(v\log v)}$ among hosts satisfying the degree condition below. The degree condition itself need only hold with probability tending to one.

For $D=1$ the rate is $(1-\sigma/K)\log_2(q)/k$. At general gaps every constant saving below $K(1-\varepsilon/\alpha)$ forces an exponentially small success fraction. The [earlier conditioned probe argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/23039d6be1b3834d89cfc2dc1559c44bc502f1bd/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/06-order-sensitive-counting.md) treats fixed positive success. The [cover argument](../../rate.md) gets the full gap coefficient for complete success. Here the two requirements are handled together.

## 1. Group hosts by a short table

A uniform host has maximum degree at most $(1+o(1))kv/u$ with high probability. Each index has hypergeometric degree with mean $\mu=kv/u\gg\log u$. Apply the upper tail bound at $\mu+\sqrt{9\mu\ln u}$ and a union bound. Include every simple host differing from some host satisfying this bound in at most $e$ rows. Each included host has a set of at most $e$ exceptional rows outside of which the same degree bound holds.

Fix one function $A$. Consider all included hosts for which $A$ is sound and $p_H(A)\ge2^{-bu}$, for fixed $b\ge0$. If any exist, choose one reference $H_0$ among them. For each host $H$ in this class let $P_H$ be the uniform law on its accepted hidden words. Its entropy deficit satisfies

$$
u\log_2 q-H(P_H)\le bu.
$$

Fix a positive integer $m$. Take $L=\lceil(\log_2 u)^2\rceil$ test histories from $P_H$. They can be chosen so that the empirical entropy on **every** set of at most $km$ hidden indices differs from the corresponding entropy under $P_H$ by $o(1)$. For example, take independent draws and apply Hoeffding's bound with tolerance $(\log_2 u)^{-1/4}$ to each pattern on each set. There are polynomially many for fixed $k,m,q$. Entropy is uniformly continuous on these finite probability simplices.

Every test output is accepted by $A$, hence is within distance $D-1$ of some output of $H_0$. Store the $L$ tests and $L$ corresponding reference histories. This costs $O(u\log^2 u)=o(v\log v)$ bits. Sort hosts into classes with identical stored tables, choosing just one table per host.

Fix a nonempty class. Its empirical law $P$ on the $L$ tests and its $L$ by $v$ reference array are common. Choose any one member of this class and let $P_*$ be its conditional law. The empirical entropy estimate holds for $P_*$ on every small index set. We will not assume that the full empirical law itself has high entropy.

## 2. What the row names cost

Take a uniform host from this table class. At each position $j$, call an unordered support light if its marginal probability is at most $1/\log_2 u$. Let $r$ be the expected fraction of light positions. There are at most $\log_2 u$ other supports at each position. The logarithm of the class size is bounded by the sum of its row entropies, hence by

$$
r k v\log_2 u+o(v\log v).
$$

Indeed we can specify the light indicator, a support from at most $u^k$ or $\log_2 u$ choices, and one of at most $k!$ orders. Independence of the rows is unnecessary.

## 3. Several hosts at the same public position

Draw $m$ hosts independently from this class. At each $j$ examine their light rows in draw order. Keep such a row if it has an index outside the union of previously kept supports at this position. Given the earlier draws the probability of discarding a light row is at most $\binom{km}k/\log_2 u$. The expected number kept over all positions is $(r-o(1))mv$ for fixed $m$.

For a fixed draw let $U_j$ be the union of the kept supports at $j$, and $h_j$ the number kept. Under independent uniform hidden letters the $h_j$ products are independent uniform group elements. Reveal a new row's fresh letters only at its turn. Even conditional on the older letters one fresh factor suffices for uniformity. This is the reason for the selection rule.

Sample a uniform test index from the common table. Let $Y_1,\dots,Y_{h_j}$ be the kept products at this index, and $W$ the reference symbol at position $j$. For $d_i=\Pr[Y_i\ne W]$, we have

$$
\begin{aligned}
|U_j|\log_2 q-H(P_{U_j})
&\ge h_j\log_2 q-H(Y_1,\dots,Y_{h_j})\\
&\ge \sum_{i=1}^{h_j}d_2(d_i\Vert\alpha)-\log_2 q .
\end{aligned}
$$

The first line is data processing for relative entropy against the uniform law. Equivalently, the product map has equal-sized fibers and the conditional entropy within a fiber is at most the logarithm of its size. For the second line pay $H(W)\le\log_2 q$ **once**, then use $H(Y_i\mid W)\le h_2(d_i)+d_i\log_2(q-1)$ with binary entropy $h_2$. The reference symbol may depend arbitrarily on the test index.

## 4. Pay for a hidden index only as often as it occurs

Write $b_i=\log_2 q-H_{P_*}(Z_i\mid Z_1,\dots,Z_{i-1})$. These numbers are nonnegative and sum to at most $bu$. By the chain rule, for every set $U$ its entropy deficit under $P_*$ is at most $\sum_{i\in U}b_i$. Replacing $P_*$ by the empirical marginal on any $U_j$ costs $o(1)$.

Discard from this accounting the at most $me$ positions where some sampled host uses an exceptional row, paying at most $km\log_2 q$ per discarded position. Each index occurs in at most $(1+o(1))mkv/u$ of the other unions. Consequently

$$
\sum_j \bigl(|U_j|\log_2 q-H(P_{U_j})\bigr)
\le mkbv+o(v)
$$

for fixed $m$. This estimate holds for each draw.

## 5. Finish the count

The sum of mismatch probabilities over all kept rows is at most $m(D-1)$, because each host agreed with its reference array to that accuracy on every test. Average over the draws, and write $\bar r=\mathbb E[\sum_j h_j]/(mv)$ and $\varepsilon_u=(D-1)/v$. Apply convexity of binary relative entropy to the collection of kept rows, weighting draws by the number kept. When $\bar r>\varepsilon_u/\alpha$, their mean error is at most $\varepsilon_u/\bar r<\alpha$. Below that threshold use only nonnegativity. In both cases the expected sum of divergences is at least $mv J_{\varepsilon_u}(\bar r)$. By Sections 3 and 4 it is at most $mkbv+v\log_2 q+o(v)$. Hence

$$
J_\varepsilon(r)\le kb+\frac{\log_2 q}{m}+o(1),
$$

using $\bar r=r-o(1)$ and continuity. First take $u$ large with $m$ fixed. The integer $m$ can be chosen as large as needed for any fixed slack.

There are $2^{(K+o(1))v\log_2 v}$ simple hosts. If $kb<J_\varepsilon(1-\sigma/K)$, choose $m$ large enough that every table class has $r<1-\sigma/K$ by a fixed margin. Their sizes from Section 2, multiplied by all tables and functions, cover an exponentially small fraction of hosts. Each may be within $e$ edits of at most $\sum_{i\le e}\binom vi u^{ki}=2^{o(v\log v)}$ draws. This proves the estimate, including the edit assertion.

The proof can be used simultaneously at all bounded description rates by rounding the rates up on a fixed fine grid, then sending the mesh to zero. No claim is made that the exponent is optimal.
