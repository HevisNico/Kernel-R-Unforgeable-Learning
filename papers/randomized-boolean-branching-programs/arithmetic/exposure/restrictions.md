# What remains hard after adaptive exposure

**Nicolas Breuillaud** · [Overview](README.md) · [Table estimates](tables.md)

Use the uniform binary field input and the inverse with $0^{-1}=0$ from [Section 5](tables.md#5-arithmetic-realization). The input basis is fixed in advance. Output projections are prescribed before the experiment. Logs are binary except $\ln$.

## 1. More than half a logarithm of hidden bits

The following calculation works even in the [experiment with the output shown first](challenge.md). Let $K_0=\lfloor(\log n)/2\rfloor$. For $K_0<k\le n/1024$ set

$$
t=\min\{k^2,\lfloor n/(8k)\rfloor\},\qquad
b=\log(2t^3)+\frac{\log\binom{n}{k}+2k}{t}.
$$

For any surjective binary linear projection $f$ of the inverse to $1\le r\le k$ bits, the error is at most

$$
2^{(r-k+b)/2}+2^{r-k}.
\tag{4}
$$

To prove this fix a $k$-set $J$ and one output symbol $y$. Write $N=2^k$, $Q=2^r$, $p=1/Q$, $V_J$ for the coordinate subspace and

$$
Y(X)=N^{-1}\sum_{a\in V_J}\left({\bf1}[f(X+a)=y]-p\right).
$$

**Independent comparison.** First replace the $N$ outputs by independent uniform symbols. Expand the $2t$-th moment. Tuples having a point of multiplicity one vanish in expectation. With $j$ distinct points, $1\le j\le t$, there are at most $N^j j^{2t}$ remaining tuples. Each contributes in absolute expectation at most $p^j$, since a centered indicator has modulus at most one and second moment at most $p$. As $Np\ge1$, the normalized moment is at most

$$
N^{-2t}\sum_{j=1}^t (Np)^j j^{2t}
\le t^{2t+1}(p/N)^t .
$$

**Transfer of this moment.** Each centered indicator has a Fourier expansion with $Q-1$ nonconstant terms of coefficient modulus $1/Q$. Thus the sum of absolute coefficients in the product is at most one. For each term, XOR the masks at equal shifts. If every aggregate mask is zero the sign product is identically one in both experiments, apart from the same fixed coefficient sign. Otherwise its independent expectation is zero and its field expectation in absolute value is at most $4t\,2^{-n/2}+2t\,2^{-n}$ by [equation (2)](tables.md#5-arithmetic-realization). This bound holds per tuple, hence also for the normalized difference of moments. Since $(k+r)t\le n/4$, for sufficiently large $n$ we obtain

$$
\mathbb E Y^{2t}\le (2t^3)^t(p/N)^t .
$$

Markov's inequality at $|Y|>2^{(b-k-r)/2}$ gives probability at most $2^{-2k}/\binom{n}{k}$. For a fixed $y$, union over all $J$. Each $Y$ is constant along its face. Even when the observer selects its exposed bits using $y$, under uniform $X$ the probability of reaching a failing face for this $y$ is at most $2^{-2k}$. In the acceptance difference, the contribution for $y$ has modulus at most $2^{(b-k-r)/2}+2^{-2k}$, by averaging the indicator difference at the leaves of the tree for $y$. Sum over $Q$ symbols to get (4), relaxing $2^{r-2k}$ to $2^{r-k}$. In the usual transcript experiment any joint statistical test can be implemented by the observer shown the output first.

If $k=o(n)$ in this range, then $b=o(k)$. Indeed $\log(2t^3)=O(\log k)$, while the other term is bounded by

$$
\max\left\{\frac{\log(en/k)+2}{k},
\frac{16k^2}{n}(\log(en/k)+2)\right\}.
$$

The first quantity is bounded for $k>K_0$. The second is $o(k)$ as $(k/n)\log(n/k)\to0$. Together with [the small range](challenge.md), this gives $r=k-o(k)$ at vanishing error for **every** $k\to\infty$ with $k=o(n)$. For example take $r=k-\lceil\sqrt{k}\rceil$ in the small range, and $r=k-\lceil b+\sqrt{k}\rceil$ here. The binary lengths of $2t^3$ and $\binom{n}{k}$ may replace the respective logarithms from above to obtain integer parameters.

A simpler single choice gives linear output at exponentially small error for every growing $k\le n$. Set $k'=\min(k,\lfloor n/1024\rfloor)$, append arbitrary unused queries until $k'$ bits remain and take $r=\lfloor k'/2\rfloor$. In the large range $b/k'\le 16(\log(1024e)+2)/1024+o(1)<1/4$ by monotonicity of $x(\log(e/x)+2)$ on $(0,1]$. Thus the error is $2^{-\Omega(k)}$ since $k'=\Omega(k)$. These constants are conservative.

## 2. A transfer estimate for properties of the remaining function

For the rest of the calculations $F(x)=(-1)^{\mathrm{Tr}(\lambda x^{-1})}$ with fixed $\lambda\ne0$. Let $B=\lfloor\log n\rfloor-1$. Expose $n-m$ bits adaptively and allow unrestricted retention of the transcript. The remaining function is a sign table on $m$ bits in the original coordinate order. The observer may have unbounded computation.

Suppose $m\le B$ and a property called failure is invariant under XOR reindexing of an $m$-bit table. Suppose an independent uniform sign table fails with probability at most $e^{-H}$. For any $0<\eta<1$, the probability that the remaining function fails is at most

$$
\eta+\binom{n}{B}\left(\delta_B+
\exp\left(2^{B-m}\bigl[\ln(2(m+2))-\eta H\bigr]\right)\right),
\tag{5}
$$

where $\delta_B\le 2^{-n/4+O(\log n)}$ by [equation (3)](tables.md#5-arithmetic-realization).

**Calculation.** On an independent $B$-bit table, a fixed suffix tree with $L=2^{B-m}$ leaves gives $L$ independent $m$-bit tables on disjoint cells. The probability of failure on more than an $\eta$ fraction of them is at most $2^L e^{-\eta LH}$ by choosing a subset of failing leaves. The tree count is at most $(m+2)^L$. The resulting event that *some* suffix tree exceeds the threshold is invariant under translations on the $B$ bits. Transfer the event once for each fixed $B$-set and stop at $B$ unread bits as in [Section 3](tables.md#3-passing-to-an-adaptive-choice-of-the-unread-coordinates). Good prefixes contribute at most $\eta$ by equality of the leaf masses. This proves (5).

## 3. Circuits, programs and a size bound

Fix $0<\rho<1$. After any adaptive exposure leaving $m\to\infty$ with $m\le B$, outside a set of transcripts of probability $o(1)$, **every** Boolean circuit of fan-in two and **every** deterministic binary branching program of size at most $c_\rho 2^m/m$ have absolute correlation less than $\rho$ with the remaining sign. Size counts gates or query vertices. The choice of device may depend arbitrarily on the exposed transcript. The bound is uniform over observers, in the sense that it bounds the exceptional probability separately for each observer.

For size at most $s$ the two classes together give at most

$$
(s+1)(2m+s+2)\left[16(2m+s+2)^2\right]^s
+(s+1)(s+2)\left[m(s+2)^2\right]^s
$$

descriptions. The circuit count uses both input literals, constants, an output choice, two ordered predecessors and one of sixteen truth tables per gate. The program count uses a start vertex, a choice of address and two successors per vertex, with two terminals. The logarithm of the sum is $O(ms)$ for $1\le s\le 2^m$. Both classes are closed under XOR reindexing by changing literals or swapping the outgoing edges at selected queries.

A fixed predictor on an independent table has probability at most $2\exp(-\rho^2 2^m/2)$ of absolute correlation at least $\rho$, by the independent signs bound. Choose $c_\rho>0$ small enough to leave $H=\rho^2 2^m/4$ after the union. Apply (5) with $\eta=2^{-m/2}$. The term $\eta H$ dominates $\ln(2(m+2))$, and $2^{B-m}\eta H=\Omega_\rho(2^{B-m/2})=\Omega_\rho(\sqrt n)$. The probability is at most $2^{-m/2}+\exp(-\Omega_\rho(\sqrt n))$.

**Larger residual programs.** Let $a=\min(m,B)$. For arbitrary $m\to\infty$ and fixed positive advantage, a randomized branching program chosen after the free exposure needs

$$
s=\Omega\left(\frac{m 2^a}{a^2}\right)
\tag{6}
$$

query vertices under a uniform size cap. Fix the coins. At each prefix select the $a$ live variables of lowest query multiplicity in its program. Their total number of vertices is at most $sa/m$. Reveal the other $m-a$ coordinates for free, then bypass fixed queries in the directed acyclic graph by redirecting incoming edges. The contracted graph computes the same restriction and retains at most $sa/m$ query vertices. The choice of extra exposures is a valid continuation, since the graph is determined before these extra replies. Apply the preceding result on $a$ bits and average, including the independent coins. Absolute correlation bounds advantage by half their value. Choosing $\rho$ smaller than twice the desired advantage proves (6).

For $m=n$ this gives $\Omega(n^2/\log^2 n)$ vertices for one inverse bit. [Cavalar and Lu, Section 4](https://link.springer.com/article/10.1007/s00453-022-01091-y) obtain the same size scale for explicit functions by a Nečiporuk argument. The calculation here concerns a specified field function and permits the initial adaptive exposure. There is no claim of a record for the unrestricted size exponent.

## 4. A time bound after arbitrary adaptive exposure

Give a second stage a layer index available without storage and width at most $2^S$, with $1\le S=o(m)$. It can depend on the complete first-stage transcript. At each step it may probe any residual bit, repeat a probe, or idle. Allow independent random coins, arbitrary nonuniform transitions and a final binary prediction. The worst-case time $T$ counts every traversed second-stage layer, including idle transitions. Exposed bits are constants. The following two bounds hold together for fixed positive advantage over random guessing,

$$
T=\Omega\left(\max\left\{ m\log(m/S),
\frac{m2^{\min(m,B)}}{2^S\min(m,B)^2}\right\}\right).
\tag{7}
$$

The second term follows immediately from (6) by unrolling the layers. For $m\le B$ it alone dominates the first term eventually because $S=o(m)$. We give the remaining calculation for $m>B$.

Leave $l=\min(m,\lfloor n/1024\rfloor)$ bits. If $l<m$, fix the coins and reveal another $m-l$ coordinates for free after the first stage. On the resulting restriction, fixed queries of the original program can be simulated by transitions in the original time slots without increasing the width or horizon. Here $l=\Theta(m)$ and $S=o(l)$.

**Four differences.** Fix an $l$-set $J$ and four linearly independent directions in $V_J$. Write $W$ for their span, of size $D=16$. The fourth multiplicative difference averaged over the face is

$$
Y(X)=2^{-l}\sum_{u\in V_J}\prod_{v\in W}F(X+u+v).
$$

It is the mean over $2^{l-4}$ distinct cosets of $W$. In the $2t$-th moment, terms with all cosets of even multiplicity admit a pairing of the $2t$ slots, with at most $(2t)^t$ pairings and $2^{l-4}$ coset choices per pair. Every other term leaves a nonempty union of disjoint cosets of at most $2tD$ points, so (2) gives

$$
\mathbb E Y^{2t}\le
(2t)^t2^{-(l-4)t}+4tD\,2^{-n/2}+2tD\,2^{-n}
\le (2t+1)^t2^{-(l-4)t}
$$

for $t=\min(l^2,\lfloor n/(4l)\rfloor)$. The last step uses $lt\le n/4$. For large $n$, $\log(2t+1)+4\le 3l/8$ since $t\le l^2$. The probability of $|Y|>2^{-l/16}$ is at most $2^{-lt/2}$.

There are at most $\binom{n}{l} 2^{4l}$ choices. If $t=l^2$, the log count is at most $l(\log(en/l)+4)=O(l^2)$ as $l>B$, against $l^3/2$ in the tail. Otherwise $lt/2\ge n/16$ and $l(\log(en/l)+4)<n/32$ for $l\le n/1024$. In both cases the union probability tends to zero. At a fixed $l$-set the mean depends only on the face. The union therefore covers any first-stage choice of the live set. The size argument and (7) use queries to the original live coordinates.

**Use of the arithmetic estimates.** Outside this exceptional probability, the restricted sign $G$ on $l$ bits has fourth difference mean at most $2^{-l/16}$ in absolute value in every independent direction tuple. To specify exactly how this suffices, put

$$
u=\log(l/S),\quad p=\lfloor u/70\rfloor,\quad R=2^{4p},
\quad v=\lfloor l 2^{-p-1}\rfloor,\quad b_0=\lfloor l 2^{-64p-256}\rfloor .
$$

Suppose $T\le pl$. In the two-family [translation bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/translations.md), set $N=\binom{l}{b_0}$ and $\pi=\binom{v}{b_0}/N$. Each direction has largest atom at most $1/N$, so dependence costs at most $15/N$. The absolute contribution of two tree indicators, each with at least $v$ free positions at every accepting leaf, is at most

$$
\pi^{-4}(15/N+2^{-l/16})^{1/16}\le 2^{-b_0}.
$$

Indeed $b_0=o(l)$, $\log N=o(l)$, $\log N\ge (64p+256)b_0$, and $\pi\ge 2^{-(p+3)b_0}$. These bounds leave at least $4b_0-O(1)$ bits of decay.

For clarity, the [two-colour argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/dd68994f976b02276455e4841ea16de85a54405b/papers/randomized-boolean-branching-programs/arithmetic/programs.md) splits a padded computation into $R$ equal-length blocks up to rounding. Colour each block independently with one of two colours. For each fixed path the expected number of positions missed by either specified colour is at least $l2^{-p}$ by convexity applied to block incidences. Changing one colour costs at most $2pl/R$ positions. Bounded differences gives failure probability at most $2\exp(-2^{2p}/(8p^2))$ for the two thresholds $v$. Each proposed boundary record and output is checked by one tree per colour simulating its blocks and enforcing the threshold. Matching the exits with the proposed entries recovers the execution in chronological order. There are at most $2^{R(S+2)}$ records. The total absolute correlation on a good face is at most

$$
2\exp(-2^{2p}/(8p^2))+2^{R(S+2)-b_0}=o(1),
$$

since $b_0/(RS)\to\infty$. The exceptional faces cost $o(1)$ in the original uniform measure. This proves the first term of (7). Truncation by Markov's inequality at a constant multiple of mean elapsed time depending on the advantage gives the same order for expected time under a width cap.

When $m=n$, (7) includes the usual counting consequence for small widths. At $S=\log n$ its time scale is still $n\log n$. The calculation does not establish an unrestricted $n\log^2(n/S)$ lower bound. If $m=\lfloor\sqrt n\rfloor$ and $S=\lfloor\log m\rfloor$, the second term is $\Omega(m^2/\log^2 m)$ for the residual computation. The first stage in this example has already seen $n-m$ bits.

## AI disclosure and verification

[Kernel R project statement](../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to these calculations.** ChatGPT (OpenAI) developed the mathematical arguments, prepared the documentation, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and parameter choices. They do not certify the asymptotic claims.
