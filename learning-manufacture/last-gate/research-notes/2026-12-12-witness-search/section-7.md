# Kernel R · A shortcut in Section 7

*Research note in English · 12 December 2026 · Proposed proof for independent review*

In Section 7 of [Checking the last implication in Kernel R](last-implication.md), a polynomial list works if it contains the exact class label. **The list can miss the label every time.** Under the uniform guarantee below, one candidate within 1% Hamming error suffices. The main step is to use the same hidden positions to score many lists at once, without knowing their letters.

## Statement and scope

Let $G=A_5$, $q=60$, and let $C$ consist of $t=100n^2$ independent uniform ordered nine-tuples of distinct indices in $[n]$. The input is $C$ and the products $y_I=z_{i_1}\cdots z_{i_9}$ for a hidden word $z\in G^n$. A word is eligible if the identity frequency lies in $[1/(2q),2/q]$ and the letters of frequency at least $\rho=1/(900q)$ generate $G$.

Put $b=\lceil n^{6/7}\rceil$, $B=[b]$ and $R_C(z)=\iota(z_B)-Au$ modulo 60. Here $\iota$ is a fixed bijection sending $e$ to zero. The offset $Au$ from the earlier audit is polynomial-time computable from $C,y$ on typical hosts. This is the only property of the offset used below. Give it a fixed default if its construction fails.

**Claim.** The following tasks are equivalent for uniform deterministic polynomial time. For each task, one algorithm must work on a $1-o(1)$ fraction of hosts, simultaneously for **every** eligible word on each such host. Lists have polynomial length.

1. Recover $z$ exactly.
2. List labels, including one within $\delta b$ wrong coordinates of $R_C(z)$, for a fixed $0\le\delta<1/60$.
3. List sign vectors on the first $s$ positions, including one satisfying
   $$
   \left|\frac1s\sum_{i=1}^{s}c_i f_i\right|\ge\epsilon,
   \qquad f_i=[z_i=e]-1/q .
   $$
   Here $c_i\in\{-1,+1\}$ and $\epsilon>0$ is some fixed constant. One may take $s=b$, or **any** $s=\lceil n^\eta\rceil$ for fixed rational $0<\eta\le1$.

The equivalence is between algorithms on typical hosts. It does not convert an oracle specialized to one isolated host. The polynomial exponents can be very large. The condition on $\eta$ matters. At $s=O(\log n)$ one can list every sign vector in polynomial time without even reading $y$.

**Easy directions.** Exact recovery gives both lists. Conversely, add the public $Au$ to each proposed label and answer $+1$ for predicted identity, $-1$ otherwise. A correct coordinate contributes at least $1/q$ to $c_i f_i$, and any wrong coordinate contributes at least $-(1-1/q)$. Hence the score on $B$ is at least $1/q-\delta$, which is $1/150$ at 1% error. This needs no assumption on where the errors fall or how often $e$ occurs in $B$.

It remains to pass from task 3 to task 1. We first produce a polynomial list on **all** $n$ positions with one signed score at least $\epsilon/8$. The final step uses the group.

## 1. Make many blocks share a sample

Take a rational lower bound $0<\epsilon\le1$ and a list bound $n^d$. Use the smallest power of two $Q\ge\sqrt{s}$ and the first $s$ points $X\subseteq\mathbb F_Q^2$ in lexicographic order. Thus $\theta=s/Q^2\ge1/4$. Let $m$ be the largest power of two at most $n/s$. Identify $X\times[m]$ with $sm\ge n/2$ hidden positions. Take the smallest positive $a$ with $Q^a\ge m$ and a balanced projection $\pi:\mathbb F_Q^a\to[m]$ by retaining bits. The dimension $a$ is bounded in terms of $\eta$, and $a=1$ for Section 7.

Fix an even $r>4(d+1)/\eta$ and put $D=2r$. For each vector $p$ of $a$ bivariate polynomials of total degree at most $D$, take the ordered block
$$
     B_p=\{(x,\pi(p(x))):x\in X\}.
$$
Rename indices so this block comes first in the order of $X$, completing the permutation deterministically. Keep the public products in row order. Run the list algorithm on this renamed input, recomputing its public offset if needed. Denote the list by $\mathcal L_p$. Cap running time and list size, discard malformed entries and supply a constant sign vector for an empty list.

The oracle sees only the renamed input. Each list must be fixed before the choice of curve below. For each fixed $p$ the renamed host has the original law, and eligibility is invariant. Thus the expected fraction of $p$ with a failed host guarantee is $o(1)$. By Markov, with high probability that fraction is $o(1)$ simultaneously for all eligible words. **We never need every renaming to succeed.** Fix such a host and any eligible word. All lists are now fixed.

Consider a curve $\gamma(t)=(U(t),V(t))$ with independent uniform polynomial coordinates of degree below $r$ over $\mathbb F_Q$. For $c\in\mathcal L_p$ put
$$
 h_{p,c}(x)=c(x) f_{(x,\pi(p(x)))}\quad(x\in X),
 \qquad h_{p,c}(x)=0\quad(x\notin X).
$$
Write $\sigma_p(c)$ for its average on $X$. Put $\tau=\epsilon/64$. For each fixed $p$, with probability $1-o(1)$ over $\gamma$, **every** entry of its list satisfies
$$
 \left|Q^{-1}\sum_{t\in\mathbb F_Q}h_{p,c}(\gamma(t))-\theta\sigma_p(c)\right|\le\tau. \tag{1}
$$
Indeed, evaluations at up to $r$ distinct times are independent and uniform by interpolation. In the centered $r$-th moment only terms without a singleton time survive. There are $O_r(Q^{r/2})$ such terms before normalization. The union bound costs $O_r(n^d\tau^{-r}Q^{-r/2})=o(1)$. No independence between candidates is used.

Find a nonzero polynomial $H$ of total degree at most $D$ such that $H(\gamma(t))$ vanishes identically. There are $\binom{D+2}{2}>D(r-1)+1$ coefficients for at most $D(r-1)+1$ homogeneous linear conditions. Choose a solution deterministically from the curve alone. If $H$ has degree $j$ in its second variable, its leading coefficient vanishes on at most $D-j$ first coordinates. Elsewhere there are at most $j$ roots per fiber. Thus at most $DQ$ points of the plane are zeros.

For each $\lambda\in\mathbb F_Q^a$ set
$$
                    p_\lambda=p+\lambda H .
$$
All these blocks agree at every sampled point in $X$. At each $x$ with $H(x)\ne0$ they visit every one of its $m$ positions equally often. Crucially, if $p$ is uniform and independent of $\gamma$, then for fixed $\lambda$ the translated $p_\lambda$ is uniform **conditional on the curve**. Translation is a bijection. Thus the expected fraction of $\lambda$ failing either the list guarantee or (1) is $o(1)$. Some pair $(p,\gamma)$ has a $1-o(1)$ fraction of good $\lambda$. This pair may depend on $z$.

## 2. Choose compatible entries without the sample labels

Use the normalized inner product $\langle u,w\rangle=Q^{-1}\sum_t u_t w_t$. Restrict every candidate in all these lists to the curve, writing zero outside $X$ and counting repeated visits. Call the resulting vectors $w$. The hidden vector $v$ of sampled $f$ values, with the same zero padding, is **the same for all lists**, since $H$ vanishes along the curve. The sampled scores in (1) are precisely $\langle v,w\rangle$.

Enumerate
$$
     g=\tau\sum_{\nu=1}^j \pm w_\nu,\qquad
     0\le j\le\lceil\tau^{-2}\rceil ,
$$
allowing repetitions. Some such $g$ satisfies $|\langle v-g,w\rangle|\le\tau$ for every candidate. To see existence, start at zero. Whenever a discrepancy exceeds $\tau$ in magnitude, add $\tau w$ with the sign of that discrepancy. Each update reduces the squared residual by $2\tau|\langle v-g,w\rangle|-\tau^2\|w\|^2>\tau^2$, and the initial squared residual is at most one. The algorithm enumerates the possible sums without performing any update that needs $v$.

For each trial $g$ choose in each list a maximizer of $|\langle g,w\rangle|$ and flip its sign to make this inner product nonnegative. Write $c_\lambda$ for the oriented choice. For the successful trial on a good block, (1) and the approximation each cost $\tau$ for the best candidate and $\tau$ for the selected one. Thus
$$
   \sigma_{p_\lambda}(c_\lambda)\ge\epsilon-4\tau/\theta\ge3\epsilon/4 .
$$
The other scores are at least $-1$, so the average is at least $\epsilon/2$ eventually.

For $H(x)\ne0$, set $d_{x,j}$ equal to the average of $c_\lambda(x)$ over the $\lambda$ with $\pi(p_\lambda(x))=j$. Put zero at the other positions, including unused indices. Each retained position occurs $Q^a/m$ times. Dropping the exceptional $x$ costs at most $DQ/s$ in the block average. Hence
$$
  \frac1n\sum_i d_i f_i
  \ge \frac{sm}{n}\left(\frac{\epsilon}{2}-\frac{DQ}{s}\right)
  \ge\epsilon/8
$$
for large $n$. Threshold all $d_i$ at the same value in $[-1,1]$ to get signs. Under a uniform threshold their expectations are $d_i$. Try the at most $n+1$ open intervals between breakpoints. Some resulting sign vector retains the score.

Enumerate all $p,\gamma,g$ and thresholds. The numbers of field coefficients and summands are constants. Field construction is uniform by trial division for a degree-$\log_2 Q$ irreducible binary polynomial. Every step therefore takes polynomial time. Probability only established existence. No sample labels or random coins are inputs to the algorithm.

## 3. From a global score to the word

Here is a self-contained constant-score version of Sections 5–8 of *From a weak identity test to exact inversion*. We allow five rounds to use only simplicity and the order of $A_5$.

For a trial sign vector $c$ let $L_g$ denote left regular permutation matrices, $P=I-\mathbf1\mathbf1^\top/q$, $M=n^{-1}\sum_i c_iL_{z_i}$ and $W=M^8P$. Use the maximum absolute row sum norm. Since $\operatorname{tr}(L_gP)=q[g=e]-1$, on the centered subspace the trace of $M$ is $q n^{-1}\sum_i c_i f_i$. An eigenvalue there has modulus at least the absolute global score. Thus $\|W\|_\infty\ge(\epsilon/8)^8$ on the successful trial.

Write $M_S=n^{-1}\sum_{i\in S}L_{z_i}$. For a test $F=(S_1,\ldots,S_j)$ of length $j\le5$ define
$$
 W_F=M_{S_1}\cdots M_{S_j}M^{8-j}P,\qquad
 T_{i,F}=\frac nt\sum_{I\in C:\ i_1=i} L_{y_I}P
 \prod_{\ell=1}^j[i_{\ell+1}\in S_\ell]\prod_{\ell=j+2}^9 c_{i_\ell}.
$$
Only $T$ is computed. With high probability, simultaneously for every $z,c,F$,
$$
  n^{-1}\sum_i\|T_{i,F}-L_{z_i}W_F\|_\infty\le 2q^2/\sqrt n .
$$
For each entry, sign the errors by arbitrary signs on the leading indices. The signed empirical mean is an average of $t$ independent variables in $[-1,1]$. Hoeffding at $1/\sqrt n$ costs $2e^{-50n}$ per choice, with at most $6q^2(128q)^n$ choices. Replacing independent indices by distinct ones changes the expected entry by at most $72/n$ by coupling. Maximize over signs and sum over entries. This uniform bound permits all the data-dependent choices above and below.

Start with the empty test. Use distance $\max_F\|T_{i,F}-T_{i',F}\|_\infty$ over current tests and put $\xi=1/\lfloor n^{1/4}\rfloor$. In each of five rounds greedily take a maximal disjoint family of radius-$2\xi$ balls of size at least $\rho n/2$. Enlarge them to radius $6\xi$. Keep the old tests and prepend each enlarged set to each old test. There are at most $(1+2/\rho)^5$ tests. By the mean error bound and Markov, all except $O(\xi n)$ indices have error at most $\xi$ on every final test. Call these indices accurate.

For every word $w$ of length at most five in frequent letters, a test of the same length satisfies
$$
 W_F M^j / m_F = L_w W+O(\xi),\qquad m_F=\prod_{S\in F}(|S|/n).
$$
Induct from the empty test. For a frequent letter $b'$ the $2\xi$ ball around an accurate copy contains all accurate copies, so it intersects a selected ball. Its enlargement $S$ contains them all. Every accurate $l\in S$ is within $10\xi$ of that copy. Thus for an old test $\|(L_{z_l}-L_{b'})W_FM^j\|_\infty\le12\xi$, since $\|M\|_\infty\le1$. Average over $S$. The inaccurate fraction in $S$ is $O(\xi)$, the true matrices have norm at most two, and $m_F\ge(\rho/2)^5$. Since $W_{(S,F)}M^{j+1}=M_S W_F M^j$, this proves the induction.

Two accurate positions within $2\xi$ in the final distance must hold the same letter. Otherwise for their nonidentity ratio $h=z_{i'}^{-1}z_i$, the last display gives $(L_{w^{-1}hw}-I)W=O(\xi)$ for every such $w$. At each length the subgroup generated by all conjugates up to that length at least doubles in size or stays unchanged. Equality makes it invariant under conjugation by every frequent letter. It is then a nontrivial normal subgroup, hence all of $A_5$. Five doublings from order at least two would exceed 60. Every element therefore needs at most 59 factors or their inverses. Telescoping and averaging over $G$ gives $W=O(\xi)$ since $\sum_g L_gW=0$, a contradiction for large $n$.

Enumerate the $(n+1)^{60}$ choices of one center or no center for each letter. Assign indices within $2\xi$ their center's letter and resolve ties and omissions arbitrarily. One trial uses accurate representatives of all letters present among accurate indices. It makes $O(\xi n)\le n/900$ errors eventually.

With high probability each index begins at least $50n$ rows by a binomial tail bound. For every set of at most $n/900$ errors and every leading index, over two thirds of its tails avoid the errors. Conditional on the leading indices each tail meets the set with probability below $0.02$. Hoeffding and a union bound over $n2^n$ choices suffice. For a guess $\hat z$, take the majority of $y_{(i,J)}(\prod_{j\in J}\hat z_j)^{-1}$ in row order at each $i$. Check every product before accepting.

**Uniqueness.** With failure probability at most $q^{2n}e^{-25n}$, every pair agreeing on the sample differs on less than $1/(4n)$ of all ordered rows. For any $i\ne j$, a common context comparing $i,j$ in slot one exists where both words agree on both products. Each marginal conditions on a specified slot and avoiding the other index, of probability at least $1/(2n)$, so the two failure probabilities sum to less than one. The same holds in slot two. Slot one gives $z'_i=z_i h$ with $h$ constant. Slot two implies $h$ commutes with every $z_i z_j^{-1}$. An eligible word contains the identity and generates $G$, whose center is trivial. Thus each verified word equals $z$.

## 4. A lower bound for the same short lists

Set $s=\lceil\sqrt n\rceil$ and $J=[s]$. Suppose a program receives $m_0$ bits computed arbitrarily from all the products. For each of at most $n^d$ candidates it can then use its own adaptive transcript of at most $L=\lfloor c_0 n^{5/7}\rfloor$ row reads, for a sufficiently small absolute $c_0>0$. No other information passes between transcripts. On a typical host and a uniform hidden word, its probability of hitting the score in task 3 is at most
$$
          2^{m_0+1}n^d \exp(-2\epsilon^2 s).
$$
In particular $m_0=o(s)$ fails even with unlimited computation on those transcripts.

**Where $5/7$ comes from.** With high probability every nonempty selection of $\ell\le L$ rows has an index outside $J$ occurring just once. Otherwise mark each of the $9\ell$ slots as inside $J$, a first appearance outside, or a repeat outside. For a fixed pattern, an inside slot costs at most $O(n^{-1/2})$ in conditional probability and a repeat at most $O(\ell/n)$. At least half the outside slots are repeats. Taking a union bound over patterns and row selections gives
$$
 \binom{100n^2}{\ell}3^{9\ell}
    \left(K\sqrt{\ell/n}\right)^{9\ell}
 \le \left(K'\ell^{7/2}/n^{5/2}\right)^\ell
$$
as an upper bound for failure at size $\ell$. Choose $c_0$ so the base is at most $1/2$ throughout. Each fixed term tends to zero and the geometric majorant is summable.

Peel a row at its private outside index and iterate. Given $z_J$, a fresh uniform letter at that index makes its product uniform independently of the remaining products. Hence every collection of up to $L$ products has a law independent of $z_J$. Run the reader with an externally fixed message, without conditioning the word on that message. Each adaptive path fixes just such a collection, so its output is independent of $z_J$. Hoeffding for the $s$ independent centered summands of range length one gives the displayed probability after a union over candidates and frozen messages. Eligibility has probability $1-o(1)$ under the uniform law, so conditioning on it changes the bound by at most a factor $1+o(1)$.

This scale for the message length is sharp at fixed $0<\epsilon\le1/60$. With unrestricted preprocessing the $s$ correct identity signs themselves fit in $s$ bits, by uniqueness on eligible inputs.

## What remains open

If $\mathrm P=\mathrm{NP}$, deciding whether these products admit a completion with prescribed letters is polynomial-time, since a word verifies a yes instance. Trying up to $60n$ successive pins then solves task 1 on typical hosts. Ruling out any of the three equivalent tasks would suffice for $\mathrm P\ne\mathrm{NP}$.

**The gap.** A polynomial program may read all $100n^2$ products and reuse its intermediate results for every candidate. Section 4 gives no bound on that computation. In particular, proving the equivalence does not prove that the weak list is hard for unrestricted programs. Neither $\mathrm P\ne\mathrm{NP}$ nor $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ follows here.

The [finite checks](checks/check_prediction.py) cover centered multiplication, normal closure, the sampling example and arithmetic in the score and exponent bounds.
