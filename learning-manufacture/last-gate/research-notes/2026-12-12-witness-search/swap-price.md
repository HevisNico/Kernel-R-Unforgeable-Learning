# What row order costs a binary inverter

**Proposed paper proof for review · 12 December 2026**

This experiment uses the independent host of [HOST-MAP §1.12](../../HOST-MAP.md) and the [rounded sums of Note 08](notes/08-obstruction-to-local-extraction.md). Reveal the supports, balanced tables and even a complete reference order. On each of the $N$ reserved rows keep one fair, independent choice secret. Should its first two letters be interchanged?

For $A_5$ the proposed high-probability bounds are as follows. The bit column counts extra information given to an otherwise unrestricted decoder. The gate column allows the circuit designer to see all the choices.

| Task on rounded observations | Additional bits | Ordinary binary gates |
|---|---:|---:|
| Exact image membership | $\Omega(N)$ | $\Omega(N/\log N)$ |
| A compatible witness on valid inputs | $\Omega(N/\log n)$ | $\Omega(N/(\log n\log N))$ |
| Equality of letters at two input indices | $\Omega(N/\log n)$ | $\Omega(N/(\log n\log N))$ |

For the last two rows one may require correctness only on valid active inputs. The indices in the third row are variable. The [fixed-bit note](one-fixed-bit.md) asks what survives when a different circuit may be chosen for each pair.

On $C_{60}$ all three tasks are invariant under these swaps, with zero extra description bits. Fix a bijection of alphabets when identifying the two experiments. This comparison leaves the cost of processing the supports and tables open.

## 1. Model and quantifiers

Unsubscripted logarithms are natural. Take integer $a,t$ and fixed $C_0$ with

$$
G=A_5,\quad q=60,\quad 100\le a\le C_0\log n,\quad m=n^a,\quad
  k=3(a-1),\quad 1\le t\le m^{1/100},
$$

Fix $t$ before sampling. Set $L=n^4t^2$, $N=nL=n^5t^2<m$ eventually, and $W=4t(n+1)$. Reserve $n$ blocks of $L$ rows. Each row $\ell$ has an independent uniform ordered injective list $I_\ell$ of $k$ indices in $[n]$ and an independent uniform balanced table $\chi_\ell:G\to\{0,1\}$. Write $I'$ for the list with positions one and two exchanged. Use $I$ when $\omega_\ell=1$ and $I'$ when $\omega_\ell=-1$, with independent fair signs. The effective rows have the original iid law. Typicality is for the joint draw, without a claim for every separating table.

The background $\mathcal B$ consists of reference lists, tables and parameters. It may include independent unreserved rows. For $z\in G^n$ write $P_I(z)$ for the ordered product and $s_b(z)$ for the sum of the $L$ table bits of effective products in block $b$. For $0\le r\le n$ define

$$
Y_r(z)_b=\left\lfloor \frac{s_b(z)+4tr}{W}\right\rfloor,\quad
 g_r(z)=\bigwedge_{b=1}^{n}
       [\,t\le (s_b(z)+4tr)\bmod W < W-t\,]. \tag{1}
$$

The input is $Y_r$. The flag specifies the promise. Use canonical encodings of quotient vectors. Define

$$
\begin{aligned}
 D_r(y)&=[\,\exists z,\ Y_r(z)=y\,],\\
 S_r(y)&=\text{return a }w\text{ such that }Y_r(w)=y,\\
 B_r(y,i,j)&=[\,\exists w,\ Y_r(w)=y,\ w_i=w_j\,].
\end{aligned}
$$

The last two tasks may be restricted to $y=Y_r(z)$ with $g_r(z)=1$.

For each background allow a list of at most $2^b$ arbitrary decoders **fixed before the signs**. After seeing the signs choose the best one. Section 7 bounds the probability that any such choice is exact. The bound is uniform over the rule preparing the list from $\mathcal B$. This permits free processing of that background. The native circuit model permits arbitrary binary tables over a fixed alphabet, constants, wires and unrestricted fan-out. A circuit can be specialized after seeing the signs.

## 2. Separation, identification and activity

### 2.1. Pairwise ratios

Words distinguishable on any ordered injective $k$-product disagree on at least a $1/(4n)$ fraction of all such products. Otherwise, for each $i\ne1$ and each zero-based position $p$ one could find a shared context $AiJ,A1J$ with $|A|=p$ on which the words agree on both products. Draw the other indices without replacement outside $\{1,i\}$. Each marginal is uniform under conditioning of probability at least $1/(2n)$, so the two failure probabilities sum to less than one.

For $b=z_1$ put $U_{p,i}=b^pz_i b^{-p-1}$. Then

$$
P_I(z)=\left(\prod_{p=0}^{k-1}U_{p,I_{p+1}}\right)b^k,\qquad
 P_{AiJ}P_{A1J}^{-1}=T_A U_{p,i} T_A^{-1},\qquad
 T_A=\prod_{s=0}^{p-1}U_{s,A_{s+1}}.
$$

Inducting on $p$ gives the same $U_{p,i}$ for both words. A common product fixes the final power, contradicting distinguishability.

By binomial concentration, except with probability at most $nq^{2n}\exp(-L/(32n))$, each distinguishable pair differs in at least $L/(8n)$ positions of every block. On a disagreeing position a random balanced table gives a nonzero bit difference with probability $30/59$, and its conditional sign is fair. For a fixed pair there are at least $L/(32n)$ independent signs per block except with probability $\exp(-\Omega(L/n))$. The central binomial coefficient bounds the probability of a sum difference smaller than $W$ in absolute value by

$$
\exp(-\Omega(L/n))+O(W\sqrt{n/L})=O(n^{-1/2}).
$$

Independent blocks and a union over at most $q^{2n}$ pairs now give, simultaneously for every offset,

$$
Y_r(w)=Y_r(z)\ \Longrightarrow\
 w_i w_j^{-1}=z_i z_j^{-1}\quad\text{for all }i,j. \tag{2}
$$

A gap of at least $W$ changes the quotient for any offset. Agreement on all products gives the ratios by taking a common tail. Uniqueness of the entire witness is unnecessary.

### 2.2. Reusing an indexed answer

Reserve $q$ reference indices $a_g$, one per $g\in G$, and prescribe $z_{a_g}=g$ in the examples. By (2), asking **the same decoder** all questions $(i,a_g)$ identifies $z_i$. Given any compatible witness, comparing its letters to its reference letters also identifies $z_i$. The description is counted only once. The proof still works if the reference convention is public.

### 2.3. Enough active examples

Let $T=\lfloor cL/\log n\rfloor$ for a sufficiently small fixed $c>0$ and $u=\lfloor T/2\rfloor$. For a fixed list of $T$ distinct reference-labelled words independent of the host, with high probability every offset is active on at least $u$ examples.

For one word each block sum has law $\operatorname{Bin}(L,1/2)$. Distinct examples are distinguishable because their reference letters are fixed. Condition on effective rows satisfying the distance event. For two examples the bit pair at each disagreement has masses $29/118,30/118,30/118,29/118$ in order $00,01,10,11$. At every nonzero frequency modulo $W$ in dimension two, the characteristic function has modulus at most $1-c_1/W^2$. Square the modulus with an independent copy and keep two outcomes differing in one coordinate with nonzero frequency.

Fourier inversion bounds total variation from the uniform residue pair by $W^2\exp(-c_2L/(nW^2))=\exp(-\Omega(n))$ since $\log W=O(\log^2 n)$ and $L/(nW^2)=\Theta(n)$. This also controls each marginal. By block independence the probability of activity is

$$
\left(1-\frac{1}{2(n+1)}\right)^n
                    +\exp(-\Omega(n))\ \longrightarrow\ e^{-1/2}>1/2,
$$

Here the exponential term denotes an absolute error. Two activity indicators have covariance at most $\exp(-\Omega(n))$ in absolute value. Their sum over all examples has variance $O(T)+T^2\exp(-\Omega(n))$. Chebyshev and a union over the $n+1$ offsets suffice since $T/n\to\infty$.

## 3. Probes that detect swaps

We need an upper bound on the mass of **any specified matrix** of rounded outputs. Integer sums require control away from frequency zero as well as a covariance estimate.

For a reference row and table let $\sigma=2\chi-1$ and set

$$
D_I(z)=\frac{\sigma(P_I(z))-\sigma(P_{I'}(z))}{2},\qquad
 C_I(z)=\frac{\sigma(P_I(z))+\sigma(P_{I'}(z))}{2}.
$$

The signed contribution is $C_I+\omega D_I$. Use the same symbols for the corresponding vectors on the $T$ probes.

### 3.1. Exchanging the two products

Use $(xy)(i)=x(y(i))$. Take

$$
A=(1\,2\,3),\quad B=(1\,2)(3\,4),\quad P=AB,\quad Q=BA,\qquad
 g=P^{-1}Q=(1\,4)(2\,3).
$$

Then $Pg=Q$ and $Qg=P$. With $d(x)=(\sigma(Px)-\sigma(Qx))/2$,

$$
d(gx)=-d(x),\qquad \mathbb E_{x\ \mathrm{uniform}} d(x)=0,\qquad
 \mathbb E_\chi d(x)^2=30/59. \tag{3}
$$

The first expectation is zero for each fixed table. The second holds at each fixed $x$. Reserve two disjoint sets of $\lfloor n/8\rfloor$ indices carrying $A$ and $B$ throughout, disjoint from the reference indices.

### 3.2. Eight control sets

Let $d_0=\lceil(\log_2 n)/4\rceil$ and $M=\lfloor n/(400\cdot2^{d_0})\rfloor$. Make eight more disjoint sets, each indexed by $(b,x)\in[M]\times\{0,1\}^{d_0}$. The remaining free set $F$ satisfies, eventually,

$$
|F|\ge0.72n.
$$

For control set $j$, example $s$ and index $(b,x)$ assign the letter

$$
g^{\,\sum_{\ell=1}^{d_0}x_\ell e_{j,b,s,\ell}\bmod 2}.
$$

Put $p_\ell=2^{-\ell}$. Choose bits so that for each $j,\ell,s$ the fraction of $b$ with $e_{j,b,s,\ell}=1$ lies between $p_\ell/2$ and $2p_\ell$. For $s\ne s'$ the fraction with both bits set must be at most $2p_\ell^2$. Independent Bernoulli choices work by Chernoff and a union bound. The smallest expected pair count is $M2^{-2d_0}=\Omega(n^{1/4})$, while $\log(T^2d_0)=O(\log^2 n)$. Fix such bits before drawing rows.

Draw every free letter independently and uniformly in $G$. Write $Z$ for the array of examples. Each pair collides with probability at most $q^{-|F|}$, so with high probability all examples are distinct.

### 3.3. An eight-position difference

Consider two row events.

- $E_0$ starts with one index in each of the $A,B$ sets in either order, followed by at least $\lceil k/3\rceil$ free indices among the remaining positions.
- $E_1$ starts with $A,B$ in that order, then one index from each control set in order, and has at least $\lceil k/3\rceil$ free indices in the remaining tail.

Eventually $\Pr(E_0)\ge0.03$ and $\Pr(E_1)\ge c_3>0$. Each control set has at least $n/800$ members. At least $0.72$ of the remaining indices are free. The variance of their count under sampling without replacement is at most one quarter of the tail length. For $k\ge297$, Chebyshev bounds the failure probability by $0.01$. For $E_0$ the two possible initial orders have limiting combined probability $1/32$.

On $E_1$ choose a level $\ell$. For $\alpha\in\{0,1\}^8$ flip coordinate $x_\ell$ of the selected index in control set $j$ when $\alpha_j=1$, obtaining $I^\alpha$. Strengthen $E_1$ to $E_{1,\ell}$ by excluding all eight possible partners from the tail. By symmetry among the unused nonfree indices the conditional cost is $O(k/n)$, so the event has probability at least $c_3/2$ eventually. Equivalently, choose the eight control indices independently, then the tail avoiding both members of each pair subject to the free-count requirement. The number of allowed tails is independent of those choices. Each flip preserves the conditional law **without changing the tail**.

With one shared table across the terms set

$$
\Delta_\ell=\sum_{\alpha\in\{0,1\}^8}(-1)^{|\alpha|} D_{I^\alpha}.
$$

Let $M_s$ indicate that all eight selected bits $e_{j,b_j,s,\ell}$ are one. Write $R_s$ for the tail product on probe $s$. Then

$$
(\Delta_\ell)_s=256\,M_s\,\varepsilon_s\, d(R_s),
                 \qquad \varepsilon_s\in\{-1,1\}. \tag{4}
$$

A zero bit cancels terms in pairs. Otherwise each flip reverses the sign by (3). The starting sign depends only on the control letters. For $p=p_\ell$ we have

$$
(p/2)^8\le\Pr[M_s=1]\le(2p)^8,\qquad
   \Pr[M_s=M_{s'}=1]\le(2p^2)^8 \quad(s\ne s').
$$

The modified rows serve only to analyze the law. The decoder sees no fictitious row values.

## 4. Simultaneous frequency control

**Lemma.** Let $K=10^6$. With probability $1-o(1)$ over $Z$ there is an absolute constant $\gamma>0$ such that, for every $\theta\in\mathbb R^T$ with $\|\theta\|_\infty\le K/W$, a fresh row and table satisfy

$$
\mathbb E_{I,\chi}|\cos\langle\theta,D_I\rangle|
 \ \le\
 \begin{cases}
  \exp(-v\|\theta\|_2^2/2),&\|\theta\|_2\le1/10,\\
  \exp(-\gamma),&\|\theta\|_2>1/10,
 \end{cases}
 \qquad v=1/80. \tag{5}
$$

Choose $\gamma$ before fixing the final constant $c$ in $T$.

### 4.1. Moment estimates at fixed probes

For $X=D_I$ under $E_0$, and $X=\Delta_\ell/256$ under each $E_{1,\ell}$, consider the conditional moments $\mathbb E_{I,\chi}\prod_{j=1}^h X_{s_j}$ for $h=2,4$, allowing repetitions. With high probability over $Z$ all are within $n^{-5}/T^2$ of their expectation over $Z$.

Expand the variance over $Z$ using two independent conditioned rows and tables. If the free supports differ, one row has a free letter absent from the other. Integrate that letter independently on each distinct example involved. Translation makes the tail product uniform. Each power on a repeated example then has expectation independent of all remaining free letters. In (4) the mask and sign depend only on the control choices. The covariance over $Z$ for these two rows vanishes.

Conditional on size, free supports are uniform and have at least $\lceil k/3\rceil$ elements. Their coincidence probability is at most $\binom{|F|}{\lceil k/3\rceil}^{-1}\le n^{-k/4}$ eventually. All variables are bounded by one. Chebyshev and a union bound cost

$$
O\big((1+d_0)n^{10}T^8n^{-k/4}\big)=o(1).
$$

Indeed $T\le L\le n^{4+0.02a}$ and $10+32+0.16a-3(a-1)/4<0$ with room to spare for $a\ge100$. Cauchy–Schwarz bounds the error in the $h$th moment of $\langle\theta,X\rangle$ by $n^{-5}T^{h/2-2}\|\theta\|_2^h$ simultaneously for all $\theta$.

### 4.2. Small frequencies

Write $r_0=\|\theta\|_2$. Before fixing the free letters, given a row and table under $E_0$, the components of $D_I$ are independent, centered and bounded by one. The second moment of the linear combination averaged over the table is $(30/59)r_0^2$ by (3). Expanding quadruples bounds the fourth moment by $3r_0^4$. After §4.1 the respective bounds are $(30/59-o(1))r_0^2$ from below and $4r_0^4$ from above. For $r_0\le1/10$, use $\sin^2 x\ge x^2-x^4/3$ to obtain

$$
\mathbb E\sin^2\langle\theta,D_I\rangle
   \ge 0.03\big((30/59-o(1))r_0^2-4r_0^4/3\big)\ge v r_0^2.
$$

Now $|\cos x|\le1-\sin^2 x/2$ gives the first line of (5).

### 4.3. Other frequencies in the box

Here $r_0^2\le K^2T/W^2=O(n^2/\log n)$. Fix a sufficiently small $\lambda_0<1/100$. For $r_0>1/10$ choose the first $\ell\ge1$ with $\lambda=p_\ell^8r_0^2\le\lambda_0$. Such a level exists eventually since $2^{-8d_0}\le n^{-2}$, and $\lambda>\lambda_0/256$.

Under $E_{1,\ell}$ put $V=\langle\theta,\Delta_\ell/256\rangle$. Before fixing $Z$, (3) and (4) give $\mathbb E V^2\ge(30/59)\lambda/256$. Singleton indices in the fourth moment give zero. Coincident quadruples cost at most $(2p_\ell)^8\sum_s\theta_s^4$. Two pairs cost at most $3(2p_\ell^2)^8r_0^4$. After §4.1,

$$
\mathbb E V^2\ge (30/59)\lambda/256-o(1),\qquad
 \mathbb E V^4\le 256\|\theta\|_\infty^2\lambda+768\lambda^2+o(1).
$$

The errors are uniform since $n^{-5}r_0^4=o(1)$ and $K/W=o(1)$. Apply the sine inequality to $256V$. The linear term dominates the quadratic term for sufficiently small $\lambda_0$, so $\mathbb E\sin^2(256 V)\ge c_4>0$ eventually. The inequality $|\sin(\sum_j x_j)|\le\sum_j|\sin x_j|$, Cauchy–Schwarz and the common conditional law of the 256 modified rows give

$$
\mathbb E\sin^2\langle\theta,\Delta_\ell\rangle
       \le 256^2\,\mathbb E\sin^2\langle\theta,D_I\rangle .
$$

The conditioning event has probability bounded below by a positive constant. This proves the second line of (5).

## 5. Maximum mass of a matrix of rounded cells

Fix good $Z$ and a set $J$ of $j$ probes, either all $T$ or $j=u$. For block $b$ write $V_b=(2s_b(z^{(s)})-L)_{s\in J}$. At fixed background this is a constant plus an independent signed vector sum. The characteristic function has modulus

$$
\prod_{\ell\in b}|\cos\langle \theta,(D_{I_\ell})_J\rangle|.
$$

Zero padding the frequencies permits use of (5). For a real random vector $X$ in $j$ dimensions write $Q_W(X)$ for the supremum, over centers, of the probability of a cube of radius $W$ in maximum norm. We use

$$
Q_W(X)\le \left(\frac{2.02 W}{2\pi}\right)^j
       \int_{[-K/W,K/W]^j}|\mathbb E e^{i\langle\theta,X\rangle}|\,d\theta. \tag{6}
$$

To see the constant, extend $\kappa_K(x)=(1-\cos(Kx))/(\pi K x^2)$ continuously at zero. This nonnegative unit-mass kernel is the inverse transform of $(1-|\xi|/K)_+$ in the $1/(2\pi)$ convention. Its mass outside $[-\eta,\eta]$ is at most $4/(\pi K\eta)$ for $\eta=0.005$. Convolve the indicator of $[-1-\eta,1+\eta]$ with the kernel and divide by $1-4/(\pi K\eta)$. This majorizes the indicator of $[-1,1]$, has integral at most $2.02$ and spectrum in $[-K,K]$. Take the product in $j$ dimensions, translate and scale, invert and bound the Fourier transform by the integral. This gives (6).

In (6) take probability over signs **at fixed background**, then average the upper bound over independent rows and tables. Equation (5) yields

$$
\mathbb E_{\mathcal B}\, Q_W(V_b\mid\mathcal B,Z)
 \le \left(\frac{2.02W}{2\pi}\right)^j
 \left[\left(\frac{2\pi}{vL}\right)^{j/2}
                +e^{-\gamma L}(2K/W)^j\right].
$$

Choose $0<c<\min(1,\gamma/4)$ in $T=\lfloor cL/\log n\rfloor$. The ratio of the second term to the first in brackets is at most $\exp(-\gamma L+T\log(C K\sqrt L/W))\le\exp(-\gamma L/2)$ eventually, since $\sqrt L/W=n^2/(4(n+1))$. All prior estimates apply to this choice of $c$.

Each quotient cell in (1) is a box of side $2W$ for $V_b$. Independence across blocks and Markov applied to the product of their concentration functions give, with probability $1-o(1)$ over $(\mathcal B,Z)$, simultaneously for the specified subsets, all offsets and all quotient matrices $y$,

$$
\Pr_\omega\big[(Y_r(z^{(s)}))_{s\in J}=y\mid\mathcal B,Z\big]
       \le \left(e^{0.01}\frac{2.04 W}{\sqrt{2\pi v L}}\right)^{nj}. \tag{7}
$$

The expected product is at most $(2.04W/\sqrt{2\pi v L})^{nj}$ eventually. The failure probability per $J$ is at most $e^{-0.01nj}$, enough to union over $2^T$ choices since $j\ge\lfloor T/2\rfloor$. The supremum over centers already accounts for offsets and matrices. This exceptional probability is paid once, independently of the number of circuits.

## 6. Counting candidate inputs

For a fixed word before fixing the background, the $V_b=2s_b-L$ are independent sums of $L$ fair signs by table independence. For $0<x<1/2$,

$$
\mathbb E\exp(x V_b^2/L)\le(1-2x)^{-1/2}.
$$

Introduce a standard normal $Z_0$ and take the expectation of $\exp(\sqrt{2x/L} Z_0V_b)$. Apply $\cosh u\le\exp(u^2/2)$ and integrate over $Z_0$. Exponential Markov with a sufficiently small fixed $x$ gives $\Pr[\sum_b V_b^2>1.1 nL]\le\exp(-\Omega(n))$. Since $\log T=O(\log^2 n)$ this holds simultaneously for the probes with high probability.

The grid of cells has side $2W$. Every cell meeting the energy ball lies in a ball of radius $\sqrt{1.1nL}+2W\sqrt n\le1.07\sqrt{nL}$ eventually. Cell interiors are disjoint. A ball of radius $R$ in $n$ dimensions has volume at most $(R\sqrt{2\pi e/n})^n$ by an optimized Gaussian majorant. Thus for $j$ probes there are at most

$$
\left(\frac{1.07\sqrt{2\pi e L}}{2W}\right)^{nj} \tag{8}
$$

possible matrices at each offset. The covering list is independent of the hidden letters.

## 7. Description bits for row order

Intersect (2), the activity event, (7), the energy bound and distinctness. This good event has probability $1-o(1)$ over $(\mathcal B,\omega,Z)$. By Markov, for a $1-o(1)$ fraction of backgrounds the conditional failure probability over $(\omega,Z)$ is $o(1)$. Fix such a background. Signs and probes are independent **before** imposing the good event.

### 7.1. Exact decision

An exact decoder accepts at most $q^n$ vectors in the canonical domain. Discard decoders accepting more. Each decoder admits at most $q^{nT}$ fully accepted matrices on all probes. Condition first on $Z$. By (7) the probability of success on the good event, unioned over $2^{b_D}$ descriptions and all offsets, is at most

$$
(n+1)2^{b_D}
       \left(qe^{0.01}\frac{2.04 W}{\sqrt{2\pi v L}}\right)^{nT}.
$$

The parenthesis is $O(1/n)$. Taking $b_D=\lfloor0.1nT\log_2 n\rfloor$ makes this vanish, giving $\Omega(nL)=\Omega(N)$ bits. The $N$ signs suffice under unlimited computation.

### 7.2. Search and indexed equality

At each offset take $u$ active probes. Union over subsets $J$ of this size to allow dependence on the signs. For fixed $J$, a specified matrix and a given decoder, success prescribes the free letters of these probes by §2.2. Use an arbitrary default if the answers fail to specify a unique letter.

The probability over $Z$ of these prescriptions is $q^{-|F|u}$. For each satisfying $Z$ for which (7) holds, the conditional probability of producing the specified matrix over the signs is bounded by (7). Multiplication follows by successive conditioning. It requires no independence between the hidden letters and the realized matrix. Using (8) and taking the union over descriptions, subsets and offsets gives

$$
(n+1)2^{T+b_S}\ q^{-|F|u}
       \left(1.02\cdot1.07\cdot e^{0.01}\sqrt{e/v}\right)^{nu}. \tag{9}
$$

With $b_S=\lfloor0.1nu\rfloor$ the log margin per $nu$ is

$$
0.72\log60-\log(1.02\cdot1.07\sqrt{80e})-0.01-0.1\log2
                  > 0.09 .
$$

The remaining $T\log 2+\log(n+1)$ is $o(nu)$. Each task needs $\Omega(nL/\log n)$ bits.

In both arguments an exact decoder on its whole promise must pass the selected tests whenever the event is good. Add the conditional probability of the complement just once. The bounds apply uniformly to any list fixed from the background before seeing the signs.

## 8. Ordinary gates and what the bound measures

With $s\le N$ gates, $O(n\log L)$ input symbols and at most $n$ outputs, the number of descriptions is at most

$$
\exp\big(O_G((s+n)\log N)\big).
$$

Record the predecessor wires and one of finitely many tables for each gate, then specify the outputs. The two indices use binary encodings. Constants and tables may depend on the effective host. Choosing the circuit after seeing the signs is precisely selection from this list. For $s>N$ the claimed bounds hold immediately. Dividing the bit budgets by $O_G(\log N)$ gives the gate bounds above.

**Gain from a witness.** Let $b_r,b_r^+$ denote the two gate minima for indexed equality on valid active inputs, respectively without and with any compatible witness. By (2) two selection trees and a comparison cost $O_G(n)$ with the witness. Thus with high probability

$$
\boxed{\quad b_r-b_r^+\ge\Omega\left(\frac{N}{\log n\log N}\right),
                \qquad \frac{b_r-b_r^+}{b_r}=1-o(1).\quad} \tag{10}
$$

This difference of minima assumes no decomposition of an optimal circuit. It does not show that the circuit explicitly constructs a witness or pays the entire search cost.

**Oracle inputs.** One fixed NP language accepts a system description, offset, target and optionally a pair of indices or pinned letters. The hidden word certifies the products, sums, quotients and required comparisons. Decision and equality use one question each. Search takes at most $qn$ successive extension questions. The signs enter the query through the orders or an explicit list of $N$ bits. The full ordinary description takes $O_G(Nk\log n)$ bits. Unit-cost oracle calls ignore the ports and memory needed to describe this instance.

**Internal reads.** Fix at most $t$ variable public positions and assign the rest. A block sum varies by at most $t$. Consecutive safe intervals are separated by more than $t$, so there is at most one active quotient vector. Inactive completions give the masked inverter the zero vector. For any inverter wire prepare one constant per flag state. Reading the flag at that assignment reconstructs the answer. Induction on the transcript also works when the wire, offset and assignment are adaptive, given the circuit and free computation of the constants. The argument includes wires of branch oracle queries. Adaptive reads of the flags themselves remain outside the nonadaptive comparison theorem in Note 08.

**Scope for M2.** A binary computation inverting one branch solely from its quotients must meet the search bound even if used only on active inputs. Three limitations matter.

1. An image decider can use raw rows or several branches, or avoid these sums entirely. Sharing prevents adding the $n+1$ bounds.
2. With $t=100n^2$, $N=10^4n^9$ and the search bound is $\Omega(n^9/\log^2 n)$. The target of Note 08 is of order $m/n=n^{a-1}$ for arbitrarily large $a$. A superpolynomial $t$ can itself entail a superpolynomial description. The bound is polynomial in that length.
3. The commutator in §3 already lies in $A_4$. Sensitivity to order does not isolate nonsolvability. For $C_{60}$ the extra order cost is zero, leaving the support and table costs unknown.

Once the signs are public an unrestricted decoder can enumerate the witnesses. Going beyond this description bound requires controlling the computation performed with known signs.

## 9. Finite checks

The [swap checker](checks/check_swap_price.py) checks the permutations and 30,720 instances of (4), each using all 256 terms. It tests the characteristic-function identity against 40,960 sign configurations, checks 89,376 nonzero frequencies for moduli 2 through 64 and evaluates the log margin in (9) as $0.09013877\ldots$. These local checks leave the asymptotic bounds and quantifier order to the paper proof. The constant $c$ can be extremely small, so the proof supplies no numerical prediction for practical sizes.
