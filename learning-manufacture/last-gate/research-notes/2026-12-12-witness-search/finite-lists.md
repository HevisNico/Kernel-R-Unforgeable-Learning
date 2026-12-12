# Kernel R · Two finite lists for testing an entire trace

*Research note for independent review · 12 December 2026*

## 1. Result and status of the separation

Section 9 of [A constant cover by single-gate losses](exceptional-addresses.md) [E] proposes a finite positive set against all losses while keeping the full negative population as constraints on the readouts. Here **both sides have prescribed finite sizes**. The criterion concerns all points lost from the input to the end of a trace. It uses neither the affine-slice hypothesis H nor the 28-slot compiler S.

Consider a binary promise with disjoint nonempty $P,N\subset\{0,1\}^m$. A computation produces at most $r$ successive bits. Each is the product of two binary affine forms in the inputs and previously produced bits. XORs, constants, reuse and a final quadratic readout are free. The minimum size realizing the requested function is $\Pi(f)$. Put

$$
u=m+r+1,\qquad U=u^2,\qquad s=4U .
$$

For a trace $\mathcal T$ let $v_{\mathcal T}(x)$ consist of $1$, the inputs and the produced bits. The moment vector $w_{\mathcal T}(x)$ lists the upper triangle of $v_{\mathcal T}(x)v_{\mathcal T}(x)^\top$. For $A\subseteq P$ and $B\subseteq N$, write

$$
H_B(\mathcal T;A)=
\{x\in A:\ w_{\mathcal T}(x)\in
\operatorname{span}_{\mathbb F_2}\{w_{\mathcal T}(y):y\in B\}\}.
$$

Call points of $H_B$ survivors. We require no normalization on $B$ or $N$. Choose both lists before the trace.

**Rank criterion.** Let $\mathcal R(r)$ denote the assertion

$$
\boxed{\quad
\exists A\subseteq P,\ B\subseteq N,\quad |A|=|B|=s,\qquad
\forall\mathcal T,\ |\mathcal T|\le r,\quad
|H_B(\mathcal T;A)|>s/3.
\quad} \tag{R}
$$

The points in each list are distinct. The trace may know the lists, host and promise. Auxiliary data and functions of the lists receive no free input wires.

**Theorem 1.** For a universal constant $C$ and $L=|P|+|N|$,

$$
\begin{aligned}
\mathcal R(r)&\ \Longrightarrow\ \Pi(f)>r,\\
\neg\mathcal R(r)&\ \Longrightarrow\
\Pi(f)\le C(m+r+1)\log_2(2L).
\end{aligned}
\tag{1}
$$

The second implication holds even if one population has fewer than $s$ points. The proof gives a more robust statement. If no solver of the size in the second line exists, we can choose $A,B$ so that every binary readout $D$ produced with at most $r$ gates satisfies

$$
\frac1{|A|}\sum_{x\in A}D(x)\ge\frac13
\quad\Longrightarrow\quad
\frac1{|B|}\sum_{y\in B}D(y)>\frac1{4096}.
\tag{2}
$$

For Kernel R, $m=5900 n^2$ and $L\le 60^n$. On any sequence of hosts determining the bit on the promise,

$$
\boxed{\quad \Pi(f)\notin n^{O(1)}
\quad\Longleftrightarrow\quad
\forall d\ge1\ \text{integer},\quad
\mathcal R(n^d)\ \text{at infinitely many sizes}.\quad} \tag{3}
$$

This gives a finite rank problem with a quantitative bound in both directions. **The two lists required by (3) for general polynomial budgets remain to be constructed.** Sections 5.4–5.5 give a second formulation targeting $\delta_r<1/r$ directly. With $8r(m+r+1)^2$ points per side it requires every trace to leave strictly more than a fraction $1-1/r$ of the selected positives alive. Order $r^3$ negatives are necessary for this test when $r\ge m$. Finally §7 constructs traces defeating short positive lists even with all negative constraints.

## 2. One rank test per point

Linear forms in the moments are exactly the quadratic readouts. Linear duality gives

$$
x\in H_B(\mathcal T;A)\quad\Longleftrightarrow\quad
\forall D\in V_{\mathcal T}^2,\quad D|_B=0\Rightarrow D(x)=0.
\tag{4}
$$

Here $V_{\mathcal T}$ spans the coordinates of $v_{\mathcal T}$. Reduce the vector of each positive against a basis of negative vectors. Verification for two given lists and one trace is polynomial. The universal quantifier over traces remains.

Survivors against $B$ also survive against $N$ since adding vectors enlarges the span. Every final survivor survives all prefixes by projection of moments. Thus (R) puts strictly more than $s/3$ points outside **the union of all losses in a trace**, even with the original negatives. An exact readout excludes every survivor. This proves the first implication of (1).

To see why (2) implies (R), draw uniformly from the linear space of readouts vanishing on $B$. Each point in $A\setminus H_B$ is accepted with probability exactly $1/2$ since evaluation there is a nonzero linear functional. If the complement contained at least $2s/3$ points, some readout would accept at least $s/3$ while accepting none of $B$, contradicting (2).

## 3. Separating laws or building a solver

We prove the second implication while distinguishing weighted measures from sets of distinct points.

### 3.1. A hash table with quadratic readout

For an integer $h\ge1$ take $2h$ affine bits of the input and split them into two halves of $h$ bits. For each half its $2^h$ indicators cost at most $2^h-1$ products. At a node with indicator $a$, computing $ab$ for the next bit $b$ gives the other child as $a+ab$. Cross-products of the indicators of both halves lie in $V^2$. Thus any binary table on the $Z=2^{2h}$ bins requires fewer than $2\sqrt Z$ counted gates. Grouping by the first half gives an actual affine output at the cost of at most $\sqrt Z$ additional products.

Choose $Z$ as the smallest power of four at least $2^{28}s$. Then $2\sqrt Z<2^{17}u$. Let $\mathcal C$ be all readouts of cost at most $2^{17}u$. It contains these tables and all budget-$r$ readouts and is closed under complementation. Any of its bits can be materialized with $O(u)$ products since grouping a quadratic on $a$ coordinates by its first factor costs at most $a$ products.

### 3.2. A two-population minimax argument

Set $g=2^{-16}$. For laws $\pi_+$ on $P$ and $\pi_-$ on $N$, write

$$
\operatorname{av}(D)=\mathbb E_{\pi_+}D-\mathbb E_{\pi_-}D.
$$

Suppose for every pair of laws some $D\in\mathcal C$ satisfies $\operatorname{av}(D)>g$. Finite minimax applied to columns $(x,y)\in P\times N$ and payoffs $D(x)-D(y)$ supplies a law on readouts such that

$$
\mathbb E_D D(x)-\mathbb E_D D(y)\ge g
\qquad (x\in P,\ y\in N).
$$

Indeed a joint distribution on columns affects the payoff only through its marginals, and every pair of marginals is possible. Finiteness and compactness ensure the minimum is attained.

Draw $O(g^{-2}\log(2L))$ independent readouts from this law. With positive probability the acceptance frequency differs from the mean by less than $g/3$ simultaneously at all $L$ points, by Hoeffding's inequality and a union bound. One threshold now separates all positives from all negatives. Fix the readouts and threshold in the circuit. A balanced tree adds the bits with a linear number of products in the number of readouts. At level $j$ the additions use $O(j)$ bits and their number falls as $2^{-j}$. Hence $\Pi(f)\le C u\log_2(2L)$.

In the remaining case there are laws $\pi_+,\pi_-$ satisfying simultaneously, by closure under complementation,

$$
|\mathbb E_{\pi_+}D-\mathbb E_{\pi_-}D|\le g\qquad (D\in\mathcal C).
\tag{5}
$$

### 3.3. Removing heavy atoms without assumptions on the laws

In each population fewer than $4096s$ points have mass greater than $1/(4096s)$. Let $T$ consist of these points on the positive side. Draw a random affine map to $Z$ bins and accept every bin meeting $T$. For each negative, pairwise independence bounds the probability of collision with $T$ by $|T|/Z\le2^{-16}$. Some table therefore accepts every point of $T$ and at most $2^{-16}$ of the negative law. By (5) and §3.1, $\pi_+(T)\le2^{-15}$. Reversing the roles bounds the heavy negative mass as well.

Delete those atoms and renormalize both laws, obtaining $\sigma_+$ and $\sigma_-$. Each law changes by at most $2^{-15}$ in total variation. Thus

$$
\begin{aligned}
\max_x \sigma_\pm(x)&\le \frac{1}{2048s},\\
|\mathbb E_{\sigma_+}D-\mathbb E_{\sigma_-}D|
&\le 2^{-16}+2\cdot2^{-15}<\eta,\qquad \eta=1/4096,
\end{aligned}
\tag{6}
$$

for every budget-$r$ readout. In particular both supports are large enough. This step allows us to require distinct points without increasing the order of the computational budget.

## 4. Sampling both lists with the constants of [E]

Pad shorter traces with zero gates to encode every readout of cost at most $r$ at fixed length $r$. Choosing the two inputs per gate costs $2rm+r(r+1)$ bits in total. A quadratic on $m+r$ bits takes at most $1+(m+r)(m+r+1)/2$ description bits. The total is at most $3U/2$. This includes readouts chosen after seeing the lists.

Draw $s$ independent points from each law in (6), initially with replacement. For fixed $D$ let $X_+$ and $X_-$ count acceptances. Writing $p=\mathbb E_{\sigma_-}D$, positive acceptance has probability at most $p+\eta$. Use $z=5/2$, $w=2^{-10}$ and $\beta=1/4096$. Markov's inequality for $z^{X_+}w^{X_-}$ gives

$$
\Pr[X_+\ge s/3,\ X_-\le\beta s]
\le
\left[
 z^{-1/3} w^{-\beta}
 (1+(z-1)(p+\eta))(1-(1-w)p)
\right]^s .
$$

With $a=z-1$, $b=1-w$, $c=1+a\eta$, the maximum over the real line of $(c+ap)(1-bp)$ is

$$
M=\frac{(a+bc)^2}{4ab}
=\frac{48843311462401}{46866683133952}.
$$

A union bound over readouts therefore bounds the failure probability of (2) by

$$
[2^{3/8} z^{-1/3}2^{10/4096} M]^s .
\tag{7}
$$

The probability of no internal repetitions in either draw is at least $(2047/2048)^{2s}$. At each draw the previously seen points have total mass at most $1/2048$. The populations are disjoint. We need the strict comparison

$$
2^{3/8} z^{-1/3}2^{10/4096}M < (2047/2048)^2 .
\tag{8}
$$

Raising to the power 6144 reduces verification to integer arithmetic after clearing denominators. We get $2^{2319} M^{6144} < (5/2)^{2048}(2047/2048)^{12288}$. The base-two logarithms of the two sides of (8) are approximately $-0.003603$ and $-0.001409$ respectively.

The probability of distinct points thus exceeds the probability that some readout violates (2). Two sets meeting both requirements exist. Sections 2–4 prove (1) and (2). The final lists are unweighted.

## 5. Consequences for the original problem

### 5.1. Quantifiers and finite lists

If $\Pi(f)$ is polynomially bounded, choose an exponent $d$ for which $n^d$ eventually dominates it. A solver at that budget excludes (R) at all large sizes. Conversely, if the right side of (3) fails, there is a fixed integer $d$ for which (R) fails at budget $n^d$ at all sufficiently large sizes. Then (1) gives

$$
\Pi(f)=O\big(n(5900n^2+n^d+1)\big).
$$

This proves (3). We may also replace (R) by (2) with the same quantifiers. An exact trace contradicts (2), and the alternative of Theorem 1 handles the other direction.

Criterion (R) implies list inequality (12) in [E] at this budget since $s/3>r$. It makes a stronger demand at fixed size. A trace eliminating almost all positives before its last gate need not have any large individual loss. This distinction allows (3) to dispense with compiler S.

On identifying hosts, polynomial circuits for product completion with a prescribed letter would let us fix the host and ask for the identity at the pivot. This gives the correct bit on the promise. The language is in $\mathrm{NP}$ with the hidden word as certificate. Expanding affine forms and the readout shows that the quadratic-readout model and ordinary circuits are polynomially equivalent. Proving the right side of (3) would therefore give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$. Existence of the lists at these budgets is precisely the open step.

**What failure would give.** To use the converse at a fixed exponent we must defeat every admissible pair of lists for the true labels at every sufficiently large size. A different trace may be chosen for each pair. The bound above would give nonuniform circuits for the promised bit. The minimax and sampling steps choose and fix readouts separately at each size. They supply no uniform algorithm for an NP-complete language. The relabeling in [Batch interactions, §11](batch-interactions.md) defeats the lists for a different bit.

### 5.2. Why a few negatives cannot suffice

The following construction works for any promise and any lists $A,B$ with $A$ nonempty. For $r\ge4$ let $t$ be the largest power of two at most $r/2$. Hash inputs using $2\log_2 t$ random affine bits. The trace of §3.1 costs at most $2(t-1)\le r$ products and all bin indicators are available as quadratic readouts. A bin missing $B$ supplies a readout vanishing on $B$.

For each $x\in A$ the chance that its bin meets $B$ is at most $|B|/t^2$. Thus some trace satisfies

$$
\frac{|H_B(\mathcal T;A)|}{|A|}\le \frac{|B|}{t^2}.
\tag{9}
$$

If more than a third must survive every trace, then $|B|>t^2/3>r^2/48$. Thus for $r\ge m$ the negative list size in (R) is optimal in order for this requirement. This construction attacks sampled negatives. A bin empty in $B$ may contain negatives from $N$.

### 5.3. What phase comparison already gives

Assume the comparison in [D, §8](differences.md) with balanced laws of density uniformly $1+o(1)$ relative to the uniform fixed-pivot laws, as in [M](loss-and-masking.md). For each public quadratic phase the difference of expectations for two pivot letters is at most $2e^{-c_0 n^{5/7}}$ in absolute value. By binary Fourier expansion, the indicator of a system of quadratic tests is a signed average of quadratic phases. The same bound holds for its probability gap.

Branching on the first factor of each product partitions acceptance of a cost-$r$ readout into at most $2^r$ disjoint systems. On each branch all products become affine and the output remains quadratic. Therefore

$$
|\mathbb E_{\nu_e}D-\mathbb E_{\nu_u}D|\le
 2^{r+1}e^{-c_0 n^{5/7}}\qquad(u\ne e).
\tag{10}
$$

For $r\le c_1 n^{5/7}$, $c_1\ln 2<c_0$, the right side tends to zero. On hosts identifying admissible words the individual masses are exponentially small by the multinomial count. Section 4 then applies directly, giving (2) and (R) at these budgets, including for uniform balanced laws since changing the densities costs $o(1)$. For the corrected laws themselves the exponential decay in (10) also gives (F2) of §5.4 with $k=r$, hence (F) in the same range. The argument also works with the $4/7$ comparison in [M].

At budget $r=n$ the right side of (10) already exceeds one for large sizes. The new criterion removes the exponentially large negative population from the test. The estimate remains ineffective at $r=n$.

### 5.4. Targeting the strict bound on $\delta_r$ directly

Increasing list size allows a much larger required proportion of survivors. For integers $r,k\ge1$ put $s_k=8k(m+r+1)^2$. Consider the property $\mathcal F(r,k)$

$$
\boxed{\begin{gathered}
\exists A\subseteq P,\ B\subseteq N,\quad |A|=|B|=s_k,\\
\forall\mathcal T,\ |\mathcal T|\le r,\qquad
 |A\setminus H_B(\mathcal T;A)|<s_k/k .
\end{gathered}} \tag{F}
$$

**Theorem 1 bis.** For any disjoint binary promise and an absolute constant $C'$,

$$
\begin{aligned}
\mathcal F(r,k)&\ \Longrightarrow\quad
 \delta_r<1/k\quad\text{and}\quad\Pi(f)>r,\\
\neg\mathcal F(r,k)&\ \Longrightarrow\quad
 \Pi(f)\le C' k(m+r+1)\log_2(2L).
\end{aligned}
\tag{F1}
$$

For the first line take the uniform law on $A$. Every loss, even with the whole of $N$, is contained on $A$ in the complement of the final $H_B$ for its trace. Finitely many traces occur at this budget, so the maximum retains the strict bound. An exact readout would contradict (F). In fact **any family of $k$ traces of budget $r$ each leaves a common survivor in $A$** by taking the union of complements of size strictly below $s_k/k$. Negative certificates may differ across traces.

With $k=r=n^d$ the first line gives exactly $\delta_{n^d}<n^{-d}$. For Kernel R the second gives cost $O(n r(m+r+1))$ on failure. By the quantifiers of (3), existence of the lists in (F) at $k=r=n^d$ for each $d$ at infinitely many sizes is equivalent to the absence of a polynomial bound. The following proof uses neither H nor S.

**Memorizing exceptions.** On the promise, a set $T$ of fewer than $4s_k$ points can be recognized exactly with $O(\sqrt{s_k}\log(2L))$ gates. For empty $T$ the answer is constant. Otherwise hash to the first power of four at least $8s_k$ and accept bins meeting $T$. A point outside $T$ passes with probability at most $1/2$. Intersecting $\lceil\log_2(2L)\rceil$ independent tables rejects all such points simultaneously with probability at least $1/2$. The cost follows from §3.1 with materialized outputs. Thus assume $|P|\ge4s_k$ and $|N|\ge s_k$, since otherwise we can memorize the smaller side and complement if needed.

**Minimax alternative.** Set $g_k=1/(64k)$. Suppose first there are a law $\pi_+$ on $P$ of maximum mass at most $1/(4s_k)$ and a law $\pi_-$ on $N$ such that every readout $D$ of cost at most $r$ satisfies

$$
 \mathbb E_{\pi_+}D\le 2\mathbb E_{\pi_-}D+g_k .
 \tag{F2}
$$

Draw $s_k$ positives successively without replacement, renormalizing $\pi_+$ on the remaining points each time. Independently sample $s_k$ times from $\pi_-$ with replacement. Enlarge the set of sampled negatives with arbitrary distinct negatives to reach $s_k$. This can only help survival.

Let $p=\mathbb E_{\pi_-}D$. At each draw the conditional positive acceptance probability is at most $(4/3)(2p+g_k)$ since the removed mass is less than $1/4$. For $X$ positive acceptances and $z=11/8$, successive conditional expectations bound the mean of $z^X$ by $(1+p+g_k/2)^{s_k}$. The probability that $D$ vanishes on all sampled negatives and accepts at least $s_k/(2k)$ sampled positives is at most

$$
 z^{-s_k/(2k)}\big[(1-p)(1+p+g_k/2)\big]^{s_k}
 \le \exp\left[s_k\left(\frac{g_k}{2}-\frac{\ln z}{2k}\right)\right].
$$

After a union bound over the readouts of §4 the log failure probability is at most

$$
 U\left(\tfrac32\ln2+\tfrac1{16}-4\ln(11/8)\right)<0.
$$

Use $\ln 2<7/10$ and $\ln(11/8)\ge 3/8-(3/8)^2/2=39/128$. Fix a successful draw. If some trace eliminated at least $s_k/k$ of these positives against $B$, averaging as in §2 would give a forbidden readout. This proves (F) under (F2).

**When the laws do not exist.** The positive laws with maximum mass at most $1/(4s_k)$ form the convex hull of uniform laws on subsets of $4s_k$ points. Indeed if two coordinates are strictly between their bounds, perturb them in opposite directions, ruling out extremality. A single intermediate coordinate is impossible since the masses sum to one.

Apply minimax to columns $(S,y)$ with $S\subseteq P$, $|S|=4s_k$, $y\in N$ and payoff $|S|^{-1}\sum_{x\in S} D(x)-2D(y)$. If (F2) fails for every pair of laws, some distribution on readouts gives expected payoff greater than $g_k$ on each column. Write $p_x=\mathbb E_D D(x)$ and $\alpha=\max_{y\in N}p_y$. Fewer than $4s_k$ positives satisfy $p_x\le 2\alpha+g_k$. Otherwise choosing $4s_k$ of them and a maximizing negative would contradict the payoff bound.

Take $h=\lceil 12\ln(2L)/g_k\rceil$ independent readouts. Accept when their sum reaches $h\theta$, where $\theta=(3\alpha+g_k)/2$. For each negative the error is bounded by

$$
 \exp\{h[\alpha/2-\theta\ln(3/2)]\}\le e^{-h g_k/5}.
$$

For each nonexceptional positive the error is bounded by

$$
 \exp\{h[\theta\ln(4/3)-(2\alpha+g_k)/4]\}\le e^{-h g_k/12}.
$$

These are Markov bounds applied to powers of the sum of responses with bases $3/2$ and $3/4$, using $\ln(3/2)\ge2/5$ and $\ln(4/3)\le1/3$. A union bound gives a choice correct on all negatives and all nonexceptional positives. Take its OR with an exact test of the exceptional positives. Votes and threshold cost $O(hu)$ products by §3.2 and memorization costs $O(\sqrt{s_k}\log(2L))$. The total is $O(k u\log(2L))$. This finishes (F1).

### 5.5. The factor $k$ is necessary on the negative side

For $r,k\ge4$ use the table of $t^2$ bins from §5.2 with $t$ adjusted below. First select a random slice independent of the table by setting random affine bits to zero. Choose their number so that the selection probability $q$ lies in $[2/k,4/k)$. Two distinct points are selected independently. Computing the product of the constraints to obtain bin indicators **within the slice** costs gates that must be charged to the budget.

Let $b=\lfloor\log_2(k/2)\rfloor$ be the number of constraints. Assume $b\le r/2$, in particular true for $k=r$. Take $t$ as the largest power of two at most $r/4$. Produce the slice indicator with $b-1$ products. Start the tree for the first half of the table with this indicator at the root and the second tree with the constant one. The trees cost $2(t-1)$ products. Total cost is at most $r$. The quadratic readouts include all bin indicators restricted to the slice.

For each selected $x\in A$, a point $y\in B$ has conditional probability $q/t^2$ of being selected and in the same bin. If none is, a readout vanishing on $B$ detects $x$. For at least one trace,

$$
 \frac{|A\setminus H_B(\mathcal T;A)|}{|A|}
 \ge q\left(1-\frac{q|B|}{t^2}\right).
$$

If $|B|\le kt^2/8$, the right side is at least $1/k$. Thus (F) requires $|B|>kt^2/8>kr^2/512$, even allowing $A$ to have a different size. For $k=r\ge m$ and $r\ge4$, the rank test at proportion $1-1/r$ therefore needs order $r^3$ negatives. This necessity concerns negative lists that work simultaneously against all traces. It gives no such size bound on a certificate for one fixed trace.

## 6. Revisiting the address argument

The two lists in Theorem 1 play a different role from exceptional addresses in [E]. The following points determine the quantifiers.

- **Conditional counting in §4.** After fixing the inactive layers, the selected product equals $[c_j(p(v))=a](\lambda_i+d_i(v))_h$. The coefficients reconstructing a polynomial evaluation may depend on its random coefficients since all powers already occur in the deterministic list. The union bound runs over coefficients of $T$ in this list. An arbitrary extra observation depending on two addresses in the mixed terms would remove the justification for this dimension bound.
- **Capacity in §5.** Independence enters only on a collection chosen before revealing the active polynomials. Each pair requires at most two evaluations per active polynomial and capacity $R/2$ guarantees at most $R$ distinct arguments. There is no independence assumption after maximizing over realized readouts.
- **From layers to slots.** For an accepted point avoiding all recorded pair names the argument gives $\forall(j_1,\ldots,j_K)\ \exists i:\ c_{j_i}(p_i)\in C_{i j_i}$. The lists $C_{ij}$ have already been united over choices of the other layers. If every $i$ had a layer avoiding its list, the joint choice would avoid them all. This justifies passing to $\exists i\ \forall j$ in this setting.
- **A basis suffices in §5.2.** For a fixed trace any positive accepted by a linear combination of readouts vanishing on $N$ is accepted by at least one basis member. Taking the union over a basis gives lists common to the trace. They still depend on the trace and solver construction.

The conclusion of [E] is that a solver gives particular traces whose missed positives are confined to these lists. A separation via (12) of [E] or (F) requires constraining **all** traces, including those outside the compiler construction. Inclusion (7) of [E] gives no missed point. It also holds when none is missed. Section 8 of [E] and the reduction in [C] lead to the same constant cover and together give no obstruction to it.

## 7. Attacking a positive list against the full negative population

This complementary result returns to **one gate** and the full set $N$. It improves the cost of pointwise memorization described in [F, §11] for long lists. It does not use S.

**Theorem 2.** Suppose a public row $E_0$ can be omitted while keeping all positives pairwise distinct. Also suppose that on each slice defined by $O(\log^2 n)$ affine constraints, every quadratic vanishing on the negatives vanishes on the whole slice of the public cube $G^t$. For any list $A$ of $l\ge1$ distinct positives with $l=\operatorname{poly}(n)$, a normalized trace has an individual loss containing $A$ at cost

$$
O(m+\sqrt{ml}).
\tag{11}
$$

The first assumption holds if a proper subset of the rows identifies the words, as in [G, §7](one-gate.md) or [E, §8.1](exceptional-addresses.md). For the second, the full-cube property follows from the fixed-pivot systems of [D, §8](differences.md). It also follows from Theorem B of [C](constant-cover.md) for such small slices by multiplying a quadratic by the constraint indicator. An implication only to positives on an arbitrary slice, taken in isolation, would be insufficient below.

### 7.1. Isolating points with a table of size linear in $l$

Hash only bits outside $E_0$. Among $v$ pending points choose an affine map to the smallest power of two at least $2v$. The expected number colliding with another is at most $v(v-1)/(2v)<v/2$. Fix a map isolating at least half the pending points. Mark bins containing exactly one of them and assign those points to this stage. Continue with the others. Each point is assigned at the first stage where its bin is marked.

There are $O(1+\log l)$ stages and $O(l)$ bins in total. The vector $\tau$ of all affine results has length $O(\log^2(l+1))$. Listed points have distinct $\tau$. Other inputs may first succeed in a marked bin while having a different full vector. We therefore verify the entire vector $\tau$ after reading the table.

Testing marked bins per stage costs $O(\sqrt v)$ products by §3.1 with materialized output, padding to a power of four if necessary. Geometric decay gives $O(\sqrt l)$ in total. Successive products of failure bits locate the first success. To index a common table of $O(l)$ bins, allocate each stage an interval of its power-of-two length in decreasing order of lengths. Its start is a multiple of its length. Adding the interval prefix thus concatenates a constant with the bin bits. Multiply each index by its stage selector and XOR. Reserve a distinct default index. The additional cost is $O(\log^2(l+1))$. All routing wires are constant on each slice $\tau$.

### 7.2. An affine certificate for the first loss during an equality test

Fix a listed point $z$ and work temporarily within its slice $\tau=\tau(z)$. Number rows $E_0,E_1,\ldots,E_{t-1}$. Put

$$
b_j(x)=[x_{E_j}=z_{E_j}],\qquad
v_0=b_0,\qquad v_j=v_{j-1}b_j\quad(1\le j<t),
$$

where equality compares public symbols. Each $b_j$ is affine in the 59 indicators of its row, including when the symbol is the identity. The point survives initially on this slice. Full equality excludes all negatives, so the point has a first loss at some index $J_z\ge1$.

We claim that an affine public form $c_z$ exists with $c_z(z)=1$ and $v_{J_z}c_z=0$ on slice negatives. Indeed the nested products satisfy $v_i v_j=v_{\max(i,j)}$. A readout detecting the point at this step can be written

$$
D(x)=Q(x)+\sum_{j=1}^{J_z} v_j(x)\,L_j(x)
$$

with $Q$ public quadratic and $L_j$ affine. Where $b_0=0$ within the slice, $Q$ vanishes on negatives and hence on the entire formal subslice by hypothesis. Take two symbols for $E_0$, the symbol of $z$ and another one. With other rows fixed, both leave $\tau$ unchanged since the hashes omit $E_0$. The difference of $Q$ between the two symbols is affine in the other rows since terms missing $E_0$ cancel. The second value is zero. There is therefore an affine form $L_0$ agreeing with $Q$ everywhere on the slice where $b_0=1$.

On $v_{J_z}=1$ every prefix is one. The form $c_z=L_0+\sum_{j=1}^{J_z}L_j$ agrees with $D$ there. This proves the claim without storing a different quadratic for every point.

Equivalently $J_z$ is the first $j\ge1$ where the vector $(1,x(z))$ leaves the span of $(1,x(y))$ for slice negatives with $v_j(y)=1$. The argument above gives necessity at the first loss. The readout $v_j c_z$ gives sufficiency. Coefficients may be chosen nonuniformly.

### 7.3. Synchronizing gates and paying for one table

For each assigned bin store $\tau(z)$, descriptions of the tests $b_j$ through $J_z-1$, the public form $b_{J_z}$ and the form $c_z$. Store the constant test one for prefix indices at least $J_z$. The data have length $p=O(m+\log^2(l+1))=O(m)$ since each ordinary prefix test uses one row and the last two forms each use $m+1$ bits. Use a default value in unassigned bins.

A table with $O(l)$ addresses and $p$ output bits can be evaluated with $O(p+\sqrt{lp})$ products. If the padded power-of-two bin count $L'$ exceeds $p$, choose a power of two $a$ comparable to $\sqrt{L'/p}$ as the row count and $b=L'/a$ columns. Compute both sets of index indicators. For each row and output bit multiply its row indicator by the sum of the appropriate column indicators. The cost is $O(a+b+ap)$. If $L'\le p$, all address indicators cost $O(p)$ and outputs are affine in them.

Verify that the bin is assigned and the full vector $\tau$ equals the stored one. Write $\sigma$ for the result. It depends only on $\tau$. The table coefficients are constant on each slice. Multiplying coefficient bits by inputs to obtain the desired forms adds $O(m)$ products, all affine in the inputs on the slice. Compute the nested prefix with constant padding tests. Use $\sigma b_{J_z}$, computed before the last gate, as the next right factor. It is affine on each slice. Do the same for $c_z$ if needed for the default.

On the slice of a target point all wires so far lie in the local span of public bits, the constant and products through $J_z-1$. Repeated multiplication by one changes nothing. Every globally sound readout remains zero on the negatives in this slice. The point therefore survives globally.

Add **one gate** multiplying the padded prefix by the selected right factor. Write $w$ for its output. The readout $w c_z$, using the circuit-supplied form $c_z$, is one on each target point and zero on all negatives. For $\sigma=0$ we have $w=0$, and for $\sigma=1$ the input lies in the full slice of an assigned point. The loss contains the entire list. Removing gates dependent on $N$ preserves this loss by normalization in [G, §2](one-gate.md).

These costs give (11). For $r=n^d$ with $d>2$, $m=o(r)$. Thus one loss within budget $r$ can capture any list of size at most $c r^2/m$ for sufficiently small constant $c>0$. A factor of order $m$ remains between this construction and size $4(m+r+1)^2$ in the criterion of [E]. That criterion remains viable.

## 8. Summary and references

Condition (R) expresses the remaining difficulty without invoking a solver, auxiliary slots or laws on an exponential population. For each fixed exponent we need, at infinitely many sizes, two lists of words meeting the promise such that every gate sequence preserves linear dependence of more than a third of the positive vectors on the negatives. The lists may depend on the host and exponent. With lists still chosen before the trace, achieving the strict fraction $1-1/r$ in (F) at $k=r$ gives an explicit law from $A$ and a common survivor against $r$ traces. Computing rank after choosing a trace leaves the prior list construction open.

Run `python3 -B checks/check_finite_lists.py`. The [companion program](checks/check_finite_lists.py) checks proof constants in exact arithmetic, the moment interpretation and small hashing and synchronization examples. These checks do not establish (R) on asymptotic hosts.

- [E] [A constant cover by single-gate losses](exceptional-addresses.md), especially §§3–7 and 9.
- [F] *Concentrating the loss at one AND gate*, §§1, 9 and 11. This separate manuscript is unavailable here. The label (F) on the rank criterion is independent of this reference.
- [G] [How much can one gate eliminate?](one-gate.md), §§1–5 and 7.
- [M] [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md), §§1, 5–6.
- [D] [Eight or nine differences for controlling losses](differences.md), §§7–8.
- [C] [Does a constant number of losses suffice?](constant-cover.md), §§5 and 8.
