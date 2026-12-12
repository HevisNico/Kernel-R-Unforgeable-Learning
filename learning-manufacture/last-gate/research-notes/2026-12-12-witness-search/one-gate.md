# Kernel R · How much can one gate eliminate?

*12 December 2026 · A reconstruction from the project arguments*

**Status.** The superpolynomial lower bound is unproved. The main result below is a quantitative equivalence for arbitrary acyclic circuits. It identifies exactly which one-gate estimate would suffice and which stronger counting estimate is false, even on perfectly balanced hidden words.

The [proof notes](proofs/one-gate.md) give the first-gate bound and a sharp detector example. [Loss and masking](loss-and-masking.md) studies longer traces. The [cover counterexample](cover-counterexample.md) concerns a proposed method for bounding their losses.

## 1. The question in one inequality

Fix a host with $100n^2$ ordered nine-tuples of distinct indices, and let $G=A_5$. In the typical-host statements these rows are drawn independently and uniformly. A public row is $Y_I(z)=z_{i_1}\cdots z_{i_9}$ for $z\in G^n$. The goal is the single bit $f(z)=[z_i=e]$ for a fixed $i$. Use either of the following promises.

- The original eligible words have between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ identities. The letters occurring at least $\lceil n/54000\rceil$ times generate $G$.
- On the balanced promise, $60\mid n$ and every letter occurs exactly $n/60$ times.

Write $P$ and $N$ for the positive and negative words on the chosen promise. A lower bound on the balanced promise applies to the full one. An upper bound on the balanced promise alone need not extend to the full one.

Use $m=59\cdot100n^2$ public nonidentity indicators. Over $\mathbb F_2$, a trace starts with $v=(1,x)$ and appends $w=ab$ for affine combinations $a,b$ of the current values. Let $V$ be the span of the coordinates of $v$ and $V^2$ the span of their products. The cost $\Pi(f)$ is the least number of appended ANDs that put $f$ in $V^2$. The quadratic readout, XORs and fan-out are free.

Call a positive word $z$ **still possible** at $V$ if there exists a set $T\subseteq N$ satisfying

$$
             v(z)v(z)^\top=\sum_{y\in T}v(y)v(y)^\top. \tag{1}
$$

The set $T$ depends on both the trace and $z$. It has odd size by the constant coordinate. Its union with $\{z\}$ is a parity certificate with exactly one positive word. Write $H(V)$ for the set of still possible positives. When the next gate is $ab$, define the set it eliminates by

$$
             L(V,a,b)=H(V)\setminus H(V+\langle ab\rangle).
$$

Consider only traces in which every new product increases the dimension of the space of functions **restricted to $N$**. Section 2 proves that this restriction preserves all losses. For $r\ge1$ put

$$
  \delta_r=\min_{\nu\text{ a probability law on }P}
       \max_{\text{such traces and steps }1\le j\le r}\nu(L_j). \tag{2}
$$

Here $L_j$ is the eliminated set at the $j$th step. The law is chosen before the trace. The maximum includes every possible prefix and next gate, and the loss is measured against the original law. Use zero for an empty maximum.

**Theorem.** Suppose $H(V_0)=P$, as holds on typical hosts for either promise by Section 5. Then

$$
 \begin{aligned}
 \Pi(f)\le r &\quad\Longrightarrow\quad \delta_r\ge 1/r,\\
 \delta_r\ge\epsilon>0 &\quad\Longrightarrow\quad
 \Pi(f)\le(m+2r+4)
      \left\lceil\frac{2(1+\ln |P|)}{\epsilon}\right\rceil .
 \end{aligned} \tag{3}
$$

Consequently, for a sequence of these hosts, the cost has no polynomial bound **if and only if** for every fixed positive integer $d$, infinitely many sizes satisfy

$$
                          \boxed{\delta_{n^d}<n^{-d}.} \tag{4}
$$

Indeed the first line excludes size $n^d$. Conversely, if (4) fails for one $d$, the second line gives a polynomial bound eventually, since $\ln|P|\le n\ln 60$. For this asymptotic equivalence the task is assumed well defined, with finitely many initial sizes immaterial.

Requiring exactly one positive point in a certificate is a stronger condition than requiring an odd number. The equivalence concerns polynomial boundedness. It does not claim that every trace failing to compute $f$ admits (1).

## 2. Why dependent gates can be deleted

For a fixed trace, elementary linear duality gives

$$
 z\in H(V)\quad\Longleftrightarrow\quad
 Q(z)=0\ \text{for every }Q\in V^2\text{ with }Q|_N=0. \tag{5}
$$

Use the upper triangle of the moment matrix as the evaluation vector. If $v$ has $s$ coordinates, a basis of the negative evaluation vectors gives a choice of $T$ of size at most $s(s+1)/2$.

Suppose $ab|_N=c|_N$ for some $c\in V$. Every still possible point satisfies $ab=c$ by (5). For each such point and every negative point, adding the gate is therefore the same linear transformation of the old trace. Every representation (1) survives. The converse follows by projecting back to the old coordinates.

To delete the gate from a longer computation, replace its uses by $c$. On negatives and all currently possible positives the simulated wires agree with the originals. Points that have already failed (1) cannot return because all the old moments remain available. Induction therefore preserves the still possible set at every subsequent step, with repetitions where a gate was deleted.

In particular, if a quadratic readout is zero on $N$ and one on a subset $A\subseteq P$, every point of $A$ has been lost by the end, even in the shortened trace. For an exact solver the losses cover $P$. They are disjoint along one trace. This proves the first line of (3).

## 3. What one gate must do

Let $w=ab$. From $w^2=w$ and $1\in V$,

$$
                (V+\langle w\rangle)^2=V^2+wV.
$$

Form the linear space

$$
       C_w=\{c\in V:(wc)|_N\in V^2|_N\}.
$$

For each $c\in C_w$ choose $Q_c\in V^2$ agreeing with $wc$ on $N$. Choose these lifts linearly by fixing them first on a basis. For $z\in H(V)$ define

$$
                  \ell_z(c)=Q_c(z)+a(z)b(z)c(z).
$$

This linear functional is independent of the lifts by (5). A point is lost exactly when $\ell_z$ is nonzero. Thus **one uniformly random $c$ detects each lost point with probability exactly one half**, and the detector $Q_c+abc$ vanishes on all negatives. A single fixed $c$ captures at least half the lost mass for any prescribed law.

There is an equivalent test with only eight patterns. For a lost $z$ choose $c$ with $\ell_z(c)=1$. On every old set $T\cup\{z\}$, all moments of $(a,b,c)$ of degree at most two sum to zero. The sum of $abc$ is one, since $Q_c$ agrees on $T$ and disagrees at $z$. The indicator of any of the eight patterns is $abc$ plus terms of degree at most two. Hence **each of the eight patterns occurs an odd number of times**. Conversely, if one $c\in V$ has this property for every old lift, no lift can survive the new moment $wc$.

In particular $1,a,b,c,ab,ac,bc$ are independent on $N$ for such a loss. The negatives in a lift realize at least the seven patterns different from the one at $z$. A quadratic vanishing on those seven has even parity over the cube of eight, so vanishes on the eighth as well. This local test does not limit how many different points $z$ can pass it.

## 4. Compiling a large loss into a circuit

Assume $\delta_r\ge\epsilon$. Start with all positives uncovered. Apply (2) to the uniform law on the remaining positives. Some step loses at least an $\epsilon$ fraction of these points. Section 3 gives one detector zero on all negatives and one on at least an $\epsilon/2$ fraction of the remaining positives. It may also accept other positives, which is harmless.

Repeat. After $k$ choices the number remaining is at most $|P|e^{-k\epsilon/2}$. The ceiling in (3) makes this less than one. OR the chosen detectors.

At step $j\le r$ the old trace has $s=m+1+j-1$ coordinates. Evaluate $Q_c$ with at most $s$ ANDs by grouping terms by their first variable. The prefix uses $j-1$ ANDs, $abc$ uses two more, and the final OR costs at most one additional AND per detector. This fits the second line of (3), even charging all these products. The choices can be hardwired. Computing the minimizing distribution or finding the detectors efficiently is unnecessary for this nonuniform implication.

## 5. The initial condition on actual balanced words

Here and below a typical host has independent uniform ordered rows, with the asserted properties holding with probability $1-o(1)$. We prove $H(V_0)=P$ by showing that every quadratic in public indicators vanishing on balanced negatives vanishes on the entire public row cube. This also handles the full promise at sizes divisible by 60. At other sizes fix counts equal to $\lfloor n/60\rfloor$ or $\lceil n/60\rceil$ adding to $n$ instead.

**Choice of positions.** With high probability the following hold.

1. For $h=2,3,4$ rows, the total number of repeated indices after their first appearances is at most $2h$. A fixed collection violates this with probability $O(n^{-2h-1})$, and there are $O(n^{2h})$ collections.
2. No pair sharing four indices contains the fixed pin $i$ in its union. A fixed pair costs $O(n^{-5})$ by symmetry, and there are $O(n^4)$ pairs.
3. No set of four hidden positions belongs to three different rows. The union bound is $O(n^4 n^6 n^{-12})$.

For any pair $E,F$ with overlap $a$, choose five private positions in each, avoiding $i$, so that any third row hits at most four of the ten. For $a\ge2$ the triple bound already gives at most $6-a$ hits, and item 2 ensures enough positions when $a=4$. For $a\le1$ at most one third row has at least five hits in the union, by the four-row bound. It has at most $6-a$ hits. If needed, omit up to $2-a$ of its available hits before choosing the five on each side. Each side started with at least $8-a$ positions.

Add ten distinct auxiliary positions outside $E,F$ and the pin, one per chosen position. Maintain the four-hit bound for every third row. At each step avoid the indices of every row already hitting the growing set four times. Item 3 excludes only a bounded number of positions, since the growing set has size at most twenty.

**Taking differences while preserving counts.** At each private position choose any two letters and put the opposite choice at its auxiliary position. Toggling the pair preserves all counts. Set the pin to a fixed nonidentity. Fill the unused positions to attain the specified counts, possible for large $n$. All $2^{10}$ assignments are negative words. Every term of the quadratic missing a switch cancels in their binary sum. A third row sees at most four switches, while $E$ and $F$ each see five, so only the interaction of $E$ and $F$ survives.

The five-switch differences of each row span all 59 nonidentity indicator coordinates. To see this in $\mathbb F_2[G]$, let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive. The group is generated by three-cycles, so the map is zero in characteristic two. Hence $I=I^2=I^5$. Products of five differences span $I^5$. For fixed intervening group elements each difference ranges over a spanning set of $I$, and multiplication by a fixed group element preserves $I$. Dropping the identity coordinate identifies $I$ with $\mathbb F_2^{59}$.

For clarity about the fixed letters, prescribe the unvaried letters of $E\cup F$ in advance before choosing any switch values. The remaining counts are completed outside all these rows. The two sets of five differences can therefore be chosen independently. The surviving bilinear form vanishes on two spanning sets and its entire coefficient block is zero. This works for every pair. For the remaining unary terms choose five nonpin positions of one row and five auxiliaries by the same four-hit rule. The five differences kill all other terms. Every unary term is constant, and the total constant must be zero. This proves the initial condition.

## 6. Rebuilding the former certificate under exact balance

The eligible members of the explicit pairs of switch cubes in Sections 2, 4 and 5 of [What survives one more gate?](parity-repair.md) used exactly $\lceil n/120\rceil$ identities. The constant sign vector in our earlier [A shortcut in Section 7](section-7.md), Section 3, already has absolute centered score $1/120-O(1/n)$ on those inputs. Applying that earlier recovery argument supplies a polynomial decoder on the union of those eligible inputs on typical hosts. The two constant origins themselves have the same public products and opposite pin answers. They are outside this decoding domain. Using those inputs alone cannot prove a superpolynomial cost there.

Here is a replacement that removes the frequency bias. Let $n=60K$ with $K$ a power of two. Start at the constant word $u^n$, where $u=e$ or $u=(1\,2\,3)$. Their public rows are identical since $u^9=e$. Keep the pin untouched. For each of the 59 other letters in turn, choose $2K-1$ unpinned positions still holding $u$ and sum modulo two over every way of replacing exactly $K$ of them by that letter. The choice of positions may depend on the earlier choices. Even at the last step there are enough positions.

For a polynomial of degree less than $K$ in the replacement bits, this sum reproduces evaluation with no replacements. For a monomial on $j<K$ bits its multiplicity is

$$
                \binom{2K-1-j}{K-j}\equiv[j=0]\pmod2 .
$$

Indeed $(1+X)^{2K}=1+X^{2K}$ over the binary field. For $j=0$ the coefficient at $K$ in $(1+X)^{2K-1}$ is one. For $0<j<K$, write the exponent as $K+(K-1-j)$, so the coefficient at $K-j$ is zero. Apply this equality backwards through the 59 stages. Any function of hidden block degree below $K$ has the required degree in the bits at each step.

Every final word is balanced and has its original pin. Combining both sums gives a parity certificate for every trace satisfying $9(p+2)<K$. The degree bound follows by substituting gates backwards, using $(V+\langle ab\rangle)^j\subseteq V^{j+1}$. This establishes a common two-sided certificate. It need not give the single positive point of (1).

**Why reconstructing the common outside evaluation fails.** On typical hosts all balanced words have at least one row product different from $e$. For a fixed balanced word, after exposing the other eight letters, at most $K$ choices of the first index make the product $e$. A union bound over $60^n$ words suffices even for the first $3n$ sampled rows. The bit testing whether all those products equal $e$ costs $3n-1$ ANDs. It is zero on the balanced promise and one at the common outside input. Adding it prevents either side separately from reproducing that outside evaluation, no matter how its support is chosen. The final bit by itself adds no constraint to joint parity on the promise. Its intermediate products may add constraints. This distinction is why (1) uses an actual positive word.

## 7. A single gate can eliminate exponentially many balanced positives

We now stress-test (2) on the same hosts. For some absolute constant $C$ and $R=\lceil C n\rceil$, with high probability

$$
                   \delta_R\ \ge\ \frac{60^{-\lceil n^{6/7}\rceil}}{R}. \tag{6}
$$

This lower bound on the loss goes in the opposite direction from (4). It rules out a bound of $e^{-cn}$ with any fixed $c>0$ for every polynomial-size prefix. It is compatible with a loss smaller than every inverse polynomial.

**A short seed and a verified trial.** Fix $b=\lceil n^{6/7}\rceil$ initial positions. Given their letters, scan the rows in order. When the first letter is unknown and the other eight are known, solve by right multiplication with the inverse tail. The schedule depends only on the host. With $s$ known letters the next independent row succeeds with probability

$$
   p_s=\frac{n-s}{n}\frac{(s)_8}{(n-1)_8},
$$

where the factorials are falling. In an infinite stream the waiting times are independent geometric variables. For $b\le s\le n/2$, $p_s\ge(s/n)^8/4$ eventually. Later $p_s\ge c(n-s)/n$ for a fixed $c>0$. The total wait has expectation at most $(4/7+o(1))n^2+O(n\log n)$ and variance $O(n^{16}b^{-15}+n^2)=o(n^4)$ by summing $1/p_s$ and $1/p_s^2$. Thus the scan finishes with high probability.

**Only a linear number of products are needed for verification.** Here is the argument from §6 of [What survives one more gate?](parity-repair.md). Set $\eta=10^{-10}$. Suppose $z$ is eligible and a word $z'$ differs from it in product on at most an $\eta$ fraction of all ordered rows. Compare two tuples differing only in the first position, sampling the ten distinct indices uniformly. With probability at least $1-2\eta$ the ratios agree, so the two first positions have the same right multiplier $z_j^{-1}z'_j$. Some multiplier $h$ therefore occurs on at least a $1-2\eta$ fraction of positions.

Now put the two differing indices $i,j$ second. With probability at least $1-8\eta$ the two products agree between words and the three positions consisting of their common leader and $i,j$ all have multiplier $h$. Taking ratios shows $h$ commutes with $z_i z_j^{-1}$. If $h\ne e$, some frequent generator fails to commute with it since $A_5$ has trivial center. Drawing this generator and the identity at $i,j$ has probability at least $1/(54000\cdot120)>8\eta$, a contradiction. Hence $h=e$ and the words differ in fewer than $n/1000$ positions.

Take the first $\lceil c n\rceil$ rows for a constant $c$ with $c\eta>2\ln 60+1$. A union bound over $60^{2n}$ pairs gives the preceding proximity for every pair agreeing there with one word eligible. From the remaining rows select the first four starting at each index, possible with high probability. Conditional on the leading indices the tails are independent. If the actual difference set $S$ is nonempty, any row starting in $S$ whose tail avoids $S$ distinguishes the words. The probability of missing any such small set is bounded by

$$
 \sum_{s=1}^{\lfloor n/1000\rfloor}
 \binom ns\left(\frac{8s}{n-1}\right)^{4s}=o(1).
$$

For large $n$ each summand is bounded by $[e\,9^4(s/n)^3]^s$, giving geometric domination and convergence to zero at each fixed $s$. Thus the selected $O(n)$ rows already determine the eligible word uniquely among all words. The constant here is large and the statement is asymptotic.

For any law on positives some fixed seed has mass at least $60^{-b}$. Hardwire it, propagate, verify the selected linear number of products and accept only if the resulting pin is the identity. Uniqueness makes this detector zero on all negatives. The scan schedule is hardwired, so only its at most $n-b$ successful updates require gates. Propagation and verification together cost $O(n)$ gates on a fixed alphabet. By Section 2 its shortened trace loses at least $60^{-b}$ positive mass in at most $R$ steps. One step proves (6).

For the uniform balanced positive law, $|P|=60^{n-O(\log n)}$ by the multinomial count. One step in a **linear-size** trace can therefore eliminate at least $60^{n-o(n)}$ actual positive points. Counting points lost per gate on an exponential scale is therefore too coarse.

## 8. Verdict

The unresolved estimate is the **upper bound** (4) on the best one-gate loss against a suitable law. Neither a circuit-independent extrapolation at an outside point nor a bound on the exponential rate of the number of lost inputs supplies it. I have no proof of (4).

If (4) holds, the language of product completion with prescribed letters gives the desired implication. Its witness is a hidden word. Polynomial-size decision circuits for all NP languages would allow successive pinning with at most $60n$ calls, hence a polynomial-size circuit for the unique hidden bit. This contradicts (3)–(4). Such a proof would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and therefore $\mathrm P\ne\mathrm{NP}$. Neither separation is established here.

**Finite checks.** Run the [independent program](checks/check_one_gate.py) with `python3 -B checks/check_one_gate.py` from this directory. It checks all eight missing corners, the exact half rule and 1,800 fresh binary transitions. These include 976 dependent deletions and 315 nonempty loss steps. The balancing checks include 2,047 power-of-two coefficient cases and six small slices. See the [source map](SOURCES.md) for the different counts in the original sample. These computations address finite algebraic components only.
