# Kernel R · What transfer width buys

**Research note · 12 December 2026**

In this note “original” refers to the sections and equation numbers of [Choosing between two branches under a promise](../branch-transfers.md). We study the same signed rows and fixed supports. The finite checks below exercise the constructions.

## Main result

Constructing a general transfer on the SAT family is equivalent to producing a list of assignments with a bound on how often **each clause** can fail. The list has one entry for each row in the impossible source guard.

| Family | What can be proved |
|---|---|
| Original §3, with bypass | The restricted certificate problem encodes SAT. A general width-zero transfer is easy on the very same instances. |
| Original §5, without bypass | There are $2K$ isolated probes. An exact list formula allows wildcards. A uniform width bound $w\le cN$ with any fixed $c<1/52$ on promised inputs implies $\mathrm P=\mathrm{NP}$. |
| Original §5, with a guarantee required even on NO instances | For proper triples the asymptotic worst-case width ratio is $0.02329337454\ldots$. The matching lower bound uses unsatisfiable formulas. |
| Direct signed variant defined below | A uniform polynomial algorithm achieves $w\le N/40-\sqrt N/20000$. Achieving $w\le(1/40-\delta)N$ for any fixed $0<\delta<1/40$ implies $\mathrm P=\mathrm{NP}$. |
| Direct signed variant with the pairs of §6 | The exact modification cost remains $K-w$ at every feasible width up to $K$. |

[Simultaneous gains](simultaneous-gain.md) improves the signed construction to $N/40-\Omega(N^{2/3})$ for sufficiently large $N$. Section 5 below gives the earlier explicit bound for all sizes.

Only the fixed-fraction hardness statements use an external gap theorem. The list formulas, the explicit constructions, the modification bound and the counterexamples are elementary. The hardness constants refer to different encodings. Sharpness of $1/52$ is **not** claimed.

## 1. Which cost is being measured?

A row is an equation requiring its three signed Boolean literals to sum to one over the integers. Write $\bar b=1-b$. Count logical rows, including repeats, in $N$. The mark is $m$. In the direction considered here a transfer is a total function $T$ taking every word with $m=0$ to a word with $m=1$. For each output row $j$ there must be a fixed set of input rows $A_j$ such that

$$
m(x)=0,\quad \forall i\in A_j\; r_i(x)
\quad\Longrightarrow\quad r_j(T(x)).
\tag{1}
$$

Here $r_i(x)$ means that row $i$ holds. The width is the maximum support size. We may minimize over supports. The function can read the entire word. Let $w_*$ be the least width over all transfers, even when both branches are empty.

A **builder** is a uniform, total polynomial-time algorithm producing a polynomial-size circuit for $T$. On a promised instance only the supplied target bit is feasible. A builder has to meet its width guarantee on those inputs. Its behavior off promise can be arbitrary within its time bound. All families in this note have explicit row order and an explicit decomposition, equivalently input $(F,K)$ with the rows written out or $K$ in unary. The hardness statements therefore also apply to a builder handling arbitrary signed row systems. The algorithms for a structured family use its given decomposition.

Two observations isolate the issue.

1. On every promised instance an individual constant circuit can print a target solution. Its width is zero. Finding the constants uniformly is the question.
2. In original §3 the bypass rows are $r+b+\bar m=1$ and $b+u+v=1$. Set $m=b=1$, $r=u=v=0$, all module bits zero, all guard $d_i=1$ and the remaining guard bits zero. This prints a target for **every** $F$. When occurrences are split, give all copies the common value and all implication slacks zero. This is a linear-time width-zero construction. The restricted reset of original equation (1) must preserve $b=0$ because $u,v$ stayed free at the source. It must therefore take $r=1$ and solve $F$. In particular, an unsatisfiable $F$ gives an explicit separation.

The degree-two matching algorithm concerns the residual variables of the reset equations. The NP-complete degree-three problem is their **decision** problem. Neither result computes a general transfer for original §5, where the bypass is absent.

## 2. A lossless translation between transfers and lists

**Lemma.** Let $G=(g_1,\ldots,g_L)$ be a set of input rows that cannot all hold on a source word. Suppose for each $i$ there is a source word $z_i$ whose only failure in the entire system is $g_i$. Then

$$
w_* = \min_{y_1,\ldots,y_L:\ m(y_i)=1}\;
          \max_j \#\{i:r_j(y_i)\text{ fails}\}.
\tag{2}
$$

Repetitions are allowed. The translations run in polynomial time when the guard rows and probes are supplied and the circuit has polynomial size.

**Proof.** Evaluate $y_i=T(z_i)$. A failure of row $j$ at $y_i$ forces $g_i\in A_j$ by (1). Thus no row fails more than $w$ times. The evaluator never needs the supports.

Conversely, on any source word find the first failed guard row $g_i$ and output $y_i$. Give row $j$ the support consisting of exactly those $g_i$ for which $r_j(y_i)$ fails. Any failed output row has a failed support row, proving (1) even for words with many errors. Act as the identity off the source branch. A scan and a multiplexer implement this circuit. This also produces explicit supports. $\square$

No family of pairwise disjoint nonempty defect sets can have more than $L$ members here. Every source word must fail somewhere in $G$.

## 3. Exact formula for the original SAT family

Let $F$ have $n$ variables and $M\ge1$ clauses of three literals. Let odd $K\ge3$. The original §5 guard consists of

$$
G_i:\ d_i+\bar m+w_i=1,\qquad
H_i:\ d_i+v_i+v_{i+1}=1
\quad(i\bmod K).
$$

At the source, satisfying the first group would force $d_i=w_i=0$ and leave an impossible odd alternation. At the target $d_i=1$, $v_i=w_i=0$ works. The module has $s=n+5M$ rows, so $L=2K$ and $N=L+s$. The indicator rows are $X_x+X_{\neg x}+\bar m=1$. Each clause has the following private rows in the displayed order, with $a_j=X_{\ell_j}$.

$$
t_1+t_2+\bar h=1,\qquad h+t_3+\bar m=1,\qquad
t_j+\bar a_j+u_j=1\quad(j=1,2,3).
\tag{3}
$$

**Twice as many probes.** Set all module bits and all $d,w$ to zero at $m=0$. Alternate the path from $v_{i+1}$ to $v_i$ starting at zero. Both endpoints are zero. Only $H_i$ fails. Changing just $d_i$ to one repairs $H_i$ and breaks only $G_i$. These are all $2K$ singleton defects required by (2).

**The five possible locations of an error.** At $m=1$ a true clause is implemented by selecting one true arm, setting its $t$ to one, all other $t$ to zero, $h=t_1+t_2$ and $u_j=a_j-t_j$. When all arms are zero, at least one row must fail. Any single one can be made the only failure.

| Failed row | $t$ | $h$ | $u$ |
|---|---|---|---|
| First | $000$ | 1 | $000$ |
| Second | $000$ | 0 | $000$ |
| Arm $j$ | unit vector $e_j$ | $t_1+t_2$ | $000$ |

A wildcard assignment takes values in $\{0,1,*\}$. A star makes both signs of that variable true. For a list $Z$ of $L$ such assignments let $D_x$ count stars at $x$, and $B_C$ count entries falsifying clause $C$. Then

$$
\boxed{w_* = \min_Z \max\left\{\max_x D_x,\
                        \max_C\left\lceil B_C/5\right\rceil\right\}.}
\tag{4}
$$

**Proof.** From (2) read the indicator pairs. Interpret $10$ and $01$ normally, $11$ as a star and $00$ as any ordinary value. Repairing $00$ can only add true literals. Each star costs its indicator row. Each clause still false had all its arms zero and cost at least one of its five rows. Hence $D_x\le w$ and $B_C\le5w$. Conversely, implement the indicated pairs, complete the target guard and rotate the single failed row for successive false occurrences of each clause independently. The largest count for that clause is $\lceil B_C/5\rceil$. Apply (2). $\square$

### Exactly when the elementary decoder is guaranteed to work

If $L>sw$, at least $L-sw$ probes satisfy the entire module. Reading $x=X_x$ on these probes gives a witness. This doubles the probe count in the original sufficient test.

The inequality is sharp in the worst case for this raw decoder. Take $M$ disjoint all-negative clauses, so $s=8M$. For each possible module row, make it the sole failure. In its selected triple set all positive indicators to one and all negative ones to zero. For a private row use the corresponding false-clause pattern from the table. For an indicator row also turn on that variable's negative indicator and select it as the true arm. Set every other triple to an ordinary all-zero assignment and complete its rows. In every case the positive indicators falsify the selected clause.

Cycle through these $s$ words for $L$ slots. The width is at most $\lceil L/s\rceil$ and every source output fails the raw decoder. The formula is satisfiable. For example $K=3$, $M=1$ already gives six unsuccessful probes at width one. The example only rules out a stronger universal guarantee for this decoder.

### Two completions per probe

Replace all stars in an entry by zero, then by one. A false wildcard clause costs two misses. An entry with a star in the clause costs at most one miss across the two completions. A clause with neither problem costs none. Thus at most $2(5w)+3w=13w$ of the $2L$ completions miss any particular clause. By averaging, one ordinary assignment satisfies at least

$$
1-\frac{13w}{2L}
\tag{5}
$$

of the clauses. Testing all candidates finds one at least this good. This is useful even for widths that defeat the exact raw decoder.

## 4. Direct signed literals and a sharp leading constant

This section changes the encoding. Keep (3) and set $a_j=\ell_j(x)$ directly. Delete all indicator rows. Use the simple guard $C_i:m+v_i+v_{i+1}=1$ of original §6. There are $N=K+5M$ rows. At the source take any $x$, set $t=h=0$ and $u_j=\ell_j(x)$. Every private row holds. The alternating paths give $K$ singleton defects. The target guard has $v=0$ and the active module solves exactly $F$.

Combining (2) with the table gives the following exact formula for a list of $K$ **ordinary** assignments.

$$
\boxed{w_* = \min_Z \max_C \left\lceil B_C/5\right\rceil.}
\tag{6}
$$

The coding and decoding in (6) preserve the width budget and take polynomial time. In particular any width-$w$ transfer yields an assignment satisfying at least $1-5w/K$ of the clauses by averaging over its probes.

### The only external complexity ingredient

We use [Johan Håstad, *Some optimal inapproximability results*, Theorem 6.5](https://people.kth.se/~johanh/optimalinap.pdf#page=42). For any fixed sufficiently small $\eta>0$, distinguishing satisfiable E3-CNF from formulas of optimum at most $7/8+\eta$ is NP-hard. Perfect completeness matters here. We use clauses on three distinct variables for the direct signed construction. A technical explanation of this convention is given at the end.

**Consequence for the original encoding.** Suppose a builder guarantees $w\le cN$ with a fixed $c<1/52$ on all sufficiently large promised instances of original §5. Choose $K=2s^2+1$. Then $N/L\to1$. By (5) the lower bound on the satisfied fraction tends to at least $1-13c/2>7/8$. Thus such a builder implies $\mathrm P=\mathrm{NP}$. In particular this covers $w=o(N)$, including $N/\log N$.

**Consequence for the direct signed encoding.** Choose $K=2(5M)^2+1$. Now $N/K\to1$. A bound $w\le cN$ with fixed $c<1/40$ gives a guaranteed fraction tending to at least $1-5c>7/8$. Again this implies $\mathrm P=\mathrm{NP}$.

Here is the promise argument in full for both cases. Pick a rational threshold strictly between $7/8$ and the limiting guarantee, then take $\eta$ small enough that the NO optimum lies below the threshold. Call the builder with target bit one. On YES inputs the promise holds. Evaluate its circuit on the probes and accept if a decoded assignment passes the threshold. On NO inputs the promise fails, but **no** assignment can pass. Enforce the polynomial time and output bounds, reject malformed circuits, and handle bounded small sizes by exhaustive search. This separates the NP-hard gap instances. There is no need to decide (1) or to recognize the promise. Conversely $\mathrm P=\mathrm{NP}$ gives a width-zero builder by finding a witness through SAT self-reduction.

The same argument gives a gap in the unrestricted optimum on inputs that can be off promise. Distinguishing $w_*=0$ from $w_*\ge cN$ is NP-hard for each positive $c$ below the corresponding constant. Indeed on a NO instance the decoded assignment cannot exceed $7/8+\eta$, so (5) or (6) forces the lower bound. On every YES instance $w_*=0$.

## 5. A polynomial builder that beats $N/40$ by a sublinear amount

For the **direct signed family**, with three distinct variables per clause, we now construct a transfer on every promised input satisfying

$$
\boxed{ w\le \frac{N}{40}-\frac{\sqrt N}{20000}. }
\tag{7}
$$

The constants in the lower-order term are conservative. Combined with §4, the leading coefficient $1/40$ cannot be reduced by a fixed positive amount unless $\mathrm P=\mathrm{NP}$. In particular, proving the strict inequality $w<N/40$ alone would not give the needed fixed improvement. This proof uses only finite counting and a bounded update algorithm.

### 5.1. A short balanced list

Connect variables that occur together in a clause. There are at most $3M$ edges. Greedy first-fit coloring uses $g\le1+\sqrt{6M}$ colors. Indeed the first vertex of each new color $j$ has at least $j-1$ earlier neighbors, counting distinct edges across these first vertices.

Give each color a distinct binary label of length $\lceil\log_2 g\rceil$ and prefix a one. Any three different prefixed vectors are independent over $\mathbb F_2$. No single vector or pair sums to zero, and a triple has first coordinate one. Iterate through all

$$
P=2^{1+\lceil\log_2g\rceil}\le4g
$$

binary seeds and set each variable to the dot product of its vector and the seed. Each clause sees all eight patterns equally often. Repeat this period and truncate to $K$ entries. Each clause fails at most $(K+P)/8$ times. Using $40\lceil b/5\rceil\le8b+32$ for integers $b\ge0$, (6) gives

$$
40w_0\le K+P+32\le K+\tfrac{19}{4}M \qquad(M\ge16).
\tag{8}
$$

The final inequality holds at 16 and the ratio $(4+4\sqrt{6M}+32)/M$ decreases thereafter.

### 5.2. Finding a common improvement without a satisfying assignment

For a nonempty variable subset $S$ write $\chi_S(x)=(-1)^{\sum_{j\in S}x_j}$. Use just the $d\le7M$ nonempty subsets of clause triples. For each clause $C$ there is an integer vector $a_C$ with seven nonzero entries $\pm1$ such that

$$
8\,\mathbf1[C(x)]=7+a_C\cdot\chi(x).
$$

Indeed if $s_j$ is $+1$ for a positive literal and $-1$ for a negative literal, then $8\,\mathbf1[\neg C(x)]=\prod_{j\in C}(1+s_j\chi_{\{j\}}(x))$. Thus $(a_C)_S=-\prod_{j\in S}s_j$ for nonempty $S\subseteq\operatorname{vars}(C)$.

Start $v=0$. While some $a_C\cdot v\le0$, add $a_C$ to $v$. Stop after at most $7d$ updates and test the condition again. If $x^*$ satisfies $F$, the unknown vector $u=\chi(x^*)$ has $a_C\cdot u=1$ for every clause. After $t$ updates

$$
v\cdot u=t,\qquad \|v\|_2^2\le7t,\qquad
t\le\sqrt{7td}.
$$

Thus on YES inputs a further update after $7d$ would be impossible. The resulting integer vector satisfies

$$
a_C\cdot v\ge1\quad\text{for all }C,\qquad
1\le V=\|v\|_1\le \sqrt d\,\|v\|_2\le7d\le49M.
\tag{9}
$$

If the cap fails off promise, use the balanced list. The algorithm never needs $u$.

### 5.3. Making the improvement into a list of exactly $K$ entries

For each $v_S\ne0$, form a block of length $B=4P$. Use the balanced seeds outside $S$. Independently cycle two free bits to set the first $|S|-1$ bits of $S$, ignoring unused free bits. Set its last bit to enforce $\chi_S=\operatorname{sign}(v_S)$. This gives the uniform distribution on the prescribed parity class inside $S$. For every clause, its variables outside $S$ are jointly uniform and independent of that block's bits inside $S$. A proper subset of the bits in $S$ is uniform. Therefore the exact failure count of clause $C$ in this block is

$$
\frac{B}{8}\left(1-\operatorname{sign}(v_S)(a_C)_S\right).
$$

Write $K=qB+r$, $0\le r<B$. Allocate $q$ blocks in proportions $|v_S|/V$. Round down and give the remaining units to the largest remainders. Each multiplicity differs from its ideal value by less than one. **Only seven multiplicities can affect any one clause's deviation from the baseline.** Fill the remaining $r$ entries with a prefix of four basic periods. It causes at most $B/8$ misses in any clause. Consequently

$$
8B_C\le qB-qB/V+7B+B
\le K-K/V+9B.
$$

This proves

$$
40w_1\le K-\frac{K}{49M}+9B+32
\le K-\frac{K}{49M}+100M\qquad(M\ge16),
\tag{10}
$$

since $B\le16(1+\sqrt{6M})$. All blocks, scores and multiplicities can be computed in polynomial time.

### 5.4. Combining the bounds

Use the list with smaller width. Its width is at most the convex combination of (8) and (10) with weights $499/500$ and $1/500$. Hence

$$
N-40w\ \ge\ \frac M{20}+\frac{K}{24500M}.
$$

The square of the right side is at least $M^2/400+K/245000\ge N/250000$, proving (7). For $1\le M<16$ a bounded search over one chosen literal per clause finds a consistent choice on YES inputs and yields width zero. This completes the total algorithm, with the balanced construction available as fallback.

The small gain in (7) is genuine. It gives no fixed fractional improvement as $N$ grows. The update algorithm finds a vector of low-order correlations. Its coordinates need not be the parities of a single assignment.

## 6. Put SAT and the exact modification law on the same instance

Attach $K$ private rows $D_j:m+p_j+q_j=1$ to the direct signed family. There are now $2K+5M$ rows. Use $w_F$ for the right side of (6), computed with the original $K$ slots. Let $R$ be the maximum over all source words of the number of pair blocks changed. No other changes are counted. The exact joint statement, for integer budgets $0\le w\le K$, is

$$
\boxed{
R_{\min}(w)=
\begin{cases}
+\infty & w<w_F,\\
K-w & w_F\le w\le K.
\end{cases}}
\tag{11}
$$

Here $+\infty$ means infeasibility.

**Lower bound.** Give every isolated probe the same source pairs $(1,0)$. Restriction to its module output gives (6), so $w\ge w_F$. For each $D_j$, at least $K-w$ probes satisfy every row in its support and must have output pair $(0,0)$. Across the $K$ probes at least $K(K-w)$ pairs change. One probe therefore changes at least $K-w$ pairs.

**Upper bound.** Take any list feasible at width $w$. Find the first failing guard row $C_i$, write the corresponding module word as in (6), set $m=1$ and zero the guard vertices. Give $D_j$ the cyclic support $C_j,\ldots,C_{j+w-1}$. Keep its pair if this support contains $C_i$ and zero it otherwise. Exactly $w$ supports contain $C_i$. A kept pair has a false support premise, and a zeroed pair satisfies its output row. All module supports remain valid. At most $K-w$ blocks change for any source word. $\square$

On promised inputs $w_F=0$ pointwise. A polynomial builder achieving the modification optimum can be compiled directly from a polynomial list constructor at the same width. Conversely, any transfer at that width, optimal for modifications or otherwise, yields a list by evaluation. This equivalence locates the computational cost precisely. The count of overwritten pairs imposes no extra search problem once the list is available. The numerical hardness thresholds of §§3–5 use the row counts **before** adding the pair rows.

In original §6 alone, printing $m=1$ with every other bit zero is already a linear-time width-zero construction. Its worst-case modification count is $K$, exactly as the law predicts.

## 7. Two checks against false conclusions

### A fully contradictory triple

Take all eight sign patterns of a clause on three variables. Every ordinary assignment falsifies exactly one clause. In the signed family the $K$ entries must fit into eight groups of capacity $5w$, giving $w_*=\lceil K/40\rceil$. Cycling through the eight assignments attains it.

In original §5, at most $3w$ entries can have a star. The other entries each falsify one clause, so $2K\le43w$. A period of 43 entries consisting of one single-star entry at each variable and five copies of every ordinary assignment attains $w_*=\lceil 2K/43\rceil$ after repetition and truncation. These formulas are outside the promise. They verify the distinction between the two encodings.

### Arbitrarily large unsatisfiable formulas with width one

Start with the eight clauses above. To increase the size, replace any clause $(a\lor b\lor c)$ by

$$
(a\lor b\lor y),\qquad(\neg y\lor c\lor z),\qquad(\neg y\lor c\lor\neg z)
$$

with fresh $y,z$. Existentially eliminating $y,z$ recovers the old clause. The formula remains minimally unsatisfiable. Indeed, assignments failing just another clause extend with $y=c$. An assignment failing only the old clause extends by $(y,z)=(0,0),(1,0),(1,1)$ to fail each new clause separately.

For each resulting even $M\ge10$, set $K=5M-1$. Cycle through the $M$ single-failure assignments for $K$ slots. No clause fails more than five times, fewer than $K/8$. Thus (6) gives $w_*=1$, since width zero would solve the formula. This family shows why a list beating the random baseline on every clause need not certify satisfiability. It does not refute the builder theorem. The latter requires a uniform guarantee on **all** YES inputs and uses a different, gap-separated set of NO inputs.

## 8. An unconditional worst case for the original encoding without a promise

For the original §5 family on proper triples, require the transfer inequality even if the target has no solution. Let $\rho$ be the unique root in $(0,1)$ of

$$
40\rho=(1-\rho)^3,\qquad \rho\simeq0.02329337454.
$$

There is a deterministic polynomial-time builder with $w\le \rho N+O(\sqrt N\log N)$ on **every** such input. There is also an explicit sequence with $w_*/N\to\rho$. This identifies the asymptotic worst-case coefficient when there is no promise. The sequence attaining it has empty target, so this lower bound does not apply to a builder that only owes correctness on promised inputs.

### Upper bound

Take $L=2K$. Choose rational $q\in[\rho,\rho+1/N]$ by bisection. Independently at each variable of each list entry place a star with probability $q$, otherwise a fair bit. A star event has probability $q$ and each clause-failure event has probability $(1-q)^3/8\le5\rho$. The factor five is exactly the number of private rows in (3).

For each of the $n+M$ events let $Y_j$ be its count over the $L$ entries and $p_j$ its single-entry probability. Put $h=\lceil\sqrt L\rceil$, $b=1+1/h$. The potential

$$
\Phi=\sum_j\frac{b^{Y_j}}{(1+p_j/h)^L}
$$

has expectation $n+M$, since a single event is independent across entries. Fix symbols one by one to minimize the conditional expectation. It can never increase. To compute it, for each event multiply the factors $1+\Pr(\text{event in slot }i\mid\text{fixed symbols})/h$ over slots and divide by its original denominator. Each probability involves at most three symbols. All numbers are rational with polynomial bit length.

At the end each summand is at most $n+M$. Using $\log b\ge1/(h+1)$ and $\log(1+p_j/h)\le p_j/h$ yields

$$
Y_j\le Lp_j+L/h+(h+1)\log(n+M).
$$

Apply (4) and $L\le N$. This proves the claimed width guarantee. In particular it works without first finding a satisfying assignment.

### Matching lower bound

For $n\ge3$ take all eight sign patterns on each of the $\binom n3$ variable triples. Let $K=2n^5+1$, so $L/N\to1$. A list entry with $a_i$ stars falsifies precisely $\binom{n-a_i}{3}$ clauses, one for each fully ordinary triple. Any list of width at most $w$ in (4) satisfies

$$
\sum_i a_i\le nw,\qquad
\sum_i\binom{n-a_i}{3}\le40w\binom n3.
$$

Use $\binom t3\ge (t-2)_+^3/6$ for integers $t\ge0$, with $z_+=\max(z,0)$. Convexity and the first bound give, for $p=w/L$,

$$
(1-p-2/n)_+^3\le40p.
$$

This forces $p\ge\rho-2/n$. The upper bound and $L/N\to1$ complete the proof.

**What this leaves open.** For the original promised encoding, a bound $w\le(1/52-\delta)N$ for a fixed $0<\delta<1/52$ would solve the gap problem. The explicit general construction reaches $\rho+o(1)$. The interval between these numbers is not settled by these arguments. On the direct signed variant, §5 closes the analogous gap in the leading coefficient.

[Wildcards under the promise](wildcard-width.md) gives a builder at $\rho N-\Omega(N^{2/3})$ on promised inputs and proposes a multilayer gap argument for every fixed coefficient below $\rho$. The latter argument is separate from the unpromised lower bound above.

## 9. The remaining question

For the structured signed family, the following condition is equivalent to $\mathrm P=\mathrm{NP}$ by §4 and the width-zero converse.

> For some fixed $0<\gamma<1/8$, a total deterministic polynomial algorithm, given a satisfiable proper E3-CNF with $M$ clauses, produces $K=2(5M)^2+1$ ordinary assignments such that every clause is false on at most $(1/8-\gamma)K$ of them. There is no correctness requirement on unsatisfiable inputs.

Averaging and testing the list gives the same fixed improvement in the satisfied fraction of one assignment. Conversely, a polynomial SAT solver can repeat a witness. The construction in §5 and the stronger [weighted construction](simultaneous-gain.md) supply gains that can shrink with the input size. Neither gives a common positive constant $\gamma$. The reset degree transition, the modification law and the finite repository example supply no such constructor. No separation or equality of the complexity classes follows from the present results.

---

### Technical note on the gap theorem

The direct signed list construction uses proper triples. For clarity, this convention can also be enforced in [Håstad's proof, §3 and the tests of §6](https://people.kth.se/~johanh/optimalinap.pdf). Here is a way to control possible query collisions. Use a smaller initial soundness slack. The starting bounded-occurrence formula has three variables per clause, each occurring five times. For fixed repetition parameter $u$, the probability that any two of the sampled clauses intersect is $O(u^2/m_0)$ for $m_0$ starting clauses, by a union bound. Discard these tests. For disjoint clauses, the table indexed by $U$ is separate from the table indexed by $W,h$. The two latter queries could still refer to the same folded bit. This requires $g_1$ and $g_2$ to agree up to a single global sign on assignments satisfying $h$.

Every assignment on the $u$ selected variables $U$ has an extension satisfying $h$ since each sampled clause has two private remaining variables. Choose one such extension for each of the $2^u$ assignments. In the test $3S$ the relative signs of $g_1,g_2$ on these extensions are independent because they use different entries of the uniform function $f$ and independent noise. For a fixed test parameter below $1/2$, each sign has probability at most $3/4$. Thus the collision probability is at most $2(3/4)^{2^u}$. This applies conditional on each parameter in the mixture. Choose $u$ large, then the starting size sufficiently large. Removing these tests and renormalizing preserves perfect completeness and costs arbitrarily little soundness slack. Bounded small starting sizes are decidable directly. Rational weights can be rounded to polynomial-size multiplicities within the remaining slack, retaining only tests of positive weight. This explains the distinct-variable convention without assuming an arbitrary conversion of repeated literals preserves the gap.

### Reproducibility

Run `python3 -B check_lists.py` in this directory. [width_lists.py](width_lists.py) uses the existing [transfer families](../transfer_families.py). Bit identifiers start at one and row indices at zero. Treat repeated assignment dictionaries as read-only. The [checks](check_lists.py) cover isolated probes, all five error positions, wildcard completions, the decoder obstruction, the joint modification bound, parity blocks and the unpromised examples.
