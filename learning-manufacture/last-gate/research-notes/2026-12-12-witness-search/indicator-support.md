# Kernel R · How many public indicators must reach the pivot?

*Research note for review · 12 December 2026*

**Question.** On the original eligible promise, can a circuit of $n$ binary gates decide whether the pivot letter is the identity? Count every gate of fan-in two, including XOR, and use the 59 public nonidentity indicators per row. The circuit can be chosen after the entire host is known.

**Result.** No. Every exact circuit in this model has at least $5.3277n-O(1)$ binary gates. The argument works for **every** host of ordered nine-tuples of distinct positions. It builds two eligible words that agree on all indicators reaching the output. It does not require the two words to agree on the other public bits.

A second bound concerns the [production model](parity-repair.md), in which XOR, fan-out and a quadratic readout are free. Give the circuit arbitrary preprocessing of any fixed set of $n$ public indicators. Even with all raw rows still available, the remaining production cost exceeds $n/2500-2$. Here the chosen set is fixed before the input word is known.

Both results are linear. They leave the exclusion of polynomial-size circuits open. The words used below meet the frequency and generation conditions of the original promise. The argument makes no claim for the smaller exactly balanced promise.

## 1. Scope and notation

Let $G=A_5$, let $e$ denote its identity and take $n\ge3600$. Write

$$
 a=\lceil n/120\rceil,\qquad k=\lceil n/54000\rceil,\qquad
 B=57(k-1)+10 .
$$

An eligible word $z\in G^n$ has between $a$ and $\lfloor n/30\rfloor$ identities. The letters with multiplicity at least $k$ must generate $G$. A host lists ordered rows $I=(i_1,\ldots,i_9)$, with no repeated position within a row. Its public bits are

$$
 X_{I,t}(z)=[Y_I(z)=t],\qquad
 Y_I(z)=z_{i_1}\cdots z_{i_9},\qquad t\in G\setminus\{e\}.
$$

Repeated rows may have separate public addresses. Fix a pivot $i$. A set $Q$ of $q$ public bits **separates** the pivot if agreement on $Q$ between eligible words implies agreement on $f(z)=[z_i=e]$. Several bits of one row count separately. The output may be an arbitrary function of the selected bits.

### Two group facts

Every proper subgroup has order at most 12. Indeed, the nonidentity conjugacy classes have sizes $15,20,12,12$ by cycle type. The 5-cycles split into two classes since their centralizer in $A_5$ has order five. No proper nontrivial union of classes containing the identity has order dividing 60. Hence $A_5$ is simple. A subgroup of index two, three or four would give a nontrivial coset action and embed $A_5$ into $S_4$, which has order 24.

For each of the 20 three-cycles $u$ there are exactly 36 letters $b$ with $\langle u,b\rangle=G$. Label the points so $u=(1\,2\,3)$. A proper subgroup containing $u$ has order 3, 6 or 12 and therefore acts intransitively on the five points. It fixes 4 or 5 or preserves the partition $\{1,2,3\},\{4,5\}$. The three corresponding stabilizers have orders $12,12,6$ and each pair intersects in $\langle u\rangle$. Their union has size $12+12+6-3\cdot3+3=24$.

### A common public baseline

The starting point is the collision in [Parity repair, §2](parity-repair.md). Use a three-cycle $u$. Put $e$ on $\ell$ positions including $i$, $u^2$ on another $\ell$, and $u$ elsewhere. Call this word $x$ and set $y_j=x_j u$ for all $j$. The entries commute and $u^9=e$, so every public product agrees. The pivot values differ. Each word has $\ell$ identities and is supported on $H=\langle u\rangle$. Neither is eligible.

## 2. Repairing both words on a fixed set of indicators

**Lemma 1.** Suppose $B$ distinct nonpivot positions can be ordered so that each is the last selected position in at most 47 indicators of $Q$. Here “last” refers to the order of the repairs, independently of the order of multiplication in a row. Then $Q$ fails to separate the pivot.

**Proof.** Start from the baseline with $\ell=\lfloor n/60\rfloor$. On both words modify the same $B$ positions in the given order. The new letters may differ between the words.

At a position $v$, consider only those queried indicators whose final modification occurs now. In a row containing $v$, the product is $Lz_vR$ with all its other factors already determined. To make the indicator $[Lz_vR=t]$ zero, exclude the single letter

$$
                         L^{-1}tR^{-1}.                         \tag{1}
$$

There are at most 47 excluded letters on each side. Thus at least 13 choices remain, at least ten outside $H$. This step uses distinct positions within a row. It does not commute the inserted letters through one another.

Choose outside $H$ and, whenever possible, pick a letter used fewer than $k$ times in earlier repairs of this word. If this becomes impossible, ten distinct outside letters have already reached $k$. Otherwise, if at most nine outside letters had reached $k$ at the end, we could have used at most

$$
               9k+48(k-1)=57(k-1)+9=B-1
$$

positions. Thus on each side at least ten outside letters reach $k$. All three letters of $H$ still have multiplicity at least $\ell-B\ge a\ge k$. The identity count can only fall and remains in range. The 13 frequent letters generate $G$ by the subgroup bound.

An untouched indicator still agrees by the baseline identity. Every touched indicator is zero on both words after its last repair. Both pivots are unchanged. This gives the required pair. $\square$

### A necessary condition on the scopes

Process the nonpivot positions in reverse repair order. Whenever a remaining nonpivot position occurs in at most 47 remaining queries, delete it with all queries incident to it. If this succeeds $B$ times, the reverse of the deletion order satisfies Lemma 1. Therefore on a separating support the process must stop with at least $n-B$ nonpivot positions. Each of them is incident to at least 48 queries **wholly inside the remaining positions**, with the pivot retained.

Each query has nine incidences. In particular every separating $Q$ satisfies

$$
                       9q\ \ge\ 48(n-B).                        \tag{2}
$$

For the numerical bound alone it suffices to take any $B$ nonpivot positions of original degree at most 47, if available.

### Binary circuits

In the ancestor graph of a single output let $s$ count binary gates, $r$ unary gates and $l$ source nodes, counting a shared input once. Discard unused gates. The undirected graph is connected, so $s+r+l-1\le 2s+r$ and $l\le s+1$. The public inputs among these sources must separate the pivot. Thus

$$
 \boxed{\displaystyle
 s\ \ge\ \left\lceil\frac{48(n-B)}9\right\rceil-1
 \ \ge\ \frac{16}{3}\left(1-\frac{57}{54000}\right)n-\frac{163}{3}.} \tag{3}
$$

The second inequality uses $B\le57n/54000+10$. In particular $s>n$ throughout the stated range. This proves the $h=1$ exclusion for ordinary binary gates on these public bits. The host may be random or deterministic and the wiring may hardwire the host. Arbitrary single-row functions given at unit input cost would change the counting in (1). Free XOR also changes what (3) measures.

## 3. What if preprocessing of the chosen bits is free?

Allow an arbitrary function of the selected $q$ indicators before the trace starts. The transcript may have any length and can select a different trace at each leaf. After this, give the trace all public rows, affine combinations over $\mathbb F_2$, $p$ successive products and a final quadratic readout. Selection of $Q$ may depend on the host. It must be independent of the word. Compare the [adaptive bound for full rows](parity-repair.md), which uses a different budget.

**Theorem 2.** Set $V=n-2a-k$. If $V>7q/10$, exact recovery requires

$$
 \boxed{\displaystyle
  9(p+2)\ \ge\
       \left\lceil\frac{V(V-7q/10)}{V+72q}\right\rceil-k+1 .}   \tag{4}
$$

In particular for $q\le n$ the residual cost satisfies $p>n/2500-2$. This is a tradeoff for preprocessing followed by production. It does not improve the unrestricted production bound at $q=0$.

### 3.1 Finding two cubes with all queried bits frozen

Use the common baseline with $\ell=a$. Fix the exponent pattern before choosing $u$. Reserve the two sets of $a$ positions and another $k$ of the remaining positions. The $V$ unreserved positions form a common set $U$. On each side the reserved letters include all identities and at least $k$ copies of a generator of $H$.

Let $d_v$ be the number of selected indicators using $v$. Give each $v\in U$ weight $w_v=1/(1+8d_v)$. We will preserve the selected indicators at their **baseline** values even when many switches are used.

1. Choose $u$ uniformly among the 20 three-cycles. Discard all positions in $U$ incident to a queried indicator already true at the baseline. Each product is $u^j$ with $j$ fixed modulo three. If $j=0$ the product never hits a queried label, since $t\ne e$. Otherwise $u^j$ is a uniform three-cycle. By a union bound, some common $u$ discards weight at most $\sum_{v\in U}w_vd_v/20$.
2. On each side independently, consider the 36 letters $b$ generating $G$ with this $u$. Discard each remaining position where replacing its letter by $b$ alone would make a queried indicator true. For each incidence at most one $b$ is forbidden by (1). By averaging, on each side some $b$ discards additional weight at most $\sum_{v\in U}w_vd_v/36$. Use the same $b$ for all switches on that side.

Thus each side retains weight at least

$$
 \begin{aligned}
 \sum_{v\in U} w_v\left(1-\frac{7d_v}{90}\right)
 &= \frac{727}{720}\sum_{v\in U}w_v-\frac{7V}{720}\\
 &\ge\frac{V(V-7q/10)}{V+72q}.                                 \tag{5}
 \end{aligned}
$$

Indeed $1/20+1/36=7/90$, and Cauchy–Schwarz gives $\sum w_v\ge V^2/(V+8\sum d_v)\ge V^2/(V+72q)$.

On each side choose a remaining position of smallest original $d_v$, keep it as a switch and remove it and every neighbor sharing a queried row. At most $1+8d_v$ positions are removed, each of weight at most $w_v$. Hence each step removes weight at most one. This produces at least the ceiling in (4) independent switches on each side. Trim both sets to that common size $M$.

Every queried row sees at most one switch. Every queried bit therefore remains at its baseline value on **both entire cubes**, including their origins. Whenever at least $k$ switches are on, the identity count is $a$ and two frequent letters generate $G$. On all such words the target is constant on each side and the two constants differ.

### 3.2 The residual degree

Both cubes use the same preprocessing transcript. If $M<k$, (4) is immediate. Otherwise the transcript occurs on eligible inputs and selects one actual trace. Evaluate its expressions at the two origins as well. The full public vectors there are equal, so one of the two evaluations disagrees with that side's target constant.

On either cube each raw row has Boolean degree at most nine in the switches. By [Parity repair, equation (4)](parity-repair.md), $p$ produced products and a free quadratic readout have degree at most $9(p+2)$. Briefly, if the current linear span is $W$ and $w$ is a product of two elements of $W$, idempotence gives $(W+\langle w\rangle)^j\subseteq W^{j+1}$ for $j\ge1$. Apply this backwards to the output. The preprocessing values are constants on these cubes.

On the disagreeing side subtract the target constant in $\mathbb F_2$. The resulting function is nonzero at the origin and vanishes at all weights at least $k$. Take a maximum-weight point of its support and fix its $t\le k-1$ ones. On the other $M-t$ switches the restricted function is exactly the indicator of zero. It has degree $M-t\ge M-k+1$, proving (4).

For $q\le n$, use $V\ge0.98n$, $V+72q\le73n$ and $k-1<n/54000$. Then

$$
 p+2\ \ge\ \frac{n}{9}\left(\frac{0.98\cdot0.28}{73}
                               -\frac{1}{54000}\right)>\frac{n}{2500}.
$$

## 4. Where the argument stops

The binary gate count in (3) uses a fact about the **set of inputs** reaching the output. On typical hosts [Parity repair, §6](parity-repair.md) gives a set of $O(n)$ complete rows determining the eligible word. Replacing each such row by its 59 indicators gives a separating set of $O(n)$ bits with an unrestricted decoder. Thus a bound on the number of visible bits alone cannot exclude every linear-size circuit, much less size $n^2$. A stronger argument must charge for the decoding computation.

On an identifiable host the language asking for an eligible completion with the pivot equal to $e$ belongs to NP. Hardwiring each host into polynomial-size circuits for that language would solve the promised bit. Exclusion at every polynomial exponent on infinitely many sizes would therefore imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$. The converse from $\mathrm P\ne\mathrm{NP}$ to that circuit exclusion is not known. Neither separation follows from the present bounds.

### Reproduction

Run `python3 -B checks/check_indicator_support.py` from this directory. The [checks](checks/check_indicator_support.py) use the permutation operations in [check_parity_repair.py](checks/check_parity_repair.py). They enumerate the generating partners, exercise all nine positions of a final change with 47 labels, test an earlier position incident to 423 indicators, check two eligible words on overlapping queries up to $n=108060$, and construct frozen switch sets on three systems. They also check the support-degree inequality on all 65,808 nonzero truth tables with one through four switches. The asymptotic statements rest on the arguments above.
