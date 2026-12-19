# Arbitrary gates, arbitrary sets of histories

[Summary](README.md) · [Counting lemma](count.md) · [Finite checks](wires.py)

Let $C$ be any deterministic circuit of native binary gates with one designated answer. The gates have arbitrary truth tables on $G$, with free fan-out. Assume $C$ rejects all far words. Take **any** nonempty set $S$ of histories accepted through $F_H$. In the main application $C$ is correct on the whole promise. We allow all choices of $C$ and $S$ after seeing $H$.

## What must actually be computed together?

For every wire $i$, including an input, let $A_i$ be its range on $F_H(S)$. Call a gate with inputs $i,j$, table $f$ and output $h$ a test if

$$
f(A_i\times A_j)\not\subseteq A_h.
$$

This checks the full Cartesian product, including pairs that never occur together. Mark every test and all its ancestors. Among the marked gates count those for which $f$ on $A_i\times A_j$ depends on both arguments. Write $M(C,S)$ for this number. Use the same Cartesian test even when the two incoming wires coincide. Count each gate at most once regardless of sharing.

**Deterministic restriction.** The following predicate has a description of at most $M\log_2 v+O(v)$ bits when $M=M(C,S)=O(v)$.

$$
B(y)=1\quad\Longleftrightarrow\quad
\text{every wire of } C(y) \text{ belongs to its range on } F_H(S).
$$

It accepts $F_H(S)$ and rejects every far word. It may lose other legal words.

1. Check the public ranges and the ranges of all marked gates. All ancestors needed to evaluate them are marked or public. Every unmarked gate sends the product of its input ranges into its output range. Induct in topological order to obtain all omitted checks. The answer range contains only accepting values.
2. On these ranges a marked gate depending on at most one argument is a constant or a unary table. Represent its value by a unary table on a previous paid signal, an input, or a constant. Compose tables along chains, including at a fork. A unary range check becomes an allowed subset of the base signal. Intersect all these subsets on that signal. A failed constant check gives the empty predicate.
3. At a paid gate absorb the unary maps on its two incoming wires into its table. Complete entries outside the allowed domain arbitrarily. This is safe because every range constraint, including those for skipped gates, is either enforced or implied by the earlier ones. In particular guessing a constant for a previously computed wire does not remove the check on its producer.
4. There are now at most $M$ binary gates and one allowed subset per input and gate. Merge duplicates with identical tables and ordered predecessors, intersecting their restrictions. The canonical circuit count from the [previous cut argument](../cuts.md#the-simultaneous-bound) costs $M\log_2 v+O(v)$ bits and the subsets cost $O(v)$ bits. The decoder tests them all. The cost here is description length. Their conjunction need not have zero gate cost in an actual circuit.

No information specifying $S$, the original wiring or the omitted gates is supplied separately. This is essential when $S$ was selected after inspecting the circuit.

## Size and probability

Put $K=k/a$ and $r=(1-M/(Kv))_+$. The [counting lemma](count.md) implies, simultaneously for all these circuits and sets on a typical host,

$$
\log_2\frac{q^u}{|S|}\ \ge\ \left(\frac{J_\varepsilon(r)}{k}-o(1)\right)u.
$$

For $M>Kv$ the claim is automatic. In particular for $|S|/q^u=2^{-o(u)}$,

$$
M(C,S)\ge \bigl(K(1-\varepsilon/\alpha)-o(1)\bigr)v.
$$

This bounds the number of genuinely binary gates still needed inside the marked subgraph, even if the original circuit is much larger. A gate can have a nonconstant output on the image and still be outside this subgraph.

## A requirement on every choice of wires

Suppose $C$ is correct and has $s$ gates. Select a set $W$ of wire values anywhere, including intermediate signals. Let $t$ count distinct gates having at least one selected operand. For a fixed value $w$, use the histories on which $W=w$ as $S$. On this set each of those $t$ gates has a singleton operand range. Thus $M(C,S)\le s-t$. For a uniform hidden history $Z$,

$$
H_\infty(W(F_H(Z))) \ \ge\
\left[\frac1k J_\varepsilon\!\left(\left(1-\frac{s-t}{Kv}\right)_+\right)-o(1)\right]u,
$$

where $H_\infty(X)=-\log_2\max_x\Pr[X=x]$. Empty events need no treatment. No assumption about a final comparison or the order of the gates appears in this statement.

For $s\le(4\theta+o(1))v$ at the [calibrated parameters](README.md), take **any** $v$ distinct gates and choose **either** operand of each. The vector of chosen values has min-entropy at least $(c_a-o(1))u$ for $a\ge27$. Repeated values are permitted. Three consequences follow.

* **Paths.** Any separator between the public inputs and the chosen operands must have at least $(c_a/\log_2 q-o(1))u$ vertices. Their values determine the vector, which can therefore take at most $q^{|\mathrm{separator}|}$ values. Equivalently by the vertex form of Menger's theorem, that many vertex-disjoint paths must exist. Include source and target vertices in the unit capacities, allow length-zero paths, and identify repeated occurrences of a wire.
* **Adaptive readings.** A procedure may choose the next wire based on previously read values, with its strategy fixed given the host and circuit. Every transcript fixing operands of at least $v$ distinct gates has probability at most $2^{-(c_a-o(1))u}$. At most $q^d$ terminal transcripts can occur through depth $d$. Thus the chance of finishing this task within $d$ reads is at most $q^d2^{-(c_a-o(1))u}$. This covers schedules that vary between histories.
* **Many descriptions.** Even if a different sound restriction is used for each part of the image, at least $2^{(c_a-o(1))u}$ parts are needed to cover it when each leaves at most $(4\theta-1+o(1))v$ paid gates. Overlapping parts are allowed. The same assertion holds for any descriptions with this budget in the counting lemma.

## Two controls

**Why checking the ranges matters.** A gate comparing two bits for equality always returns one on the diagonal. Replacing it by a constant merely because this was seen on the chosen histories would accept unequal bits. The Cartesian test marks this gate and forces its value to be checked.

**Why even this restriction can miss a simplification.** Compare $(a,b,a,b)$ to four public bits. Each comparator emits a validity flag and a copy of the expected bit. Combine pairs by AND on the flags and XOR on the copies. Each combined mask takes both values. If the root tests only the two flags, all three combining gates disappear under the range argument. If it also demands agreement of the two combined masks, all seven gates remain. The two masks are always equal, even on invalid words. Both circuits compute the same function on every input. This adapts the [earlier masked example](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/23039d6be1b3834d89cfc2dc1559c44bc502f1bd/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/04-completion-and-four-gate-threshold.md#5-why-correctness-alone-does-not-force-the-region-hypothesis). The local rule gives a sufficient simplification. It does not minimize over equivalent circuits.
