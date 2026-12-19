# Can we charge the gates that combine the tests?

[Main question](README.md) · [Cover bound](../rate.md) · [Earlier completion model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e5127356101dd877b2b82a9fe67f4163e2673268/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/04-completion-and-four-gate-threshold.md)

The earlier four-gate argument counts the cost of predicting individual coordinates and the cost of a separate comparator. Here no gate needs to predict a coordinate. We count the information still needed when part of an arbitrary deterministic circuit is removed.

## What is supplied to the decoder?

Fix a decoder for each size **before** drawing the host. Its running time is unrestricted. It receives the following data.

1. A canonically numbered acyclic circuit with $j$ binary native gates, the $v$ named public inputs and up to $O(v)$ additional named ports. It can inspect the whole description. No outputs need to be named.
2. A string of $b$ bits.
3. The public input to decide.

Together the first two items specify a single answer function. For example, the decoder may test all assignments to the additional ports and accept if one passes its checks. The host is unavailable except through the two items. Canonical numbering merges duplicate gates with identical tables and ordered predecessors, then orders by depth, table and predecessor numbers. Any use of multiplicities or names lost by merging must be specified in the extra bits.

Take any $s=O(v)$ gate circuit. Delete $t$ gates and expose any missing predecessors as ports. The surviving circuit has $j\le s-t$ gates. A description succeeds if some string lets the decoder decide correctly on the promise. It need not reconstruct the deleted gates, reproduce intermediate values or agree on intermediate distances. Ordinary suffix removal needs no ports. For scattered deletions one may supply the erased values at the ports and check their consistency, provided the checks really do fit in the stated description.

## The simultaneous bound

Use the parameters of the [main question](README.md), and put $\lambda=(3-3/a)\theta$. With probability tending to one over the uniform host, every successful description satisfies

$$
j + b/\log_2 v \ \ge\ (\lambda-o(1))v.
$$

This holds simultaneously for **all** choices of deleted gates. It also holds simultaneously for all simple hosts obtained by changing at most $e=o(v)$ rows of the draw, for any fixed such budget sequence.

**Proof.** There are at most $2^{j\log_2 v+O(v)}$ possibilities for the supplied circuit. In a labelled description each gate has an ordered pair of predecessors from $O(v)$ wires and a choice from a fixed finite set of tables. After merging duplicates every automorphism fixing the named inputs is trivial by induction on depth. Divide by $j!$ and use $j\log(v/j)=O(v)$. The number of additional ports can be recorded in $O(\log v)$ bits. The extra string multiplies the count by at most $2^{b+1}$. Naming deleted gates or choosing their locations requires no extra union bound, since the decoder only sees the supplied data.

By the [per-function estimate](../rate.md#lower-bound-from-a-shared-answer), any one answer function covers at most a fraction $2^{-(\lambda-o(1))v\log_2 v}$ of the hosts. For clarity, for every fixed slack we can choose a list radius below $1-1/|G|$ sufficiently close to it, then take $u$ large. Each host has at most

$$
\sum_{i=0}^e {v\choose i}u^{\kappa i}=2^{o(v\log v)}
$$

neighbors in the edit budget. Multiplying by this factor still leaves an exponentially small fraction below any fixed positive slack. Sum over $j=O(v)$ and $b=O(v\log v)$, since larger strings make the bound automatic. This proves the claim. It also permits a family of $2^{o(v\log v)}$ decoders fixed in advance.

## Tests that can be described cheaply

Suppose a final computation takes $L=O(v)$ bits extracted by arbitrary unary maps from public or earlier gate values, and uses a symmetric Boolean rule. It suffices that such a rule gives **some** correct completion using the earlier values. The physical computation can be different.

For each remaining wire and each of the finitely many unary bit maps record how often that flag occurs. There are $O(v)$ counters of total $O(v)$, hence $2^{O(v)}$ possibilities by stars and bars. The table for the sum takes $L+1$ bits. This costs $b=O(v)$ even if a flag was used many times. A fixed number of separate counts followed by an $O(v)$-bit rule works as well. A threshold, an AND or an XOR over the flags is enough for the basic case. The upstream gates may be shared arbitrarily.

If $L$ distinct incoming wires reach a single output through the final computation, its binary cone has at least $L-1$ gates. Indeed a connected cone with $t$ gates has at most $2t$ edges and at least $t+L-1$ edges. Count distinct incoming wires for this step, even if the table uses multiplicities. More generally one can simply use the actual number $t$ of dispensable gates. Consequently

$$
s\ge \lambda v+t-b/\log_2 v-o(v).
$$

For $t\ge v-o(v)$ with a cheap rule the coefficient is $1+\lambda$. It exceeds $4\theta$ exactly when $a>3\theta/(1-\theta)=26.5$. At the other end, $t=\theta v+o(v)$ gives only $(4-3/a)\theta$.

## An unrestricted consequence and a failed step

Suppose $s\le(4\theta+o(1))v$. There are at least $v$ gates by the simultaneous estimate for a decoder that reads the ordinary output. Cut off the last $v$ gates in **any** topological order. For any decoder fixed as above, even given the full earlier circuit, the string must have length at least

$$
\bigl(1-\theta-3\theta/a-o(1)\bigr)v\log_2 v.
$$

A tempting deduction would give every deterministic circuit a cheap symmetric replacement for this suffix. The [edited hosts](edits.md) refute it for $a\ge27$. With high probability the lower bound still holds for them. Yet they have a deterministic circuit at the target. Its last $v$ gates necessarily include work outside the cheap aggregation. The bound measures description length. It gives no claim that these bits encode the difficulty of selecting a history.

## Finite control

On the six binary pair products for four indices, give a decoder the sum of unary flags on the six inputs and optionally one binary gate. Each available wire contributes at most one bit after a unary map. Allow an arbitrary final table on the sum. There are $3^6\binom62 16=174{,}960$ layouts with a gate, since constant shifts in the sum do not matter. Keeping exactly the sum classes that meet the image minimizes false positives.

For exact membership the optimum still has 24 false positives without the gate and 12 with it. For distance threshold two the optimum has no forced errors even without a gate. For instance the parity of the three letters of a triangle suffices on this promise. The [check](check.py) exhausts all layouts. It also tests an interleaved deletion where a missing middle gate is recovered from a count.
