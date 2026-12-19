# Can the modular count fit the cost of one comparison pass?

[Counting bound](README.md) · [Native gate convention in HOST-MAP](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/455f4d55dde847b79b4fb6772a563e615b99aaf7/learning-manufacture/last-gate/HOST-MAP.md#L825-L848)

**Yes, including the leading coefficient.** This is a size bound for a verifier with a modular acceptance rule. The count over its auxiliary inputs is external to the gate budget. A deterministic circuit has to produce the answer itself.

Use $v=u^a$ for fixed integer $a>2$, group-valued wires and arbitrary native gates of fan-in at most $h$. Charge one unit per gate and per auxiliary symbol. Constants, wiring and fan-out are free. The public input is already in $G^v$. A bit is encoded by two distinct letters, with a validity test on guessed bits.

| Fan-in $h$ | Maximum arity $\kappa$ | Coefficient $c$ |
| --- | --- | --- |
| 2 | $3(a-1)$ | $4$ |
| $\ge 4$ | $(h-1)(a-1)$ | $1+1/(h-1)$ |
| $\ge 5$ | $(h-2)(a-1)$ | $1$ |

For each row of this table the following bounds hold.

* **Gap.** For any host and fixed $0<\varepsilon<1$, put $D=\lceil\varepsilon v\rceil$. Some completion has a parity verifier of size at most $c(1-\varepsilon)v+o(v)$.
* **Gap with distinct supports.** For nonempty products on distinct indices with distinct unordered supports, this improves to $c\theta v+o(v)$, where $\theta=\max(0,1-\varepsilon/(1-1/|G|))$.
* **Exact.** For any host with a separating sample of size $t=o(v/u)$, the exact predicate has a verifier modulo any fixed prime of size at most $cv+o(v)$.

## One full check suffices

Use the [weighted sums](README.md#how-to-read-the-answer-without-selecting-a-history). For $t=o(v/u)$ the preliminary residue checks, their composition, selection of the first nonzero residue and evaluation of the weights on the final history together cost $O_{G,p,\kappa}(ut+u^2)=o(v)$. The private checks enforce the preliminary guesses modulo $p$. There is no need to guess the **last** residue.

In the exact case multiply the final weight by the reciprocal of the selected nonzero residue, assigning zero weight if none exists. The final count is then one on every image word and zero everywhere else, modulo $p$. In the gap case take $p=2$. An odd selected sum suffices and even on an intermediate input the count gives a bit. This avoids applying an extra nonzero test to a count that includes the full pass.

## A cheap gap test

Let $B=\lceil\log_2(v+2)\rceil$ and $T=\lceil v/B^3\rceil$. Take the preliminary sample on the **whole** host at distance threshold $T$. It has size $O_G(uB^3)=o(v/u)$ since $a>2$. On an image input every history passing the sample has fewer than $T$ mismatches.

For sufficiently large $v$, omit any $D-BT$ positions from the final comparison. Divide the remaining $R=v-D+BT$ positions into blocks of length at most $B$, taking full blocks except possibly the last. Mark a block if any comparison in it fails. Require fewer than $T$ marks.

* On an image input every history in the sampled fiber passes.
* On a far input every history disagrees in at least $BT$ retained positions. At least $T$ blocks are marked.

The preliminary sample may still read omitted positions. There are $O(v/B)=o(v)$ block flags. A binary tree of additions counts them in linear size in the number of flags, so this part costs $o(v)$. The gap proof needs no distance guarantee for pairs of close image words beyond the one supplied by the sample.

### Saving more on simple hosts

Put $\alpha=1-1/|G|$. When $\varepsilon\ge\alpha$ constant one suffices by the [variance argument](rate.md#upper-bound-by-freeing-letters). Otherwise use the deletion rule from that argument, stopping just before the number $s$ of omitted positions would violate $\alpha s\le D-BT$. Its step size is $o(v)$, so now $R=v-s=\theta v+o(v)$.

On a far input fix the letters used by a candidate history at the retained positions. Let $d$ be the number of mismatches there. Resampling the removed letters leaves those comparisons unchanged. Every extension must have distance at least $D$, so the mean $d+\alpha s$ is at least $D$. This forces $d\ge BT$, just as before. The resampling is only a proof about a far input. The verifier never performs it, and those hypothetical extensions need not pass the preliminary sample.

## Gate accounting

Precompute all ordered products of lengths through $a-1$ on the final guessed history for $O_{G,a}(u^{a-1})=o(v)$ gates. Split each retained product into chunks of length at most $a-1$. Use $R=v$ and require all blocks to pass in the exact case.

1. With fan-in two, combine up to three chunk values by two gates, compare in one gate and combine the flags in each block using at most one further gate per position.
2. With at most $h-1$ chunks, one gate per position compares the product to the proposed symbol. Combining flags within blocks takes at most $R/(h-1)+O(v/B)$ gates.
3. With at most $h-2$ chunks, one gate per position takes the chunks, the public symbol and the running block flag and updates the flag.

In each case this costs at most $cR+o(v)$, giving the stated bounds. In particular the linear tensor bound alone would not have justified the stated constants in the native model.

The comparison argument is independent of the source of the final history. If a deterministic circuit of size $o(v)$ can supply one history passing the sample or correctly report failure, the same gap coefficients hold for that circuit followed by the block check. The modular calculation above gives no such deterministic supplier.

## A smaller sufficient target for M2

Fix a simple host family as above and $0<\varepsilon<\alpha$. If for some $\gamma>0$ every deterministic completion needs at least $(c\theta+\gamma)v$ native gates along a subsequence, producing a sample history or reporting failure costs at least $(\gamma-o(1))v$ there. This follows by appending the comparison circuit to any such supplier.

In the [extension formulation of M2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/455f4d55dde847b79b4fb6772a563e615b99aaf7/learning-manufacture/last-gate/HOST-MAP.md#L758-L777), the sample and pins have encoded length $\ell=O_{G,\kappa}(u\log^4 v)$. The repository's prefix search uses $O_G(u)$ extension calls. Thus a deterministic size bound $S(\ell)$ for extension must satisfy $u S(\ell)=\Omega(v)$ on these lengths. The encoding and pin updates cost at most $O_{G,\kappa}(u^2\log^4 v)=o(v)$, and binary gates can be implemented on two designated native symbols. If the gate target holds for arbitrarily large fixed integers $a$, no single polynomial bound for extension survives. This is a sufficient target only.

## What remains between the bounds?

For example, with $G=A_5$, $\varepsilon=1/10$ and $\kappa=3(a-1)$, the factor $\theta$ is $53/59$. The [typical lower bound](rate.md#passing-to-ordinary-circuits) for binary native gates has coefficient $(3-3/a)\cdot 53/59$. The parity verifier has coefficient at most $4\cdot 53/59$. The difference persists as $a$ increases.

[Can the final computation supply the missing charge?](deterministic/cuts.md) The answer depends on how many gates can be removed while keeping a short description of a valid answer. The [edit experiment](deterministic/edits.md) tests that condition against ordinary deterministic circuits.

One can also compare the coefficients for a larger fixed arity. Take $\kappa=K(a-1)$ with fixed integer $K\ge 3$. For binary gates, using $K-1$ products, a comparison and a running flag gives an upper coefficient $(K+1)\theta$ for parity. The typical lower coefficient is $K(1-1/a)\theta$ even for parity. For $\theta>0$ the ratio tends to one as $a,K$ increase after the limit in $u$. This comparison does not give a deterministic upper bound.
