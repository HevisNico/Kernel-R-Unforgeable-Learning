# How many public products must change?

[Main question](README.md) · [Typical edit distance](random.md) · [Finite edit search](edits.py) · [Noncommutative check](rooms.py)

The [earlier planted control](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e5127356101dd877b2b82a9fe67f4163e2673268/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/increments/Kernel-R-increment-30-high-stretch-immunity-and-easy-core-control.md) uses a sequence of overlapping windows. Here we start with a given host, keep its length fixed and measure the distance to the same sufficient property of local propagation.

## An exact distance

Let $H$ have $v$ distinct unordered supports of size $\kappa$ on $u$ indices, each read in a specified order. Say that a set of indices spans if repeatedly adjoining the one missing index of a support reaches all $u$ indices. Write $\sigma(H)$ for minimum spanning set size. Fix $\kappa-1\le r\le u$, with $v\ge u-r$. One edit replaces a product at a given position by another ordered product, retaining distinct supports. Let $d_r(H)$ be the minimum edit distance to a host spanned by at most $r$ indices.

$$
\boxed{d_r(H)=(\sigma(H)-r)_+.}
$$

**Lower bound.** Take a successful propagation after $d$ edits. Give the original host the initial indices and each index first reached through a changed row. There are at most $r+d$ such indices, since a row can introduce only one index. Replay the remaining steps in order.

**Upper bound.** Let $S$ be a smallest spanning set, of size $s>r$. Protect the $u-s$ rows used in a propagation from $S$. Pick $r$ indices from $S$ and fix a subset $B$ of $\kappa-1$ of those. For each of the $s-r$ others, say $i$, insert the support $B\cup\{i\}$ in an unprotected position. These supports are distinct and none was present. Otherwise $S$ without $i$ would already span. There are enough unprotected positions since $v-(u-s)\ge s-r$. The new rows restore the missing indices, then the protected sequence finishes. For $s\le r$ zero edits suffice.

This identity concerns a specific rule for recovering letters. It cannot lower-bound unrestricted circuit size on its own.

## Ordinary deterministic size on the changed host

Take the [calibrated parameters](README.md) and $r=\kappa-1$. Given a spanning set of that size, hardwire a propagation order. Try all $|G|^r$ initial assignments, a constant for fixed $a$. In a row $LxR=y$ with one unknown, the missing value is $L^{-1}yR^{-1}$. Each trial determines one candidate in $O_\kappa(u)$ gates. A legal word has its true history among the candidates.

Use $B=\lceil\log_2(v+2)\rceil$ and $T=\lceil v/B^3\rceil$. Take the fixed sample of $O_G(uB^3)$ positions from the [one-pass argument](../calibration.md#a-cheap-gap-test), so two image words agreeing on it differ in fewer than $T$ positions. Check the sample on each candidate. Reject if none pass. Select the first passing candidate before making **one** full comparison. This stage costs $O_{G,\kappa}(|G|^r u B^3)=o(v)$ deterministic gates. It also works without edits whenever the actual spanning set size $r$ satisfies $|G|^r u B^3=o(v)$.

For clarity, omit $s$ rows by freeing letters as in the [simple-host comparison](../calibration.md#saving-more-on-simple-hosts). Write $\alpha=1-1/|G|$. Stop just before $\alpha s$ would exceed $D-BT$. This retains $R=\theta v+o(v)$ rows. Split them into blocks of length at most $B$. Reject if at least $T$ blocks have a mismatch.

* On a legal input the selected candidate has fewer than $T$ mismatches, so it passes.
* On a far input every candidate has at least $BT$ mismatches on retained rows. Otherwise resampling all freed letters would give expected total distance less than $D$, which contradicts farness.

Precompute products of up to $a-1$ letters on the selected history in $o(v)$ gates. Two products and one comparison per retained row produce all mismatch bits. Combining within blocks takes at most $R$ gates and counting the block flags costs $o(v)$. The total deterministic cost is at most $4\theta v+o(v)$. The final block stage has $R-o(v)$ or more gates and can be **described** on the promise just by testing whether the total mismatch count is below $T$. That symmetric test may behave differently between the promises.

Consequently, by the [simultaneous description bound](cuts.md), for a typical original host an edited example exists on which the minimum cost among implementations with $\theta v+o(v)$ cheaply describable aggregation gates lies between $(4-3/a)\theta v-o(v)$ and $4\theta v+o(v)$. The lower bound for general circuits without this qualification remains $(3-3/a)\theta v-o(v)$.

## What an edit can and cannot transfer

The original and edited images have Hausdorff distance at most the number $d$ of edits. Evaluate both maps on the same history to see this. A legal input can move into the intermediate region of the promise. Acceptance there is unconstrained. In particular feeding the old public word to the edited circuit is unjustified.

There is a useful exact test of the missing step. Fix a deterministic answer function on the edited host at threshold $D-d>0$. On an input to the original host, let the $d$ edited public letters vary freely, leaving all other positions fixed. The OR of the answers is a valid original completion. On a legal input at least one choice agrees with the edited image. On a far input every choice is at distance at least $D-d$ from the edited image, since the unchanged coordinates alone have that many mismatches against every history. This does not give a linear deterministic circuit for the OR.

Write $C(H)$ for minimum deterministic size at the **same** original threshold $D$ throughout an edit path. If $C(H)\ge(4\theta+\gamma)v$ with fixed $\gamma>0$, then for sufficiently large $u$ some step from $H_i$ to $H_{i+1}$ toward the easy host satisfies

$$
C(H_i)-C(H_{i+1})\ge \frac{\gamma v}{2d_{\kappa-1}(H)}.
$$

This follows by telescoping. The statement concerns one step somewhere along the path. It gives no inequality in the other direction.

## Checks

The [edit check](edits.py) computes distances independently by breadth-first search in the graph of labelled support families, then compares them to minimum seed sizes. It covers 22,289 families in five parameter settings.

The [group check](rooms.py) changes one of eight ordered triples over $S_3$ on seven letters. Before the edit no pair of indices spans. Afterwards the first two indices span. The check compares all $6^7$ histories to the candidates obtained by propagation, and tests all $6^8$ public words at threshold two with a seven-position sample. It uses no asymptotic gate estimate. There are 256,608 legal words, 489,888 extra accepts at distance one and 7,776 far rejections.
