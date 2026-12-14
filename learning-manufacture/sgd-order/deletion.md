# How much order must survive a deletion?

[Overview](README.md) · [Neural theorem](real-histories.md) · [Digits experiment](digits.md)

## Two levels of order

SGD with exact mean reduction sees a sequence of batches. Different orders **within** a batch give identical gradients at every step. An operation that removes a row and closes the gap can turn those invisible choices into different **sequences** of batches. For the networks and generic initializations of the theorem, every difference in the resulting normalized batch sequences changes one fixed exact probability.

This gives an exact memory result for a particular replay policy. Fix a known catalogue, initialization, batch width $B$, a prescribed schedule of positive real learning rates and an epoch schedule. Each epoch uses each identifier once. The original ordered list of sets in each epoch is public. The order inside each original group is hidden and may vary independently between epochs and groups. There is no available shuffle seed, old output from a previous deletion or other information about that hidden order.

Remove the requested IDs in every epoch, preserve the relative order of survivors, and form fresh batches of width $B$ separately in each epoch, allowing a shorter last batch. Retrain from the common initialization. For a fixed request the rates and epoch lengths are known and independent of the hidden choices. The possible normalized histories form a finite family for each request, so the [one-initialization result](restarts.md) applies. The **profile** maps every allowed set of additional removals to its current or subsequent answer. Include the empty set to require reproduction of the current answer. The answer can be the sequence of batch sets or, by the theorem, just one exact class probability at a fixed probe.

## Exact count after arbitrary removals

Consider one epoch. In original group $j$ let $N_j\le B$ be the number of survivors, $s_j$ the number of survivors in earlier groups, and $b$ the number of additional removals allowed. The sets of surviving identifiers per original group are public. Keep the **set** of the first $r$ survivors in group $j$ for exactly the interior ranks $1\le r<N_j$ satisfying

$$
x=s_j+r\ge B,\qquad x\bmod B\le b .
$$

These ranks cut the surviving word into segments. Sort IDs inside each segment to obtain a canonical representative. The number of distinct profiles and optimal worst-case fixed-length storage in bits are

$$
P=\prod_j\frac{N_j!}{\prod_{c\text{ segment of }j}|c|!},
\qquad \lceil\log_2 P\rceil .
$$

**Sufficiency.** If the left side of a future batch boundary ends at current position $x$, then $x-d$ is a positive multiple of $B$ for some $d\le b$ earlier deletions. An interior cut there is retained. Ends of original groups are already known. Equivalently, all possible future prefixes ending at whole batch boundaries can be obtained by filtering the retained prefix sets and group ends by the requested IDs. Their cardinalities tell which filtered prefixes to use.

**Necessity.** Concatenate the public groups sorted internally by ID. Request removals one by one in that public list up to $\min(b,B-1,\sum_j N_j)$. For every retained cut, put $d=x\bmod B$. Since $x-d\ge B>r$, the first $d$ removals are in earlier groups. The intersection of group $j$ with the first $(x-d)/B$ whole reformed batches is the desired prefix set. The current answer suffices for $d=0$. Thus this single chain distinguishes all the retained segmentations. The prefix differences are exactly the segments, giving the multinomial count. For the scalar version we use only injectivity of the answers, without assuming efficient inversion.

**Updating the memory.** A new interior cut at $x'$ with budget $b-1$ comes from $x'$ or $x'+1$ before the latest deletion. Both satisfy the old criterion whenever interior. Thus a surviving old segment never needs to be split. Decode any representative, remove the named ID and recut. This defines a deterministic transition independent of the representative. Ranking the possible segmentations gives the storage bound without charging for working memory.

**Multiple epochs.** Multiply the counts for all epochs **before** rounding the logarithm. If two joint profiles differ in some epoch, one legal set of removed IDs witnesses the difference there. Use that same set in every epoch. The boundaries between epochs are known for this request, hence no other epoch can cancel the difference. Independence of the allowed internal orders gives the product. The separating chain in the previous paragraph can depend on the epoch.

For $E$ epochs, $m$ initially full groups in each epoch, and $h=\min(b,B-1)$, the initial joint count simplifies to

$$
P_{\mathrm{all}}=\left(\frac{B!}{(B-h)!}\right)^{E(m-1)} .
$$

For one epoch of 192 groups of eight and two allowed removals, the costs are 1,110, 1,110 and 919 bits when both IDs come from the first group. With both IDs from the last group the costs are 1,110, 573 and 0 bits. After two early removals only the set of the first two members of each remaining full group matters, explaining the factor $\binom82$ per group at the last step.

## What this costs in information

For independent uniform internal permutations and a fixed removal path independent of them, surviving words are uniform, and every current profile has equal probability. The optimal rank carries $\log_2 P$ bits of information. If only the original batch sets and model are available, even the entire original trajectory gives zero information about the internal permutations under exact mean reduction. The probability of guessing the entire uniform profile from that view is at most $1/P$.

If the policy keeps survivors in their original batches and omits empty batches, every request gives a single history from the public sets alone. The extra order cost is zero. This policy changes the counterfactual being computed. For example, an early removal followed by a full next group normally changes which records train together under compaction.

The count excludes the records, catalogue, public schedule, authentication, and any stored model. It concerns reproducing the exact specified counterfactual for every request. It does not apply unchanged when a seed restricts the orders, when the optimizer uses extra randomness, when approximate answers suffice, or when one requires only a distributional match to retraining. A commitment to the original batch **sets** still leaves the entire profile ambiguous. To certify actual-order replay, independent evidence of the missing order information must be available.
