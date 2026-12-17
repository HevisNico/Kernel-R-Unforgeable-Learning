# Prior work and scope

[Manuscript](main.pdf) · [Search log](searches.csv) · [Experiments](check.py) · 17 December 2026

## One message and a channel

The condition on page 2 is the usual zero-error list-decoding condition for the $q/(q-1)$ channel. [Chakraborty, Radhakrishnan, Raghunathan and Sasatte](https://doi.org/10.1007/11944836_14) study the transition from perfect hashing to larger lists. [Bhandari and Radhakrishnan](https://doi.org/10.1109/TIT.2021.3111455) state the $1-5\alpha$ bound for fixed $\alpha<1/5$ in the [journal abstract](https://www.researchgate.net/publication/354489335_Bounds_on_the_Zero-Error_List-Decoding_Capacity_of_the_qq_-_1_Channel). The [bibliographic record](https://dblp.org/rec/journals/tit/BhandariR22.html) identifies the 2022 journal version. The [open manuscript](https://arxiv.org/pdf/1802.08396) has the earlier $1-6\alpha$ statement in Theorem I.3. We used the open manuscript for the proof comparison.

The ideas of an ensemble of partial lists, phases, classifying columns and restricting the next pool on the exceptional columns come from that work. The proposed argument changes the invariant. For each column and each possible future set of symbols, it controls a lower tail for the number of missing symbols after adjoining that set. Conditioning on the next draws then amounts to changing the future set in the previous test. The next ensemble is smaller by an exponential factor, so its size times the previous absolute error is small. This gives the exponent $1-2\alpha$ in Theorem 1.

The finite regime in Theorem 2 requires only occupancy and a random array. It does not imply the capacity bound when the alphabet is fixed and the number of messages tends to infinity. The proposed theorem leaves the full range $\alpha\ge1/2$ open for unrestricted message counts.

## Many witnesses and nonadaptive search

[Kawachi, Rossman and Watanabe](https://www.math.toronto.edu/rossman/witness.pdf) prove quadratic lower bounds for nonadaptive randomized witness finding with Boolean monotone queries. Their Sections 2–3 supply the density argument and the approximation of predicates with negative requirements. Theorem 6 in the present manuscript permits a polynomial-size output list and an adversary returning any label other than the unique active one, when there is such a label.

The additional factor $q$ needs an answer distribution. Page 11 chooses a preferred label independent of the actual scale. Outside that label, the reply only needs to change its reference distribution on rare singleton events, at a relative entropy cost of order $1/q$. This also permits one fixed reply function per hidden set. Conditioning on the algorithm's coins does not give the oracle knowledge of those coins.

The upper bound uses [Valiant and Vazirani's isolation argument](https://ics.uci.edu/~vazirani/ValVaz.pdf) with affine filters. The prefix code keeps the decoder polynomial by capping the number of partial words. Its simultaneous guarantee comes from a union bound over complete reply strings. Generating every map in advance is essential to the batch statement. The result assumes an exclusion interface, with no free decision queries.

## Relation to Kernel R

[One collision across resets](../hidden-anchor/vote.pdf#page=2) gives the cyclic deletion rule and its adaptive use on a verifier. Its [finite field construction](../hidden-anchor/vote.pdf#page=9) also supplies a convenient field for the prefix maps. [The earlier deletion notes](../../learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/advantage/README.md) estimate distributions of answers and prune adaptively. The question here is how many answers can be used without choosing new questions in between.

[Training orders](../training-order-mixing/training-orders.pdf) use a final random translation to change the distribution of an order. [The replay hierarchy](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/c8ad385225173db587d7273b05f5be037c6e56da/papers/randomized-boolean-branching-programs/shifted-tables/hierarchy.pdf) studies hidden changes of the input coordinates when gates can be recovered. The present hidden-set model charges whole replies and leaves computations on a supplied circuit unrestricted outside the model. None of these comparisons establishes priority.
