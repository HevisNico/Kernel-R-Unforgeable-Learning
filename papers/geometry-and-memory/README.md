# When does geometry determine memory?

Kernel R · 29 December 2026 · Revision 2 · Draft for independent review

[Manuscript with proofs](paper.pdf) · [LaTeX](paper.tex) · [Priority review](priority.pdf) · [Source comparisons](priority.md) · [Test driver](check.py)

## Start with the synthesis

[When can one network certify a memory law for all networks?](bridge.pdf) · [LaTeX](bridge.tex) · [Prior work and review questions](priority.md#certification-from-one-network)

Can a single graph test an exact law on all bounded-degree families? Pages 2–10 give the proposed answer for independent renewal with a common nonconstant balanced reporting channel. The reader receives the exact law of three consecutive frames after a fixed scramble of all positions and separate permutations of the letters.

- A graph requiring at least four colours suffices. Total correlation in the recovered middle frame must equal the cycle rank times log₂ κ. The one-edge quantity κ is observable without knowing the state count.
- On every three-colourable graph a pair of four-state channels can give the same entire observation law. Only one obeys the proposed universal law. The orientation and letter naming assumptions matter.
- Passing certifies an exact robust logarithmic gain θ log₂ κ for every family. The calibrated channel may ignore some distinctions between hidden states. Full-state calibration requires the additional comparison κ = q for known q.
- Pages 11–13 separately identify the **lower envelope** θ log₂ r under adjoint symmetry using the same three-frame protocol. This does not generally equal the value of the observed family.

The proof of the operational statement invokes the recovery argument in the parent and the envelope in the cycle paper. The passive equivalence and chromatic obstruction can be reviewed independently. The six PDFs include the five research texts and the parent priority review.

## Three companion papers

[Can a network survive the loss of its clock?](clock.pdf) · [Reading guide](clock.md) · [Source comparisons](priority.md#pooled-totals-and-chronology)

The second and fourth moments of pooled totals recover the unlabelled graph under a separation condition on site retentions. Two further experiments distinguish synchronization of scrambled positions from the statistical cost of ordering shuffled frames. A common rate can hide the entire expanding fraction at every fixed moment order.

[Can a network be read from its changes alone?](movie.pdf) · [Reading guide](movie.md) · [Source comparisons](priority.md#temporal-reconstruction)

When the sites and their connections are hidden, the exact law of three consecutive frames determines which columns share a site under a common independent refresh model. Four suffice if sites refresh at different rates. A separate path statistic counts what the channel transmits without error under additional conditions. An infinite recording can fail to determine that count even when the wiring is fully identifiable.

[What can cycles tell us about memory?](cycles.pdf) · [Reading guide](cycles.md) · [Source comparisons](priority.md#companion-paper)

Cycle laws identify the finest partition transported by a balanced channel. Its size r fixes the least logarithmic gain at expanding fraction t, across graph families in the robust reading experiment. This is the benchmark used in the temporal paper.

## Three observations, one question

Imagine a graph on which each edge reports something about its two endpoint states. Which reporting rules make robust recovery depend exactly on the expanding fraction θ on **every** bounded-degree graph family?

Theorem 1 gives a calibration experiment. Sample three independent states from the same full-support prior on q states. Use one common finite channel, with fresh independent randomness given the states. Let A, B and C denote the honest reports on the ordered edges 12, 23 and 13.

- C is independent of A and independent of B.
- Together A and B provide at least log₂(q) bits about C.

These conditions force equality, independence of A and B, a uniform prior and finite-group differences with possible random refinements of the letters. After the test passes, the support of the triple law identifies the group table up to isomorphism. The graph used for recovery can be triangle-free.

## What the value measures

An adversary sees all states and reports, then replaces up to δn reports on a graph with n vertices. Only afterwards does each state independently become visible with probability β. The score is mean accuracy above prior-mode accuracy divided by the maximum possible improvement.

At a fixed degree cap D ≥ 3, take the supremum of the optimal worst expected score over the graphs in a family, then send β to zero and finally δ to zero. The proposed equivalence requires the resulting value to equal θ across all families. Changing who sees the revealed locations, or the order of the limits, changes the problem.

## Guide to revision 2

| Pages | Result |
| --- | --- |
| 2–8 | Theorem 1. Necessity, the two prediction tests, group classification and the observable criterion. Sufficiency ends on page 18. |
| 9–18 | Theorem 2. A cut attack, learning from sparse pins and a local rule with polynomial communication radius. The bound allows large messages and computation. |
| 18–19 | Theorem 3. Agreement of recall indicators under local convergence, centring and graph-only choices. |
| 19–21 | Theorem 4. A weighted formula for letters that are partial matchings, the zero-expansion case for any channel and the exact loss from hiding a component. |
| 22–25 | Theorem 5. A sharp fourth-root channel bound independent of the number of letters. An arbitrarily weak extra clue can change the limiting path value from zero to one. |
| 26–28 | Theorem 6. With q, a prior floor and the report alphabet fixed, order ε⁻⁴ independent honest triangles suffice to test for separation ε at fixed risk. This exponent is necessary in general. Even adaptive finite experiments cannot estimate the path value uniformly. |
| 29–32 | Finite checks, examples, comparison with prior work and scope. |

The construction balances recall probability against the expected number of sites that adopt each vertex as an origin of a new reference. This counts sites. A reference shared by many sites may contain a single random symbol. The results assume a specified reading rule and observation interface. They establish no spontaneous physical implementation.

## Reproduction

Use Python 3.12 with assertions enabled and the versions in [requirements.txt](requirements.txt).

    python3 -m pip install -r requirements.txt
    python3 -B check.py

The driver limits numerical libraries to one thread and compares twenty-seven outputs with their text fixtures. Last digits may vary across platforms. The scripts need no network access.

| Script | What it exercises |
| --- | --- |
| [channels.py](channels.py) | Posterior maxima and the group classification on 39,528 deterministic table/prior pairs, plus stochastic controls. |
| [reports.py](reports.py) | Integer tests on report triples and reconstruction of all 36 ordered products of the noncommutative group S₃. |
| [learn.py](learn.py) | Learning and reading on 384 vertices with 20 corrupted reports under six renamings. |
| [owners.py](owners.py) | Coupled clocks and balance on seven finite graphs. |
| [envelope.py](envelope.py) | 5,460 exact posterior comparisons and a pentagon that requires the radius correction. |
| [radius.py](radius.py) | 48 diagonal updates on each of eight graphs, the matrix bounds and symmetric normalization. |
| [sharp.py](sharp.py) | A weak extra sign, majority recovery and independent erasures. |
| [samples.py](samples.py) | Exact product divergences, binomial risks for two simple hypotheses and 768 seeded checks of the plug-in bounds. |
| [cycles.py](cycles.py) | Rank and spectral projection from cycle moments, hidden splits, a point/line separator, decision values on paths and local validation. |
| [groupfactor.py](groupfactor.py) | Seven noisy group channels, exhaustive partitions, and 7,168 contraction and monotonicity checks. |
| [anchors.py](anchors.py) | Triangle separation for transitive actions, centralizers and exact probabilities on chains of triangles. |
| [gap.py](gap.py) | 85,844 joint tables and 1,267 channel/prior cases for the uniform gap argument. |
| [movie_graph.py](movie_graph.py) | Three-frame laws on 3,650 oriented examples and all 4,096 sign moments of a two-frame ambiguity. |
| [movie_rates.py](movie_rates.py) | Two incidence tests on 7,560 cases with site-specific retentions. |
| [movie_scale.py](movie_scale.py) | Trace and diagonal bounds on 393,216 marked cases. |
| [movie_path.py](movie_path.py) | 496 exact path interpolations and the swap of coordinates at sinks. |
| [movie_sample.py](movie_sample.py) | Blind recovery from a shuffled, renamed 12-column record of 300,000 frames. |
| [clock_pool.py](clock_pool.py) | Decode 67 line graphs and twelve exceptional components from shuffled pairs of pooled moments. |
| [clock_modes.py](clock_modes.py) | Skew-symmetric kernels, cancellation and three-edge components. |
| [clock_dual.py](clock_dual.py) | Exact conjugacy of two distinct sets of rates on the complete graph on four sites. |
| [clock_cut.py](clock_cut.py) | Two graphs with identical two-frame cut laws and distinct three-frame laws. |
| [clock_slots.py](clock_slots.py) | Track alignment in 96 scrambled layouts, including independent renaming of letters. |
| [clock_bags.py](clock_bags.py) | Exact histogram distances and ordering of 96 shuffled frames at eight levels of pooling. |
| [bridge_cycles.py](bridge_cycles.py) | All orientations of the Grötzsch graph, small permutation supports and explicit twists. |
| [bridge_laws.py](bridge_laws.py) | Exact total correlations on 448 oriented examples, with separate lag calculations of κ. |
| [bridge_paths.py](bridge_paths.py) | Recover 84 spatial path values from 1,524 three-frame interval patterns. |
| [bridge_rank.py](bridge_rank.py) | Compare six finite Hankel certificates with direct enumeration of transported partitions. |

To rebuild all six PDFs, install pdfLaTeX, TikZ, Palatino, Helvetica, Latin Modern and the packages in [layout.tex](layout.tex). Run the following in this directory.

    sh build.sh

Build individual targets with `sh build.sh paper`, `sh build.sh priority`, `sh build.sh cycles`, `sh build.sh movie`, `sh build.sh clock` or `sh build.sh bridge`. The finite checks illustrate claims and catch implementation errors. Independent mathematical assessment and priority remain open. AI assisted the mathematics, writing, literature review and computations.
