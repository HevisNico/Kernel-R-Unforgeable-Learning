# When can one network certify a memory law for all networks?

**Kernel R · 30 December 2026 · A chromatic threshold and a one-bit discontinuity**

[Read the complete 34-page preprint](bridge.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.25780323) · [Lean 4 coverage](#lean-4-coverage) · [LaTeX](bridge.tex) · [Layout](layout.tex) · [Prior work and challenges](priority.md#certification-from-one-network) · [Run the checks](check.py)

The single article above contains the calibration result, the proof for the adversarial prediction game, the universal stability criterion, counterexamples and the finite-sample analysis. All proofs needed from the earlier project drafts are included. Below, the earlier manuscripts are retained as background on other experiments and objectives.

## Reading the preprint

| Pages | Result | Essential qualification |
| --- | --- | --- |
| 2–8 | A probe requiring at least four colours certifies the all-family logarithmic law by entropy saturation. | The guarantee is uniform over orientations. On a three-colourable probe some orientation permits an exact collision after fixed recodings. |
| 9–10 | Two scrambled frames in law decide the property. Three recover κ even outside the group class. | The one-frame and two-frame lower bounds are worst-case statements with exact distributions. |
| 11–15 | The worst discrepancy is max(A, L₀) for degree caps 3 and 4. For D ≥ 5 the coefficient D/2 − 1 of L₀ in the upper bound is sharp. | A is the supremum of the honest mean site information on finite graphs. L₀ = log₂(κ/r) compares the one-edge scale with the persistent partition. Sharpness allows growing finite alphabets. |
| 16–18 | On chains of odd cycles an arbitrarily weak, balanced perturbation raises the value from zero to one bit per site. Even cycles give a zero control. | The family is fixed for the jump. The binary flip example with θ = 1 varies the subdivision length with the noise. |
| 19–25 | Small deficit gives a nearby group model in weighted distance. The sharp worst-case testing exponent for a specified deficit margin is two. | A prior adjustment is allowed. Uniform rates require size and retention bounds. The conservative implementation may abstain. |
| 26–30 | Adjoint symmetry lets path measurements read the lower envelope. A separate small-residual condition gives the exact discrepancy in any degree. | The expansion fraction uses the whole family. Exact rank decisions can be unstable. |
| 31–34 | Checks, close reductions and prior work. | Independent review and priority remain open. |

## Lean 4 coverage

[PR #168](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/168) added 38 `MemoryProbe` modules for the [34-page preprint](bridge.pdf). To check them, run `lake build MemoryProbe` in [the Lean package](../../learning-manufacture/lean). The [axiom audit](../../learning-manufacture/lean/Audit.lean) includes all 38 modules.

**Theorem 1.** On a connected probe requiring at least four colours, a balanced channel saturates the total correlation bound exactly when it represents a uniform group difference with disjoint report supports. Lean proves [the equivalence of (i) and (ii)](../../learning-manufacture/lean/MemoryProbeMain.lean#L48) for every orientation. On a [three-colourable probe](../../learning-manufacture/lean/MemoryProbeTwist.lean#L268), one orientation and fixed recodings can make two channels that disagree on (ii) indistinguishable at every movie length. The general equivalence with the prediction game in (iii) remains outside the formalization.

**Theorem 4.** For a fixed family of chains of odd cycles, the [iterated limit](../../learning-manufacture/lean/MemoryProbeParityLimit.lean#L117) gives zero gain at $\eta=0$ and one bit per site for every $0<\eta<1$. Even cycles give zero throughout. The private pin rate tends to zero first, then the damage rate. The formal game allows finite mixtures of strictly positive predictions.

**Where the hypotheses enter.** The [two-frame test](../../learning-manufacture/lean/MemoryProbeFrames.lean#L533) assumes paired slots, normalized row classes and the vertex count. For Theorem 3, Lean derives the [discrepancy bounds and stability criteria](../../learning-manufacture/lean/MemoryProbeStabilityError.lean#L186-L225) from the [operational estimates](../../learning-manufacture/lean/MemoryProbeStabilityError.lean#L123-L132). These include the cut bound, the persistent lower bound and approximating families. The [inverse-square sample bound](../../learning-manufacture/lean/MemoryProbeSampling.lean#L275) assumes linear separation. The [moment extraction formula](../../learning-manufacture/lean/MemoryProbeHankel.lean#L165) assumes a finite positive atomic representation with distinct nodes including one, and convergence for the limit identity.

## Using the experimental test

Run `python3 -B bridge_confidence.py` for the seeded example. For a known cycle rank and real measurements, use for instance

    python3 -B bridge_confidence.py --csv observations.csv --letters 2 --rank 3 --alpha 0.05 --tv-bias 0

Each headerless CSV row is an independent stationary three-frame movie with 3m columns. Use the same slot and letter coding in every repetition. Give every possible letter an integer from 0 to L−1 and supply L even if a letter has yet to appear. The rank is m−n+1 for a connected probe. Omit it for an interval on κ alone. The alphabet matching step is exponential in L.

Fix the sample size, error budget and risk before observing data. Rolling windows are dependent. The probability of a false reported interval is controlled unconditionally. An interval containing zero establishes compatibility at the stated precision. It cannot certify exact equality from a finite sample. See pages 22–25 for assumptions, systematic error and abstention.

## Three companion papers

[Can a network survive the loss of its clock?](clock.pdf) · [Reading guide](clock.md) · [Source comparisons](priority.md#pooled-totals-and-chronology)

The second and fourth moments of pooled totals recover the unlabelled graph under a separation condition on site retentions. Two further experiments distinguish synchronization of scrambled positions from the statistical cost of ordering shuffled frames. A common rate can hide the entire expanding fraction at every fixed moment order.

[Can a network be read from its changes alone?](movie.pdf) · [Reading guide](movie.md) · [Source comparisons](priority.md#temporal-reconstruction)

When the sites and their connections are hidden, the exact law of three consecutive frames determines which columns share a site under a common independent refresh model. Four suffice if sites refresh at different rates. A separate path statistic counts what the channel transmits without error under additional conditions. An infinite recording can fail to determine that count even when the wiring is fully identifiable.

[What can cycles tell us about memory?](cycles.pdf) · [Reading guide](cycles.md) · [Source comparisons](priority.md#companion-paper)

Cycle laws identify the finest partition transported by a balanced channel. Its size r fixes the least logarithmic gain at expanding fraction t, across graph families in the robust reading experiment. This is the benchmark used in the temporal paper.

## Parent draft · When does geometry determine memory?

Kernel R · 29 December 2026 · Revision 2 · Draft for independent review

[Manuscript with proofs](paper.pdf) · [LaTeX](paper.tex) · [Priority review](priority.pdf) · [Source comparisons](priority.md) · [Test driver](check.py)

### Three observations, one question

Imagine a graph on which each edge reports something about its two endpoint states. Which reporting rules make robust recovery depend exactly on the expanding fraction θ on **every** bounded-degree graph family?

Theorem 1 gives a calibration experiment. Sample three independent states from the same full-support prior on q states. Use one common finite channel, with fresh independent randomness given the states. Let A, B and C denote the honest reports on the ordered edges 12, 23 and 13.

- C is independent of A and independent of B.
- Together A and B provide at least log₂(q) bits about C.

These conditions force equality, independence of A and B, a uniform prior and finite-group differences with possible random refinements of the letters. After the test passes, the support of the triple law identifies the group table up to isomorphism. The graph used for recovery can be triangle-free.

### What the value measures

An adversary sees all states and reports, then replaces up to δn reports on a graph with n vertices. Only afterwards does each state independently become visible with probability β. The score is mean accuracy above prior-mode accuracy divided by the maximum possible improvement.

At a fixed degree cap D ≥ 3, take the supremum of the optimal worst expected score over the graphs in a family, then send β to zero and finally δ to zero. The proposed equivalence requires the resulting value to equal θ across all families. Changing who sees the revealed locations, or the order of the limits, changes the problem.

### Guide to revision 2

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

The driver limits numerical libraries to one thread and compares thirty-three outputs with their text fixtures. Last digits may vary across platforms. The scripts need no network access.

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
| [bridge_orientations.py](bridge_orientations.py) | Check the chromatic criterion on all 59,049 labelled five-vertex configurations. |
| [bridge_frames.py](bridge_frames.py) | Compare exact laws for the one-frame and two-frame obstructions. |
| [bridge_degree.py](bridge_degree.py) | Check rank, cut counts, edit costs and pin probabilities, with a symbolic large-field comparison. |
| [bridge_parity.py](bridge_parity.py) | Check 248 oriented cycles, and site posteriors on two linked triangles. |
| [bridge_noise.py](bridge_noise.py) | Compare deficit, scale, majority errors and binary noise bounds. |
| [bridge_confidence.py](bridge_confidence.py) | Reproduce the confidence intervals and the abstention control, or read independent movies from CSV. |

To rebuild all six PDFs, install pdfLaTeX, TikZ, Palatino, Helvetica, Latin Modern and the packages in [layout.tex](layout.tex). Run the following in this directory.

    sh build.sh

Build individual targets with `sh build.sh paper`, `sh build.sh priority`, `sh build.sh cycles`, `sh build.sh movie`, `sh build.sh clock` or `sh build.sh bridge`. The finite checks illustrate claims and catch implementation errors. Independent mathematical assessment and priority remain open. AI assisted the mathematics, writing, literature review and computations.
