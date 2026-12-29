# When does geometry determine memory?

Kernel R · 29 December 2026 · Revision 2 · Draft for independent review

[Manuscript with proofs](paper.pdf) · [LaTeX](paper.tex) · [Priority review](priority.pdf) · [Source comparisons](priority.md) · [Test driver](check.py)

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
| 18–19 | Theorem 3. Agreement of role assignments under local convergence, centring and graph-only choices. |
| 19–21 | Theorem 4. A weighted formula for letters that are partial matchings, the zero-expansion case for any channel and the exact loss from hiding a component. |
| 22–25 | Theorem 5. A sharp fourth-root channel bound independent of the number of letters. An arbitrarily weak extra clue can change the limiting path value from zero to one. |
| 26–28 | Theorem 6. With q, a prior floor and the report alphabet fixed, order ε⁻⁴ independent honest triangles suffice to test for separation ε at fixed risk. This exponent is necessary in general. Even adaptive finite experiments cannot estimate the path value uniformly. |
| 29–32 | Finite checks, examples, comparison with prior work and scope. |

The construction balances recall probability against the expected number of sites that adopt each vertex as an origin of a new reference. This counts sites. A reference shared by many sites may contain a single random symbol. The results assume a specified reading rule and observation interface. They establish no spontaneous physical implementation.

## Reproduction

Use Python 3.12 with assertions enabled and the versions in [requirements.txt](requirements.txt).

    python3 -m pip install -r requirements.txt
    python3 -B check.py

The driver limits numerical libraries to one thread and compares twelve outputs with their text fixtures. Last digits may vary across platforms. The scripts need no network access.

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

To rebuild all three PDFs, install pdfLaTeX, TikZ, Palatino, Helvetica, Latin Modern and the packages in [layout.tex](layout.tex). Run the following in this directory.

    sh build.sh

Build individual targets with `sh build.sh paper`, `sh build.sh priority` or `sh build.sh cycles`. The finite checks illustrate claims and catch implementation errors. Independent mathematical assessment and priority remain open. AI assisted the mathematics, writing, literature review and computations.
