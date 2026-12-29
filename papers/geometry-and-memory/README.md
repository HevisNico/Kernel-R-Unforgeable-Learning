# When does geometry determine memory?

Kernel R · 29 December 2026 · Research draft for independent review

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof and prior-work review](priority.md) · [Test driver](check.py)

## One experiment on three vertices

There are q possible hidden states. Three independent samples from a
common full-support prior produce one report each on edges 12, 23 and 13.
All edges use the same ordered pair channel, with independent randomness
given the states. Write A, B and C for the reports in that order.

The proposed criterion uses just q and the distribution of (A, B, C).

- A, B and C are pairwise independent.
- Together A and B carry exactly log₂(q) bits about C.

Theorem 1 identifies these conditions with a universal prediction law
and with reports of finite-group differences, up to random splitting of
the symbols. The group is a conclusion. The support of the triple then
recovers its multiplication table up to isomorphism.

## What the prediction law measures

An adversary who has seen every old state and report can replace up to
δ times the number of vertices in reports. Their locations are hidden.
Each state is then independently revealed with probability β.
The score is the fraction of the possible improvement in mean accuracy
over always guessing a prior mode.

At each fixed degree bound D ≥ 3 the theorem concerns **all** families
of finite graphs of degree at most D. For each family take the supremum
of the optimal worst expected score over its members, then send β to
zero and finally δ to zero. The limiting value equals the family's
expanding fraction θ precisely for channels satisfying the criterion,
where the equality is required across all families.

| Pages | Argument |
| --- | --- |
| 2–6 | The experiment, the triangle, the induced group and the uniform prior |
| 7–9 | A cut attack and local learning of unknown report meanings on a line graph |
| 10–14 | Finite reference balance, weighted recovery and a local implementation |
| 15–16 | Uniqueness of site roles on locally convergent sequences and stability |
| 17–19 | The observable entropy criterion, recovery of the group table and approximate tests |
| 20–21 | Finite checks, counterexamples and prior work |

In the construction the probability of attempting recall at a vertex
plus the expected number of sites using that vertex as their fresh
reference is exactly one. This counts sites. A reference shared by many
sites may contain just one random symbol.

## Reproduce the checks

Use Python 3.12 with assertions enabled. Install NumPy and SciPy in
your environment for the last two tests. The recorded versions are
listed in [requirements.txt](requirements.txt).

    python3 -m pip install -r requirements.txt
    python3 -B check.py

The driver sets numerical libraries to one thread and compares standard
output with the four included text files. Small last-digit differences
can occur on other numerical platforms.

- [channels.py](channels.py) enumerates 39,528 deterministic table/prior
  combinations with two or three states and three possible letters.
  It also checks stochastic examples and auxiliary star experiments.
- [reports.py](reports.py) checks the observable criterion by exact
  integer arithmetic on the same deterministic cases. It reconstructs
  all ordered products of the group of six permutations of three objects.
- [learn.py](learn.py) tests the two uses of the same line-graph walk,
  including six renamings of the letters. It evaluates a finite polynomial
  filter before task selection, with held-out pins and 20 altered reports.
- [owners.py](owners.py) checks the minimizer and coupled exponential
  clocks on seven finite graphs. It compares simulated and integrated
  probabilities of neighbouring sites choosing different origins.

Run individual scripts to see the raw output. No downloads or account
access are needed by the tests. To rebuild the PDF, run the following
with pdfLaTeX, TikZ, Palatino, Helvetica, Latin Modern and the packages
in layout.tex installed.

    sh build.sh

## Scope

This statistical model does not require the physical equations of R.
It requires a fixed observation interface, the cardinality of the hidden
alphabet and a protected order of information. The clocks and the reader
are a construction. Their implementation by an unprogrammed physical
system is open. The sample checks do not prove the limit or provide
uniform finite-sample tests. AI assisted the mathematics, writing and
computations. No formal certification or priority claim is made.
