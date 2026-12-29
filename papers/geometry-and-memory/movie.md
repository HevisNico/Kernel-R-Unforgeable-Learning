# Can a network be read from its changes alone?

[Paper, 16 pages](movie.pdf) · [Source](movie.tex) · [Priority notes](priority.md#temporal-reconstruction) · [All checks](README.md#reproduction)

A movie is a table with one row per time step and one column per relation. The reader can track a column through time. It does not know which relations meet. A site becomes observable as a set of columns sharing one endpoint.

## What the reader gets

- Stable columns on a finite simple graph, a shared clock and repeatable symbol identities within each column. Each column may use its own names.
- A stationary, independent state at every site with the same finite full-support prior. At each tick each site independently retains its state or redraws it from the prior.
- Independent report draws conditional on the states. One common nonconstant channel is balanced, meaning that a single report is independent of either endpoint taken alone. No hidden alphabet size, state values, directions, topology, channel table or prior are supplied.

## Which questions can be answered?

| Pages | Data and conclusion | Limit |
| --- | --- | --- |
| 2–5 | With common retention, exact laws at lags one and two recover the retention and the undirected incidence of all columns. Pairwise contacts give the line graph. A test on three columns distinguishes a common centre from a triangle. | Two consecutive frames can have exactly the same joint law on connected families of expanding fractions zero and one. Isolated sites leave no data. |
| 6–7 | On bounded-degree families the expanding fraction θ is a limit of constrained averages of closed-walk weights. The trace criterion works with fractional or binary marks. | The order of the family supremum and limits matters. No estimator based on finite prefixes works consistently on every sequence. |
| 8–10 | Under common retention, correlations along paths give upper bounds on r, the number of classes that every report permutes without error. Their infimum equals r on families with arbitrarily long directed paths, or with a symmetric channel and arbitrarily long undirected paths. | A short path can give a noninteger bound. The assumptions concern the available paths, even when their directions are unknown. |
| 11 | Two fair bits per site produce an exact obstruction. Swapping the bits at every sink preserves all movies on a bipartite graph oriented from one side to the other. | The two channels have r equal to two and one. Their difference concerns how an arriving bit would be used on departure. A pure sink never sends. |
| 12–13 | With a common fixed model, a single movie of length N recovers incidence consistently if N divided by log(m+2) tends to infinity for m columns. For fixed error tolerance logarithmic order is necessary in general. Growing paths give a consistent class estimator under the stated conditions. | Constants depend on the model. The exact three-frame law is a distribution. Three observed rows do not provide that distribution. |
| 14–16 | Four consecutive frames in law suffice for incidence when every site has its own unknown retention. A staggered three-time moment supplies the lag-zero value used to separate two decay rates. Checks and prior work follow. | The optimal window for unequal retentions is open here. The path estimator assumes common retention. |

## A comparison of experiments

In [the cycle paper](cycles.pdf), the least gain in logarithmic score over graph families at a fixed expanding fraction t is t log₂(r) bits per vertex. That experiment allows corrupted reports followed by sparse state revelations. The movie experiment uses honest observations without any revealed states. Under the conditions above it can identify both arguments of the earlier benchmark. The benchmark need not be the gain of the observed family.

All proofs assume a reader with a particular observation protocol. They leave open how sites could establish the time index, identify a relation across ticks or implement this reader on their own. No causal orientation is inferred.

## Reproduction

Run the [test driver](check.py) with the dependencies in [requirements.txt](requirements.txt) and rebuild this paper with **sh build.sh movie**. The five scripts beginning with **movie_** can also run individually. The seeded example uses a hand-set tolerance and lag for demonstration. The consistency proof uses a different asymptotic schedule.

This is a research draft. The comparisons are targeted and the results await independent assessment.
