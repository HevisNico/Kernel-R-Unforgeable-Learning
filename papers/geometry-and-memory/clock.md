# Can a network survive the loss of its clock?

[Paper, 21 pages](clock.pdf) · [LaTeX](clock.tex) · [Prior work](priority.md#pooled-totals-and-chronology) · [Reproduction](README.md#reproduction)

## The reader's information

The three experiments erase different data. In each one a site keeps its state at a tick or independently draws another state from the common prior. Each relation emits a random letter given the states of its two endpoints. All site updates and all conditional emission draws use independent innovations. The reader knows this model class. There is no assumption of a physical mechanism that invents the model or the reader.

| Observation | Result | What remains unresolved |
| --- | --- | --- |
| One scalar total per run. Separate ensembles of runs at consecutive durations starting at one. Only the exact second and fourth moments for each ensemble survive, paired but in unknown order. | Pages 2–7. Under condition (1), variance sorts the durations. Second differences identify relation decay factors. Fourth moments identify the line graph and resolve the three-edge ambiguity. The full unlabelled active graph follows. | This needs replication in law and a common centred contrast. Accuracy at finite precision is open. An unmarked mixture of all durations would erase more. |
| All individual observations in a fixed scramble, even across times. Positions correspond across repetitions. | Pages 10–12. Four frames in law suffice to group positions by relation, order each group, synchronize adjacent relations and reconstruct incidence. The rates need no separation. | A component can be reversed independently. Three frames fail to guarantee synchronization. |
| Shuffled frames with histograms of reports in B persistent groups. R independent histories share the same shuffle. | Pages 13–18. At bounded degree with a fixed fully balanced channel and rates bounded away from zero and one, BR of order log T is necessary and sufficient up to constants to order T frames. | With BR of smaller order, even a fixed positive fraction of neighbours is inaccessible under uniform shuffling. A connected high-degree counterexample works in each direction. |

## Three cautions

1. **Knowing the graph and placing numerical labels on its edges are different questions.** On four sites, complementing every pair gives the same whole histogram process with different site retentions. See page 8.
2. **The order of the moment and the length of a run are different resources.** For any fixed order, a common retention allows two connected cubic families with expanding fractions zero and one to agree through that order at all durations. The examples can depend on the order. The full-law question remains open. See page 9.
3. **Ordering is only up to reversal.** The state process is reversible. No observation here breaks that symmetry or infers causal orientation. The number of classes transported without error can remain ambiguous even when the undirected graph is identifiable.

## Reproduction and review

Run **python3 -B check.py** from this directory. The six programs beginning with **clock_** have individual text fixtures. Rebuild only this paper with **sh build.sh clock**. The first inverse calculation uses exact rational moments and a reciprocal-integer root grid. The last simulation uses seeded frequencies, rounds pair costs to nine decimal places for tie handling and reports both local and exact accuracy.

For proof review start with (3), the matching weights (5), the extra test for three-clique components and the induced-matching argument leading to (8). Independent verification of novelty and proofs remains open.
