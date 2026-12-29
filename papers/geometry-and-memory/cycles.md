# What can cycles tell us about memory?

[Companion manuscript, 20 pages](cycles.pdf) · [LaTeX](cycles.tex) · [Parent manuscript](paper.pdf) · [Reproduction](README.md)

## Main result

Assume a common finite channel, independent hidden states and conditionally independent reports. The prior has full support. A report must be independent of each endpoint separately. Two incident edges with a common tail and two with a common head test this condition through their exact report laws.

Each letter transports a certain partition of the states by a permutation. There is a finest such partition. Write r for its number of blocks. Exact laws on simple cycles determine r without knowing the number of hidden states.

The least robust gain in logarithmic score over all families with expanding fraction t is **t log₂(r) bits per vertex**. The least value is an infimum. The same extremizing sequence of families works for every fixed finite decision problem. Its limiting benchmark reveals the block with probability t and otherwise reveals nothing.

The information order is exactly the one in the parent paper. The attacker changes reports before seeing the private pins. Take the family supremum first, then the pin probability to zero, then the damage rate to zero.

| Pages | Result | Main qualification |
| --- | --- | --- |
| 2–7 | Theorem 1. The finest partition, loss of residual information on a path and the lower envelope for decisions. | The lower bound uses the local recovery theorem of the parent manuscript. Individual families may exceed the envelope. |
| 8–11 | Theorem 2. A rank certificate, recovery of the group from cycles and of its action from graphs of degree three. | Exact probabilities are needed. A point/line example separates these two types of identification. |
| 12–13 | Theorem 3. Linear lower and upper envelopes for normalized guessing under arbitrary channels. | The coefficients remain statistical optimization problems in general. |
| 14 | Theorem 4. For balanced permutation channels the excess above geometry is controlled exactly by the centralizer. | The statement uses the uniform prior forced by full transport under balance. |
| 15–17 | Theorem 5. A nonzero uniform discrepancy separates the exact class from every other channel at fixed q and positive prior floor. | The discrepancy is a supremum over all families. Graph size can diverge as noise decreases. |
| 18 | Theorem 6. A local validation scheme dispenses with a supplied channel and block map. | It uses a known prior on named states and can enumerate very many partitions. |
| 19–20 | Finite checks and selected precedents. | The tests and the literature comparison are internal. |

## Three examples for review

- A fair invisible bit changes normalized guessing accuracy, while leaving r and the lower envelope in bits unchanged.
- For two fair bits, report one difference and erase the other half of the time. The anchored gain after j steps is 1 + 2⁻ʲ bits. Exactly one bit survives along a long path.
- In the two seven-state actions of GL(3,2), all path and cycle laws agree. A specified pattern on two triangles joined by one edge has probabilities in ratio one to three. The group representations are classical.

## Priority and dependencies

The [priority review](priority.pdf) covers revision 2 of the parent. Page 20 of the companion and the [supplemental comparisons](priority.md#companion-paper) address the extensions. The conjectured novelty concerns the combination of the decision bound, the observable count and the degree restriction. Earlier work covers many ingredients. Independent verification remains open.

The parent and this companion are English research drafts. AI assisted the proofs, literature searches, code and writing.
