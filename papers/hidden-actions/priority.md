# Related work and review questions

This is a targeted comparison. It does not establish priority.

## What is inherited

- [OrderHidden](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/order-necessity/Lean/OrderHidden.lean) proves equality of ordinary final firing behaviour under its cap hypothesis. [OrderRigidity](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/order-necessity/Lean/OrderRigidity.lean) already handles adaptive reads that do not write. [OrderDamage](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/order-necessity/Lean/OrderDamage.lean) factors firing traces through the writing cells. The free-call argument on page 8 is a use of this work.
- The [history notes](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/history-rewrite/EXPLORATION.md) and [read-at-entry experiments](../../learning-manufacture/dichotomy/read-at-entry/results.md) already discuss observable latency, timing effects of residual charge, and reads that leave the parameters unchanged. [Cell equations](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/model/CELL.md) specify the nominal dynamics. The proof here checks its particular asynchronous slots directly. It does not invoke a synchronous correspondence theorem on staggered arrivals.
- [Can a record guide the next action?](../one-frame-sampling/actions.md) already asks what changes under the same command. [Can a fading trace call itself back?](../one-frame-sampling/return.md) studies spontaneous action. Here the cue is supplied. [The geometry draft, pages 14–17](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/aff9d9e63c9da0e53ba0e4deb6ae009fb9a626bf/papers/learned-geometry/paper.pdf) already gives reusable nominal timing gates in a system with feedback.
- [Wolff et al.](https://doi.org/10.1038/nn.4546) use impulse responses to study hidden memory. [Comșa et al.](https://arxiv.org/abs/1907.13223) and [Göltz et al.](https://arxiv.org/abs/1912.11443) study first-spike coding and derivatives. First-output classification, latency as a carrier of information and differentiating a regular crossing all have prior uses.
- The [Hamming centre objective](https://dflund.se/~jj/Publications/hcpSHORT2_SODA1999.pdf), [write-once storage](https://people.csail.mit.edu/rivest/pubs/RS82c.pdf) and [online mistake bounds](https://arxiv.org/abs/2302.13849) provide distinct comparisons. Here a query must be answered correctly, and the observation itself may consume the resource. No label arrives from a teacher. The reader can run many probes during one call.
- [Páles and Pasteczka, section 4.1](https://doi.org/10.1186/s13660-018-1685-z) discuss deviation means. [Pasteczka](https://doi.org/10.1007/s00010-017-0513-8) studies comparisons using the Arrow–Pratt index. The final variance estimate on page 12 is [Hoeffding's lemma](https://gubner.ece.wisc.edu/notes/HoeffdingInequality.pdf). The local implicit mean need not itself be associative. The two bounding exponential means compose along the graph.

## Claims to check

### The same trained network, two observations

Pages 3–7 and 15 impose one training multiset, exact nominal equality of all dated internal replays on the five old masks, a simultaneous choice between outputs, and a sharp limit on a fresh firing-only reader even on new masks.

1. Check the distinct meanings of “old” and “allowed”. The old masks always apply the same letter to both triples. Commands P and Q are outside that family. There is no equality claim for all subsets, all currents, the preparation itself or hidden parameters.
2. Check the silent pair in slot 4, the small difference of arrival times in slots 5 and 9 and the protected ERROR phases. Page 6 uses a bound on residual charge through silent slots. Exact return of the main charge is used only after firing. Energy need not return to 100. At coincident independent events the pulse onset changes no charge, the main guards are separated from the MARK and ERROR windows, and additive sensor updates commute.
3. Check every possible state after a destructive read. The only new pair is $(H,H)$. In the case with the largest difference of arrival times its two input ages at firing still exceed .04. One weak port per triple can change once. A reset between calls excludes retained answers, visit numbers and timing side channels.
4. Distinguish the equations from a physical claim. The earlier output specifies the action. Both outputs fire. No winner-take-all circuit, analogue comparator, parameter fabrication tolerance beyond the stated initial gains, or measured hardware reliability is established.

### What the reserve pays for

For the page 9 lower bound, fix the word and a deterministic reader. The successive addresses chosen against its current defaults form a legal schedule. At termination all addresses wrong for the final default have been used up. A first disagreement outside this set costs another unit. The adversary does not have to infer a hidden reader state from external observations because correctness is required on every schedule.

For sufficiency, scan only candidates disagreeing with the current default. A silent probe at the true port simultaneously spends a unit and identifies the word. One switch to a nearest centre suffices. The reader retains only that index. If its present centre is nearest, keeping it works at every subsequent disagreement. The dictionary can be exponential and the allowed cap can be chosen by the implementation. Graph size, time, initial training cost and energy have no price in this theorem.

The tests cover all nonempty families for one to three bits at $t=1,2$. They compare the two-state formula to an adversarial recursion for every ordered pair of defaults and replay all request orders for minimizing implementations. They do not enumerate arbitrary readers. The result allowing a visit number on page 11 is a separate interface.

### How timing propagates

Theorem 4 fixes a branch, an admissible input box and a curvature interval. A nominal output coincidence alone cannot ensure the same parents stay active throughout the box. If paths merge, the backward walk counts their probabilities at the shared vertex. The derivative formula for the second variation follows by conditioning one step of this walk.

Proposition 6 uses its own unit-write dynamics with rest between slots. The histories there demonstrate that matching time gradients need not close the problem. [transfer.py](transfer.py) uses the overlap test only in the listed examples where sufficient positive gains cross on the rising branch. The random graph pairs elsewhere in that script are calibrated, with no assertion that training realizes them.

## Status

The paper, proofs, searches and test programs were developed with ChatGPT (OpenAI), including multiple model instances. Their agreement is not independent peer review. A useful next test would be an independent implementation of the six-cell experiment with a predeclared timing tolerance and a check of both learned parameters after every command.
