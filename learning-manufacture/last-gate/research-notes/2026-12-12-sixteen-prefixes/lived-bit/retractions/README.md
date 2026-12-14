# Which safe deletions admit a simple repair rule?

**Author** — Nicolas Breuillaud

Start with the [free-order M2 problem](../safe-deletion/README.md).
A repair is an exact cover after removing the last writer. Here we also
ask how to change an arbitrary repair when we delete a blocked lesson.

**With a known repair and a blocked conflict, degree two always suffices.
A four-vertex path shows that degree one can fail for every target.**
Even when given a repair and promised that some fixed mask works, finding
the index of any target admitting an affine rule is NP-hard.

**Without a supplied repair**, choosing a random endpoint of a conflict
succeeds with probability at least $1/2$. The [odd-cycle reduction](advantage/README.md)
places the polynomial-time question near inverse-linear advantage in
the lesson count $L$. Every fixed $c/L$ advantage is attainable on
large inputs. An advantage of $\Omega(L^{-1+\delta})$, for any fixed
$0<\delta<1$, even just on unique repairs, would imply $\mathrm{RP}=\mathrm{NP}$.

The [masked paths](advantage/endpoint/README.md) sharpen the exponential-rate
consequence. Under randomized ETH no polynomial sampler can guarantee
$\omega(1/L)$ advantage, even on unique repairs.

The [adaptive read bound](reads/README.md) first treats success above
$2/3$. The [extension](advantage/extensions.md) gives, for each fixed
$\epsilon>0$, a family on which success $1/2+\epsilon$ in linear reads
requires a quadratic sum of retained information. See the [literature
comparison](advantage/comparison.md) for scope and related work.

For unrestricted randomized reads, the [quartic construction](reads/quartic/README.md)
gives a lower bound of order $L\log(L/S)$ for $1\le S=o(L)$ bits
of space at fixed positive advantage. A [uniform Boolean function](reads/quartic/forms.md#3-an-explicit-boolean-problem)
has the same order of lower bound with one bit per probe and one
output bit. The proof compares [four translated inputs](reads/quartic/box.md)
and permits different adaptive paths on all four.

The [query-count analysis](reads/profiles/README.md) gives a logarithmic
factor over a scan when the combined budget for state information and
query-count entropy is polynomially sublinear. For a separate
[large-alphabet problem](reads/profiles/cauchy.md), the logarithmic
bound requires no count condition.

## Try it

Run from this directory with Python 3.10+ and the standard library, with
assertions enabled. The scripts use the existing [recording validator](../safe-deletion/safe_deletion.py)
and [positive-copy wiring](../residual/tables.py).

```sh
python3 -B check_retractions.py --verify path-191.json
python3 -B check_retractions.py
python3 -B check_retractions.py --large
```

The first command reads only the ordered supports and certificate. It checks
the repair set both by parity and by branching on uncovered ports. The second
also rejects a corrupted certificate. The third extends the guarded test to
every labelled simple graph without isolated vertices on two to five vertices.

## The contract matters

Write `S` for the repair set and `t(z)` for the writer bit of the chosen
blocked lesson. A **retraction** takes every repair into
`S0 = {z in S : t(z) = 0}` and fixes each member of `S0` individually.
Without the last condition, any known member of `S0` gives a constant map.
The target is chosen before the repair to transform is revealed.
A fixed mask uses the affine rule `z + t(z) delta` for one constant vector
`delta`. A general affine rule may use any matrix and offset.

Over GF(2), if a supplied repair `w` omits the target, use

```text
h(z) = z + t(z) (z + w).
```

One of any two conflicting blocked lessons is absent from `w`. The formula
returns `w` when needed and otherwise leaves `z` unchanged. The compact
writer-bit expression has linear size. The [implementation](retractions.py)
also expands it in parity coordinates. Those coordinates are affine functions
of the writer bits and conversely. On an empty repair set the contract is
vacuous. With the recording alone, a uniform polynomial construction would
give the [iterable safe selector](../safe-deletion/README.md#2-why-one-choice-suffices).
Conversely, if P = NP, decide whether a repair exists and find one by
fixing bits one at a time whenever possible. Apply the reset, or choose
any blocked target on an empty instance. Thus a polynomial construction
from the recording alone for every instance with a conflict exists
exactly if P = NP.

## Why degree two can be necessary

Suppose two repairs using a lesson have an XOR difference equal to the XOR
of four repairs avoiding it. An affine retraction must preserve that
difference, since it fixes the four repairs. If no pair of avoiding repairs
has that difference, the target cannot work.

In [path-191.json](path-191.json) the arrays index lessons from zero. For
lesson 95, `24 XOR 154 = 29 XOR 31 XOR 110 XOR 238 = 130`. The avoiding
codes are `28, 29, 30, 31, 102, 110, 230, 238`. XOR with 130 takes each
outside that set. Every entry in `six` gives two users followed by four
nonusers. The 24 repairs leave 10 mandatory blocked lessons and 94 targets
with this obstruction. The M2 recording has 191 ports.

The same argument works on any nonempty bipartite graph where each vertex
has a neighbour of degree at least two. Use three colour indicators per
vertex, computed with `a+b=s`, `s+c=1`, and one sum per edge and colour.
These are **integer** sums of bits. Write the colours as 10, 01 and 00.

Pick adjacent vertices v and k. For each colour of v, give its whole side
that colour. On the other side choose either remaining colour at each
vertex, holding all but k fixed within the pair. Vary k between those two
colours. The three pair differences XOR to zero. If two pairs avoid the
target, the last pair must keep its difference. Since only k changed,
the two images must agree at v. Their difference at k fixes its unordered
pair of colours, so the common colour at v must stay the same.

- For an indicator at v, use the pair with the forbidden colour at v.
- For an edge sum, take an endpoint v with a neighbour k off the edge.
  Such an endpoint exists by the degree assumption. In each avoiding pair
  give the other endpoint the unique colour different from both the
  forbidden colour and the colour at v.
- For `s` at vertex i, use a path i-v-k. The deletion forces i to colour 2.
  Fix i to 2 when v is 0 or 1, and to 0 when v is 2. In the last pair v
  would have to change.

These cases cover all positive copies apart from the mandatory unit.
Conversely, conditionally swapping colours 0 and 1 everywhere when a chosen
vertex has colour 0 gives a degree-two retraction for that indicator using
only the labelled graph encoding.

## One call with a known repair

For a simple graph G with no isolated vertices introduce a bit d. Use the
following integer gates on colour bits x, for each vertex i, colour k and
edge i-j with i smaller than j.

```text
d + x[i,k] = u[i,k]
u[i,0] + x[i,1] = b[i]       b[i] + x[i,2] = 1
u[i,k] + x[j,k] = h[i,j,k]
```

For r vertices and m edges this gives `1 + 56r + 36m` ports. At d = 1 there
is a unique known repair w. All x are zero, all other signals one. At d = 0
the repairs correspond bijectively to proper 3-colourings. All blocked
lessons absent from w are positive copies of colour indicators. Using u on
the edges is important for this last property.

- If G is uncolourable, any valid target is absent from w. Choose the
  indicator for colour 0 at vertex 0. A mask that flips x[0,0] and x[0,1]
  together when the indicator is on works because w is the only repair.
- If G is colourable, a copy of d works. For a colouring repair y use
  `z + d(z) (w + y)`. This mask moves only w among the repairs.
- No indicator works in the colourable case. Permute the colours of one
  colouring in all six ways. Their XOR is zero because every indicator is
  on twice and every auxiliary bit is affine. Four avoid the indicator.
  The two users must keep their nonzero difference. They have equal d
  and cannot both map to the unique w. At a neighbour their difference
  identifies the two other colours, leaving the original vertex forced to
  the forbidden colour.

Thus **any valid affine target is used by w exactly when G is colourable**.
`decode_answer` reads just this bit. It requires an already selected target.
Evaluating a returned rule on w also recovers a colouring in the positive
case. The reduction never needs a colouring to produce the input. Isolated
vertices can be dropped, and a disjoint edge can be added to ensure a
nonempty graph.

Checking a proposed mask is coNP-complete. Target colour 0 at vertex 0
and use the same two-colour flip above, expressed in the public parity
basis by `switch_mask`. The target is always safe because w omits it. The rule
succeeds exactly on uncolourable graphs, and one bad repair witnesses
failure. Each six-colouring orbit forces at least one error for any affine
attempt on an indicator. With q nonempty orbits, the error fraction under
uniform sampling is at least `q/(6q+1) >= 1/7`.

The XOR of the whole repair set is w and its size is odd. Every affine
permutation of the repair set fixes w. Independently, the finite tests check
rigidity of the port/lesson incidence structure by colour refinement,
retaining only the types port, writer, blocked and last writer.

## A limit of checking the raw equations

A stronger test for an affine map asks that a chosen flag vanish identically
after substitution and that every transformed defect lie in the linear
span of the original defect polynomials. On the ordinary K4 instance
(299 ports) there is no repair, so the semantic requirement is vacuous.
The stronger test still fails for every target.

The span contains no nonzero affine form. Killing a sum forces its two
summands to agree. Their product must then be in the span, so both vanish
by Boolean idempotence. Thus killing any possible target forces at least
one colour indicator to vanish. Relabel to make the first vertex row
`(0,f,1+f)`. Across the 512 choices of f, `audit_k4` finds 8,272 compatible
rows, 4,136 compatible pairs and zero triples for the remaining vertices.
Rows cannot repeat because their entries would have to vanish individually.

## Related checks

The [test transcript](results.txt) includes the command for each run.
The larger guarded test covered 814 graphs (752 colourable and 62
uncolourable) and 20,098 repairs including the defaults. The other checks
explore what a selector can certify from the recording alone.
An abstention is never evidence that no repair exists.

| Command after `python3 -B` | What it checks |
| --- | --- |
| `check_blocks.py --discover` | A 34-line reverse unit propagation proof fixes 28,089 flags in the [Boolean fixture](../residual/boolean_blocks.py). Reversing the allowed tuple order breaks a different, order-sensitive decoding rule. |
| `bounded.py --all-records` | An iterable selector for a bounded number of missing parity directions, fresh list-colouring instances and a family where removing the cap is expensive. |
| `transport.py --large --all-records` | Energy-preserving exchanges, one-way moves and conditional moves. |
| `batches.py --transport --large --all-records` | Simultaneous deletions, with transport on abstention. The combined checks decide all 38,721 small recordings and can still abstain at eight ports. |
| `check_graphs.py --large` | Recovery from mixed quadratic equations, a second eight-port example, a cycle obstruction to affine 2-CNF, and deletion of four indicators per attached square. |
| `check_masks.py --large` | Sharp bounds on the number and span of corrections on complete bipartite graphs. |

These experiments have different contracts. The transport and batch
checks may certify a safe deletion without fixing every avoiding repair.
Apply one certified batch and recompute. Independently safe batches
can have an unsafe union.

The supporting modules [model.py](model.py) and [quadratics.py](quadratics.py)
implement the parity coordinates, defect equations and graph reconstruction.
Finite enumeration is a test oracle for the reduction. The bounded selector
has a separate cost that grows with its parity budget.

The proposed arguments and Python checks do not resolve P versus NP.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
