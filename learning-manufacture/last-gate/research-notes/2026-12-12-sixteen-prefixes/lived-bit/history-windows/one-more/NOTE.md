# One bit between nine boards

Can a reader choose a single useful bit of a successful repair when it may choose the repair too? We build a public M2 experiment where the difference between seven and eight correct answers has a direct consequence for SAT.

Arrange nine Boolean formulas in a square. Rotate the rows and columns in all nine ways. On each board the reader names any measured position and predicts whether its first writer filled two or three ports. The rules, formulas and both reference runs are public. Give credit whenever **some** successful repair has that gain. Different answers may use different repairs, including different satisfying assignments.

### Three observations about the same construction

| Information | What a reader can do | Where to check |
| --- | --- | --- |
| Public template | One fixed answer works on at least seven boards whenever any formula is satisfiable. If two cells are satisfiable it works on all nine. | Pages 2–4 |
| Public algorithm | A deterministic polynomial-time guarantee of eight, even only when exactly one cell is satisfiable, would give a deterministic SAT algorithm. | Page 5 |
| One recorded gain | A bit observed on the left of one repair gives nine compatible answers on the right. It can disagree with the original history. | Page 6 |

**A lower bound with a specified cost**

Pages 8–10 allow adaptive access and repeated reads. With n packets per vector, at most n log₂(n)/32 probes and at most √n bits of state, the reader gets at most 7/9 plus a vanishing error on a particular distribution. We also give a polynomial procedure outside that budget.

These are proposed proofs from the discrete rule. The statements about nine boards and the bound on packet access have different hypotheses. They leave P versus NP open. No priority claim, external lower bound or formal verification is assumed.

[PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) · [Source and checks](README.md) · [Results](results.txt) · [Earlier grid](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/public-choices/NOTE.md)

## 2. Every triple begins with a literal

A lesson fills its entire support if every port in it is empty. Otherwise it stalls. Starting empty, the goal is to fill every port. This compiler removes the fixed first gains of the earlier construction.

### Signed exact-one rows

The source has Boolean variables and rows of two or three signed literals on distinct variables. Each row must sum to one. For each variable i introduce positive and negative indicators Pᵢ and Nᵢ. Use a common switch t. Every displayed row is a triple summing to one. The term 1−x denotes Boolean complement.

**(Pᵢ, Nᵢ, 1−t)     (Nᵢ, Pᵢ, 1−t)     (A, B, 1−t)     (A, B, 1−h)  and  (C, h, 1−t)**

Use the first two rows per variable, the third for a binary row, and the last two with a fresh h for a ternary row. A, B and C are the indicators of its signed literals. At t = 0 all indicators and helpers are zero. At t = 1 the original rows hold, with h = A+B. The duplicated variable rows give every sign at least two occurrences.

### Pairs and links

Make a pair of alternatives per slot. Both contain its own pivot. Place all copies of each wire on a cycle. Alternative 1 uses the outgoing link and alternative 0 the incoming link. Each row has an extra port on precisely the alternatives making a row term true. Full coverage selects one writer per pivot, forces agreement around every cycle and enforces the row. Each row gains seven ports. Its first pair gains two plus its first literal.

### Opening and deletion

Mark a variable. The opening pair is {v,r₁} and {v,r₀}. Two reporters have one port r₀ or r₁. Add two triples of copies (N, P, t) of the marked indicators and the switch. On the 1 rails of N and P put r₀ and r₁ in the first triple, then the same port d on both in the second. The switch copies here have no extra port. The last lesson is {d}.

In each reference play the opening pair in either order, both reporters, all pairs with 0 first and finally {d}. The states agree after four attempts. Dropping {d} leaves just d empty. After reset and deletion, covering d forces t = 1. The marked value fixes the opening, both reporters stall at the end and both new triples measure N. Every solution gives exactly one normalized repair by playing each writer first. All supports and port incidences are at most three.

A normalized repair starts with both opening attempts, then runs the triples in their listed order and ends with both reporters. Every triple has three write/stall pairs. The reader chooses any triple and reports the gain of its first pair. The opening and the reporters are outside this question.

[Direct compiler](direct.py) · [Replay](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/history_windows.py) · [Raw covers](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/check_windows.py)

## 3. Let a repair select a row and a column

Use trits modulo three. On the left select a row a containing some satisfiable formula. On the right select a column b with the same property. The witnesses on the two sides are independent. Their intersection need not be satisfiable.

### Make every Boolean wire relative to a colour

A colour consists of three indicators with exactly one true. The colour is its true index. A wire at origin U with relative bit x has colour U+x. To forbid A−B = d, add three exact-one rows (Aᵢ, Bᵢ₋d, Sᵢ), one per index i. The slack S gets the remaining colour. Rotating both inputs rotates S by the same amount. Binary rows with a complemented second indicator implement shifted or reflected identities.

Use the rotating gates linked below. The two relative bits p = [a ≠ 0] and q = [a = 2] emit U+a, with the invalid pair 01 excluded. The right stage emits V+b. Identify V with the left output and U with the negative right output. This fixes both origins uniquely.

**V = U + a,       U = −(V + b)       ⇒       U = a + b,       V = b − a.**

### Only one block of each stage contains free choices

For every row k make a separate left block. Its enable bit is [a = k]. Each source bit x in this block satisfies x ≤ enable, imposed by forbidding their difference one. Include a spare bit with the same constraint and no other test. When enabled require the disjunction of the three row formulas on a single local assignment. Repeat by columns on the right. A formula may use any subset of the common variable names.

Evaluate all gates even when disabled. Inactive sources are zero, so their gates, helpers and slacks have computable offsets. Place every wire involving a block inside it. The shared controls use only the selector and public data. Acceptance is a constraint on the final local wire. It creates no outgoing channel from a block.

**A property of every measured position**

Outside the selected block a left colour is U + d(a), where the public circuit computes the offset d. A right colour is V + e(b). This calculation ignores acceptance in an inactive block, whose acceptance test is disabled. The signed literal map on page 2 covers the entire measured address space. The reader can choose any first gain, including a slack or control.

[Two stages](cells.py) · [Gate implementation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/frames.py) · [Gate tables](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/check_frames.py)

## 4. Why seven answers come for free

A cell is satisfiable if its formula has at least one solution. An array with exactly one satisfiable cell may still have exponentially many repairs. For now suppose that cell is (i,j).

In presentation (u,v) move each cell (i,j) to (i+u,j+v). Each of the nine presentations forces a = i+u and b = j+v. Always choose the positive colour-zero indicator of the left spare in block zero and announce gain two. This says that the colour differs from zero.

### Credit if at least one repair supports the answer

| Row a | b = 0 | b = 1 | b = 2 | Reason |
| --- | --- | --- | --- | --- |
| 0 | Hit | Hit | Hit | Choose the spare bit to avoid zero. |
| 1 | Hit | Hit | Miss | The spare is zero. U = 1+b. |
| 2 | Hit | Miss | Hit | The spare is zero. U = 2+b. |

The two misses are exactly (1,2) and (2,1) in physical coordinates. With two or more satisfiable cells, every presentation admits at least one successful choice. If all feasible row and column combinations lay in these two misses, their Cartesian product could contain at most one pair. Two distinct cells forbid that.

### A second version on a single board

Predict gain two at each of the three indicator positions for the spare of each left block. These are nine distinct positions. With a single fixed repair exactly six predictions are true. If each prediction may cite its own repair, the active block can avoid any requested colour. With one satisfiable cell the two inactive blocks contribute two hits each. The total is seven.

With multiple feasible rows or columns, U takes at least two values. In each repair the spare may be set to zero. For any requested colour one of these origins therefore avoids it and all nine predictions are individually valid.

**What is being counted**

Six uses one repair on one board. Seven allows separate repairs when only one cell is satisfiable. Nine is attainable by this fixed list when two cells are satisfiable. A reader that solves the formulas can always obtain nine.

[Strategy](cells.py) · [Raw integration](check_physical.py) · [All 511 patterns](check_prune.py)

## 5. The eighth answer removes a branch

Assume a total deterministic algorithm returns one position and one gain per presentation. Whenever exactly one of the nine cells is satisfiable, suppose at least eight answers are individually compatible. No agreement across calls is required.

### Read an answer as exclusions

Test each of the nine hypotheses that a given cell is the only satisfiable one. Its rotated coordinates determine a and b. Suppose the chosen position is on the left. If its block is active, give the answer the benefit of the doubt. Otherwise set the sources of that block to zero, evaluate its offset and compare the signed gain. Shared controls need no exception.

Fix a row where the gain can be evaluated. As b varies, U visits the three colours exactly once. Predicting an indicator or its complement must be wrong at least once. At least two rows are evaluable. The right side has the same property by varying a. A malformed answer excludes all nine hypotheses. Undo the rotation before counting.

**9 answers × at least 2 exclusions  ≥  18 exclusions on 9 candidates.**

Some candidate receives at least two exclusions. If it were the sole satisfiable cell, at least two answers would be incompatible, against the promise. Delete this one candidate. With several satisfiable cells, deleting any single cell is safe. With none, no deletion can create a solution. Do not delete all candidates with two exclusions at once.

### A decision algorithm

Begin with the empty prefix of a formula. Extend each retained prefix by both values of the next variable. While at least nine prefixes remain, put any nine restrictions of the formula in the square, score the nine answers and drop one prefix as above. At most eight prefixes survive each round. At the end evaluate them directly. A satisfiable input retains a solution by induction.

There are at most eight deletions and 72 calls per input variable. All other work is polynomial. The promise allows arbitrarily many solutions inside the sole satisfiable cell. It asks for no performance when there is no such cell. Conversely, a polynomial SAT solver can find an accepting row and column, recover their witnesses and answer every call.

**The same argument without rotations**

On a single board, a deterministic list of nine answers with eight individually valid suffices. Apply the same exclusion count directly. The argument even allows repeated positions. The blind list on page 4 uses nine distinct positions.

[Exclusions](cells.py) · [Prefix algorithm](prune.py) · [Test oracle](check_prune.py)

## 6. One recorded bit reaches the right

Observe one specific early gain of a successful normalized repair of the original board. It reads colour zero of the left relative bit p = [a ≠ 0]. Subtract two to obtain E. The board and template are public.

**E = [a + b + [a ≠ 0] = 0],              V = b − a.**

### The early bit gives a choice of two later positions

| Observation | Possible (a,b) | Consequence | Right spare in block 2 |
| --- | --- | --- | --- |
| E = 1 | (0,0), (1,1), (2,0) | V is 0 or 1. | Exclude colour 2. |
| E = 0 | The other six pairs | V = 0 implies (2,2). | Exclude colour 0. |

For E = 1 a zero spare works. For E = 0 and V ≠ 0 a zero spare also works. In the remaining case (2,2), the right block 2 is active and a spare of one works. The reader always announces gain two. Only its choice of position carries the information from E. It never needs a, b or the value of the spare.

### Transport the answer across presentations

Under shifts u and v, the same accepted row and column move by u and v. Their witnesses remain valid. The right origin moves by v−u. On each shifted board select the right spare at block 2+v and exclude colour 2E+v−u. All nine answers are compatible. One choice of the spare in the original coordinates suffices for all of them.

The reader uses one measured bit once, before these nine answers. It works whenever at least one cell is satisfiable. Each query is on the opposite side and the recorded left gain occurs earlier in the normalized order. No satisfiability test enters the transfer.

**Compatible can differ from actual**

Across the four repairs of each of the nine sole-cell examples the transfer agrees with 32 actual histories out of 36. It can fail for (0,2) with right spare one and (2,2) with right spare zero. Each case has two left spares. Changing the right spare suffices in all four cases. The count 32/36 uses equal weights for this test.

[Transfer rule](cells.py) · [Raw histories](check_physical.py) · [Transcript](results.txt)

## 7. Which resource does the proof use?

There are two distinct ways to obtain the early bit E. A person present at the successful run can record one comparison. A public algorithm must derive a value from the array and the rules.

### Predicting the early bit itself

When there is only one satisfiable cell, its nine shifts put the selected pair at every point once. The early bit is one at exactly three points. Always reporting zero succeeds six times. Each proposed value for E rules out at least three hypothetical sole cells, since the wire is a shared control.

**9 × 3 = 27 exclusions. Some candidate receives at least three.**

A guarantee of seven correct E values over the nine presentations of every sole-cell input would already suffice for SAT. Apply page 5 with at most two errors. Allowing the public reader to move to a block raises the easy score from six to seven and the sufficient score from seven to eight.

### The number of possible histories can grow freely

Give every block r spare bits. On each side only the selected block permits free spares. Even an array with one satisfiable cell and a single assignment in it has 2<sup>2r</sup> different normalized repairs. The proof of the exclusions, the public score and the transfer use the first spare and are unchanged. Extra eligible positions remain covered by the same count.

### More than three blocks

For a multiple B of three, use B rows and columns. Select an index on each side with a binary circuit checking its range. Emit the residue of that index modulo three. Shifting indices cyclically modulo B still shifts their residues. All selector gates depend on the local choice alone. In B² presentations any answer excludes at least (B−1)B/3 sole-cell hypotheses.

**Blind score  =  2/3 + 1/(3B)     on a sole cell.**

A fixed left spare in block zero always succeeds on its active row and on two thirds of the other entries. One more hit in B² calls suffices by the same counting argument, for fixed B. The transfer on page 6 uses B = 3. It relies on knowing the active block when a = b = 2, which a residue alone need not reveal.

[Three-block implementation](cells.py) · [Exact enumeration](check_prune.py) · [Previous scoring rule](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md)

## 8. Make the rotations part of the rules

To look for a cost obstruction, implement the rotations with public inputs inside each stage. The following bound restricts probes and stored state. It even allows the reader to know the sole satisfiable cell and a satisfying assignment.

### Independent public packets on each side

Fix any array with a sole satisfiable cell (i,j). Take q the least power of three at least 2n. Choose distinct α₁,…,αₙ, β₁,…,βₙ in the field of q elements and any nonzero ternary linear functional π. On each side expose two independent uniform vectors X,Y of n field elements. One packet is one field element. Use independent copies on the two sides.

**Cᵢⱼ = 1/(αᵢ − βⱼ),          D = π(Xᵀ C Y),          shift = D + z.**

Give the reader both independent uniform trits z for free. Let the two shifts be u,v. The left block k verifies the disjunction in original row k−u. The right block uses column k−v. Implement this selection inside the circuit, with a fixed layout. Then a = i+u and b = j+v. The free shifts make the fixed spare strategy succeed with probability exactly 7/9.

### Public input convention

Compute the shift with ordinary relative Boolean gates. Encode packet bits using an identity from a relative bit to a fresh copy of the origin shifted by that public bit. Only this pin changes with the input value. The three binary rows always start with the same three indicators. The literal labels in the direct compiler therefore stay fixed.

On the pin’s second side only the occurrences of its private copy are permuted. Its previous links depend on this same packet. No other variable shares that copy. Thus each indexed support of the compiled board is either fixed or computable using one specified packet. The reference orders and their attempt-by-attempt gains use the same local presentation. The shift itself is an internal result, never a public input field.

**Cost model**

At each step a reader may query any packet, including a previous one. It has at most W states at each time, may use arbitrary transition tables and emits a position and gain from its final state. The fixed template, static formula data and both z values can be built into the tables. No packet-dependent preprocessing is free.

[Product pin example](cells.py) · [Access checks](check_access.py) · [M2 links](direct.py)

## 9. Cut a run into intervals

Fix one side’s packets as constants. Consider the reader as a function of the other side. With o the output and any complex weight |h(o)| ≤ 1, we bound its correlation with the phase ωᴰ, where ω = exp(2πi/3).

Assume at most T = ⌊n log₂(n)/32⌋ probes in total and log₂ W ≤ √n. Use idle steps to reach T. Split the timeline into L = ⌈n<sup>1/3</sup>⌉ consecutive intervals of length at most m = ⌈T/L⌉. Colour the intervals independently red or blue with equal probability. The reader never sees the colouring.

### A fixed path leaves two large sets

At least half the X coordinates are probed in at most log₂(n)/16 intervals, by the total probe count. Each of these has probability at least n<sup>−1/16</sup> of never being probed in blue. The expected number of X coordinates missed in blue is at least n<sup>15/16</sup>/2. The same holds for Y missed in red. Unread coordinates count too.

**r = ⌊n<sup>15/16</sup>/4⌋.     A good path has at least r of each kind.**

Changing one colour affects either count by at most m. Reveal the colours one by one and track the conditional mean of one count. Given the earlier colours the next change takes two opposite values of size at most m/2. For any real λ its conditional exponential moment is at most exp(λ²m²/8), since cosh(t) ≤ exp(t²/2) by the power series.

Multiplying these bounds by successive conditioning and applying the exponential tail test at λ = 4r/(Lm²) bounds a downward deviation of r by exp(−2r²/(Lm²)). For each path the probability of being bad is at most twice that. This also bounds the total bad mass over paths and colours.

### Keep the first r, in a fixed index order

Fix the colouring. On good paths let A be the first r indices of X missed in blue, B the first r of Y missed in red. Guess A, B and the state at the end of every interval, including the last. For a fixed guess also condition on the packets outside these two sets. The next page shows why the event for this guess is a product of sets even with adaptive reads.

[Adaptive finite test](check_access.py) · [Model](README.md)

## 10. How the reader loses the trit

For each guess on page 9, replay just the red intervals from their specified starting states. Reject any query to Y on B. Check their end states and that B consists of exactly the first r indices missed by these red intervals. All of these tests use only X on A and the fixed packets.

The blue test exchanges X and Y and checks A. The interval boundaries agree, so passing both tests gives the actual computation by induction. The event is a rectangle in X on A and Y on B. The last state fixes h. The first-r rule makes these events disjoint for a fixed colouring.

### Cancellation inside the rectangle

Every r by r submatrix M of C is invertible. A column dependence gives a rational function ∑ cⱼ/(t−βⱼ) zero on r distinct α values. Clearing the denominators gives a polynomial of degree at most r−1 with r roots. Evaluating this zero polynomial at each selected β forces all coefficients to vanish.

Write x and y for the two free packet vectors. Fixing the rest leaves the phase ω raised to π(xᵀ M y), up to a separate unit factor on each side. Its matrix rows are orthogonal. For distinct x,x′ the functional y ↦ π((x−x′)ᵀ M y) is nonzero and takes each trit equally often. The row squared norm is q to the power r.

Cauchy–Schwarz bounds the sum over a rectangle by q to the power 3r/2. Divide by the full q to the power 2r and average over the fixed packets. Sum over guesses and add the bad mass. For all sufficiently large n this gives

**|E [ωᴰ h(o)]| ≤ ε = 2 exp(−2r²/(Lm²)) + binom(n,r)² Wᴸ q<sup>−r/2</sup>.**

Here binom(n,r) ≤ (en/r) to the power r, by bounding one term of (1+r/n) to the power n. The two binomial factors cost at most r log₂(n)/8 + O(r) bits. The states cost O(n<sup>5/6</sup>) bits, while q to the power r/2 saves at least r log₂(n)/2 bits. The first exponent has magnitude of order n<sup>5/24</sup>/(log n)². Thus ε is smaller than every inverse polynomial eventually.

The same estimate holds for the conjugate phase. The bound is uniform in data fixed on the other side, either public shift constant and any coins fixed before the input.

**Why adaptive probes do not invalidate the cut**

A guess must specify the first missed coordinates, including the claim that every smaller omitted index was queried. All red intervals together can check that claim for B. All blue intervals together check it for A. Checking only that the named coordinates were missed would count a path several times and could lose cancellation.

[Minor and path checks](check_access.py) · [Field implementation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb082e7d663cf044f51a46bf100eef63e9b1759a/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/field.py)

## 11. Return to a single freely chosen gain

Allow the reader to choose any measured position and to cite any successful repair. Give it full credit whenever the chosen position belongs to the active block on its side. Call that event H.

For a left answer the active test is a = k for the block k named by the output. It tests the left trit D against a value determined by the output and constants. Use [d = c] = 1/3 + (2/3) Re(ω raised to d−c). The phase bound applies with weight zero on other answers. Add the right-side test. Shared controls are never counted as active.

**Pr(H) ≤ 1/3 + 4ε/3.**

For a left answer outside H fix the left packets. Selection of the left side, inactivity and its relative offset are now tests of the output and fixed data. The signed gain asks for equality or inequality to the right trit, with constant part at most 2/3. Its phase term costs at most 2ε/3. Repeat with the sides exchanged. Adding H with full credit gives

**Pr(success) ≤ 2/3 + Pr(H)/3 + 4ε/3 ≤ 7/9 + 16ε/9.**

The bound holds for randomized readers by fixing their coins. Over the nine free shifts the expected number of hits is at most 7+16ε. Thus for at least 1/8−2ε of packet inputs a deterministic reader gets at most seven. One recorded gain still suffices by page 6. Conversely, with the sole cell supplied, a reader can compute both shifts by a double loop in O(n²) probes and O(log n) bits of working space, then select an origin indicator. Storing all packets also permits a single scan.

### What was checked

The raw port search and signed rows agree on the nine sole-cell examples. Other boards include no solution, multiple cells, a cell with three assignments and extra spares. Checks cover 511 nonempty patterns, 324 shifted transfers and a prefix test with an exponential oracle. The packet controls include exact minor and orthogonality tests, 925 adaptive rectangles and a four-packet board with 119,702 ports.

**What remains open**

The probe bound concerns the variable packets, whose total length is smaller than the compiled board. It gives no superpolynomial time bound. Page 5 allows arbitrary computation, but its implication to SAT is conditional. The unresolved step is to bound the eighth public answer for unrestricted polynomial time.

[Checks](run_checks.py) · [Transcript](results.txt) · [Source](README.md) · [PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66)
