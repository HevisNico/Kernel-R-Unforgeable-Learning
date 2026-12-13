# What a repair can forget

A public reader chooses the position of one gain on each of nine M2 boards. We give it all the rules, polynomial time, arbitrary rereads and as much memory as it can use in that time.

Can a fact be unnecessary for a repair and still be necessary for finding a correct answer? We propose an explicit family where this happens. On every input in the test distribution we can withdraw all permissions at once and preserve the original repairs. Yet a public reader must use many of those permissions on almost all such inputs.

The reader must give at least eight compatible answers on every array. We also analyse the distinct task of computing the observed bit exactly on every array. The same test distribution works for both.

### Three different costs

| Resource | Proposed result | Scope |
| --- | --- | --- |
| One observed bit | A gain recorded in a successful run gives nine compatible answers on the other side without consulting the permission masks. | The original repair must already exist. |
| Public computation | For any fixed exponent below one, at least four correct answers each need more than K to that power in distinct permission leaves, eventually on almost all test inputs. See pages 8–9. | K counts public mask bits. No prior scan is free. |
| Computing the bit itself | Six groups can each reverse the bit. Every correct computation of the bit must use many permissions from every mask in all six groups on almost all tests. See page 10. | Reading a bit from a repair presupposes a successful run. |

**A deliberate control against a false separation**

The family has a polynomial-time solver. Gaussian elimination determines the winning cell exactly. The lower bound concerns distinct input facts and the structure of successful computations. It cannot separate P and NP.

The argument starts from the signed rows and rotating stages of PR 66. Section 7 derives the approximation estimate it needs from the switching argument in the repository. No new Lean result is claimed. These proofs are for review.

[PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) · [Nine boards](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/NOTE.md) · [Argument and tests](README.md) · [Transcript](results.txt)

## 2. The freedom to change histories

The reader sees all nine formulas, the public rule and each rotated board. It can select a different triple and a different successful repair on every call. No predicting position is reserved for it.

### The physical question

In M2 a lesson fills all of its ports if they are empty and stalls otherwise. Two old histories reach a full cell. Removing the last writer leaves a hole. A normalized repair from empty after deletion has an opening, then triples of pairs, then two reporters. Each pair writes once. Each triple fills seven ports. A prediction names a triple and says whether its first pair gains two or three.

Place nine formulas in a square indexed by trits. Shift the rows by u and columns by v in all nine ways. A repair selects a satisfiable row a on the left and a satisfiable column b on the right, with independent witnesses. If only one cell is satisfiable, (a,b) is its shifted location. The reader needs eight individually compatible answers out of nine on every such array.

### Why two disagreements can rule out a cell

The signed compiler makes each measured gain a colour indicator or its complement. The two origins are U = a+b and V = b−a modulo three. On the left, block k can use nonzero witness bits only when k = a. On other rows its colour is U plus a known offset depending on a. The right side exchanges the roles and uses V. The controls have no active block.

For a left answer ignore its active row if it has one. On each other row vary b. The colour visits every trit once, so the prediction fails at least once. The same argument applies on the right. Thus every answer contradicts at least two sole-cell hypotheses. Undo the rotation to count these exclusions. A malformed answer excludes all nine.

**Hⱼ = 1  when at least two answers exclude original cell j.**

With eight hits, Hⱼ must be zero at the sole satisfiable cell. Some other Hⱼ is one since there are at least 18 exclusions. Page 5 makes the exclusions independent of the permissions for any fixed answer. That property lets us study the reader’s own computation.

[Rotating stages](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/cells.py) · [Pair compiler](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/direct.py) · [Nine-board proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/NOTE.md)

## 3. Two certificates with odd intersection

At each point of a Boolean cube the public input D contains one bit. A one bans the point. A zero permits it. We will count the zero bits used by a reader.

### Paths

Fix positive integers d and m. Write h = m(d+1). The points are all binary strings of length 2h, so a mask contains N = 2<sup>2h</sup> bits. Work over the two-element field. Interpret a function as its N-bit truth table. Let T be the product of the first h coordinates. Let V be the span of all square-free monomials of degree strictly below h.

**Path P = T + v,    v in V.     All points with P = 1 must be permitted.**

The word path refers only to the selected set of points. It does not impose an order on them. The plus sign is XOR. Write the inner product of two tables as the parity of the number of points where they both take value one.

### Blockers

**Blocker Q ⊆ D,       ⟨Q,T⟩ = 1,       ⟨Q,v⟩ = 0 for every v in V.**

Here inclusion means support inclusion. Every proposed path meets every blocker in an odd number of points. They cannot both obey the mask.

### Exactly one kind of certificate exists

Give each lower monomial a coefficient. For every banned point x impose v(x) = T(x). Row reduction either returns the coefficients of a permitted path or adds some equations to give 0 = 1. In the latter case the indicator of the chosen equations is a blocker. Conversely, testing orthogonality on the monomial basis suffices for the displayed condition.

**The public solver**

All tables, variables and equations have length or count at most N. Binary elimination takes polynomial time in N. Keeping the row combinations returns an actual witness for either outcome. No hidden event or choice of ordering is needed.

[Elimination](parity.py) · [Exhaustive comparison](check_parity.py)

## 4. Sparse tests that always disagree

Split each half of the 2h coordinates into m disjoint groups of d+1. For a group G let B be the product of its coordinates. Draw an independent random polynomial R of degree at most d in all 2h variables. Each square-free coefficient is a fair bit.

Use one perturbation R per group. Multiply the m factors B+R on the first half to obtain P. Use the second half for Q. Multiplication and addition take place pointwise. Repeated variables reduce by x² = x.

**P = T + lower terms.        Q = T′ + lower terms.**

T′ is the product of the last h coordinates. Replacing even one B drops the total degree below h. The parity sum of a monomial over the cube vanishes unless it uses all 2h coordinates. Consequently Q is orthogonal to V and ⟨Q,T⟩ = 1. The mask D = Q is blocked. The mask D = 1−P has a path. This holds for every seed.

### Independence where the proof needs it

Put t = 2<sup>d</sup>. At any t or fewer distinct points, a random R has independent fair values. To see this, fix one point x in the set. Multiply d random affine forms conditioned to be one at x. Any other point survives the product with probability 2<sup>−d</sup>. The expected number of other survivors is at most (t−1)/t. Some product therefore isolates x.

All these products have degree at most d. Isolating each point proves that the linear evaluation map onto the selected positions is surjective. A uniform coefficient vector therefore gives uniform answers. Adding B preserves this. The m factors are independent.

**ρ = 2<sup>−m</sup>.       Pr[all t selected points lie in P] = ρ<sup>t</sup>.**

The same formula holds for Q. We will use the two distributions separately. The hard inputs are the blocked masks. The path masks test whether an alleged exclusion would be sound on another public input.

[Products of perturbed groups](parity.py) · [Small cubes](check_parity.py)

## 5. Erase every permission at once

Make eight groups of L masks each. The total input size in mask bits is K = 8LN. Call a group open if at least one of its masks admits a path. Otherwise every mask in it has a blocker.

### Give each outcome a cell

Number the nine cells in row order from zero. Formula zero requires blockers in all groups. Formula j from 1 through 8 requires blockers in every earlier group and a path in group j. Exactly one cell is satisfiable on every input. An open group can have many possible paths. Within the selected cell the witnesses remain independent on the two sides.

Use one path bit P and blocker bit Q per point of each mask. To ask for some path within a group, attach one tag b to each mask, use path equation P = bT+v and require at least one tag. Encode parity using chains of binary XOR constraints. This takes polynomial space per mask and linear growth in L for fixed N. In formula zero force all P bits to zero.

### A fixed layout

Use a dummy bit z constrained to zero for each point. To test a path, include the unit literal ¬P at a ban and ¬z at a permission. To test a blocker, use ¬z at a ban and ¬Q at a permission. All other syntax stays fixed. The same template works for every mask. Only the identity of the source of a negative literal changes.

An inactive block has zero sources, including dummies. A switch of one such literal therefore gives identical relative values in every gate and slack. In the direct M2 compiler a changed source label in a measured row can only swap two inputs with equal inactive offsets in the same block. Active blocks receive no exclusions from their own row or column. For a fixed position, gain and shift, the exclusion set is consequently static.

### A stable set of real histories

On the test distribution every mask is an independent Q from page 4. Cell zero wins. In any active assignment P is zero everywhere. Every Q witness bit at a permission is zero too. Adding any bans switches only literals with equal values. All gates, signed row indicators and helpers retain their values. Even a rewired slot copies the same value as before. Thus every old normalized orientation word still works and keeps every first gain after any further bans.

Each P or Q bit used in a switched literal has a fixed variable slot. Blocker tests use a basis of V. Clause lengths are fixed, including the switched units. The number of gates and ports is L times a polynomial in N. The presentation includes the raw masks. It contains no precomputed label telling the reader which group is open.

[General CNFs](linear_rows.py) · [Mask groups](check_groups.py) · [Physical checks](check_boards.py)

## 6. How a circuit justifies a veto

Take any deterministic polynomial-size Boolean circuit producing the nine answers. It may share work across all calls and use NOT gates anywhere. Include any input-dependent preprocessing. Compute both polarities of each gate by De Morgan’s laws. This gives AND and OR gates with signed input leaves at constant overhead.

### The object being counted

A gate justification follows both children of a true AND and one true child of a true OR. It ends in true literals and constants. To justify one answer follow the indicated polarities of all its output bits, including the position. Count distinct permission leaves, irrespective of how often the circuit reuses them. This is a syntactic property of a computation. A mathematical proof of the same verdict may be shorter.

Attach the eight outputs Hⱼ for nonzero cells. Use an OR over pairs of calls and over exact answer codes that both exclude j. Each match is a conjunction of signed output bits. The position alphabet is polynomial and the exclusion tables are fixed by page 5. Let S bound the size of this augmented circuit, including inputs and constants, using binary gates.

### One varying mask

Fix a group j and one mask in it. Fix all other masks at blocked values. If the varying mask admits a path, j is the sole satisfiable cell. Correctness forces Hⱼ = 0. Thus Hⱼ = 1 is sound evidence for a blocker in that mask, even though Hⱼ need not always fire on blockers.

Fix any set A of points in this mask. Keep only the ban inputs outside A. Inside A force the ban leaves to zero and the permission leaves to one. Outside A force the permission leaves to zero. Leave all fixed data in place. The resulting output B is monotone in the bans and has size at most S.

**Two facts about this substitution**

If B fires at D, then Hⱼ fires at D with the bans on A removed. Restoring any missing complementary inputs can only help an AND/OR computation. This gives a blocker supported inside D. Conversely, a true proof at D survives in B if A is its set of permission leaves in this mask. A true proof cannot use a ban at any such point.

[Signed gate controls](check_gates.py) · [Exclusion code](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/cells.py)

## 7. How rarely a fixed choice can work

Put t = 2<sup>d</sup>, r = t−1 and m = d+3. Then ρ = 1/(8t). A monotone circuit B of size S below 4<sup>t</sup>/2, sound for blockers on every mask, accepts a random Q from page 4 with probability at most S·8<sup>−t</sup>.

Dualize B to F(X) = 1−B(1−X), exchanging AND and OR and complementing constants. F accepts every P because its complement mask admits that path. We bound how often F can reject 1−Q. This is the switching argument of the repository with the two new test distributions.

### Keep a CNF of clause width at most r at each gate

Inputs and constants are exact. At AND concatenate the clauses. At OR distribute the two CNFs to get width at most 2r. From the empty set of points, take a clause still unhit by the current set and branch by adding each of its points. Stop on success or at depth t. An empty clause gives no branches.

Successful sets reached before depth t give a sufficient DNF of term width at most r. A lost true input must contain a depth-t set. There are at most (2r)<sup>t</sup> such sets, each with t distinct points. Apply the same construction to the complemented DNF on complemented inputs and negate back. This gives an upper CNF of width at most r for the DNF. A newly accepted input must vanish on one of at most r<sup>t</sup> sets of t points.

### Share the error count across the circuit

By page 4 each exceptional set costs ρ<sup>t</sup> on the relevant distribution. Outside the union of gate exceptions, induction preserves acceptance on positive tests and rejection on negative tests, in the respective directions. Count a shared gate once. The losses on P and 1−Q are bounded respectively by

**S (2rρ)<sup>t</sup>  <  1/2,                  S (rρ)<sup>t</sup>  ≤  S·8<sup>−t</sup>.**

The final CNF accepts over half the positive tests. Any single clause of width at most r is hit with probability at most rρ by a union bound. Hence there are no clauses. This constant-true approximator can reject no negative tests, which proves the bound.

Indeed, the loss on 1−Q counts inputs on which F really rejects and the approximation accepts. Its probability now equals the acceptance probability of B on Q. The estimate therefore covers circuits that certify only some blockers and abstain on every other input.

[Kernel R switching argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/lean/MonoSwitch.lean) · [Distribution checks](check_parity.py)

## 8. At least four answers need permissions

The next bounds hold separately for every fixed reader that meets the eight-hit guarantee on every mask array. Draw all 8L masks independently from the blocked distribution. The rare exceptional inputs may depend on the reader.

### The reader may select its assumptions after seeing the input

In the varying mask on page 6, allow a menu of M sets A fixed before seeing that mask. The menu may depend on every other mask. Even if an unrestricted computation selects the best set on the menu, a union bound costs at most MS·8<sup>−t</sup> for a surviving true justification of Hⱼ. Average over the other masks. No independence of different choices by the reader is assumed.

Take the menu of all sets of at most k points. It has at most (N+1)<sup>k</sup> members by padding a sorted list with a blank symbol. Put W = log₂ N and choose k as follows.

**k = ⌊t/(W+1)⌋,              (N+1)<sup>k</sup> ≤ 2<sup>t</sup>.**

Apply this argument separately to each of the 8L choices of group and mask. Except on a set of probability at most 8LS·4<sup>−t</sup>, every true justification of any firing Hⱼ uses more than k distinct permission leaves from **each** mask of group j. The proof counts leaves separately in disjoint masks. It does not add conditional information bounds.

### Transfer to individual correct answers

Call an answer cheap if it has some justification using strictly fewer than L(k+1)/2 permissions in total. Suppose five correct answers were cheap. None excludes cell zero and each excludes at least two other cells. Among ten or more exclusions on eight cells, some j occurs twice. Combining those two proofs through the pair test gives a true proof of Hⱼ using fewer than L(k+1) permissions, a contradiction.

**A consequence for every choice of address**

At most four correct answers can be cheap. At least four of eight correct answers, or five of nine, therefore need L(k+1)/2 distinct permissions apiece in every justification. This count includes a binary-coded position. It makes no claim that the answers read disjoint sets.

Suppose at least one firing veto on every blocked array can be justified with a permission set from such a menu for the first mask in its group. A union bound over the eight groups gives 1 ≤ 8MS·8<sup>−t</sup>. Thus M ≥ 8<sup>t</sup>/(8S). Each menu may still depend on the other masks.

[Pair counting](check_groups.py) · [Position map](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/cells.py) · [Gate controls](check_gates.py)

## 9. What a read means

Take a deterministic program that gets the mask bits by indexed access. The rest of the board is generated from them by a fixed public recipe. The program may retain every past observation and revisit any location. Charge the reads used to prepare any data that depend on the masks.

### From an actual run to gate justifications

Unroll the computation up to its polynomial time bound. Use binary cells or polynomially many bits per configuration, Boolean transitions and one input query per step. Padding after stopping is harmless. A direct simulation can update every memory cell at each step. Only polynomial size matters. Compute a read at address a as an OR over addresses i of the conjunction of [a = i] with the requested input bit.

For the opposite output polarity use the same address tests and complemented data. Each true rail therefore has a justification using the actually chosen address. All internal gates keep both polarities. Induct on time. Every claimed output bit has a justification using only mask literals read during that run. Fixing an address by arbitrary prior computation brings along the proofs of those prior bits.

Thus a reader running separately on the shifts must, on the indicated correct calls, actually query that many distinct permitted points. For a joint computation the bound applies to the union of its reads. Input-independent advice of polynomial size may be included. A program supplied with a free summary of the mask has a different interface.

### Increase the number of masks within each group

**L = 2<sup>⌊√t⌋</sup>,       K = 8LN,       W = 2(d+1)(d+3).**

For every polynomial bound S in K, log₂ S = O(√t + W) = o(t). Hence S < 4<sup>t</sup>/2 eventually and 8LS·4<sup>−t</sup> tends to zero. Since W grows quadratically in d while √t grows exponentially, the logarithm of L(k+1)/2 divided by log₂ K tends to one.

**Size of the lower bound**

The read count is at least K divided by 2 raised to O((log₂ log₂ K)²). Its exponent approaches one. Its fraction of K can tend to zero. The measured resource is distinct public permission bits, so reading the full mask always fits in K queries.

[Public input construction](linear_rows.py) · [Signed gate controls](check_gates.py)

## 10. One observation replaces the reads

Keep a particular early gain from a successful normalized repair of the unshifted board. This takes one bit after subtracting two. It tells the reader which later position to choose, even on a different shift.

### A concrete transfer

Let (a,b) be the original winning location. The measured bit E is colour zero of the relative wire [a ≠ 0] on the left. The right origin is V = b−a. Each right block k has a spare bit. It must be zero when k ≠ b and can be either value when k = b.

**E = [a + b + [a ≠ 0] = 0].**

If E is one, the possible cells are (0,0), (1,1) and (2,0), so V is zero or one. Exclude colour two at the right spare of block two. A zero spare works. If E is zero, exclude colour zero there. This works with a zero spare unless V = 0. In that case the cell must be (2,2), so the active spare may be set to one.

On shift (u,v), choose right block 2+v and exclude colour 2E+v−u. Report gain two at that positive indicator. The block, origin and colour move together. The same choice of the spare in the original coordinates works on all nine calls. The positions depend only on E, the shift and the public dimensions. No mask probe is needed after receiving E.

### The cost of computing E itself

Now require a public reader to output E exactly on every array. On our blocked tests E = 1. Changing a single mask to admit a path in any of groups 1, 2, 3, 5, 7 or 8 makes E = 0. For each of these 6L masks, with the others fixed at blocked values, the output E itself replaces Hⱼ on page 6. The same substitution and union bound apply.

With S now bounding the circuit for E, except with probability at most 6LS·4<sup>−t</sup>, every true justification uses at least k+1 permissions per mask in all six groups. That is **6L(k+1) distinct permissions** for one exact bit. Page 9 transfers this bound to indexed reads.

### Why the reader cannot assume the test distribution

On the blocked tests alone cell zero always wins. A reader told that promise could answer from the fixed location. A public algorithm has to meet its guarantee even when changing one mask opens another cell. The observed bit comes from a successful repair for the input at hand.

**The cost we deliberately leave visible**

The recorded answer need only be compatible. It can differ from what the original spare actually did. The cost of reaching a successful repair before recording E is outside the one-bit transfer. The public reader can compute E by solving the linear systems on page 3.

[Original transfer](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/NOTE.md) · [Right spare implementation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ded1e58919650d4a582482b447fb9684d406a27f/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/one-more/cells.py) · [Elimination](parity.py)

## 11. Where the argument stops

The implementation uses only the Python standard library and the M2 sources of PR 66. The finite controls below test the construction and the interpretation of a gate proof. They do not measure asymptotic hardness.

| Test | Observed result |
| --- | --- |
| Duality | All 65,536 masks on 16 points agree with exhaustive search. There are 16,663 with a path and 48,873 with a blocker. Every one of 32 path tables meets every one of 1,024 blocker tables oddly. |
| Freedom of choice | The solver can return a smaller path within a sampled one. This occurred on 16 of 128 seeded tests on 256 points. Equality with the sampled path is not a test of correctness. |
| Gate proofs | For a 5,986-gate elimination circuit on 16 points, declaring all permission leaves true admits 12,567 additional inputs. The consistent substitution on page 6 passes all 256 input and set pairs of a separate four-point example. |
| Early bit | Pin the base witness, then open each group in turn. The measured bit is one at cells 0, 4 and 6. It is zero at all six other cells. |
| Physical M2 | On a 92,934-port board, four original orientation words survive each of four ban patterns with all 13,276 gains unchanged. With all eight groups varying, the signed exact-one check preserves 1,572,138 first gains across nine shifts. Only the smaller test replays the physical supports. |

### What this rules out

A polynomial-size public reader cannot cover every successful computation by a polynomial menu of fixed consistent permission choices in each mask. The bound also rules out reading only K raised to a fixed power below one on every input. It applies to exact deterministic guarantees. The small experiments use parameters outside the asymptotic regime.

**What the linear solver teaches us**

A small circuit can choose among a superpolynomial number of uses of its inputs. To obtain a time lower bound one would have to charge for the operations needed to produce those choices, despite sharing. The explicit solver shows that counting the choices or the distinct inputs alone cannot do this. P versus NP remains open.

[Reproduction](README.md) · [Run checks](run_checks.py) · [Transcript](results.txt) · [PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66)
