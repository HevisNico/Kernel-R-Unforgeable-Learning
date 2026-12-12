# Kernel R · Witness search, exact losses and finite lists

**Research notes for review · 12 December 2026**

How many positive inputs can one AND gate eliminate from a parity argument for hidden-bit recovery? A positive input survives while every quadratic readout that vanishes on the negatives also vanishes there. Each gate can shrink this set. The aim is to find a single distribution on positives under which each loss has small mass, even when the circuit knows the host and the distribution.

The [one-gate game](one-gate.md) makes the question precise. [Eight or nine differences](differences.md) proposes complete survival through $\lfloor c n^{5/7}\rfloor$ gates on typical hosts. [Does a constant number of losses suffice?](constant-cover.md) studies what a polynomial-size solver would imply far beyond this range. Its constant-cover argument assumes a specified construction with 28 independent slots. Its row-degree argument is independent of that assumption.

These are paper arguments and finite checks for review. The supplements present their proposed extensions separately.

## Which question remains open?

The [audit of the reductions](frontier-audit.md) connects the forced-variable problem in the image paper and safe deletion in PR 63 to the circuit questions here. Section 3 explains why one identifiable host with a hard common list at each selected size would suffice for the nonuniform separation. A claim about a fixed pivot on a random host needs a separate probability estimate.

## How much prediction suffices for inversion?

[From sparse pivot answers to inversion](sparse-pivots.md) proposes recovery on the same typical host given $2s$ exact identity answers, where $s=\lceil C n^{6/7}\rceil$. The proof uses rows with seven middle positions in a selected set and two free endpoints. Section 7 explains why the resulting test can accept independent noise below this scale.

[Predicting whether a swap changes a product](swap-comparison.md) compares two orders on the same nine positions. Measuring both orders gives the identity flags on typical hosts. Given the original array alone, predicting the change bits with a sufficiently small constant fraction of errors on every promised word would suffice for exact inversion.

[A common list for all pivots](prediction-lists.md) measures improvement in squared prediction error, allowing a different circuit at each position. For polynomial budgets $r\ge n^3$, the proposed minimum list size is $\Theta(n^{1/7}r\log r)$ under a bound on the parity weight of each output bit. For unrestricted circuits, the lower bound on list size still applies. The existence of such lists is open.

[Certificates for the identity of the pivot](pivot-certificates.md) supplies the simultaneous parity estimate used in the list proof. It also bounds covers by shallow Boolean tests intersected with systems of parity equations. The [finite checks](checks/check_prediction_lists.py) exercise the counting, group identities, score conversion and hashing arguments.

[Recovering a word from shared ordered blocks](ordered-blocks.md) gives complete lists on four generated hosts of size 30. Each of the four tables has one eligible preimage. A second word uses the first host's schedule unchanged. At sizes 32 and 35 the test settles one pivot. Section 4 explains why the first step with three guesses fails asymptotically. The [C++ and NumPy replay](checks/ordered-blocks/run.sh) runs separately.

## How much information selects a decoder for a whole block?

[Choosing an affine decoder](affine-decoders.md) asks for simultaneous answers under one shared circuit budget. For $b=\lceil C n^{6/7}\rceil$ pivots, the proposed cost of selecting an affine vector is $\Theta(b)$ bits for a prescribed block and $\Theta(b\log\log n/\log n)$ for the best block chosen after seeing the host. For all $n$ identity flags the proposed exponent is $7/8$.

Section 9 allows a full propagation schedule after the initial affine guesses. The cost then matches the order of the minimum number of [initial letters](choosing-initial-letters.md). Section 10 asks for one list of at most $r$ words defeating every size-$r$ circuit that guesses those letters. Existence for unrestricted circuits remains open. See the [finite checks](checks/check_affine_decoders.py).

## Can a single public challenge test the initial letters?

[One public challenge](one-public-challenge.md) replaces the whole vector of initial letters by a bit chosen with $O(\log n)$ public bits. Section 2 gives a polynomial decoder for inputs where a circuit has enough correlation over the challenges. Section 3 asks for a common list of at most $nr$ words against circuits of size $r$.

The proposed lower bound in §§4–6 allows arbitrary nonlinear computation by an encoder with limited communication. The decoder sees the challenge and can ask adaptive parity questions. A polynomial-size control in §7 satisfies the same restricted lower bound. The unrestricted list problem remains open. See the [finite checks](checks/check_public_challenge.py).

## Can one real threshold combine arbitrary parity votes?

[A real threshold of arbitrary one-hot parities](threshold-votes.md) allows a different binary table on every row for every voter. The final threshold has unrestricted real weights. Under equal prior probabilities for identity and nonidentity at the pivot, the proposed error bound is $1/(64T^8)$ for $T\le\exp(n^{1/3})$ terms including the intercept. Each class uses uniform eligible words with its prescribed pivot condition.

For polynomial $T$, two polynomial lists chosen before the vote retain at least half the error bound. This concerns one threshold. It leaves unrestricted circuit size open. The [finite checks](checks/check_threshold_votes.py) include a cancellation example with coefficients as large as $10^8$.

## Can a single final gate eliminate every positive?

[Nine slots and one exact loss](nine-slots-and-one-exact-loss.md) proposes a construction for hypothesis S in [One exact loss](one-exact-loss.md). The same prefix must preserve quadratic transfer even when extra observations are chosen later. The [six-slot supplement](six-pulse-slots.md) gives an alternative coefficient argument for the slot reduction.

- **Amplification.** On the stated host event, the proposed implication takes $\delta_{n^d}\ge n^{-d}$ to $\delta_{n^{D(d)}}=1$ at a larger polynomial budget. The existence of such a trace remains open.
- **Open question.** Equation (22) asks whether, for every fixed exponent, infinitely many sizes have probability below one half of producing a particular linear form in a prefix that preserves transfer. The seven public factors are sampled before the trace is chosen.
- **Anchored reconstruction.** For a supplied selector, exact XOR reconstruction can require exponentially many calls even when Boolean OR needs only two. The selector in this example uses the bit it is asked to expose.

[The degree threshold for the seven-factor mask](mask-threshold.md) asks what happens if the masked answer is supplied. Under the raw transfer and table hypotheses, even the entire space through row degree $6k-1$ preserves quadratic transfer. Degree $6k$ permits exact recovery. A separate example uses independent guard bits on designed hosts. Neither argument constructs the missing prefix in (22).

The [compiler checks](checks/slots/README.md) reproduce finite ranks, table identities and executions with nine or six pulse slots.

## Which observations survive a change of the row product?

[Seven private positions](seven-private-positions.md) constructs a signed extension on $A_5$ that preserves every observation of at most three adjustable blocks. Its 35-term example appears in §9. [Public recovery and pivot survival](public-recovery-and-pivot-survival.md) uses two coprime masses to obtain integer coefficients, then applies the construction down a tree of overlapping rows.

- **Public recovery (§§2–6).** The [solver](checks/recovery/public_recovery.py) recovers a prefix in the 55,936-clause example by checking all assignments at a two-variable boundary. On the 92,872-clause example it leaves all 16 candidates. A [separate certificate](selector-certificate.md) resolves that example by reusing one local refutation 48 times. The independent checker verifies a full model and excludes every selector except 15.
- **Pivot survival (§§7–15).** The proposed transfer allows $n^\beta$ rows per summand for fixed $3/4\le\beta<1$ under the stated tradeoffs. The row families must be chosen before the random host. The integer representation applies to covered columns on a fixed cylinder.
- **Paired executions (§§16–18).** The fixed switch and the modified involution have different supports. The larger batch estimate uses the modified involution. Both tests give necessary conditions for a loss.

The [reproduction guide](checks/recovery/README.md) separates the finite checks from the asymptotic claims. The negative lists can depend on the trace. The [finite-list question](finite-lists.md) asks for lists chosen before the trace.

## What does choosing a trace reveal about the true pivot?

[A cubic identity for the choice and the true pin](choice-and-the-true-pin.md) takes four public inputs. A chooser returns two product tables on a four-bit selector. When at most one input is negative, the correct four-bit answer must be exposed and the moment rank must stay below 16. The note studies what any such chooser must compute.

- **Detection.** Fixing three positives as anchors gives sound quadratic tests covering at least half the positive mass for a suitable position and anchors. If no positive is visible initially, a common chooser using $s\ge1$ products with affine table outputs implies $\delta_s\ge1/(2s)$.
- **Reconstruction.** Four fixed cubics sum to one on the usable table pairs and vanish individually when their own point is exposed. In at least two positions the true bit can be reconstructed by XOR over positive anchors. The number of anchors can be large.
- **Cost.** On the two balanced slices with $K=n/60$ a power of two, §7 gives a rank requirement even if each anchor triple uses its own trace. Section 6 uses [exponential sparsity](exponential-sparsity.md) for conjunction dictionaries.

The [certificate checks](checks/README.md) cover all 16,800 usable pairs. Degree two fails for the normalized identity in §4. The quadratic detectors in §3 remain valid. The general cost of constructing the tables is open.

## Which wires change when the hidden letters switch?

[Switching the hidden letters](switching-the-hidden-letters.md) interchanges the identity and a three-cycle throughout a balanced word. The true answer changes on every positive. Under the cell law, the two values of the [multiscale label](multiscale-relabeling.md) before and after this switch are jointly close to two independent uniform labels. The experiment requires the hidden word.

| Question | Proposed bound | Scope |
|---|---|---|
| Can an affine output recover the true bit? | An exact solver needs at least $n/1080-3/2$ independent wire differences modulo hidden degree nine. | Any host with $n=60K$ and $K$ a power of two. A free quadratic readout introduces an extra term for common wire values. |
| Can a single gate lose even one positive? | [Paired products](paired-products.md) requires $100b(k+3)>\lfloor n^{0.49}\rfloor$ for the pre-gate rank $k$ modulo free-cell degree $b$. | Typical random hosts, ordinary acyclic traces and free quadratic readouts. Both runs may have the same negative pin. |

The [finite calculation](checks/check_switch.py) checks all 1,770 unordered pairs of distinct group elements. Section 6 of the second paper allows the two runs to agree on specified public answers. Section 7 gives a trace with quadratically many independent changes and zero loss for the stated degree range. High rank alone does not force a loss.

## How many batches can interact in one test?

[Polynomially many interacting batches](polynomial-batch-interaction.md) raises the proposed limit from $\lfloor 0.001\ln n\rfloor$ to $\lfloor n^{0.01}\rfloor$ batches **per summand** of the final test. Each batch has at most $\lfloor n^{0.73}\rfloor$ rows. A summand can also use $\lfloor n^{0.49}\rfloor$ individual rows. The procedure can first query whole batches and individual rows adaptively under a separate budget. If the output vanishes under one pin's cell law, the proposed theorem forces it to vanish on the entire formal input space.

- Sections 4–6 bound how many prescribed row values enter a coefficient through the inverse matrix. The count uses disjoint slots for first visits and repeated hits. One degree cutoff then suffices for the argument.
- Section 7 gives necessary conditions for even one positive to be lost. It also allows different small query trees for different wires after a shared adaptive stage.

[A multiscale counterexample](multiscale-relabeling.md) starts with a fixed family of tests and constructs a new label **after** that choice, before the host is sampled. Six sums of majorities at different scales preserve the probability comparison even for a terminal test of low row degree. A single trace then eliminates all positives for the new bit at its last gate and none for the true bit. Each label has probability $1/60$ under each cell law. The estimate for the uniform balanced population is $1/60+o(1)$.

For an unrestricted target, see [Two finite lists, §§5.4–5.5](finite-lists.md). For each fixed integer $d\ge1$ and infinitely many sizes, set $k=r=n^d$. Condition (F) asks for lists chosen before the trace such that **every** trace of budget $r$ leaves a fraction strictly greater than $1-1/r$ of the listed positives in the span test. This would give $\delta_{n^d}<n^{-d}$. The results above cover restricted tests. The [five companion checks](checks/README.md) exercise finite examples.

## Adaptive queries and a 60-way control

[Adaptive queries to whole batches](adaptive-batch-queries.md) studies the true pivot. A procedure can choose its next batch from earlier replies, reading up to $\lfloor\kappa n^{0.27}\rfloor$ batches of at most $\lfloor n^{0.73}\rfloor$ rows and $\lfloor n^{0.46}\rfloor$ extra rows. At the end it can inspect the whole array through a restricted test. For a terminal test of row degree $b$, the proposed comparison factor between pin laws is $(60!)^{C'b}$, independent of the number of replies. Section 6.1 constructs two lists for traces whose terminal readouts all satisfy (11).

[A 60-way control on the original host](relabeled-pin.md) shows why the choice of label still matters. For the label $L$, one trace eliminates every relabeled positive at the final gate and preserves every true positive. The 60 classes have equal probabilities under the cell laws. The variant $L_*$ has exactly equal counts over all balanced words, with a fallback that can read the entire array. The explicit final-gate proof applies to $L$. A corresponding total loss for $L_*$ remains conditional on the compiler hypothesis.

Both arguments use a partition into cells of 60 hidden positions. A cell law fixes the permutation of the pin cell and chooses the others independently. It covers a subset of the balanced words. The [finite checks](checks/README.md) include adaptive transcripts, conditional sampling, rational weights and group actions.

## How many conjunctions does the true pivot need?

[Exponential sparsity for the true pivot](exponential-sparsity.md) studies $n=60K$ with $K$ a growing power of two. Take any fixed host. On the two balanced slices with pivot letters $e$ and $(1\,2\,3)$, an exact XOR of conjunctions of row tests accepting at most two letters requires $\exp(\Omega(n))$ terms. A pair of hidden reference words produces the same public input, while parity interpolation forces opposite values for any sufficiently sparse representation.

The count distinguishes the true pivot from the relabeled function in [Batch interactions, §11](batch-interactions.md). Section 5 of the sparsity note also gives a necessary rank bound for general traces. In particular an exact trace needs a wire of hidden degree at least $n/240$ on one slice for sufficiently large sizes in the sequence. Section 7 explains the limit of both tests. On typical hosts a linear-size prefix can generate exponential sparsity and many independent directions while losing no positives. The [finite checks](checks/check_sparsity.py) include a failure of interpolation at the degree boundary in a three-letter example.

[Counting tests in conjunctions with arbitrary row predicates](conjunction-volume.md) allows a test to accept any subset of the 60 letters. An exact XOR of conjunctions needs $\Omega(n\log n)$ test occurrences, counting a row separately in each conjunction that uses it. The bound also holds with a free quadratic in the conjunctions and all public indicators. Section 5 gives a rank condition on unrestricted acyclic traces. A tree of shared conjunctions in §6 shows why the occurrence count alone cannot give a superlinear gate bound.

[Sharing conjunctions in overlapping trees](shared-conjunctions.md) treats the tree control directly. Fix $0<\alpha<1/2$. Allow $o(n^\alpha/\log n)$ trees whose nodes are conjunctions of unary row tests, with distinct row names at the leaves within each tree. The trees may use the same rows. An XOR of polynomially many node values, plus an arbitrary raw polynomial of row degree $o(n^\alpha)$, has positive acceptance at most $\exp(-\Omega(n^\alpha))$ if it rejects all negatives on a typical host. Section 6 allows an initial adaptive choice of the trees. Section 7 gives a [common list](prediction-lists.md) for predictors that can abstain and must give the correct sign whenever they answer anywhere on the eligible promise. General products of the shared values can violate the local support condition.

[Arbitrary overlaps in an XOR of conjunctions](arbitrary-conjunctions.md) removes the restriction on the support families. On a typical host, the proposed proof requires more than $\exp((\ln n)^2/(2000\ln\ln n))$ conjunctions, with arbitrary unary tests and overlap, for exact recovery. After fixing frequently used outside rows, it takes two levels to reduce the number of terms. Section 8 covers a free quadratic readout and gives a mass bound when the intermediate wires admit short representations on the negatives. A separate prefix produces many independent values outside every small dictionary on the actual negative promise while losing no positives. The unrestricted circuit bound remains open.

[Shared products of global affine tests](shared-products.md) allows an initial XOR to use every public row. The proposed lower bound is $\Omega(n^{10/7}/(\log n)^3)$ distinct AND gates for shared conjunctions followed by a free quadratic. For arbitrary circuits, Appendix A tracks a substitution that changes the output. Appendix B bounds the rank needed at a single intermediate wire even with separate dictionaries per wire and pin. Section 7 explains why high representation cost alone does not force high gate cost.

[Two closures for XORs of conjunctions](two-closures.md) proposes a term budget of $\exp(\kappa(\ln n)^2)$ for some fixed $\kappa>0$, with an additional raw polynomial of row degree $\lceil n^\alpha\rceil$ for fixed $0<\alpha<1/2$. The list of possible terms shrinks at every step. Even given a polynomial dictionary of conjunctions, an exact decoder with a free quadratic readout then needs $\Omega(\ln n)$ further products. The [checks](checks/check_two_closures.py) test the two closures, private differences and anchored substitutions.

[Joint tests on public rows](joint-tests.md) allows a different matching of row names in each product. For any fixed $0\le\gamma<5/7$, each row can have $O(n^\gamma)$ partners across the representation. The proposed transfer covers the high-rank prefix of [Arbitrary overlaps, §8.3](arbitrary-conjunctions.md) and its quadratic readouts. Without the partner bound, §7 finds many distinct outside rows paired into a small set at a gate whose substitution changes the output, assuming the stated descriptions on negatives. The [checks](checks/check_joint_tests.py) include the failure of imposing equalities only on frequent rows.

[Production paths at a substitution that changes the answer](production-paths.md) stops at wires with short descriptions on the negatives by polynomially weighted conjunctions of unary tests. The proposed argument locates a change of answer and counts distinct nonterminal ANDs leading to it. Either many such gates combine two high-degree signals or a long path uses low-degree inputs. Section 4 constructs both patterns in a short computation with no loss. The unrestricted circuit bound remains open.

[A second term and the supports left after cancellation](second-term.md) studies pair tests with no partner bound. In a sound sum, almost all rows of a medium-size weighted matching must occur together in the host closure of another term of comparable size. Section 4 works directly with the surviving coefficients of a gate discrepancy. At each scale it requires an extension of a given closure or exponentially many higher supports. The [checks](checks/check_second_term.py) include weighted tables and cancellation on small cubes.

## Two ways to test general traces

The [finite-list criterion](finite-lists.md) asks for two lists, one per class, fixed before the trace. A positive survives if its vector of quadratic moments lies in the span of the listed negative vectors. The [exact-loss criterion](one-exact-loss.md) keeps the entire promise and asks whether the first nonempty loss can eliminate every positive.

| Manuscript | Main point | What remains to check |
|---|---|---|
| [Two losses](two-losses.md) | Under the row-degree, identification and enlarged transfer hypotheses, a solver yields one loss missing only polynomially many positives, followed by a cleanup loss. | The [proof supplement](proofs/two-losses.md) separates ordinary and enlarged transfer on 16 points and gives a local test for affine compression. |
| [One exact loss](one-exact-loss.md) | Binary averages over decoder fibers and gluing across disjoint row blocks remove the cleanup step under A and S. | The same prefix must support extra raw observations on a restriction that removes extra negatives while keeping all positives in the reference region. The external compiler argument is unverified. |
| [Two finite lists](finite-lists.md) | For $m$ input bits and budget $r$, seek $4(m+r+1)^2$ distinct points per side with over a third of the positives surviving every whole trace. Theorem 1 and its converse bound use no slot compiler. | Existence of the lists for general polynomial budgets is open. Failure at a fixed polynomial budget for all large sizes gives a nonuniform upper bound on this promise. |
| [Batch interactions](batch-interactions.md) | On the ordered-product host, bounded interactions and covers by sound rectangles face separate obstructions. Section 11 compares two labels on the same balanced words. | The trace has a first total loss for the new label and zero loss for the pivot. Neither restricted bound settles unrestricted traces. |

For a lower bound via [equation (3)](finite-lists.md), one needs the two lists for every fixed exponent $d$ at infinitely many sizes for that $d$, with $r=n^d$. Even the unrestricted linear budget $r=n$ remains open. Under A and S, [equation (2)](one-exact-loss.md) gives a different target with the same asymptotic quantifiers. Each single loss must miss at least one positive, which can depend on the trace and gate.

## What a polynomial solver would imply

Start with [§§1–2 of the constant-cover note](constant-cover.md). A loss is a set of positives leaving the survivor set at one gate. A cover in these two papers takes a union of such losses from possibly different traces. The full negative set is used for every loss.

| Argument | Conclusion proposed for review | Dependency |
|---|---|---|
| [Eight or nine differences](differences.md) | No positive is lost through $\lfloor c n^{5/7}\rfloor$ gates. Small consistent quadratic systems have balanced solutions at each prescribed pin. | The [supplement](proofs/differences.md) examines rank extraction and proposes extensions to fixed products and prediction lists. |
| [Exceptional addresses](exceptional-addresses.md) | For every selected positive set, one loss misses at most a polynomial remainder plus a $2^{-\Omega(n^{5/7})}$ fraction under a polynomial solver. Section 9 gives a finite-list criterion. | The long addresses use the quadratic-system estimate and the independent-slot premise S. |
| [Constant cover, Theorem A](constant-cover.md) | Repeated tables give a proposed equivalence between a polynomial solver and a cover by an absolute constant $J$ of losses of polynomial-size traces on typical hosts. | The 28-slot premise in §2, called S in the other paper, is unverified here. The small-slice argument uses Theorem B. |
| [Constant cover, Theorem B](constant-cover.md) | A trace of arbitrary length preserves every positive if each produced bit on balanced negatives has row degree at most $\lfloor D/2\rfloor$ for $D=\lfloor c'\sqrt n/\log n\rfloor$. | Section 8 uses balanced blocks, closure and private differences independently of S and phase comparison. |

The outstanding condition in (13) of the last note asks whether for each fixed $d\ge1$ there are infinitely many sizes at which **every** choice of $J$ losses within $n^d$ gates misses a common positive. The point can depend on all the traces. A result for the uniform balanced law alone would have different quantifiers. No separation of complexity classes is claimed.

The [earlier counterexample](cover-counterexample.md) addresses a different cost. It makes a single rare loss expensive to dominate by a sound nonnegative function measured in quadratic-phase weight. That result is compatible with the new conditional arguments about unions of losses.

## Following one positive through a trace

For a fixed pin, a positive word has the identity letter there. In the following notes $\delta_r$ minimizes the largest probability lost in any one normalized step through $r$ gates. The distribution is chosen first. Changing it from one trace to the next would change the problem.

| Manuscript | Main argument | Supplement for review |
|---|---|---|
| [How much can one gate eliminate?](one-gate.md) | Relates exact recovery to the one-step loss inequality and gives a detector for at least half the lost mass. | [Cubic isolation, sharp detection and balancing](proofs/one-gate.md) |
| [Loss and masking](loss-and-masking.md) | Corrects the balanced law at a fixed pin and proves survival through $\lfloor c n^{4/7}\rfloor$ gates on typical hosts. | [A proposed extension to $\lfloor b n^{2/3}\rfloor$ gates](proofs/loss-and-masking.md) |
| [The cover counterexample](cover-counterexample.md) | A trace of $O(n^{8/9}\log n)$ gates has a loss violating the proposed phase-weight threshold even when a sound cover may accept extra positives. | [An $O(n^{7/8})$ construction, exceptions and exact cost $7/6$ in the ten-bit model](proofs/cover-counterexample.md) |

The two uses of **Section 7** are distinct. The counterexample concerns §7 of [Loss and masking](loss-and-masking.md). The [earlier shortcut](section-7.md) concerns weak prediction in §7 of [Checking the last implication](last-implication.md).

The relevant thresholds measure different events. Losing a positive at one gate can happen before a circuit recovers the answer on every word. Even a nonzero minimax loss can be far smaller than $1/r$. The lower bound for exact recovery below is compatible with both phenomena.

## From weak prediction to exact recovery

For a fixed hidden position, the target bit records whether its letter is the identity of $A_5$. Production cost counts each AND feeding a later AND once. XOR, fan-out and the terminal quadratic readout are free. The first three manuscripts below develop the prediction bounds. The next two study the cost of computing and sharing intermediate values. The last note counts the public indicators reaching one output.

| Manuscript | Main point | Further arguments under review |
|---|---|---|
| [A shortcut in Section 7](section-7.md) | A polynomial list with a constant correlation guarantee suffices for inversion when one algorithm works for every eligible word on typical hosts. | [Shared samples and reconstruction](proofs/prediction.md) |
| [Global prediction](global-prediction.md) | Per-sign bounds for adaptive modular sums, exact counts and threshold queries. The cyclic group gives a control on the same host. | [Answer domains and covariance](proofs/prediction.md) |
| [Quadratic certificates](quadratic-certificates.md) | Comparison with independent public rows gives a worst-case certificate length bound and limits affine guesses for internal values. | [A separate extraction scale of order $n^{4/7}$](proofs/quadratic-certificates.md) |
| [State production](state-production.md) | A quadratic decoder characterizes production cost. On a fixed class a shared producer can be optimal, and the label cost differs from full recovery by at most $m$ gates. | [Linear outputs, unions of classes and the fair-prior $7/8$ bound](proofs/state-production.md) |
| [Parity repair](parity-repair.md) | A collision outside the promise yields an eligible parity witness, a deterministic bound for exact recovery and an adaptive preprocessing tradeoff. | [Disjoint certificates, residual costs and lists fixed in advance](proofs/parity-repair.md) |
| [How many indicators must reach the pivot?](indicator-support.md) | On every host the exact eligible bit needs at least $5.3277n-O(1)$ binary gates on the 59 indicators per row. | With preprocessing of $n$ fixed indicators, the remaining production cost exceeds $n/2500-2$. The support count alone stops at linear order. |

Each manuscript defines its own label. The residual label in Section 7, the cubic construction in State production and the two parity classes use different functions of the public rows. In particular, the fair-prior approximation guarantee belongs to the cubic construction.

For the shortest route to the exact result, read §§1–3 of [Parity repair](parity-repair.md). With $a=\lceil n/120\rceil$ and $k=\lceil n/54000\rceil$, the proposed bound for all sufficiently large $n$ and every host of ordered nine-letter products is

$$
\Pi(f)\ge\left\lceil\frac{n-a-2k+1}{9}\right\rceil-2.
$$

Sections 4–5 explain how one gate can eliminate all witnesses on either fixed class while a certificate survives on the full promise. The [additional counting argument](proofs/parity-repair.md) shows that even exponentially many disjoint certificates can disappear together. Section 6 allows adaptive raw reads before the circuit starts. The exact bounds use interpolation directly. Only the optional comparison of the two classes uses the earlier distributional estimate.

## Earlier work on the nine-letter host

For $100n^2$ independent ordered rows of nine distinct indices, each public value is a product of hidden $A_5$ letters. In [Choosing the initial letters](choosing-initial-letters.md), the schedule uses the row indices alone. Rows with seven known and two unknown letters give edges of a graph. Guessing one letter per selected component allows recovery along its spanning tree. A fresh scan completes the word, and all products are checked.

| When the seed positions are chosen | Proposed order of the number of seed letters |
|---|---:|
| A prescribed set independent of the host draw | $\Theta(n^{6/7})$ |
| After seeing the host indices | $\Theta(n^{6/7}/\log n)$ |

The upper bounds use single-row propagation. The lower bounds allow any deduction of a single letter from the known letters and at most $c n^{5/7}$ raw rows per step, for sufficiently small absolute $c$. These are paper arguments on a typical host. The improved enumeration gives time $60^{O(n^{6/7}/\log n)}\operatorname{poly}(n)$ on every valid input there. A bound on the number of seeds does **not** bound the running time of an unrestricted solver from below.

[Checking the last implication](last-implication.md) explains the problem with extending local lower bounds. A class of hidden words can have the same local laws as the uniform cube and still admit uniform polynomial-time inversion. The class has vanishing mass. On the full cube, finding a polynomial list guaranteed to contain the residual label would suffice for polynomial-time recovery on the eligible promise. Whether such a procedure exists is open.

## Keep the observation models separate

| Manuscript | What the decoder receives | Result under review |
|---|---|---|
| [What row order costs a binary inverter](swap-price.md) | Rounded block sums from independent rows and tables, with one fair order bit per row | Bounds on description bits and native gates for decision, search and equality at two input indices. Once the signs are public the description argument has reached its limit. |
| [One fixed bit](one-fixed-bit.md) §§1–7 | An explicitly designed system of balanced tables and repeated product rows | A verifier encoded into one ratio bit under global separation. Variable descriptions lead to the zero-or-one-solution SAT promise. The universal claim about efficiently generated separating families is equivalent to P = UP. |
| [One fixed bit](one-fixed-bit.md) §8 | The independent swap experiment with a separate circuit for each ordered pair | Conditional on the swap estimates, a positive density of pairs need large circuits. A prescribed pair gets a constant-probability guarantee. |
| [Checking the last implication](last-implication.md) and [Choosing the initial letters](choosing-initial-letters.md) | All raw products on the iid nine-letter host | An obstruction to extending local reasoning, and a search upper bound with a matching seed count in the specified deduction model. |

The constructed verifier does not give a hardness reduction to a typical iid host. Conversely, an information bound on a list prepared before the swaps leaves open computation with known order.

## Background and proof dependencies

The [repository host map](../../HOST-MAP.md) is the reference for results already incorporated on the main branch. The following notes collect the subsequent paper arguments and their controls.

| Note | Role in the argument |
|---|---|
| [01 · M2 calibration](notes/01-m2-calibration.md) | Sample a separating core, search with extension queries, verify the full word. |
| [02 · Algebraic immunity and transport](notes/02-algebraic-immunity-and-transport.md) | Separate low-degree functions on a product fiber and locate a nonlocal return. |
| [03 · Restricted circuit bounds](notes/03-restricted-circuit-lower-bounds.md) | Identify where read restrictions or the cost of communication enter. |
| [04 · Completion and four gates](notes/04-completion-and-four-gate-threshold.md) | Account for shared predictions and state the extra private-region hypothesis. |
| [05 · Isolating witness search](notes/05-isolating-witness-search.md) | Compare minimum completion costs with and without a compatible witness. |
| [06 · Order-sensitive counting](notes/06-order-sensitive-counting.md) | Control probes conditional on success and compare $A_5$ with $C_{60}$. |
| [07 · Compressed oracle calls](notes/07-eliminating-compressed-oracle-calls.md) | Simulate narrow questions to the same host, including on rejected inputs. |
| [08 · Local extraction](notes/08-obstruction-to-local-extraction.md) | Hide inversion from short fixed lists of wire observations using rounded sums. |
| [09 · Research status](notes/09-research-status-and-next-steps.md) | Record sufficient targets, counterexamples and the proposed time–space direction. |
| [Additional proof details](notes/proof-details.md) | Expand the closure, dependence, counting and joint approximation arguments. |

## Increments 24–32 and overlap with earlier work

[PR #57](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/57) tracks the earlier rank-two manuscripts. [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results into HOST-MAP and Lean. The links below preserve the manuscript-level derivations, experiments and caveats. Where the sources overlap, use the reviewed repository statement for its exact scope.

| Increment | Material in this collection | Earlier coverage |
|---|---|---|
| [24](increments/Kernel-R-increment-24-symbolic-boundaries-and-free-consensus.md) | Symbolic paired counts and free-valued consensus | Continues the paired model of #57. |
| [25](increments/Kernel-R-increment-25-one-sample-verification-magnification.md) | Sample magnification and verification experiments | #59, §1.12 and [OneSample](../../../lean/OneSample.lean) for selected lemmas. |
| [26](increments/Kernel-R-increment-26-circuit-counting-and-chunk-threshold.md) | Circuit counting, calibration, two-chunk decoder | #59, §1.12 and [ChunkThreshold](../../../lean/ChunkThreshold.lean). |
| [27](increments/Kernel-R-increment-27-derived-word-and-masked-verification.md) | Solvable controls and masking | #59, §1.12 and [DerivedWord](../../../lean/DerivedWord.lean). |
| [28](increments/Kernel-R-increment-28-linear-core-and-puncture.md) | Linear core, punctures and star reading | Additional manuscript and checks. |
| [29](increments/Kernel-R-increment-29-degree-four-annihilators-and-claw.md) | Degree four, exceptional cycles and the claw | #59, §3.2⁗ and [DegreeFourLocal](../../../lean/DegreeFourLocal.lean). The exact result uses $\operatorname{Hom}(G,K^+)=0$. Perfectness is sufficient but unnecessary. |
| [30](increments/Kernel-R-increment-30-high-stretch-immunity-and-easy-core-control.md) | High-stretch immunity and an easy decoding core | Additional manuscript and checks. |
| [31](increments/Kernel-R-increment-31-robust-transport-and-conditional-wires.md) | Robust transport and conditional approximations | Uses the hypotheses of Note 02. |
| [32](increments/Kernel-R-increment-32-exact-swap-norms-and-random-chain-contraction.md) | Exact swap norms and chain contraction | Local operator argument for Note 03. |

## Verification

Run the [finite checks](checks/README.md) from this directory with Python and NumPy.

~~~sh
python3 checks/run.py
~~~

The [source map](SOURCES.md) identifies the original sections, translations, missing companion programs and independent replacements. The runner checks 66 programs, nine JSON comparisons, thirteen transcripts and one DIMACS example. The notes have no new Lean certification. In particular, the host probabilities, asymptotic lower bounds, complexity reductions and uniformity arguments require mathematical review.
