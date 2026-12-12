# Kernel R · Reading the forced bit from failed runs

*Research note for review · 12 December 2026 · Paper arguments and executable checks*

**Result.** In the [two-read construction](../honest-rewrite/README.md), the number of missing writes is a quadratic function of the chosen inputs. On a pair of 19-variable examples, every one of the 191 calibration trials fails, yet comparing three minimum cuts identifies the forced bit in both cases. Both branch bounds are strictly negative.

**Limit.** The polynomial test can abstain. A [six-clause example](#5-counterexamples-and-limits) shows why choosing the smaller bound would be unsound. The exact search can take exponential time. These arguments leave P versus NP open.

## What is actually supplied?

Use the corrected two-recorder construction of [§7 of the preceding note](../honest-rewrite/README.md#7-a-single-missing-port-with-no-prescribed-location), including the repeated reference pair. The public data controls consist of T, F and N complementary pairs, including any auxiliary pairs. For a word x, send T and the selected member of each pair, then F with all other members. Each trial starts from the same trained X. The observer retains just the number H(x) of target writes missing at the end. In the public model the observer can simulate these experiments. This is a more restricted measurement interface. The mark is the first coordinate unless specified.

Every such word fills all compulsory monitors and leaves exactly one reporter short. A required split S leaves one more hole precisely when all its data lines arrive together. Optional monitors for nonrequired splits are already full. Consequently Q(x) = H(x) − 1 is the number of failed splits. A successful word has Q=0. By the repeated-anchor proof, every one-hole path gives such a word, allowing reversal of the two reads. The promise is that the zero set is nonempty and the mark agrees across it. Arbitrary single attempts outside this family of experiments are unnecessary.

This note gives a polynomial-time predictor which can abstain, a proof explaining why it can decide even when neither of its two branch bounds refutes that branch, and an exact algorithm with a measured exponential parameter. The distinction between choosing a trial and merely observing a random result is quantified in §6.

## 1. Recover every score with quadratically many trials

Represent a line by its side of the partition, as a spin u in {−1,+1}. Complementary lines have opposite spins. T and F are constants. The failure indicator of a triple u,v,w is

    (1 + uv + uw + vw) / 4.

For pairs it is (1+uv)/2 and for a singleton it is 1. Thus on Boolean coordinates, after reducing squares, Q has the form

    Q(x) = c + sum a_i x_i + sum b_ij x_i x_j,   i < j.

This remains true for auxiliaries as long as their signs are directly chosen. Use the zero word, each single change and each pair of changes. Subtract the baseline to obtain the linear coefficients. The mixed difference Q(e_i+e_j) − Q(e_i) − Q(e_j) + Q(0) gives b_ij. This takes 1+N+N(N−1)/2 trials. A trial is two reads. The predictor receives just these named choices and counts. No successful trajectory is needed during this calibration. This reconstructs the score function, which is distinct from finding its zeros.

## 2. Compare the branches without needing either separate bound to be positive

Give each bit two rails u_i,v_i. Call a pair definite if it is (1,0) or (0,1). A physical word x lifts to (x,1−x). Construct an integer function G starting at 2c. Add

- a_i (u_i+1−v_i) for each linear term,
- b_ij [u_i u_j+(1−v_i)(1−v_j)] when b_ij is negative,
- b_ij [u_i(1−v_j)+(1−v_i)u_j] when b_ij is positive.

On physical words G=2Q. Every mixed coefficient of G is nonpositive. Write a term −w pq, w positive, as w p(1−q)−w p. The first term is a directed cut cost from p to q with bit one on the source side. Positive linear terms use arcs to the sink. Negative linear terms use arcs from the source with a constant adjustment. Pin a rail with capacity one larger than the total original capacity. Thus three polynomial-time minimum cuts give L, the unconstrained minimum, and L0,L1, the minima with the marked pair definite on each side. The code uses integer shortest augmenting paths. There are polynomially bounded capacities here, so even one integral unit per augmentation suffices for the time bound.

**Pasting rule.** If Lb=L, there exists a zero with mark b whenever a zero exists. In particular if exactly one side attains L, choose that side on a forced instance. This conclusion can hold when L0 and L1 are both strictly negative. Positivity of the rival bound would be sufficient separately.

**Proof.** Write `z* = (1−v,1−u)` for the order-reversing involution. G is invariant under it. A negative product obeys

    G(a AND b) + G(a OR b) ≤ G(a) + G(b)

term by term, with equality for affine terms. Let z attain L with the marked pair definite on b. Both z and `z*` minimize. Their meet p and join `p*` also minimize. On the marked rails p and `p*` agree. Start with any physical zero t. Replace it by

    t' = (t OR p) AND p*.

Joining with a minimizer cannot raise the value, by the inequality and the lower bound L on the meet. Meeting with a minimizer cannot raise it either. Because `p ≤ p*` and `t = t*`, distributivity gives `t' = (t')*`. Hence t' is a physical word. Its nonnegative score is at most that of t, so it is a zero, with the marked bit b. The algorithm uses no t. Its existence is the only use of this part of the promise. End of proof.

A minimum with both marked rails equal supplies no such conclusion. If neither pinned value attains L, a strictly positive pinned value still excludes that side. Comparing which negative value is smaller without the equality test is unsound, as §5 demonstrates.

**Propagation.** Repeat the tests on any other coordinate. Even if that coordinate is unforced, choosing a side attaining L preserves at least one zero. If both sides attain L, either is safe. If only one side has a nonpositive bound, it is necessary whenever a zero exists. Substitute the choice in Q, renumber, and repeat. A zero left in this restriction is still a zero of the original instance. Thus the original forced mark is preserved. At most N rounds with at most 2N+1 cuts per round are needed. No new experimental count is required.

## 3. Exact search after abstention

Let k=max(0,−L). Prune when L>0 or both pins of a coordinate have positive bounds. Apply all safe choices as above. If no such choice is available, branch on one coordinate. Both pins now strictly raise the integral bound, and both are nonpositive. In particular each branching level spends at least one unit of k.

Restriction commutes with the displayed doubled formula. Pinning a definite pair turns each incident term into the doubled affine term or zero and leaves all other pair coefficients unchanged. Consequently the recomputed optimum is the previous pinned optimum. This proves an exact 2^k times polynomial bound, with polynomial space using depth-first search. At any leaf verify the assignment on Q. The code uses the first remaining coordinate and tries zero first. No upper bound logarithmic in the input size is obtained for k.

## 4. A family decided by failures alone

Use bits X_0,...,X_n with X_0 marked, a bypass g, and n further bits r_i. Enforce each equality X_(i−1)=X_i by the two implications, also require ¬g, the clause g OR [X_n=s], and unit clauses r_i. Here s is zero or one. Every clause has width at most two and is represented by its literals together with F as a split set. A two-hole path for either mark is obtained by setting the entire chain to that mark, g=1 and every r_i=1. It misses only the unit ¬g and one reporter. Every one-hole solution has X_0=s.

To make both separate bounds negative, attach three fresh triples (a,b,c), requiring each to split, with the extra clause ¬g OR a for each triple. On the two supplied paths use (1,0,1) for each triple. The score for a triple is

    1−a−b−c+ab+ac+bc.

Its doubled minimum is −1. To see the lower bound it suffices to check 64 rail choices. Both all-zero and all-one rails attain −1. The doubled equality cost is the sum of absolute differences on the corresponding rails. The guarded terminal cost is the sum of two directed cut penalties, one on each rail pair, as are the additional binary clauses. In this example no two interactions of opposite sign have been combined. With g definite zero and the chain on s the base cost vanishes and all three triples achieve −1. With X_0 fixed opposite to s, each of the two rails must pay at least one unit along the chain, at the guarded endpoint or on the unit fixing g. The bound is attained by keeping the chain constant and paying at the terminal. Thus the three minima are (−3,−3,−1) or (−3,−1,−3).

For n=4 the actual compiled network has N=19 variable pairs. Its 191 calibration words all fail. The smallest measured H is 6 or 7, respectively, against a target of 1. The predictor, which is passed only the counts, returns the correct bit both ways. A successful word is exercised separately after the prediction for validation.

## 5. Counterexamples and limits

The initial 720 seeded small split systems contain 204 forced cases. The single pass decided 203. In the remaining case the bounds were (−3,0,0). Coordinate four had bounds (−3,−1,2). Setting it to zero left (−1,2,0) at the mark and settled the last example. These are development tests. The sample was used while designing the rule.

We then tested a fresh adversarial formula. Signed integers name literals.

    ( 1, 3,−2)   (−3,−1, 2)   ( 3,−1,−2)
    (−2,−3,−1)   ( 1,−3, 2)   ( 3,−1, 2)

The only solutions are 000 and 011. Compile with the actual gap.bypass and use its known unit to set g=0. The bounds are (−6,−1,−2). The smaller pinned value would give the wrong answer. Propagation finds no safe first pin. Exact search recovers zero for the mark and the original network verifies the returned trajectory. This test is intentionally included.

**An exponential search tree for the specified algorithm.** Use a unit x, represented by {F,x}, and k arms of two triples (x,a_i,b_i) and (a_i,c_i,d_i), with private variables. For k≥3 this connected system has the forced value x=1. The following lower bound concerns this unit-and-triples system alone. The bound triple is (1−2k,2−k,−k). All-inconsistent zero rails pay one for the unit and gain one per triple. Pinning x loses one negative unit per incident triple. Pinning a private variable spoils at least one triple's minimum. The unit cannot improve while x is indefinite. No variable can attain the same minimum with a definite pair. Neither pin of a private bit has positive bound, for example set x definite true and extend that bit to a splitting assignment. Both pins of x also have nonpositive bounds.

In the wrong branch x=0, each first triple is the nonnegative penalty (1−a_i)(1−b_i). Its minimum can be attained with b_i=1 and a_i indefinite. After propagating these choices there are k disjoint triples plus the constant one. With r untouched triples the doubled bound is 2−r. Either pin of a fresh triple loses exactly one negative unit. The residual pair is a binary clause and can be settled for free. While r≥3, both children are explored because no solution exists and the other untouched triples keep the child bound nonpositive. At r=2 positive pinned values allow pruning. Hence the wrong branch generates 2^(k−1)−1 recursive nodes. This is a limit of the implemented search order and bound. The explicit unit or component analysis solves that family immediately by other methods. It gives no lower bound for arbitrary algorithms.

## 6. What is lost if the other choices are not recorded?

Return to the chain in §4 without the extra triples. A blind trial picks all bits except the mark uniformly and independently, then reports the two counts for the two marks using the same random tail. The observer sees neither the chosen tail nor the program, wiring or training states. This is a restriction on the experiment only.

Let Y_1 denote X_1. It is revealed by which of the two counts is larger. Remove the unavoidable reporter cost and take the smaller count, obtaining Z. When g=1 the distribution is independent of s. When g=0, given Y_1=e the n remaining chain and terminal failures are uniform subject to parity e XOR s. Add the independent binomial noise from the n units r_i. The joint probability difference between s=0 and s=1 at fixed e therefore has generating polynomial

    (−1)^e (1−z)^n (1+z)^n / 2^(2n+1).

The normalization includes the probabilities of g=0 and Y_1=e. Summing the absolute coefficients over both e and dividing by two gives total variation 2^(−n−1). In q independent blind trials total variation is at most q times this value by telescoping the product distributions. Constant advantage requires exponentially many such trials. Named interventions and public access are outside this bound. This distinction is essential.

## 7. Run the tests

    python3 -B probe.py

Python 3.10 or later, standard library. The checks use the neighbouring [honest-rewrite](../honest-rewrite/README.md) directory. Use `--source` to choose another checkout of that directory. [read_bit.py](read_bit.py) implements calibration, the three comparisons, repeated safe choices, and the exact search. [probe.py](probe.py) uses the network for the chain checks, the fixed-apparatus cases and the six-clause counterexample. It uses direct split scores for the larger enumerations. The [recorded output](results.txt) includes the counterexamples. The tests use zero-based internal coordinates, with printed variable labels starting at one.
