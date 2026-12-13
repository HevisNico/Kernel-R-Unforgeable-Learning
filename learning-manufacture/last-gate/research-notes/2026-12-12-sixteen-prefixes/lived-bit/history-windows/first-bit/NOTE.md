# Who chooses the first useful bit?

*Research draft · 13 December 2026 · [PDF](first-bit.pdf) · [Reproduction](README.md) · [Earlier counting argument](../partial.md)*

Give the algorithm every rule, both old histories and the freedom to choose which coordinate to predict. Can the algorithm avoid doing the hard part by picking an easy coordinate?

## 1. Main idea

Run two computations whose local Boolean values are expressed relative to a rotating origin. Close them into a loop. The other computation sets the absolute colour of every wire, including auxiliary wires. A public rule then turns each eligible M2 reading into a test of one colour.

### A test for the role of experience

Suppose two different successful runs are possible. A fixed guess can score 26/27 if each challenge may be explained by a different run. Require agreement with one witness across challenges and the blind score falls to 2/3. Section 8 calculates both probabilities. The difference is which run has to explain the data.

### Three different claims

| Setting | Proposed result | Where it stops |
| --- | --- | --- |
| Two public challenges | Any inverse-polynomial advantage over 2/3 on every uniquely satisfiable formula gives a randomized SAT solver with one-sided error. | Equivalent to NP = RP under the stated guarantee. |
| Explicit easy family | At any fixed depth, polynomial-size circuits with AND, OR, NOT and one prime modulus cannot beat 2/3 by a fixed constant on average. | A circuit with modulus 6 succeeds exactly on this family. |
| All paired verifiers | A constant advantage above 2/3 on every unique pair yields nonuniform circuits for SAT with one parallel layer of selector calls. | The general circuit lower bound remains open. |

The 2/3 score is attainable. Pick a colour uniformly and say the selected variable for that colour is zero. Exactly two of the three answers work. An individual answer can be wrong. Even a high score need not certify that any given choice is safe.

**What this means for P versus NP**

The obstacle is to find a dependence on the successful assignment even when the answer address can move. Loss of historical information alone cannot prove a time bound. This note gives a restricted lower bound and reductions. It does not show P ≠ NP or P = NP.

This is a research draft for review. No formal verification or priority claim is made. The checks use discrete M2 and require no physical assumptions.

[Kernel R · PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66)  · [Cook · SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [Clay · Open problem](https://www.claymath.org/millennium/p-vs-np/)

## 2. What counts as a useful choice?

The actual past can be ambiguous. Here a correct answer only has to extend to some full repair. We focus on instances that admit just one normalized repair.

### The public data

An M2 lesson fills all its ports if they are empty and stalls otherwise. Two supplied orders reach the full target. Remove their last writer, reset to empty and allow a new repair. In the PR 66 construction a normalized order chooses one writer per adjacent pair. In a successful order the first lesson writes and the second stalls. Each triple in the main part fills seven ports. A first gain is the number filled by the first pair of that triple, either two or three.

The input may include the source system, all supports, the old recordings, the prescribed coarse totals, the one-hole failed trial and the labels described below. The successful orientation and its refined gains are absent. An algorithm can simulate any polynomial number of new trials in polynomial time when each trial has polynomial length and the rules are explicit.

### The exact-one interface from PR 66

A row of two or three signed Boolean literals on distinct variables requires exactly one true entry. For n variables, p two-literal rows and q three-literal rows, the unpadded construction has

**g = 3n + 3 + 18p + 45q  ·  C = 2 + 6p + 9q**

Satisfying words correspond one to one to normalized repairs. A known list of C gains is fixed by the construction. Each other position has a public signed literal L and gain 2 + L. Each input variable has its own indicator positions. These facts use the specific winner and slack order in the linked compiler. For an exact-one row the winners are its literals. A slack for two different positions is either zero or the remaining literal. The linked proof checks the extra pair clauses too.

**The selector**

Give one position outside that list and its gain. Equivalently give a Boolean coordinate of the exact-one system and its value. Convert either answer to the other using the labels. If a method returns C + 1 distinct correct readings, take the first one outside the list. We allow any coordinate, including auxiliary bits.

On the full family a deterministic polynomial-time exact selector exists iff P = NP. Pin its value, simplify and repeat. Each correct pin preserves at least one solution. An inconsistent system cannot become consistent by fixing a variable. The algorithm must halt on every input.

The linked proof reduces 3-SAT to these rows using a winner and a slack for each literal occurrence. Conversely a polynomial-time SAT decision procedure can test the two extensions of every prefix and recover a full solution.

[Exact-one proof](../partial.md) · [Labels](../partial.py) · [M2 compiler](../history_windows.py) · [Opening argument](../../history-audit.md)

## 3. Give every wire a rotating origin

Work in the integers modulo three. A colour X consists of three Boolean indicators. Exactly one is true. Its index is the value of X. A local Boolean x is represented by X = U + x, where U is the origin of its stage.

### Two operations implement the construction

Write E for an exact-one row. To set A = sB + d, with s equal to 1 or −1, use E(A[c], ¬B[s(c−d)]) for c = 0,1,2. The two colour vectors are distinct. To require A − B ≠ d, use E(A[c], B[c−d], S[c]) for each c with fresh slack bits S[c]. Exactly one colour is missing from A and B + d. It selects the true slack. All three slack bits rotate with the stage.

Require U − X ≠ 1 for a Boolean wire. Fix a public input by equating it to a shift of U. A free witness wire has only the Boolean restriction. NOT uses two Boolean wires of different colours. Acceptance equates the verifier output to U + 1. Use distinct copies if two names would coincide.

### A rigid AND gate

For Boolean X, Y, Z and a fresh unrestricted colour H, impose these five exclusions.

**X−Z ≠ 2      Y−Z ≠ 2      X−H ≠ 1      Y−H ≠ 2      Z−H ≠ 2**

Subtract U throughout. The only possible quadruples (x, y, z, h) are (0,0,0,0), (0,1,0,0), (1,0,0,2) and (1,1,1,1). Thus z = xy and the extension is unique.

### Emit a trit a as the colour U + a

Compute the two Boolean outputs P = [a ≠ 0] and Q = [a = 2] relative to U. Introduce unrestricted colours Z, R, S. Each triple (A,B,d) below means A − B ≠ d.

**(U,R,2)    (U,S,1)    (P,Q,2)    (P,Z,1)    (P,S,2)**

**(Q,Z,1)    (Q,R,1)    (Z,R,2)    (Z,S,1)    (R,S,1)**

With U subtracted, the only rows (p,q,z,r,s) are 00000, 10101 and 11220. Check by trying the 27 triples (z,r,s) for each Boolean pair. This rejects 01. Hence Z is the required output. Both gate tables are checked independently by enumerating signed exact-one rows.

[Row format](../partial.md) · [Circuit-to-SAT background](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)

## 4. Close two computations into a loop

Each stage checks a witness and produces a trit. For fixed valid local data, the only freedom before closure is the origin. No constant-colour wire is supplied.

Let the outputs be U + a and V + b. Set V equal to the first output and U equal to the negative of the second, using the binary rows from section 3. These two equalities determine both origins uniquely.

**V = U + a,   U = −(V + b)   ⇒   U = a + b,   V = b − a**

For example, set a = 1. As b runs through 0, 1, 2 the left origin runs through 1, 2, 0. A wire carrying a known local one now has colours 2, 0, 1. Even this public input has no constant absolute indicator.

For each pair of accepted witnesses the two stages extend uniquely. Every solution restricts to such a pair. In particular two unique witnesses give one normalized repair. This remains true when the two stages check the same unique formula.

### Why choosing an auxiliary coordinate cannot bypass the other stage

With the left data and witness fixed, every colour there is U plus a fixed offset. This includes each missing colour at an exclusion. Every raw Boolean variable is therefore a test that b equals one particular residue. On the right every Boolean variable similarly tests one residue of a. A signed answer may ask for the complement.

| Fixed left offset | b = 0 | b = 1 | b = 2 |
| --- | --- | --- | --- |
| Colour test 0 | 1 | 0 | 0 |
| Colour test 1 | 0 | 1 | 0 |
| Colour test 2 | 0 | 0 | 1 |

The table is up to a row permutation. Fixing a side freezes the offset. It does not freeze the solver’s choice of row. Handling that dependence is the point of sections 5 and 9.

**A first attempt that fails**

Replace both trits by easily computed public sums. Every eligible coordinate still changes with the opposite trit, yet a global algorithm computes both origins immediately. Dependence on the rest of the run gives no unconditional time lower bound.

A trial chosen by the solver can depend on the complete public data. The proofs below restrict the computational resource explicitly. No trial is assumed to reveal an unknown witness for free.

[Compiler and repair order](../README.md) · [Known and compatible histories](../../history-audit.md)

## 5. Read the choice of address itself

Fix a Boolean formula F with a unique satisfying assignment w. Append one to form W = (w,1) of length d. Draw independent public challenges r and s uniformly from the ternary vectors of length d.

Both stages check F. On the accepting word they emit a = ⟨W,r⟩ and b = ⟨W,s⟩ modulo three. The public input contains F, r, s and all board data. The witness is absent. Either compute the two trits by Boolean circuits or use the repeated verifier construction on section 12.

### A hypothesis about an algorithm

Suppose a single randomized polynomial-time selector is correct with probability at least 2/3 + δ on **each** uniquely satisfiable F, averaged over r, s and its coins. Here δ is a known inverse-polynomial lower bound in the formula length. A fixed indicator at the first origin with proposed value zero scores exactly 2/3 because W is nonzero.

Keep the same raw Boolean IDs across challenges for a given F. Let M be the number of possible raw pairs e = (coordinate, proposed truth value), polynomial in the input length. Translate a proposed M2 gain into such a pair first. Give malformed outputs score zero. For each e freeze its own stage’s challenge and the solver’s random tape. Let x vary over the other challenge.

**gₑ(x) = 1  if the solver outputs e on this input,  0 otherwise.**

By section 4 the truth of e is either [⟨W,x⟩ = c] or its complement, for a residue c that may depend on the frozen inputs and w. There is no need to compute c. Use ω = exp(2πi/3) and define the Fourier coefficient Gₑ(v) = Eₓ gₑ(x) ω<sup>⟨v,x⟩</sup>.

### Keep every input in the average

Replace the equality test by 1/3 and its complement by 2/3, keeping the event gₑ. The resulting total score is at most 2/3 since at most one event occurs per input. The change for an equality event is (2/3) Re[ω<sup>−c</sup> Gₑ(W)], by the three roots of unity. A complement negates the change. Summing and taking absolute values gives

**δ ≤ (2/3) ∑ₑ E |Gₑ(W)|**

The outer expectation averages over the local challenge and coins. The Fourier average includes every x, even when the solver chooses another location. Conditioning on its chosen address could destroy uniformity.

[List decoding · Steurer](https://www.dsteurer.org/complexity12/notes/listdecoding-hadamard) · [Akavia, Goldwasser & Safra](https://people.csail.mit.edu/akavia/2003-focsAGS.pdf) · [Related help-bit results](https://eccc.weizmann.ac.il/report/2014/100/download/)

## 6. Recover the witness from a correlation

Only the solver’s emitted coordinate and value are observed. The extractor never asks whether the answer is right. It can repeat a call with the same random tape.

Choose e uniformly among the M possibilities, then sample its local challenge and a random tape. The mean of |Gₑ(W)| is at least 3δ/(2M). Since this quantity is at most one, the chance of magnitude at least τ = 3δ/(4M) is at least τ. Write g for the resulting Boolean function and G for its Fourier transform.

### List all large coefficients without trying all vectors

For a frequency prefix h of length j, define H(h) as the sum of |G(h,b)|² over all suffixes b. Orthogonality cancels unequal input suffixes. For independent uniform ternary prefixes u,v of length j and one shared uniform suffix z,

**H(h) = E [ g(u,z) g(v,z) cos(2π ⟨h,u−v⟩ / 3) ].**

Indeed, sum the Fourier product with its conjugate over all b. The inner character sum is zero unless the two suffixes coincide, in which case it is 3<sup>d−j</sup>. The imaginary part vanishes by swapping u and v. The displayed summand is 0, 1 or −1/2.

Start with the empty prefix and test all three children of every retained node. Estimate H to additive error τ²/4, retaining values estimated at least τ²/2. Every prefix of a coefficient with magnitude at least τ survives whenever these estimates hold.

Parseval gives total mass at most one at each depth. Thus no more than L = ⌈4/τ²⌉ prefixes survive at any depth on that event. Abort on overflow, bounding the number of tests by Q = 3dL even on bad inputs. For each test use fresh samples, at least ⌈32 ln(8Q) / τ⁴⌉. Hoeffding’s bound and a union bound, conditional on earlier tests being correct, give simultaneous success at least 3/4.

**No need to identify the right event**

Filter final frequencies to binary prefixes with a final one. Check each resulting assignment directly against F. Repeat independently ⌈4/τ⌉ times. On a unique input the failure probability is at most exp(−3). On any no input a verified solution is impossible.

Each evaluation of g rebuilds a public board at the query challenge, runs the selector with frozen coins and tests its translated answer against e. The unknown residue never enters the decoder. All loop bounds are polynomial in d, M and 1/δ. In a bit model, use an integer upper bound for the logarithm in the sample count.

The parameter losses can be large. This is a polynomial-time implication for inverse-polynomial δ. It is not a practical estimate of the cost of inversion.

[Binary prefix search](https://www.dsteurer.org/complexity12/notes/listdecoding-hadamard) · [Finite abelian Fourier learning](https://people.csail.mit.edu/akavia/2003-focsAGS.pdf)

## 7. What the threshold actually proves

The previous decoder is guaranteed to work on formulas with one satisfying assignment. The next step removes that promise using randomized isolation.

### From one satisfying assignment to arbitrary SAT

For a nonempty solution set S on n variables, choose k uniformly from 1 through n + 1 and a random affine binary hash into k bits. Add the condition that the hash is zero. Encode the hash gates with full equivalences so each input has a unique internal evaluation. An empty solution set stays empty.

Some k gives λ = |S| / 2<sup>k</sup> between 1/4 and 1/2. With X the number of surviving assignments, pairwise independence gives E X = λ and E X(X−1) ≤ λ². Hence Pr[X = 1] ≥ λ − λ² ≥ 1/8 for that k. Repeating the isolation and decoding procedure 32(n + 1) times gives success above 0.9. Direct verification prevents false acceptance.

Draw trits and bounded integers by rejection from fair bits. If the total draw bound is B, cap each draw at ⌈log₂(100B)⌉ attempts using the fewest bits sufficient per attempt. Reject on overflow. A union bound limits the additional failure probability to 0.01.

### An equivalence with a randomized class

RP means randomized polynomial time with no false accepts and success probability at least one half on every yes input. The construction puts SAT in RP, hence NP = RP, since SAT is NP-complete and accepting random tapes are certificates.

Conversely if NP = RP, a randomized SAT solver can test each branch during witness search. Amplify its probability of missing a live branch below 1/(100n) with independent repetitions. On a unique formula this recovers w with probability at least 0.99. It can then compute the origins and give the right answer. Trivial small cases can be solved directly.

**Inverse-polynomial advantage on the challenge family  ⇔  NP = RP**

**The remaining distinction**

Ruling out this advantage for all randomized polynomial-time selectors would imply P ≠ NP. Even a deterministic predictor on random challenges yields a randomized SAT solver through this proof. A deterministic exact rule on every repairable board in the original family gives P = NP.

The forward implication uses Valiant–Vazirani isolation. The ternary prefix search is a direct variant of established Fourier list decoding. The two-stage reduction and its adaptation to M2 are proposed here for review.

[Valiant–Vazirani · lecture proof](https://cs-people.bu.edu/mbun/courses/535_F26/lectures/lec18.pdf) · [SAT and NP](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [PR 66 · exact choice](../partial.md)

## 8. How a blind answer can score 26/27

What changes if the same public formula has several solutions? The order in which the witness and challenges are chosen matters even for a fixed answer.

Use one verifier per stage, with independent choices of accepting words. Consider the fixed answer “the indicator for U = 0 is false”. Let S be the nonempty set of satisfying binary words, with a final one appended to each. Choose any W₀ in S. Over the field of three elements, let D be the span of W − W₀ for W in S and let k be its dimension.

### If any repair can justify the answer

The answer fails precisely when every pair of words A,B in S has ⟨A,r⟩ + ⟨B,s⟩ = 0. Holding either word fixed and subtracting forces r and s to be orthogonal to D. Conversely these two conditions and ⟨W₀,r+s⟩ = 0 suffice.

Each orthogonality condition costs k independent linear constraints. The last condition is independent of them since every member of D has a final zero and W₀ has a final one. The two public challenges are independent and uniform. We obtain the exact score

**Pr[at least one repair agrees] = 1 − 1 / (3 · 9ᵏ).**

One witness gives 2/3. Two distinct witnesses already give 26/27. The selector can return the very same answer on every input. It never has to find a witness.

### If one witness must explain the challenges

Fix one W before drawing r,s and use it in both stages. The answer now succeeds with probability 2/3 because ⟨W,r+s⟩ is uniform. If on each satisfiable F there exists one fixed W explaining a selector’s answers with inverse-polynomial advantage, sections 5–6 recover a satisfying word directly. This hypothesis needs no uniqueness and no isolation. It strengthens the scoring rule when F has several solutions.

**A concrete test with witnesses 00 and 11**

Among 729 challenge pairs, the constant answer succeeded 702 times with one verifier per stage. With a separate verifier for each coordinate the words can mix. Both bits are free independently, so k becomes two and the answer succeeds 726 times, or 242/243. The two implementations agree on unique inputs.

This calculation concerns the one fixed answer and its score. It does not bound the best algorithm. In particular a public formula with two obvious solutions may itself be very easy.

[Witness checks](../partial.md) · [SAT background](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)

## 9. A public family with a sharp limit

Use both rotating stages with no private witness inputs. Each checks a deterministic calculation. This is a separate family from the random witness challenges on section 5.

In each stage take m independent uniform trits A and h = ⌈log₂ m⌉ independent uniform m-bit blocks B₀,…,Bₕ₋₁. The two stages are independent. Compute the trit

**f(A,B) = ( ∑ᵢ Aᵢ + ∑ⱼ 2ʲ parity(Bⱼ) ) mod 3.**

All sums have fixed Boolean circuit templates of O(m log m) gates, using running sums modulo three or two. Both absolute origins are then determined. The public input includes the raw source data. Let p be any fixed prime. Consider polynomial-size constant-depth circuits with unbounded AND, OR, NOT and MOD p gates, denoted AC⁰[p].

**Proposed bound**

For any fixed ε > 0, success above 2/3 + ε is impossible at all sufficiently large m for such circuits, even on average under this distribution. Random coins do not help, since one can fix them at the average or better. The selector may examine all rules and choose any eligible reading.

### A change in one stage’s sum must matter

Keep the solver’s output unchanged. Only in scoring a choice on the opposite side, replace a stage’s sum by a fresh independent residue. For p ≠ 3 replace the ternary sum. For p = 3 replace the first t block parities by fresh independent bits, choosing a constant t with 2<sup>−t</sup> < ε/2. For sufficiently large m we have h ≥ t. Perform this substitution for both stages.

An answer depends on the opposite stage through a single equality to a residue or its complement. A fresh ternary sum is uniform. The t fake bits give a uniform integer in [0,2<sup>t</sup>), with each residue modulo three occurring with probability at least 1/3 − 2<sup>−t</sup>. Thus the fully replaced score is at most 2/3 + ε/2, even conditioned on the public data and the output.

Replace the sums one at a time. At least one replacement drops expected score by a positive constant. Its block has modulus q = 3 or 2, different from p. Fix all other inputs and fake residues preserving the drop. When the solver picks the same stage as the varying block its score does not change and cancels. Section 10 turns the remaining difference into a contradiction.

[Razborov–Smolensky · Goldreich, Thm 1](https://eccc.weizmann.ac.il/report/2023/034/download/) · [Approximate majority](https://www.wisdom.weizmann.ac.il/~oded/PDF/approx-maj.pdf)

## 10. How the bound breaks

A constant gap between residue classes suffices to compute MOD q exactly with small extra depth. Allowing two moduli then gives a direct solution on these same boards.

### Turn a gap into an exact test

For the surviving block z, let Dₐ(z) test that the selector answers on the other stage and is correct if the sum of z were a. All offsets on that other stage, with its own inputs fixed, are constants. A lookup indexed by the chosen address and answer computes Dₐ with constant extra depth. Write μ(a,b) for its mean on uniform z with sum b modulo q.

The drop equals the average of μ(a,a) − μ(a,b) over a,b. Hence some distinct a,b give a constant positive gap. On Boolean input x, for each nonzero t modulo q use

**z = r + (b−a) t⁻¹ x   mod q,     with r uniform subject to ∑ rᵢ = a.**

For input sum zero, Dₐ has mean μ(a,a). For sum t it has mean μ(a,b). Take O(m) independent shifts with a sufficiently large constant. Concentration and a union bound over all binary inputs and t fix shifts that preserve a constant gap everywhere needed. Approximate threshold gates separate the means. AND the q−1 tests to recognize sum zero.

Section 11 gives the elementary threshold construction. The final depth D is the selector depth plus a constant. A selector of size S yields size polynomial in m and S. The Razborov–Smolensky theorem requires size at least exponential in the (2D)-th root of m for this MOD q test. This also gives a stretched-exponential selector bound for fixed depth and fixed excess success.

### The public presentation has small depth

Use a fixed template for each input length. One-hot input shifts use local projections. Use fixed-size indexed records for exact-one rows, copies, ports and lessons. Equality of IDs is in AC⁰. A cyclic predecessor is a matching occurrence with no match strictly between, allowing wraparound. Parallel comparisons and unbounded AND/OR suffice. The reference writers are fixed by the zero orientation, opening and reporters. Each prefix is the union of earlier prescribed writes. The literal labels use constant-size row tables and parallel lookups.

**A two-layer counting shortcut**

A MOD 6 gate on three copies of each bit tests parity zero. Two copies test divisibility by three. Represent each trit by zero, one or two contributions and reduce the weights modulo three. Two counting layers plus local Boolean gates recover both trits and an origin exactly. A linear scan works too.

[Prime-modulus lower bound](https://eccc.weizmann.ac.il/report/2023/034/download/) · [M2 wiring](../history_windows.py) · [Position map](../partial.py)

## 11. What a general circuit would imply

Consider all pairs of polynomial-size verifier circuits with unique witnesses and trit outputs. A guarantee above 2/3 by a fixed ε on every such pair has a nonuniform consequence.

Take a nonuniform polynomial-size circuit class closed under parallel copies and AC⁰ pre- and postprocessing. Examples include AC⁰[p], TC⁰, NC¹ and P/poly. Assume a selector in this class with the stated success, possibly using coins. We show that SAT has circuits in that class. This proof uses advice that may depend on the input length.

### From free addresses to a specified witness bit

Fix any distribution on uniquely satisfiable formulas of one input length with a requested variable. Use k independent samples per stage, with 2<sup>−k</sup> < ε/2. A stage checks all k witnesses and returns their k requested bits as a binary integer reduced modulo three. All verifier templates can be fixed in advance with formula and index supplied as inputs.

In scoring only the opposite stage, replace these bits one by one by independent fair bits. As on section 9, the final score is at most 2/3 + ε/2. Some replacement drops it by at least ε/(4k). Fix other samples, fake bits and coins at that advantage. The remaining input retains its original distribution. Same-stage answers cancel.

Compute the two opposite-stage scores with the unknown requested bit set to zero or one in the scoring rule. The opposite offsets can be hardwired. Predict the bit with larger score, breaking ties fairly. Its advantage is exactly the drop. Fix the tie coin without loss. This works for every distribution, with different constants hardwired.

### From weak prediction to exact SAT

All predictors fit one polynomial size bound. Finite minimax gives a mixture with the same advantage on every promised input. For input length L, O(L) sampled predictors suffice by concentration and a union bound. Fix them as advice. A constant-gap approximate threshold gives the exact answer everywhere on the promise.

Use section 7 isolation with polynomially many fixed hashes covering all satisfiable length-L inputs, by another union bound. In parallel request every bit of every candidate assignment and check the original CNF in constant depth. Spurious outputs cannot make a false formula true. Fixed gate templates with pinned input bits implement the hash constraints in CNF.

**Why approximate thresholds cost only AC⁰**

For fixed fractions α < β in [0,1], sample ANDs of l = O(log L) random positions with replacement. OR ⌈3L/βˡ⌉ of them. At weight ≥ β the miss probability is ≤ exp(−3L). At weight ≤ α choose l so the hit probability is < 1/8. AND L independent copies and fix the samples by union bound over all L-bit strings.

[Coding and help bits](https://eccc.weizmann.ac.il/report/2014/100/download/) · [Approximate majority](https://www.wisdom.weizmann.ac.il/~oded/PDF/approx-maj.pdf) · [Isolation](https://cs-people.bu.edu/mbun/courses/535_F26/lectures/lec18.pdf)

## 12. What remains to be proved

The colour construction, the Fourier decoder and the circuit argument have different guarantees. The companion scripts check them at distinct interfaces.

### Finite checks with assertions enabled

| Control | Observed result |
| --- | --- |
| Gate tables | All rotations of Boolean AND and NOT. Four input pairs for trit emission, including rejection of the invalid pair. |
| Two public stages | 16 input pairs in each of three modes with one, two or zero witnesses. All 672 checks included the slack bits. |
| Kernel R replay | 16 boards of 48,155 ports. 110,064 first gains matched. All 5,545 literal positions varied across the inputs. Four extra challenge boards had 63,527 ports each. |
| Public challenges | 729 challenge pairs for the unique witness 10. All 6,318 local-input and variable combinations tested one remote residue each. |
| Changing position | A blind rule scored 2/3. A control deliberately given the answer part of the time scored 7/9. Exact prefix search recovered 10. A sampled check recovered the spectrum of a ternary plane. |
| Counting shortcut | MOD 6 recovery matched all 1,728 small inputs. Tested 224 affine translations. No finite run proves a circuit lower bound. |

### Where a proof of P ≠ NP would have to go further

A polynomial-time predictor can simulate polynomially many trials of polynomial length from public data. It can also skip the trajectory entirely. To separate P from NP on the original family it suffices to find, for every polynomial-time deterministic selector, a repairable input where its chosen bit is incompatible with every repair.

A stronger sufficient goal for the challenge family is this. For each randomized polynomial-time selector and each positive integer c, find arbitrarily large unique formulas F where success averaged over both challenges and the coins falls below 2/3 + 1/|F|<sup>c</sup>. By section 7 this would separate NP from RP. The circuit bound on sections 9–10 covers only a restricted model on a different family.

In the challenge implementation one copy of the verifier per coefficient emits a relative witness bit. For coefficient 0, 1 or 2 pass on the local origin, the bit colour or its Boolean complement shifted by −1. Add the final constant trit, then close the two stages. Uniqueness forces agreement between copies. All wires still rotate together inside each stage.

The [reproduction guide](README.md) separates the finite controls from the M2 integration check. These arguments have not been independently reviewed or formalized in Lean.

[PR 66 · checker](../check_windows.py) · [Counting proof](../partial.md) · [Open status](https://www.claymath.org/millennium/p-vs-np/)
