# Who chooses the witness?

*Research draft · 13 December 2026 · [PDF](witness.pdf) · [Reproduction](README.md) · [First-bit setup](../first-bit/NOTE.md)*

## 1. Two ways to choose a witness

A lived history has already happened. A SAT solver is free to construct any satisfying assignment. This difference changes how much one can prove about a first useful bit.

Give a reader the entire public M2 instance. It may inspect all the rules, choose an auxiliary wire and change its answer position on every challenge. We ask how often its answer agrees with one word that stays fixed across the experiment.

### Two conclusions with different quantifiers

| Target | Proposed result | Limit |
| --- | --- | --- |
| A previously chosen word | With K equally likely words and N available Boolean addresses, even unlimited computation gains at most √(2N / (9K)) above 2/3. | The public record must leave those K words equally likely before the new challenges. |
| Any one word explaining a table | On a specified polynomial grid, a deterministic decoder lists all witnesses meeting a calibrated score. A deterministic polynomial-time method producing such a table for every satisfiable formula exists iff P = NP. | This uses a different challenge distribution from the uniform one in the preceding note. |

There is a trap in the second claim. Some public challenges cancel. A reader can exploit them and beat 2/3 on the entire grid without knowing any witness. We calculate the shortcut, give a sufficient decoding threshold and leave a gap between them.

**A concrete consequence for retained information**

Suppose 2²⁵⁶ words remain equally likely and a reader may choose among one million Boolean addresses. To average one percentage point above 2/3 on the original uniform challenges, a record made before those challenges must carry at least 225 bits of storage under the model on section 3.

The proof depends on who chooses the word. A single word can score perfectly on its own table even when the average over all words is nearly blind. The open task is to bound the best agreement a polynomial-time reader can manufacture by inspecting F.

The separation of P and NP remains open. This draft gives an unconditional information bound, a deterministic reduction and explicit counterexamples. It makes no claim of priority. The arguments have not been independently reviewed or formalized in Lean.

[PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) · [First-bit argument](../first-bit/NOTE.md) · [SAT background](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [Open status](https://www.claymath.org/millennium/p-vs-np/)

## 2. What counts as the same history?

Fix a public Boolean verifier F with n ≥ 1 witness bits. A word w accepted by F can generate a different physical repair at each challenge. The word is the object required to stay the same.

### The interface inherited from Kernel R

In the exact-one construction a reader sees the supports, the old recordings, the coarse totals and the public labels. Some first gains are fixed by the construction. At every other position the gain is two plus a signed Boolean literal. Translate that position and proposed gain into a raw variable and truth value. Count distinct raw variables, including all auxiliary variables, in N. Multiple readouts of one variable share its address.

Let W = (w,1). For public ternary vectors r and s of length n + 1, the two stages emit a = ⟨W,r⟩ and b = ⟨W,s⟩ modulo three. In a coherent evaluation use the same w in every verifier copy. The two origins U and V are the solution of V = U + a and U = −(V + b).

**U = a + b,                 V = b − a                 (mod 3)**

Every local wire has its stage origin plus an offset determined by the local challenge and w. A colour is encoded by three indicators. The unused colour of a disequality gives a slack with the same rotation. The closing equalities add no extra variable. Thus each left address tests b = c and each right address tests a = c, for a residue c fixed once w, the address and the local challenge are fixed.

For example, if a local wire is U + 1 and the selected indicator is colour 0, the proposed value true asks whether b equals −1 − a. Changing the remote challenge moves the answer even though the local value one was public. The right origin has the opposite sign on a, which is absorbed by the residue c.

### What the reader can do

An answer names a side, an address there and a truth value. Malformed answers score zero. The reader may use both challenges jointly. Given any proposed w, the verifier and the associated wires can be evaluated directly in polynomial time. This permits testing the reader’s answers against a candidate word. On a table, the score S(w) counts agreements divided by the total number of cells.

**Order of choices**

For the hidden-word experiment draw w before either challenge. For the construction problem allow any one w to explain the entire table. Permitting different words in different cells is a third rule. The preceding note shows that it can give a blind score of 26/27 with only two witnesses.

[Exact-one labels](../partial.md) · [Rotating wires](../first-bit/frames.py) · [Two-witness example](../first-bit/NOTE.md#8-how-a-blind-answer-can-score-2627)

## 3. What a prior record must retain

Draw r and s independently and uniformly. Let S(w) be the reader’s expected score against w, including its private coins. The public input visible before the challenges is held fixed.

### One bound for all possible histories

Freeze the coins and one local challenge. For each raw address i on that side, form a function gᵢ of the remote challenge u. Give it value +1 if the reader selects i and proposes true, −1 if it selects i and proposes false, and zero otherwise. Use the other side for the analogous functions. Average the two kinds of terms over their respective local contexts.

Replace correctness by 1/3 on true answers, 2/3 on false ones, and zero on invalid outputs. Let B ≤ 2/3 be the resulting mean. For i, the difference is the mean of gᵢ(u) times ([⟨W,u⟩ = c] − 1/3). Its absolute value is at most (2/3)|Gᵢ(W)|, where Gᵢ(v) = Eᵤ gᵢ(u) ω<sup>⟨v,u⟩</sup> and ω = exp(2πi/3). This follows by expanding the equality with the three roots of unity.

Cauchy–Schwarz across the N addresses and Jensen’s inequality over contexts bound (S(w) − B)² by (4N/9) times the sum of the mean squared coefficients at W. Sum over distinct w. Each real function has equal Fourier energy at W and −W. The last coordinate 1 keeps the two sets disjoint. Parseval therefore charges at most half the energy. The total mean of all gᵢ² is at most one since each call chooses at most one address.

$$\sum_w(S(w)-B)^2\leq 2N/9.$$

This argument requires the answer rule to be the same function of public information for all words being compared. There is no computational restriction. In particular a reader can enumerate the full solution set before selecting a position.

### Storage before the challenges

For K equally likely words, average the last display by Cauchy–Schwarz. With a b-bit retained message, partition the K words into at most 2<sup>b</sup> cells. In a cell of size h the mean advantage is at most √(2N/(9h)). Sum with weights h/K and apply Cauchy–Schwarz again. Randomized encoders obey the same bound by fixing their random tapes independently of the word and challenges, then averaging.

$$\mathbb E[\text{score}]\leq \frac23 + \sqrt{\frac{2N\,2^b}{9K}}.$$

For a nonuniform prior with masses p(w) and no extra message, Cauchy–Schwarz bounds the excess by the square root of (2N/9) times the sum of p(w)², with the entire product under the root. The bound becomes weak when almost all the mass is on a single word.

The message can depend on w. The fresh challenges are independent of that message and w. The score is averaged over w, challenges and coins. For the example on section 1, take the ceiling of log₂(9K · 0.01² / (2N)).

[Fourier background](https://people.csail.mit.edu/akavia/2003-focsAGS.pdf) · [Address selection](../first-bit/NOTE.md)

## 4. How much can a global reader gain?

A public calculation can exploit a small bias even when it knows nothing about the particular word. One auxiliary Boolean wire attains the inverse square root scale for three addresses.

Allow all K = 2<sup>n</sup> words. Add a left wire carrying the parity Q(w) of the number of adjacent pairs of ones. Its colour U + Q(w) gives three eligible indicators. Write d for the first n coordinates of r + s. The last coordinate gives a known shift. Count words at each of the three residues of ⟨d,w⟩ + Q(w). Exclude a least frequent residue. This is optimal among the three indicators since one minus the smallest mass is at least the largest mass.

The count requires only 12 states per step. Store the last bit, current parity and residue of the linear sum. Branch on the next bit and add the integer counts. The counts have at most n + 1 bits. No word needs to be sampled or supplied.

### A lower bound on the resulting bias

Let C, R and T be averages of ω<sup>⟨d,w⟩</sup> multiplied respectively by 1, by the sign (−1)<sup>Q</sup> and by ω<sup>Q</sup>. Then T = (1 + ω)C/2 + (1 − ω)R/2. Orthogonality gives E |R|² = 1/K. Also E |C| = (2/3)<sup>n</sup>, since each nonzero coordinate multiplies the absolute product by 1/2.

For the sign sum start with A = B = 1. At each coordinate with z = ω<sup>dᵢ</sup>, replace (A,B) by (A + zB, A − zB). Inductively A is the partial signed sum and B has an extra sign for the last bit. The sum of squared magnitudes doubles each step. Thus |R| ≤ √(2/K), implying E |R| ≥ 1/√(2K).

Fourier inversion on three residues puts the minimum mass at most 1/3 − |T|/3, since one of three evenly spaced cosines is at most −1/2. Use the reverse triangle inequality and (2/3)<sup>n</sup> ≤ 1/√K to obtain

**Mean advantage  ≥  (√(3/8) − 1/2) / (3√K).**

### Comparison with the plain origin

Without Q, let j count the nonzero entries of d. The product C has magnitude 2<sup>−j</sup> and argument an integer multiple of π/3 with the parity of j. The advantage of excluding the least probable residue is 2<sup>−j</sup>/3 for even j and twice this for odd j. Averaging over j gives (2/3)<sup>n</sup>/2, since the mean of (−1/2)<sup>j</sup> is zero for n ≥ 1.

The upper bound on section 3 uses N = 3 when only this triple is used. It matches the dependence on K up to constants. This does not claim optimal dependence on a growing number of addresses. For n = 9 the observed advantage multiplied by √K is 0.493099.

[Rudin–Shapiro constructions](https://www.ii.uib.no/~matthew/RudinShap2.pdf) · [Wire compiler](../first-bit/frames.py)

## 5. A polynomial set of challenges

Change the distribution. Instead of the two independent full vectors on section 3, use a public grid. It contains enough tests to recover every word whose answers agree often enough.

Choose in advance a rational 0 < δ ≤ 1/3 whose reciprocal is polynomial in the input length. Use k = max(1,n − 1). Let q be the smallest power of three strictly greater than the following bound. Here N is any public upper bound on the number of addresses the reader can use.

$$q>\max\left\{k,\frac{16kN}{9\delta^2}\right\}.$$

Use the original compiler on expanded vectors. Its size, and hence N, can be fixed before q is chosen. It only receives n + 1 trits per side. In particular it need not build a verifier for each field value. The grid may also publish the indices to the reader. Include F in the public input throughout.

### A Reed–Solomon evaluation with a ternary inner product

Work in a field of q = 3<sup>m</sup> elements with a fixed basis over the three-element field. Write the witness bits as the coefficients of a polynomial P of degree below n, starting at its constant term. For each outer x use two independent inner indices (t,z) and (v,h), with t,v field elements and z,h trits. The two sides share x. Use the ordinary dot product of basis coordinates over the three-element field.

**rⱼ = ⟨t, xʲ⟩,      sⱼ = ⟨v, xʲ⟩      for 0 ≤ j < n.      Append z, h.**

Linearity gives a = ⟨t,P(x)⟩ + z and b = ⟨v,P(x)⟩ + h. At fixed x, each is uniform because of its last trit. The uniform grid has q(3q)² = 9q³ indexed pairs. Count repeats with their full multiplicity even if the expanded boards coincide.

**The deterministic task**

Given the table of one answer per pair, return exactly the accepting words that agree on a fraction at least 2/3 + δ of the cells. A fixed word must explain the entire score. The table can also be generated by calling a deterministic reader on each cell. The decoder uses no isolation and no random samples.

For example, with five bits and q = 27, one outer field point has 81 possible inner indices per side. The whole table has 177,147 cells. This small example uses the observed-score certificate on section 8. The general size bound can be much larger, and the algorithm is intended as a complexity reduction.

Field construction is polynomial in q. Try monic polynomials of degree m and divide by every monic polynomial of degree at most m/2 to find an irreducible one. The existence of finite fields guarantees success.

[Polynomial interpolation](https://www.cs.cmu.edu/~venkatg/teaching/codingtheory/notes/notes10.pdf) · [Compiler interface](../first-bit/frames.py)

## 6. Read the position as well as the bit

No correctness oracle is available. The decoder must cope with a reader that studies both sides before deciding where to answer.

Fix x, a side, its local index and an address i on that side. For the other side write the index as (t,z). Define gᵢ as on section 3 using all 3q remote indices. In particular keep a zero entry when the reader chooses another address. For each trial field value y, form the following nonnegative rational number.

**Hᵢ(y) = max over c of  E [ gᵢ(t,z) · ( [⟨t,y⟩ + z = c] − 1/3 ) ].**

Take the maximum over the three residues. The three averages sum to zero. This computation uses only signed counts. The unknown local offset is allowed to be different at each address and local index. Average Hᵢ over the local index, then sum over all addresses on both sides. Call the result A(x,y).

### Two inequalities for the entire table

Let B be the mean baseline from section 3, computed directly from the answers. For any one word, its true offset is among the three choices considered at each local context. Therefore

**S(w)  ≤  B + (1/q) ∑ over x of A(x,P(x)).**

Use Fourier coefficients on the inner variables (t,z). As on section 3, Hᵢ(y) is at most 2/3 times the magnitude at frequency (y,1). Summing squares over y consumes at most half the energy of the real function gᵢ, since the negatives have last coordinate 2. Jensen over local indices and Cauchy–Schwarz across at most N addresses give, for each x,

$$\sum_y A(x,y)^2\leq 2N/9.$$

To check the normalization, each side averages over its own local index and its own remote index. Both use the same product distribution once x is fixed. The sum of the mean squares of the gᵢ over both sides is at most one. Dividing by the number of calls on which i was actually chosen would invalidate this step.

For implementation, group calls by x, side, local index and address. At a trial y accumulate the signed counts by the remote trit. If they are h₀,h₁,h₂, the local numerator is three times the largest count minus their sum. Divide by 3(3q)² after summing these numerators over all groups at x.

These inequalities remain true if a fixed pair of vectors is added to all the expanded challenges. The new constant term in the remote sum is absorbed into the unknown offset.

[Moving positions](../first-bit/NOTE.md) · [Soft-decision decoding](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf)

## 7. Make all qualifying words into roots

The scores on section 6 yield a nonzero bivariate polynomial Q. For every qualifying word, substituting its witness polynomial P into Q gives the zero polynomial.

### How much multiplicity each point receives

Put λ = 2/δ. At each field pair (x,y) impose multiplicity m(x,y) = ⌊λ A(x,y)⌋. This requires all coefficients of total degree below m(x,y) in Q(x + X,y + Y) to vanish. These linear constraints use binomial coefficients reduced modulo three. They are valid even when ordinary derivatives lose information in characteristic three.

Multiplicity m costs m(m + 1)/2 equations, at most m² for integer m ≥ 0. By the energy bound, the total cost C satisfies

**C  ≤  λ² · q · 2N/9  =  8qN / (9δ²)  <  q² / (2k).**

Use monomials XⁱYʲ of weight i + kj at most q − 1. There are at least q²/(2k) such monomials. Round both coordinates of each point of the triangle u,v ≥ 0, u + kv < q down to integers. The resulting unit squares cover the triangle. Thus there are more unknowns than equations. Gaussian elimination finds a nonzero Q.

### Why the score forces a root

For every word with S(w) ≥ 2/3 + δ, the sum of A(x,P(x)) is at least qδ because B ≤ 2/3. Rounding down loses at most one per x. Consequently

**∑ over x of m(x,P(x))  ≥  λqδ − q  =  q.**

Every local term after substituting Y = P(X) contains at least the prescribed order of X − x because P(X) − P(x) is divisible by X − x. So Q(X,P(X)) has at least q zeros counted with multiplicity, but degree at most q − 1. It vanishes identically.

**What is guaranteed**

This is a sufficient field size fixed before the table exists. Smaller examples may still be certified from their observed scores on section 8. Failure of that certificate is inconclusive.

[Sudan interpolation](https://www.cs.cmu.edu/~venkatg/teaching/codingtheory/notes/notes10.pdf) · [Koetter and Vardy](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf)

## 8. Recover the complete list

Only binary coefficients are needed. Successive substitutions find all such roots without searching the entire Boolean cube.

At each node divide out the largest common power of X. The normalized polynomial R has R(0,Y) nonzero. Any next coefficient b must be 0 or 1 and satisfy R(0,b) = 0. For every passing b, substitute b + XY for Y and normalize again. Stop after n coefficients. Accept a leaf algebraically only if setting the remaining Y to zero gives the zero polynomial in X.

### A polynomial bound even on an arbitrary table

If b has multiplicity r in R(0,Y), then the term of degree r in the expansion about b has a nonzero coefficient at X = 0. On substitution the coefficient of Y to power r has order exactly r in X. At most r common powers can be removed. Every higher Y degree still contains X after normalization. The degree at X = 0 of the child is therefore at most r.

Summing the children’s bounds costs at most the parent degree at X = 0. Thus the number of active prefixes at any depth is at most the original Y degree. The X degree increases by at most that original Y degree per step. Normalizing never increases it. This handles repeated roots without branching exponentially.

Evaluate F on the binary candidates. For each satisfying one, recompute its stage wires across the grid and count the actual agreements. Keep exactly the words meeting the threshold. This last step discards spurious roots. All loops, field operations and rational comparisons take polynomial time in q and the original size.

### Certificate for a smaller grid

The code tries rational scales λ. Set Δ = target − B > 0. For a given scale define L as the sum over x of the largest fractional part of λ A(x,y) among the y values. Let D be the smallest weight giving more monomials than constraints. Accept the plan only when

**D  <  λ q Δ − L.**

The lower bound on root multiplicity is then strictly larger than D. Otherwise try a different scale or a larger grid. The proof on section 7 supplies a fallback at the prescribed size. The code can use λ = 2/Δ since Δ ≥ δ.

[Roth–Ruckenstein root search](https://tmo.jpl.nasa.gov/progress_report/42-153/153F.pdf) · [Multiplicity scores](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf)

## 9. Which question is equivalent to P = NP?

Fix an efficiently computable advantage δ in advance, with polynomially bounded reciprocal. The grid grows with the requested sensitivity. No uniqueness promise is imposed.

**Deterministic equivalence on this grid**

There is one total deterministic polynomial-time reader such that on every satisfiable F, some single satisfying word explains at least 2/3 + δ of its answers over the grid on section 5, if and only if P = NP.

### Both directions

Given such a reader, run it once per indexed pair. Interpolate, extract the candidate list and verify it. A yes instance contributes a qualifying word. No false formula can pass the final check. The calls are parallel in the sense that their input boards are fixed before any response is known. The construction uses no advice and works for any number of satisfying words.

Conversely, if P = NP, find the lexicographically first witness by testing whether the current prefix has an accepting extension. Always use that same word, independently of the challenge. Evaluate the wires to answer any eligible reading exactly. On an unsatisfiable input halt with an arbitrary response.

### How many words can the same table explain?

Take J ≥ 1 different qualifying words. Write h(x,y) for the number of their polynomials taking value y at x. Each distinct pair can agree at at most k points. So the sum of h² over the grid of field pairs is at most qJ + kJ(J − 1). By section 6 the sum of hA is at least qJδ. Applying Cauchy–Schwarz to these two arrays gives

**J δ²  ≤  (2N/9) · (1 + (J − 1) k/q).**

At the field size on section 5 the coefficient of J on the right is less than δ²/8. Hence J ≤ 16N/(63δ²). The analogous bound for full independent challenges is 2N/(9δ²), directly from section 3.

This equivalence changes the experiment. It requires a single word across the grid. A reader that merely preserves some repair in each separate cell need not meet that requirement. The unmodified exact choice problem has its own reduction by repeatedly pinning variables.

[Original exact reduction](../partial.md) · [SAT is NP-complete](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [Open status](https://www.claymath.org/millennium/p-vs-np/)

## 10. When public cancellation suffices

The grid has predictable cells. They defeat the claim that any positive inverse-polynomial advantage on any one polynomial grid reveals a witness.

Use the left origin indicator for U = 0. Always saying false scores 2/3 against each fixed word because the final trits are uniform. Now inspect the two public inner indices (t,z) and (v,h). If t + v = 0 and z + h = 0, the origin is certainly zero. Change the answer to true in precisely these cells.

**Score for every fixed word  =  2/3 + 1/(3q).**

The correction event has probability 1/(3q). Every changed answer had been wrong. Even when the indices are withheld, checking r + s = 0 on the expanded vectors corrects at least these cells. On the n = 5, q = 27 test this stronger rule scores 503/729 against each of the 32 words. The indexed version scores 55/81.

### A decision problem with two regimes

Input a formula and an explicit table of answers on a specified polynomial grid. Ask if a satisfying word explains a fraction at least T. At T = 2/3 + 1/(3q), this problem is NP-complete. A candidate word verifies all cells in polynomial time. To reduce SAT, generate the public cancellation table from the formula without first finding a witness. Every satisfying word attains the threshold, and an unsatisfiable formula has none.

For T = 2/3 + δ and q satisfying section 5, the same decision problem is in P by deterministic list recovery. Both statements can refer to the same grid at different thresholds. They do not prove that the two complexity classes differ.

| Guaranteed excess | What is established for explicit tables |
| --- | --- |
| 1/(3q) or less | The fixed public shortcut already qualifies on every satisfiable formula. The existence test is NP-complete. |
| Above (4/3)√(kN/q) | The interpolation proof suffices when this excess is at most 1/3 and q > k. |
| Between those bounds | No sharp general transition is claimed. Some individual tables have a stronger certificate. |

The sufficient bound is conservative. If it exceeds 1/3, use a larger field or the actual certificate on section 8. The tests on small fields use that certificate where indicated.

[SAT background](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [The original challenge](../first-bit/NOTE.md)

## 11. Can we keep the original distribution?

Translations transfer the decoding method to the full uniform experiment with random coins. A fixed small query set can miss the advantage entirely.

### A randomized transfer without isolation for one coherent word

Suppose one fixed satisfying word explains a fraction at least 2/3 + δ over two full uniform vectors. Choose the grid for δ/2. Draw two independent uniform vectors and add one to all left challenges and the other to all right challenges. For any one cell the shifted pair is uniform and independent. The expected grid score against that same word is at least 2/3 + δ.

Since scores lie in [0,1], a fraction at least δ/2 of shifts reach 2/3 + δ/2. Fixed shifts leave the section 6 bound intact. Repeat independently ⌈4/δ⌉ times and verify every candidate. This gives one-sided error. If the reader uses coins, sample its tapes along with the shifts. For fair binary coins, cap uniform-trit rejection sampling after logarithmically many retries per draw with a union-bound loss below 0.01.

### Why a deterministic transfer needs more

Any fixed list of polynomially many grids covers a vanishing fraction of the full 9<sup>n+1</sup> input pairs, for sizes polynomial in n. A reader for a known word can return a blind answer on the list and the correct one elsewhere. Even a very high average over all challenges gives no guarantee on this particular list.

**A precise barrier for access by queries alone**

Hide an arbitrary n-bit word behind an equality test. A deterministic extractor makes at most L calls to the prediction table and J equality tests. Give it only the blind answer and negative equality results. If J + 1 < 2<sup>n</sup>, choose a word outside its tested words and its final guess. Keep the table blind on queried cells and make it exact for that word elsewhere. The extractor still fails, although the full score is at least 1 − L/9<sup>n+1</sup>.

The hostile table can even be implemented by a small circuit when the query list is polynomial. Store the chosen word and the list in the circuit, compare incoming queries in parallel and compute the correct origin elsewhere. This observation concerns access to the answers alone. The code of the circuit would disclose additional information.

This last argument assumes the formula is unavailable and the word can only be checked for equality. It is an obstruction to a query-only proof. A SAT algorithm sees the verifier itself and can inspect or transform it. Extending this barrier to that model would require a separate argument.

[Uniform extraction](../first-bit/NOTE.md) · [Full public formulation](../partial.md)

## 12. What the checks establish

The companion programs separate planted-answer controls from calculations that receive only public data. All small-interpolation results use exact arithmetic.

| Check | Observed result |
| --- | --- |
| Full uniform experiment | For lengths 1 through 9, the 12-state calculation checks all ternary inputs. Direct enumeration checks the quadratic histogram through length 6. |
| A moving position | On 177,147 indexed pairs with n = 5, q = 27, a planted reader using four addresses and both proposed values yields the single word 10110. |
| Multiple explanations | A table made to fit two known words perfectly yields both 01101 and 10110. A separate reader given the answer on one third of the calls yields 10110 at score 7/9. All three lists agree with enumeration of 32 words. |
| Interpolation | One test meets the worst-case field guarantee for one address. Another has 12 incorrect field symbols out of 27. Multiplicity two and weight 23 recover the intended word. A test lacking a certificate returns inconclusive. |
| Independent checks | 90 binary root lists match direct formal substitution. Another 320 inequalities hold with changing addresses, both signs, erasures and local offsets. |
| M2 integration | 6,561 indexed pairs give 81 distinct boards and 324 covers. All 490,860 first gains were checked. Negative labels for slack variables on both sides recover the planted word 1. The competing word 0 scores 16/27. |

### The unresolved step

For a fixed choice such as δ = 1/12 and its calibrated grid, prove that every deterministic polynomial-time reader fails on some satisfiable public F. Failure means that every satisfying word scores strictly below 3/4 against that reader. By section 9 this would establish P ≠ NP. Neither the hidden-history bound nor the query-only argument supplies this step.

A concrete intermediate question is how far the field-size requirement can be reduced before cancellation or other public structure defeats the decoder. A better size bound alone would leave the uniform computational lower bound open.

Based on Kernel R PR 66 at commit 816cc59. See the [README](README.md) for reproduction commands. All finite tests are controls of the constructions.

[PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) · [M2 replay](../history_windows.py) · [Labels](../partial.py) · [Open problem](https://www.claymath.org/millennium/p-vs-np/)
