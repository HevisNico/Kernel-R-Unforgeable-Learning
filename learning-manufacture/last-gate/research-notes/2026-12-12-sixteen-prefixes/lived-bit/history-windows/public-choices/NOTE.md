# How far can public choices go?

A table can agree with every possible hidden word surprisingly often. This note calculates how far that observation goes and how much evidence a deterministic decoder actually needs.

On the five-bit test in PR 66, one public rule gets **151,443 out of 177,147** indexed challenges right for each of the 32 words. The reader receives no answer key. It uses the two public vectors and selects a wire already present in the compiler.

### Three different claims

| Setting | Result proposed here | Where it applies |
| --- | --- | --- |
| Existing grid | The same table scores 85.49% for every five-bit word at q = 27. For long free words we calculate the exact best simultaneous score. | The small example is below the sufficient field size in PR 66. |
| Modified wire list | With a quadratic offset a reader reaches 8/9 for every symbol at q = 9. Removing both obvious cancellations leaves at least 7/8. | This experiment explicitly adds a wire. |
| Deterministic decoder | Grouping the three indicators of each colour and using a larger interpolation scale divides the leading sufficient field-size bound by twelve. | The guarantee requires a strict margin. Runtime also depends on the interpolation cost. |

**The question that still separates the cases**

A reader may score perfectly for one word even when it performs poorly on average. A SAT algorithm only needs to find one satisfying word. The difficulty is to rule out every efficient way of choosing that word from the public input.

This draft follows commit eee4599 on PR 66. It studies mathematical properties of the discrete M2 model. It does not claim a separation of P and NP. The arguments have not been independently reviewed or checked in a proof assistant.

[PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) · [Previous proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md) · [PR 64 · source law](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md) · [PR 65 · histories](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/six-readers/README.md) · [Clay](https://www.claymath.org/millennium/p-vs-np/)

## 2. What the crypto experiments suggest

Two lessons from the companion notes are useful here. Look for an easy completion rule before treating a failed search as evidence. Then condition on everything the reader is allowed to see.

### The two controls

The six-reader note in PR 65 revisits two size-12 examples on which a chosen algebraic solver timed out. Propagation from three positions and enumeration of their assignments gave one solution in each case. Its separate structured host leaves many private histories after the complete public frame is fixed. A compatible history can still be easy to construct.

PR 64 studies a case in which a public bit and a retained bit are individually fair, yet complementing the public bit predicts the retained one with probability 81/82 on a specified event. Its revised selector groups public observations by their neighbours before counting orders. Here the local context consists of a side, an index and the other information a particular wire may depend on.

### The public grid of PR 66

A word w has n Boolean coordinates. Use q = 3<sup>m</sup>, with a fixed basis over the ternary field. Its polynomial is P(X) = ∑ wⱼ Xʲ, starting at j = 0. For a common outer point x, take independent uniform indices (t,z) and (v,h), with t,v field elements and z,h trits. Angle brackets denote the coordinate dot product over the ternary field. Write

**rⱼ = ⟨t,xʲ⟩,       sⱼ = ⟨v,xʲ⟩,       a = r·w + z,       b = s·w + h.**

There are 9q³ indexed pairs with repetitions counted. The origins are U = a + b and V = b − a. A colour is represented by three Boolean indicators. The reader names an indicator and its value. Every eligible first gain of the M2 construction translates to such a bit by its public signed label. Fixed gains are excluded.

Each copy of the verifier is evaluated on the same word throughout the table. The reader may examine the entire public input and pick a different position in every cell. Fixing the word across cells does not require the physical repair to be identical across different boards.

[PR 65 · section 1](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/six-readers/README.md) · [PR 64 · section 3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md) · [Grid definition](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md) · [Gain labels](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/partial.md)

## 3. A bit can cancel another bit

The repeated verifier in PR 66 makes one copy per coefficient. Every copy exposes the origin, the relative input bits and the corresponding exclusion slacks. These three choices suffice for a public strategy.

### Split the coefficient vectors at a copy boundary

Put A = s + r and D = s − r, leaving out the last trits. At copy j, the local origin on the left has accumulated the first j terms of r·w since U. The right origin has accumulated the first j terms of s·w since V. Since 2 = −1 modulo three, their unknown coefficient vectors are

**Left    (D before j, A from j on)       Right    (−A before j, D from j on).**

The known offsets are z + h and h − z. At a local origin O the input wire for wᵢ has colour O + wᵢ. The Boolean restriction excludes coincidence of O and O + wᵢ + 1. Its slack has the missing colour O + 2 − wᵢ. Thus a choice of wire can add either sign of one bit, with a known constant.

### A rule that never needs to know w

Scan the two vectors at each boundary. If the weight is zero or one, the origin has at most two possible colours. At weight two, remove one coefficient. Choose the bit wire for coefficient two, or the slack for coefficient one. After the known constant is added, at most two colours remain. Pick any missing colour and predict that its indicator is false.

When no boundary qualifies, predict that the indicator for U = 0 is false. The fallback event is independent of z and h. So, for every fixed w, the fallback is correct exactly two thirds of the time on its cells. If a fraction p of the outer and inner vector choices admits a qualifying boundary, the total score against **each** word is

**S = 2/3 + p/3.**

The proof needs the input and slack triples at each copy. It works with any extra verifier logic preserving these wires and the repeating layout. Other encodings may not expose both signs. The code sends a single answer per indexed pair.

[Stage.bit and challenge_board](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/frames.py) · [Reading a signed literal](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/partial.md)

## 4. The small grid gives away 85.49%

For each row of this table the same public prediction rule achieves its score against every binary word. These are exact fractions over indexed challenges.

| q | n | Only U | Both origins | All copy boundaries |
| --- | --- | --- | --- | --- |
| 3 | 5 | 7/9 | 23/27 | 73/81 |
| 9 | 5 | 59/81 | 565/729 | 1787/2187 |
| 9 | 11 | 59/81 | 565/729 | 577/729 |
| 27 | 5 | 503/729 | 13951/19683 | 5609/6561 |
| 27 | 17 | 503/729 | 13951/19683 | 14059/19683 |

Only U uses the public test A = 0. Both origins also uses D = 0. In those cells the reader knows at least one absolute colour. The final column uses page 3. Each method uses the same fixed fallback on its remaining cells.

### A worked choice

Suppose a left origin equals O = 1 + w₀ + 2w₁. Pick the slack for w₀. Its colour is O + 2 − w₀ = 2w₁. Colour one is impossible for both values of w₁. The reader can exclude one without learning either input bit.

### Checks against the compiler

For q = 27 and n = 5 the test enumerates every indexed pair and evaluates the chosen indicator separately against each of the 32 words. All score 151,443/177,147. A second check takes representatives for both sides and all three wire types. It pins the coherent word and local origins, solves the signed exact-one rows and verifies the M2 label on 192 models.

**Why this does not refute the earlier decoder**

The five-bit grid was a small, table-dependent test. Its successful planted recoveries used a certificate checked on those particular tables. A table compatible with all 32 words at 75% need not have that certificate. The general size condition was deliberately much larger.

[Earlier small-grid checks](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/results.txt) · [Earlier threshold](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md)

## 5. A common distribution for all cells

For the next result we need a single distribution on binary words under which every eligible colour is uniform in each cell that survives the public cancellations. The distribution is a proof device.

Assume x ≠ 0. Over the field of three elements, consider sequences with entries ⟨t,xʲ⟩ for j ≥ 0. Let D be the set of their distinct prefixes of length L, for all nonzero x and all t, including the zero sequence. A block starting later also belongs to this family. Multiplying the powers by a fixed field element only changes the linear functional t.

**L = 2m ⌈log₂(4q²)⌉,               |D| ≤ q².**

### Distinct frequencies differ often

The minimal polynomial of x has degree at most m and nonzero constant term. It gives a reversible linear recurrence for each sequence. Two such sequences have a difference satisfying the product recurrence of order at most 2m. A nonzero difference cannot have 2m consecutive zeros, since they force both its past and its future. Distinct prefixes therefore differ in at least ⌊L/(2m)⌋ positions.

### Make the moments exactly zero

Start with independent fair signs bᵢ in {−1,1} as ternary elements. Put ω = exp(2πi/3). The character for a vector d is χᵈ(b) = ω<sup>⟨d,b⟩</sup>. The Gram matrix G for these characters under the fair law has entries

**G[d,e] = E [ conjugate(χᵈ) χᵉ ] = (−1/2) to the distance between d and e.**

Every off-diagonal entry has absolute value at most 1/(4q²). Hence the maximum column sum norm of G − I is at most 1/4. Solve Gc = e₀, where e₀ selects the zero frequency. The geometric series for the inverse gives the sum of absolute differences between c and e₀ at most 1/3.

The density ρ = ∑ cᵈ χᵈ relative to the fair law is real by the symmetry d ↦ −d and uniqueness of c. It is at least 2/3 and has mean one. Every nonzero frequency in D has zero mean under this new law. With wᵢ = (bᵢ + 1)/2 the corresponding ternary dot products remain exactly uniform, since this change only rescales and shifts them.

[Public setup](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md) · [Source symmetry in PR 64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6a0a163b681a5408eef762fc8a65aabc79c7552e/learning-manufacture/key-between-two-lessons/rejection-order/README.md)

## 6. How far a public table can go

Take n ≥ 3L. Let the verifier accept all words, creating only the n ordinary inputs per copy. Keep all auxiliary wires of the compiler, including the selected-bit negations and slacks.

Mark a cell easy when x = 0, A = 0 or D = 0. Write p for the fraction marked. At x = 0 only coordinate zero can have a nonzero coefficient. In the other two cases at least one origin is known. Page 3 gives one public table reaching 2/3 + p/3 against every word.

### An upper bound even for unlimited computation

Use three consecutive independent blocks of length L with the distribution on page 5. Fix any other bits. In a remaining cell, both A and D come from nonzero power sequences with x ≠ 0. All wires in the bare verifier are a copy origin plus a constant and at most one signed word bit. The negation of a bit has this form too. Its disequality with the original bit leaves the third colour. The terminal origins use the full prefix.

For any selected wire, at most one block is cut by the boundary and at most one is touched by its extra bit. On an intact block its coefficient vector is a nonzero restriction of A, D or their negatives. The common law makes that contribution uniform independently of the rest. The selected indicator is therefore true with probability 1/3, even after the reader sees the cell and chooses the wire.

**max over tables   min over words   S(w)  =  2/3 + p/3.**

Indeed every table has mean score at most this value under the same word law, so some word scores no higher. Randomized readers obey the same upper bound in expectation. After removing the marked cells the exact value is 2/3, since the unchanged last trits still give the fallback that score.

### Counting the marked cells

For x ≠ 0 of degree d, the powers span d dimensions. The two independent uniform functionals t + v and v − t each vanish there with probability 3<sup>−d</sup>. The conditional marked fraction is 2·3<sup>−d</sup> − 3<sup>−2d</sup>. For d dividing m, the number of degree-d elements is 3<sup>d</sup> minus the counts at proper divisors. Remove zero from degree one and count it separately as always marked.

The upper bound also covers a fixed satisfying core with three additional free blocks, if the verifier handles the extra bits only as ordinary inputs to the repeated sums. Fix the core word. Extra gates on the core then add only fixed offsets to copy origins. The same intact block still exists.

**Two objectives on exactly the same remaining cells**

In the free model, choose the all-zero word. The reader can evaluate U = z + h in every cell. The best simultaneous guarantee is 2/3, while the best agreement with one chosen word is 1.

[Compiler wires](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/frames.py) · [Fixed-word scoring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md)

## 7. A quadratic wire changes the score

The following variant gives the left verifier access to the shared public x and adds a colour computed from y = P(x). This wire is extra. It was absent from the five-bit test on page 4.

Let m be even and at least two. Work in ternary basis coordinates. Set d = t + v. Ignore the known shift z + h for a moment. The new wire is U + Q(y), where the first two coordinates use squares and the other coordinates come in pairs.

**Q(y) = y₁² + y₂² + y₃ y₄ + y₅ y₆ + … + yₘ₋₁ yₘ.**

For m = 2 use just the two squares. For each d choose g with first two entries 2d₁, 2d₂ and all subsequent pairs swapped. Then Q(y + g) = Q(y) + d·y + Q(g). Exclude colour z + h − Q(g). This answer is wrong exactly when Q(y + g) = 0. The reader needs d,z,h and never needs y.

### Count the zeros

The first two squares vanish together only at the origin. If a form on R points has Z zeros, adjoining a product of two fresh trits gives 5Z + 2(R − Z) zeros, since a product has five representations of zero and two of each nonzero value. By induction the count is (q − 2√q)/3.

**Score against each y  =  2/3 + 2/(3√q).**

For each fixed y the shift g is uniform. At q = 9 this gives 8/9. If both t + v = 0 and v − t = 0 are excluded as separate cancellation events, d is uniform on nonzero vectors by independence. Dropping one possible g leaves a worst score of (8 − 1)/8 = 7/8 at q = 9.

**Exactly which change matters**

This is a fixed-symbol game with a public shared outer index. The displayed value uses the whole new wire including its three indicators. A Boolean circuit can evaluate the offset locally and the rotating gates can emit it. The tests evaluate the algebraic rule directly. They do not claim that the unmodified board contains this extra wire.

[Quadratic and bent functions](https://arxiv.org/abs/2108.00612) · [Rotating gates](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/frames.py)

## 8. The optimal score for B colours

At one fixed outer point let the hidden symbol y range over all q field values. Permit B colour registers. Each register adds an arbitrary local function of y and its side’s own index to the appropriate origin.

The reader sees all indices and may select any indicator of any register and propose either truth value. To bound its worst score, average over uniform y. At a fixed cell, a register on the left has the form ⟨v,y⟩ + H(y), after absorbing its own linear term and known shifts. Constant shifts on the remote side do not affect the magnitude below. For a right register use −t instead.

### An energy bound for the reader

At a fixed register and local index let M(d) = E over y of ω raised to H(y) + ⟨d,y⟩. Equivalently this is the Fourier coefficient of a function of absolute value one. Parseval gives ∑ over d of |M(d)|² = 1. Each indicator has frequency within (2/3)|M(d)| of 1/3, by the three-character expansion of equality.

For the best answer in a cell, the excess over 2/3 is at most 2/3 times the largest such magnitude. Its square is bounded by the sum of the squared magnitudes times 4/9. Each register contributes 1/q to the expected sum because its remote vector is independently uniform. Jensen’s inequality now bounds the worst-symbol score by

**min over y of score  ≤  2/3 + (2/3)√(B/q).**

### Equality for a family of budgets

Let B = 3<sup>b</sup> with m − b positive and even. Split y and d after coordinate b. Offer one left register for each possible prefix vector j. Its offset is the dot product of j with the prefix of y plus the quadratic form on the suffix. Choose j equal to the negative prefix of d. The remaining suffix is exactly the game on page 7 with q/B possible values. Its score meets the upper bound for every y.

For example, at q = 81 a single quadratic register attains 20/27 and nine registers attain 8/9. The upper bound counts only the B registers allowed in this experiment. It does not bound an unrestricted circuit or change the address count of the original compiler.

[Fourier background](https://arxiv.org/abs/2108.00612) · [Grid scores](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md)

## 9. Group the three indicators together

Return to the original grid and an arbitrary public verifier. Every Boolean address belongs to a triple for one colour. This includes the slacks. Let B count eligible triples across both sides, so N = 3B when all addresses are eligible.

Fix x, a side, a local index and a triple. Let T be the remote dot product plus its last trit at trial symbol y. If the reader selects indicator γ in this triple, the test for truth is T + c = η. Use η = γ on the left and η = −γ on the right, absorbing the remaining terms into the local residue c. Crucially, one common c must work for all three indicators in this context.

Use σ = 1 for a proposed true value, −1 for false and 0 if another triple was chosen or the answer was invalid. For a zero term set η to zero. Take the average over the full remote domain, including unchosen cells. Define

**H(y) = max over c   E [ σ · ( [T + c = η] − 1/3 ) ].**

Average over local indices and sum over the triples to get A(x,y). For each word, the score S(w) minus the mean baseline is at most the average over x of A(x,P(x)). The baseline gives 1/3 on true answers, 2/3 on false ones and zero on invalid outputs. For the upper bound simply insert the offset of the word instead of maximizing.

### A sharper sum of squares

The local H is nonnegative, since averaging over c gives zero. It is at most 2/3 times the magnitude of the Fourier coefficient of σ·ω<sup>−η</sup> at (y,1) on the remote index. Parseval bounds the sum of these squared magnitudes over y by the mean of σ². Jensen over local indices and Cauchy–Schwarz across B triples now give

**E = (1/q) ∑ over x,y of A(x,y)²  ≤  4B/9.**

Each cell contributes to at most one triple. With only a fraction p of cells retained and the others treated as erasures, the right side becomes 4Bp/9. All scores still divide by the original grid size. A single quadratic register attains 4/9 in the separate symbol game. The earlier real-coefficient argument for N individual addresses gave 2N/9.

For a public filter retaining a fraction p > 0, a score of at least 2/3 + δ among retained cells gives a full-grid gap of at least pδ above the baseline. With the strict margin on page 10, q > max { k, 4Bk / (9pδ²) } suffices. This calculation allows the filter to depend on the public indices.

[Previous independent scores](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/coherence.py) · [Colour groups](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/first-bit/frames.py) · [Interpolation](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf)

## 10. A smaller sufficient field

Let k = max(1,n − 1), fix a target 2/3 + δ and put Δ equal to the target minus the observed baseline. Then Δ ≥ δ. A sufficient condition for complete list recovery is qΔ² > kE.

### Interpolation with a strict margin

Choose an integer λ greater than (2qΔ + kq)/(qΔ² − kE). At (x,y) impose multiplicity ⌊λ A(x,y)⌋ on a bivariate polynomial. As 0 ≤ A ≤ 1, the cost C in homogeneous equations and the total multiplicity M on a qualifying word satisfy

**2C ≤ λ²qE + λq²,               M ≥ λqΔ − q > 0.**

By the choice of λ, (λqΔ − q)² > 2kC. Monomials of weight i + kj at most ⌈λqΔ − q⌉ − 1 therefore outnumber the constraints, by the triangle count in the earlier note. Solve the homogeneous system. Substitution of any qualifying polynomial yields a univariate polynomial of degree below its root multiplicity sum, so it vanishes. List binary roots and verify each by replay, as in PR 66.

### Worst-case size comparison for full tables

**q > max { k,  4 k N / (27δ²) }      with N = 3B.**

The previous second term was 16kN / (9δ²). The leading bound falls by a factor of twelve before rounding to powers of three. For a fixed rational δ, or inverse-polynomial strict margin, the scale is polynomially bounded. A field chosen with constant slack also works. This is a grid-size result. Larger multiplicities may increase solving cost.

With n = 5, δ = 1/12 and only two eligible triples, the sufficient q falls from 6,561 to 729. This divides the number of cells by 729. Page 4 allows many more triples. We calculated these sizes without building either grid. At smaller sizes the checks verify 240 signed cases with erasures and recover the earlier planted lists.

**The question that remains**

At the calibrated size, can a polynomial-time reader make even one satisfying word reach 3/4 on every satisfiable formula? The reduction on page 9 of the previous note still applies. Proving that every reader fails somewhere would separate P from NP. An upper bound on the worst word cannot supply that step.

[Root extraction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/interpolate.py) · [Earlier equivalence](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows/witness/NOTE.md) · [Open status](https://www.claymath.org/millennium/p-vs-np/)
