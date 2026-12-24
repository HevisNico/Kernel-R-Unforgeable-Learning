# Avoiding consensus in shifted tables

**Kernel R** · Updated 22 December 2026

[**One-bit leakage from shifted tables and adaptive derandomization** · 26 pages](consensus.pdf) · [LaTeX source](consensus.tex) · [Prior work](prior-work.md) · [Search log](consensus-searches.csv) · [Reproduction](#reproduction)

[**Quantified derandomization for polynomials and depth-three circuits** · 18 pages](quantified.pdf) · [LaTeX source](quantified.tex) · [Prior work](quantified-prior-work.md) · [Search log](quantified-searches.csv)

[**Low-weight Reed–Muller words over every finite field** · Kernel R · 19 pages](reed-muller.pdf) · [LaTeX source](reed-muller.tex) · [Prior work](reed-muller-prior-work.md) · [Search log](reed-muller-searches.csv)

Earlier notes · [Cubic word, 12 pages](square-root.pdf) · [Quadratic word and reduction, 19 pages](main.pdf) · [Review questions](#review-questions)

Can we write down one word that a collection of voters fails to reproduce with overwhelming agreement? Each voter reads $b$ balanced binary tables at index $x$ shifted by linear functions of the same seed. Any $t$ shifts are jointly uniform. A seed witnesses a word if **at least one** position has at most $60\%$ support for its prescribed bit. The task asks for at least $2^{\lfloor\sqrt r\rfloor}$ witness seeds out of $2^r$.

See [page 3 of the preprint](consensus.pdf#page=3) for the full input promises. At most one word fails. Even a word that occurs in the image may qualify.

## What the preprint adds

[Theorem 1](consensus.pdf#page=2) gives quantitative bounds for several bits at once. Let $x'$ be the first $n'$ bits of $x$, with $n'=n$ or $n-1$, and let $A$ be any surjective binary linear map to $j$ bits. Set $D=A((x')^7)$. The vector $Z$ contains one arbitrary bit from each shifted address. For $t=\lfloor N^\tau\rfloor$, $0<\tau\le 1/3$ and $b\le 2t+\sqrt t$, the following bounds hold as $n$ grows.

| Question | Total variation bound | Vanishing error for $j=\lfloor\lambda n\rfloor$ |
| --- | --- | --- |
| How close is $(D,Z)$ to an independent uniform output paired with $Z$? | $O(2^{j/2}N^{-1/4})$ | $0<\lambda<1/2$ |
| How close is the law of $Z$ given each value of $D$ to its unconditioned law, for $3\nmid n'$? | $O(2^j N^{-1/4})$ | $0<\lambda<1/4$ |

[Pages 12–13](consensus.pdf#page=12) prove both bounds using a common event for the biased reads. This gives a randomized encoding for Shamir sharing over a binary extension field. [Page 14](consensus.pdf#page=14) gives the upper construction for general shifts. Its sharpness statement applies to fixed words against unrestricted voters.

[Theorem 3](consensus.pdf#page=3) and [Corollary 5](consensus.pdf#page=23) give the adaptive reductions for consensus and for an explicit multi-output circuit. The queries can be much wider than the unconditional range. **A polynomial-time selector for all widths remains open.**

## One voter, a list of voters and derandomization

[Follow-up note, 12 pages](voters.pdf) · [LaTeX source](voters.tex) · [Finite checks](check_voters.py)

[Page 11](voters.pdf#page=11) gives a short, separate reduction. Given a circuit on $r$ bits with three possible outputs, find a label it misses on at least $2^{\lfloor\sqrt r\rfloor}$ inputs. A deterministic polynomial-time algorithm for this task is equivalent to $\mathsf{prP}=\mathsf{prBPP}$. Each call rules out a child carrying more than three quarters of the current Walsh energy whenever that energy is still large. The reduction needs a selector for arbitrary circuits.

[Pages 2–6](voters.pdf#page=2) compare a single small randomized circuit with a polynomial list of them. The sampler draws a list member and a private tape once for the whole word. Avoiding any word of probability at least $19/20$ for the list suffices for promise derandomization. A shared set of sampled points checks previous answers.

| Affine reads | Width | Consequence of a polynomial-time selector |
| --- | --- | --- |
| Original total size bound, common voter | $2t+C_\tau\sqrt t$ | [Local hardness on almost all inputs](voters.pdf#page=9). The reverse direction can require a smaller size exponent. |
| Larger group budget, separate voters | $2t+C_\tau\sqrt t$ | [Full promise derandomization](voters.pdf#page=10), even for coordinate reads |
| Larger group budget, common voter | $2t+t^{1/2+\varepsilon}$ | [Full promise derandomization](voters.pdf#page=10) for every fixed $\varepsilon>0$ |

In the last two rows the bound on total size is replaced by a polynomial group count and a bound per voter. The note leaves the original selection problem open.

## Quantified derandomization for polynomials and depth-three circuits

The [unified preprint](quantified.pdf) treats [Open Problems 6 and 7 in Roei Tell's survey](https://eccc.weizmann.ac.il/report/2021/120/download/#page=52) using one sampling theorem. The [literature comparison](quantified-prior-work.md) identifies earlier versions of the individual techniques and the parameter ranges that matter for each question. The proofs await independent review.

- [Pages 2–3](quantified.pdf#page=2) give the sampler, its stability under changes on a set of small evaluation rank, and the two applications. For fixed $C$, a list indexed by $O_C(\log(n+1))$ bits hits every nonzero polynomial function of degree at most $d$ whose zero fraction is at most $Cq^{-d}$. The bound is $o(d\log n)$ when $d$ grows. The lower bound on page 2 explains the restriction.
- [Pages 4–8](quantified.pdf#page=4) compare prior bounds and prove the general result. Two moment matrices detect the origin even if the field sum cancels. Multiplying by a polynomial that vanishes on the changed positions reduces the problem to two applications of the same sampler.
- [Pages 9–12](quantified.pdf#page=9) give a direct algorithm for XOR–AND–XOR. With at most $n^c$ middle gates and at most $2^{n^\alpha}$ exceptions to a common bit, a majority over the Hamming ball of any fixed radius $k>c/(1-\alpha)$ recovers the bit for all sufficiently large $n$. The paper gives a finite criterion, matching term counts for a fixed ball, and a selector allowing a dense polynomial part.
- [Pages 13–16](quantified.pdf#page=13) separate a single test from a majority of its linear images. They also show that selecting a label for amplified first Walsh comparisons in full generality is equivalent to $\mathsf{prP}=\mathsf{prBPP}$. The equality remains open here.
- [Pages 17–18](quantified.pdf#page=17) summarize the checks, references and manuscript history.

Earlier versions of the two arguments remain available in the [affine subspace note](flats.pdf) and the [finite-field moments note](moments.pdf).

## Rank-two changes before the Walsh vote

[Research note, 11 pages](changes.pdf) · [LaTeX source](changes.tex) · [Finite checks](check_changes.py)

This follow-up changes the maps used in the vote on [page 15 of the unified preprint](quantified.pdf#page=15). Each original map $E_i$ is composed with invertible linear maps $A_j$ satisfying $\operatorname{rank}(A_j-I)\le 2$. One plurality is taken over all pairs. The extractor guarantee is preserved. Starting with the shorter seed on [page 14](quantified.pdf#page=14) keeps the total within $2R^{256}$ maps for sufficiently large parameters.

- [Pages 3–5](changes.pdf#page=3) give a deterministic construction. For Boolean tests of bounded binary degree, a child with the stated energy gap gets over $60\%$ of the votes at **every nonzero word**. This also covers weighted sums of bounded-degree signs with polynomial total absolute weight. For encoded three-label tests the note gives a separate guarantee under a structural hypothesis on the rare errors.
- [Page 6](changes.pdf#page=6) shows that rank one can fail even for a quadratic test and changes chosen with knowledge of the test. The example uses a particular admissible choice of index sets and the specified tie rule.
- [Pages 7–10](changes.pdf#page=7) show that a uniform, test-independent construction for all dominant comparisons is equivalent to the existence of a language in $\mathsf E$ requiring circuits of size $2^{\Omega(n)}$ at every sufficiently large length. The same lower bound follows from an adaptive selector using only evaluations of the original amplified first comparisons. A selector given a circuit description has more information. The general derandomization question remains open.

## Reversible corrections for Walsh votes

[Research note, 9 pages](repairs.pdf) · [LaTeX source](repairs.tex) · [Finite checks](check_repairs.py)

Keep the original list of linear maps and add **two equally weighted copies**. Each new copy first applies a permutation that is its own inverse and fixes zero. The permutations can depend on the test and can be nonlinear. The combined list preserves the extraction guarantee. Take one plurality over all three copies.

- [Pages 2–3](repairs.pdf#page=2) construct a partition into small affine spaces from estimates of conditional averages. For at most $2^h$ exceptions, the two permutations can move just $h+2$ prescribed coordinates while leaving at most one exception among the three images of each nonzero word. In the worst case $h+1$ prescribed coordinates do not suffice.
- [Pages 4–6](repairs.pdf#page=4) use pairwise independence and a second moment bound. For tests of bounded binary degree, and more generally the weighted sums on page 6, the dominant label gets over $60\%$ at every nonzero word. All displacements lie in a public subspace of dimension $O(s)$ for test size bound $s$. For general circuits a uniform polynomial-time construction with these guarantees is equivalent to $\mathsf{prP}=\mathsf{prBPP}$.
- [Pages 7–8](repairs.pdf#page=7) give an admissible design and a quadratic test for which two equally weighted copies fail even with arbitrary permutations fixing zero. With the original list and two corrections, each correction with $O(s)$ displacement dimension needs binary degree $\Omega(s^{2/5})$ when $R$ is the least power of two at least $s^{64}$. This separates linear maps from the nonlinear permutations above at the same number of copies and displacement budget.

## Partitions for polynomial tests and Walsh votes

[Research note, 13 pages](partitions.pdf) · [LaTeX source](partitions.tex) · [Finite checks](check_partitions.py)

The partition used for the reversible corrections can be chosen **before seeing the test**. Both ends of a swap recover the same small part from their own address. They choose partners from the observed votes in that part, without estimating conditional averages of the test.

- [Pages 2–4](partitions.pdf#page=2) give a generator for polynomial tests over finite fields. Its output includes its entire seed. Translates of its graph partition the domain. For common zero sets of fixed binary degree the resulting extractor has a matching order of output loss for relative error at every output.
- [Pages 5–8](partitions.pdf#page=5) extend the sparse-support sampler to every part of a partition. A separate bound on evaluation rank gives inverse-polynomial error for structured binary exceptions at the critical degree. The radius can grow when the circuit has few inputs relative to its size.
- [Pages 9–11](partitions.pdf#page=9) combine the two estimates for Boolean functions given by weighted sums of bounded-degree polynomial signs with polynomial total absolute weight, allowing the sparse changes on page 8. The three copies give the dominant label over $60\%$ of the votes at every nonzero word. The same tools directly simulate an $\mathsf{RP}$ machine in deterministic polynomial time if its acceptance test on the random bits has this structure on yes inputs. The simulator needs no decomposition of the test.
- [Page 12](partitions.pdf#page=12) shows that even one successful word in a fixed publicly enumerable part for every unrestricted test with a dominant label would imply an exponential circuit lower bound for $\mathsf E$. The general $\mathsf P=\mathsf{RP}$ question remains open.

## Binary polynomials of small weight

[Research note, 13 pages](weight.pdf) · [LaTeX source](weight.tex) · [Finite checks](check_weight.py)

A nonzero binary polynomial of degree at most $d$ on $n$ variables has weight at least $2^h$, where $h=n-d$. Fix $C\ge 1$. What if its weight is at most $C2^h$?

- [Theorem 1](weight.pdf#page=2) writes it as a sum modulo two of at most $\lfloor C\rfloor$ pieces. Each piece has global degree at most $d$ and is supported on a flat of dimension $h+O_C(1)$, with bounded degree in its local coordinates. [Pages 6–8](weight.pdf#page=6) use additive energy and a common choice of coordinates to handle intersections.
- [Pages 3–5](weight.pdf#page=3) give a separate elementary argument. Projecting onto $h-2$ bits forces an affine dependence through every support point. Counting them yields a pointwise Fourier bound. For polynomials with at most $C2^h$ **zeros**, explicit hitting sets have optimal size up to constant factors, $\Theta_C(h+1)$, for all sufficiently large $d$. This addresses one range of [Tell's Open Problem 5](https://eccc.weizmann.ac.il/report/2021/120/download/#page=51).
- [Pages 8–9](weight.pdf#page=8) give sharp affine rank for integer $C$ and large $h$, an exact sequence of minimum sizes for full-rank zero-sum sets, and the leading constant for hitting sets when $C$ is a power of two, $h$ grows and $n\ge C(h+1)$.
- [Pages 10–12](weight.pdf#page=10) give inverse-polynomial accuracy for arbitrary Boolean combinations of logarithmically many small-weight polynomials at fixed ratio. A logarithmically growing ratio is allowed in the parity-sum theorem and in the exceptional sets of the one-sided simulation. These results require structure on the tests. The unrestricted problem remains open.

## Rare zeros over every finite field

[Research note, 12 pages](fibers.pdf) · [LaTeX source](fibers.tex) · [Finite checks](check_fibers.py)

Fix $C\ge1$ and $1\le d\le n$. On $\mathbb F_q^n$, consider polynomials of degree at most $d$ with at most $Cq^{n-d}$ zeros.

- [Theorem 1](fibers.pdf#page=1) gives deterministic hitting sets of optimal order $\Theta_C(n-d+1)$ whenever $q^d$ is sufficiently large in terms of $C$. The constants are uniform in the field. The seed length is $\log_2(n-d+1)+O_C(1)$ bits. This extends the range treated in the binary note for [Tell's Open Problem 5](https://eccc.weizmann.ac.il/report/2021/120/download/#page=51). General zero densities remain open.
- [Theorem 2](fibers.pdf#page=2) covers the zeros by at most $\lfloor C\rfloor$ affine spaces of dimension $n-d$ for large $q$. It also applies to supports with extra degree. A first projection gives polynomial equations by interpolation. A fresh projection shows that a tangent space at each regular point contains nearly $q^{n-d}$ support points. [Page 7](fibers.pdf#page=7) explains why the conclusion about values is specific to indicators.
- [Pages 8–10](fibers.pdf#page=8) use weighted affine dependences for bounded fields and construct a short list against all affine hyperplanes. [Page 11](fibers.pdf#page=11) gives inverse-polynomial estimation and a restricted one-sided simulation over growing fields of characteristic two. The field size, weight ratio and degree must satisfy the stated inequalities.

## Low-weight Reed–Muller words over every finite field

[Preprint, 19 pages](reed-muller.pdf) · [LaTeX source](reed-muller.tex) · [Prior work](reed-muller-prior-work.md) · [Search log](reed-muller-searches.csv) · [Finite checks](check_reed_muller.py)

Fix $C\ge 1$ and put $h=n-d$. A word of degree at most $(q-1)d$ and weight at most $Cq^h$ over any finite field can be written as a sum of at most $\lfloor C\rfloor$ words of the same degree bound. Each term lives on an affine space of dimension between $h$ and $h+B(C)$. The equality includes values at intersections. The excess bound is independent of the field and the ambient dimension.

- [Pages 2–4](reed-muller.pdf#page=2) give the additional orders, the three-line example, the comparison to the two earlier notes and the distance bound.
- [Pages 5–10](reed-muller.pdf#page=5) obtain the initial cover. At fixed field size a degree cost for partially filled coordinate fibers controls the passage from additive subgroups to field-affine spaces. Large fields use the projection argument of [Rare zeros](fibers.pdf).
- [Pages 11–13](reed-muller.pdf#page=11) choose coordinates separately on each flat and split the values without losing degree. Minimum distance forces the exceptional positions to agree.
- [Pages 14–15](reed-muller.pdf#page=14) give the sharp affine rank bound $\lfloor C\rfloor(h+1)$ for large $h$ when $C-\lfloor C\rfloor$ is below $1/2$ for $q=2$ or $1-2/q$ otherwise. They include uniqueness near maximum rank and counterexamples at the endpoints.
- [Pages 16–19](reed-muller.pdf#page=16) give deterministic polynomial-time recovery for fixed parameters from a complete list of nonzero values, finite checks and sources. The proofs await independent review. The case of all orders with one field-independent bound remains open.

## Affine leaves for rejecting prefixes

[Research note, 10 pages](affine-leaves.pdf) · [LaTeX source](affine-leaves.tex) · [Finite checks](check_affine_leaves.py) · [Recorded output](affine-leaf-results.txt)

Can a tree of affine queries certify that one prefix has no rejecting extension? In an explicit family with $m+o(m)$ binary gates and at most $2^{\lfloor\sqrt m\rfloor}$ rejections, mark $t=(1-o(1))\sqrt m$ products. A leaf can check any $k$ of them together and all unmarked equations for free. For $1\le k\le t$ the minimum number of leaves is polynomial exactly when $t-k=O(\log m)$.

- [Pages 2–6](affine-leaves.pdf#page=2) define the certificate and relate the cost of a signed decomposition to the binary ranks of graph cuts. The lower bound allows arbitrary affine partitions.
- [Pages 7–9](affine-leaves.pdf#page=7) give the graphs, a clause application and the circuit. Even one omitted prefix forces the lower bound. Four specified prefix bits and a single derived product identity suffice under a stronger rule.
- [Page 10](affine-leaves.pdf#page=10) records the checks and references. The proofs await independent review.

## Rank tests and heavy prefixes

[Research note, 11 pages](rank-prefixes.pdf) · [LaTeX source](rank-prefixes.tex) · [Finite checks](check_rank_prefixes.py) · [Recorded output](rank-prefix-results.txt)

How much Fourier mass does it take to cover every input on which a linear sampler misses a dense target? For one explicit list and a binary rank test on a $t$-by-$2t$ matrix, the minimum nonconstant mass at mean at most $1/2$ is $(1+o(1))2^{t-2}$. The same estimate holds for the event that some prefix has too many rejected continuations.

- [Pages 2–7](rank-prefixes.pdf#page=2) prove the sampling guarantee for index-dependent tests, count all gates together and match the leading constant. The lower bound survives every affine change of coordinates. A full-rank block gives an explicit accepting input.
- [Page 8](rank-prefixes.pdf#page=8) returns to the [earlier list](history.pdf#page=9). Jointly surjective outputs can be chosen before seeing the target. For arbitrary dense targets the worst cost has logarithm $r/2+O(\log m)$ on $r$ output bits when $r/\log m$ grows without bound. The lower bound for this list allows unrestricted target size.
- [Pages 9–11](rank-prefixes.pdf#page=9) treat polynomial signs, give a sufficient condition for finding a path, prove sharp bounds for unrestricted sets and document the checks. The arguments await independent review.

## Rank-one changes of a linear sampler

[Research note, 9 pages](rank-one.pdf) · [LaTeX source](rank-one.tex) · [Finite checks](check_rank_one.py) · [Recorded output](rank-one-results.txt)

Keep one linear surjection $L$ from $m$ bits to $r$ bits. Each additional map adds a fixed word to $Lx$ when one linear form on $x$ is one. All maps stay onto. How many changes are needed to hit every dense target at every nonzero input?

- [Pages 2–3](rank-one.pdf#page=2) give the exact minimum $m+(2^r-1-t)\lceil m/t\rceil$ for targets of size at least $t$, subject to the two length conditions of Theorem 1. Shortened polynomial evaluation codes attain the integer bound.
- [Page 4](rank-one.pdf#page=4) constructs $(2+o(1))m$ changes for affine parities with up to $m/(\log m)^2$ truth-table errors, for $r=\lfloor m^\sigma\rfloor$ with fixed rational $0<\sigma<1/4$. The leading constant is optimal.
- [Pages 5–8](rank-one.pdf#page=5) characterize exponential circuit hardness in $\mathsf E$ using public lists, even for a Fourier bound on balanced tests with a supplied accepting word. This also explains why a lower bound for those lists can coexist with an easy path in the [original sampler](history.pdf#page=9). The hardness hypothesis remains open and the arguments await independent review.

## Searching a circuit through its gate operands

[Research note, 21 pages](gate-boxes.pdf) · [LaTeX source](gate-boxes.tex) · [Finite checks](check_gate_boxes.py) · [Recorded output](gate-box-results.txt)

Suppose a circuit on $n$ bits rejects every input or rejects at most $2^h$ inputs. Choose an operand of each multiplication, guess its value and check consistency with the wiring. Each input has one valid encoding. A deterministic layered graph selecting more than $2^h$ valid words suffices for decision, with an actual input on success.

- [Pages 2–7](gate-boxes.pdf#page=2) give two exact searches. One uses few remaining equations. The other shares prefixes that leave the same space of equations on suffixes. A chain can require unbounded nullity at every acceptance and still use two states per layer.
- [Pages 8–10](gate-boxes.pdf#page=8) count the inputs covered by invertible systems and separate full coverage from decision. For one choice of controls, full coverage needs exponential width in every order while a width-one graph covers $2^{n/2}$ inputs.
- [Pages 11–15](gate-boxes.pdf#page=11) give a stronger obstruction for circuits of size $o(n^{1+\delta})$ for each fixed rational $0<\delta<1$. Even if either operand or their sum can be chosen independently at each listed product, polynomial width and logarithmic letters cover only polynomially many inputs when the graph selects valid words. This also applies with polynomially many residual values. The obstruction can accompany an arbitrary empty or half-dense test.
- [Page 16](gate-boxes.pdf#page=16) leaves some products as formal polynomials. This handles the standalone example.
- [Pages 17–20](gate-boxes.pdf#page=17) bound coverage for linear states on trees of growing degree. A rank condition on changes to internal operands forces enough local readings for the bound to apply. A table of field values gives a different polynomial algorithm on this example. The underlying arbitrary test remains open. The proofs await independent review.

## Sampling from the output alone

[Research note, 24 pages](output-cuts.pdf) · [LaTeX source](output-cuts.tex) · [Finite checks](check_output_cuts.py) · [Recorded output](output-cut-results.txt)

An explicit list uses only the final bit. The rejections on a nonempty instance may be covered by polynomially many exponentially rare sets. Each can have its own unknown reading order and its own fixed-degree change of coordinates.

- [Pages 2–6](output-cuts.pdf#page=2) give the sufficient rank and width conditions. A sharp product inequality needs only individual block distributions. An adaptive version uses the event probability when a fresh input supplies each segment.
- [Pages 7–13](output-cuts.pdf#page=7) expose the evaluation points of a polynomial sampler. For fixed $d$ and $h=\lfloor n^\epsilon\rfloor$, a graph of at most $2^{h-2}$ points costs $2^{\Omega_d(h)}$ in total width to cover even halfway in degree $d$. In degree $d+1$ it becomes a coordinate subspace. The obstruction can accompany an arbitrary empty or half-dense test.
- [Pages 14–16](output-cuts.pdf#page=14) give an almost linear dependence on width for one hidden affine order, the sharp exponential rate for affine covers at a specified block scale and a large identity submatrix at every balanced affine split.
- [Pages 17–20](output-cuts.pdf#page=17) give a near-linear size circuit that rejects every entry of the first list. Adding masks from an evaluation code handles this example, including unknown partitions, subspaces and translations.
- [Pages 21–23](output-cuts.pdf#page=21) show how a second circuit tests the corrected list. Each finer spacing handles the preceding example. Every fixed number of these corrections still admits a circuit of size $n^{1+o(1)}$ that rejects the entire list and very few inputs overall. This limits the specified lists. Search using arbitrary circuit information remains open. The proofs await independent review.

## Counting inputs across a circuit cut

[Research note, 16 pages](input-cuts.pdf) · [LaTeX source](input-cuts.tex) · [Search and finite checks](check_input_cuts.py) · [Recorded output](input-cut-results.txt)

An $n$-input circuit is identically zero or has at most $2^h$ zeros. Here the circuit determines which inputs stay in the search. Partition its vertices into parts with at most $K=O(\log n)$ inputs each, allowing any number of gates. Write $c_K$ for the least number of wires crossing between parts.

- [Pages 2–4](input-cuts.pdf#page=2) count the inputs compatible with a partial transcript. With a supplied partition of cost $c$, the search is polynomial for $n-c\ge h-O(\log n)$. The same guarantee allows a shared value computed by a polynomial-width pass.
- [Pages 5–7](input-cuts.pdf#page=5) find useful parts by directed cuts without an optimal partition. For $h=o(n)$, any fixed positive fractional saving $1-c_K/n$ suffices.
- [Pages 8–10](input-cuts.pdf#page=8) adapt the [graph fraction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/81bb2b2d38fe353db8cf8ad13ba731880f4c0ce9/papers/local-arrow-of-time/capacity.pdf#page=5) by measuring expansion against the number of inputs. At threshold one, insufficient saving leaves a subgraph containing at least $n-(2K-1)h$ inputs and expanding on every set with one to $K$ inputs.
- [Pages 11–15](input-cuts.pdf#page=11) give a polynomial search if $\theta_X+\limsup h/n<1$. At equality the general empty or half-dense test still reduces to this problem, even with bounded degree, ordinary $\theta=0$ and an optimal partition supplied. The reduction gives no lower bound for arbitrary search. The proofs await independent review.

## Which inputs can a circuit keep private?

[Research note, 16 pages](functional-cuts.pdf) · [LaTeX source](functional-cuts.tex) · [Search and finite checks](check_functional_cuts.py) · [Recorded output](functional-cut-results.txt)

For the same promise, express the circuit as quadratic updates and an affine output over $\mathbb F_2$. Give disjoint groups of updates independent input coordinates in a basis we can choose. Each group discloses parities sufficient for the other groups to evaluate their updates. The remaining gates form a common circuit.

- [Pages 2–7](functional-cuts.pdf#page=2) optimize the input basis for a fixed family of groups. With $b$ independent parities, $g=n-b$ and at most $K$ independent quadratic parts per group, the search takes $2^{K+\max(0,h+1-g)}$ times a polynomial. For constant group size $k$, a polynomial algorithm finds at least $1/(2k+1)$ of the best saving without a supplied partition.
- [Pages 8–10](functional-cuts.pdf#page=8) eliminate reversible changes of variables. A grid with $\theta_X=1$ and a nonlinear change admits a single transcript covering $3^{n/2}$ inputs.
- [Pages 11–13](functional-cuts.pdf#page=11) give a weight test that makes the best saving zero, even under affine restrictions of bounded codimension. The construction can accompany an arbitrary empty or half-dense test. This obstruction concerns a fixed list of updates.
- [Pages 14–15](functional-cuts.pdf#page=14) bypass the weight test by averaging a score over the retained words. In the example the test costs no additional branching. The score must be supplied in the coordinates of the search. The unrestricted circuit remains open and the proofs await independent review.

## Parallel queries for a dense circuit

[Research note, 16 pages](parallel-avoid.pdf) · [LaTeX source](parallel-avoid.tex) · [Finite checks](check_parallel_avoid.py) · [Recorded output](parallel-avoid-results.txt)

For an arbitrary circuit on $m$ bits, find an accepting input whenever at least half the inputs accept. The reduction asks the [explicit sampler question](main.pdf#page=15) in batches of $w$ queries. Up to $E<w$ answers per batch may be invalid, with no indication of which ones.

- [Pages 2–5](parallel-avoid.pdf#page=2) give an upper bound of $(1+\varepsilon)m/\log_2(1+\lfloor w/(E+1)\rfloor)$ rounds for polynomially bounded $w$ and fixed positive slack. Quantiles of whole blocks protect different positions. A matching leading constant holds for reductions that access an arbitrary predicate by evaluation.
- [Pages 6–13](parallel-avoid.pdf#page=6) replace several random bits at once. The sampler weights recovered messages by squared bias. All earlier tables are explicit. Even one valid answer per batch suffices in at most $(1+\varepsilon)m$ rounds.
- [Pages 14–16](parallel-avoid.pdf#page=14) show sharpness of the mass bound for unrestricted tables, check a small analogue on all four-bit truth tables and compare the weakest reply guarantee with avoiding one long word. The reduction leaves the deterministic implementation of the replies open. The proofs await independent review.

## Additive counting at the last read

[Research note, 17 pages](last-reads.pdf) · [LaTeX source](last-reads.tex) · [Algorithm and finite checks](check_last_reads.py) · [Recorded output](last-read-results.txt)

An oblivious branching program reads a fixed sequence of bits. Given its transition tables, we estimate the entire final distribution and return a real input for each state assigned positive mass. With at most $k$ reads per variable, the time is polynomial in the length, width and inverse additive error for fixed $k$. Occurrences may interleave arbitrarily.

- [Pages 2–6](last-reads.pdf#page=2) keep each bit symbolic until its final use. The comparison of two histories on the same live input is a product program with one fewer read per remaining variable. The additive error bound gives a witness for dense acceptance.
- [Pages 7–9](last-reads.pdf#page=7) give a certificate for shorter lists, an example attaining the local squared error and a way to answer a sampler question when just one output bit has the stated representation.
- [Pages 10–12](last-reads.pdf#page=10) give valid replies for the first median batch of every replacement and for all batches of the first eight replacements for any predicate in the parallel query construction. The latter covers only a logarithmic number of input bits.
- [Pages 13–17](last-reads.pdf#page=13) add a validation step to the sampler. For this variant, estimates of the original predicate on restricted inputs suffice to answer all median batches. The general construction of the replies remains open. The proofs await independent review.

## Counting across repeated scans

[Research note, 20 pages](block-reads.pdf) · [LaTeX source](block-reads.tex) · [Python implementation and checks](check_block_reads.py) · [Recorded output](block-read-results.txt)

The previous algorithm pays once for each occurrence of a bit. Here each block supplies its transition as an ordered matrix product, with a separate variable order allowed in every block. If each variable belongs to at most $d$ blocks, the proposed algorithm gives deterministic additive approximation and witnesses in time polynomial in the explicit description and inverse error for fixed $d$.

- [Pages 3–7](block-reads.pdf#page=3) use a fresh suffix in a comparison of two histories, leaving its original values in earlier blocks. An evaluation bound transfers the error to the actual input. Each comparison reduces maximum block incidence by one.
- [Pages 8–10](block-reads.pdf#page=8) construct the factors from schedules. For a fixed crossing budget a greedy algorithm attains at most twice the incidence of any feasible partition for each variable.
- [Pages 11–14](block-reads.pdf#page=11) allow an adaptive read-once final decision diagram on the same input. A shifted inner product example in this extension requires growing read multiplicity for polynomial-width oblivious programs even at two-thirds agreement.
- [Pages 15–17](block-reads.pdf#page=15) exhibit a grid where merging consecutive complete scans forces exponential dimension. Reusing the maps through stored tables can avoid this problem even for noncommuting updates when the storage bound holds.
- [Pages 18–20](block-reads.pdf#page=18) cover the implementation and related work. The Python checks use schedules and explicit tables, including two deliberately different implementations of a 64-bit grid predicate. No efficient partition is assumed to exist for arbitrary programs. The proofs await independent review.

## Counting with score differences

[Research note, 20 pages](score-intervals.pdf) · [LaTeX source](score-intervals.tex) · [Python implementation and checks](check_score_intervals.py) · [Recorded output](score-interval-results.txt)

For a fixed-degree integer polynomial on independent uniform bits, [Theorem 1](score-intervals.pdf#page=2) proposes one deterministic list of inputs estimating **all interval probabilities** to additive error $\varepsilon$. The time is polynomial in the binary description length, the number of bits and $1/\varepsilon$. Every listed score has a witness. The list depends on the polynomial.

- [Pages 3–6](score-intervals.pdf#page=3) average the collisions of shifted dyadic bins. Each comparison depends only on a difference of two restrictions to the same live bits. Its degree drops, even for large coefficients or exact ties.
- [Pages 8–10](score-intervals.pdf#page=8) treat boxes, simultaneous polynomial equations, cyclic intervals and group products. Introducing a fresh variable per circuit gate can cost an exponential factor in precision.
- [Pages 11–12](score-intervals.pdf#page=11) replace ordered matrix factors by the ability to count joint outputs of a fixed number of restricted transitions. The number of blocks using each bit stays bounded in this reduction.
- [Pages 13–16](score-intervals.pdf#page=13) give a constant-width grid program with distinct noncommuting updates. Three residues of degree at most six describe the entire output. Even a rewritten ordered matrix product of polynomial width needs growing read multiplicity to predict its sign with 90% agreement.
- [Pages 17–20](score-intervals.pdf#page=17) give a limitation in the permutation group on three objects, the implementation for one integer score with optional residue labels and comparisons with prior work. The proofs await independent review.

## What a table of failed runs can tell us

[Research note, 16 pages](records.pdf) · [LaTeX source](records.tex) · [Finite checks](check_records.py)

Each row records the input and every wire of an actual computation up to a final parity. Every recorded run rejects. For any fixed $t\ge 3$, the table can reproduce the exact frequencies of the full population on every set of at most $t$ columns, even when almost every input accepts.

- [Pages 2–7](records.pdf#page=2) give a deterministic reduction from arbitrary circuits. Triples of columns suffice to replay any input. The augmented binary span of the possible runs either equals the recorded span or has **one extra dimension**. In the latter case at least $1-2^{-N^\alpha}$ of the runs leave the recorded span, for record length $N$ and fixed rational $0<\alpha<1$. Deciding between the two cases in polynomial time is equivalent to $\mathsf{prP}=\mathsf{prBPP}$.
- [Pages 8–9](records.pdf#page=8) compute the span of the binary pairwise closure in polynomial time and show how three letters suffice to recover the hard problem using pairs.
- [Page 10](records.pdf#page=10) allows adaptive edits to past inputs. The recorded tapes can affinely span the entire input cube while every tape built in at most $c_t N$ steps still rejects. Each step applies a fixed binary affine rule on an interval of two available tapes, keeping the first tape elsewhere.
- [Pages 11–14](records.pdf#page=11) study an unknown circuit in a known gate order. Given a deterministic search algorithm for explicit dense circuits, the observer needs only the output and one named gate bit per fresh input. Even with full traces, a sufficiently small number of adaptive batches would imply circuit lower bounds. Efficiently choosing the next input in general remains open.

## Escaping the span of failed runs

[Research note, 11 pages](escape.pdf) · [LaTeX source](escape.tex) · [Algorithms and checks](check_escape.py)

Write $R$ for the rejected tapes. For a fixed $a\in R$, form the matrix $K_a(x,y)=\mathbf{1}[x+y+a\in R]$ indexed by $x,y\in R$. The algorithms below only run the computation on chosen tapes. They need no enumeration of $R$.

- [Theorem 1](escape.pdf#page=1) gives a deterministic list of $O(n^2r^5)$ tapes for the ordinary one-sided threshold of at least half the tapes accepting. It suffices that $K_a$ have **real rank** at most $r$ for some unknown anchor. Pages 4–5 handle the case of many rejections by bounding the failure of closure under addition, then counting pairs outside a subspace.
- [Pages 2–3](escape.pdf#page=2) give a bound over **any field** when rejections are rare. In the earlier table problem, a shift that fails on all recorded tapes preserves the whole rejection set if its response is affine in the recorded wires on that set. Theorem 3 allows a bounded number of additional independent response functions.
- [Pages 7–8](escape.pdf#page=7) separate real and binary rank for the list criterion. Even with the one-dimensional gap from the earlier note, both ranks can be exponential at every anchor.
- [Pages 9–10](escape.pdf#page=9) give an exact search algorithm for XOR–AND circuits. It runs in polynomial time if only a bounded number of multiplications introduce no independent input form in the given order. The proof keeps actual prefixes and decreases the degree of the stored monomials at those multiplications.

The script implements `find_escape` for Theorem 1, `try_changes` for the history test and `solve` for the gate algorithm. The rank hypotheses on the full rejection set are sufficient conditions. A general polynomial-time selector remains open.

## Learning a change of coordinates from failed runs

[Research note, 18 pages](coordinates.pdf) · [LaTeX source](coordinates.tex) · [Algorithms and checks](check_coordinates.py)

Let $Q$ give $m$ observed bits on each failed tape and write $B=Q(R)$. Form the preceding matrix on $B$ instead of $R$. A nonlinear change can bring exponential rank down to one. The information available during a run affects the cost of using such a change.

- [Pages 2–5](coordinates.pdf#page=2) extend the real-rank list to every proper $B$. Suppose each failure offers up to $L$ moves. If common changes modulo earlier ones span the observation space, the algorithm learns to reach the listed words with at most $mL$ blocked corrections in total. The search is polynomial for polynomial real rank at some anchor and efficient moves and observations. Page 5 gives a partial version for the one-dimensional gap in the earlier table.
- [Pages 6–11](coordinates.pdf#page=6) cover observed triangular changes of arbitrary degree, even in an unknown basis. For every fixed $d$, there are examples where a change of degree $d+1$ gives rank one and every permutation of degree at most $d$ leaves exponential rank.
- [Pages 12–15](coordinates.pdf#page=12) give the exact deterministic query cost when only the decision bit is visible and a hidden triangular change gives rank at most $r$ at the image of zero. Without a density promise the optimal list is the Hamming ball of radius $\min(n,\lfloor\log_2(r+1)\rfloor)$. Even at acceptance density one half the worst-case cost is $n^{\Theta(\log n)}$ for $r=n^{\Theta(1)}$. This lower bound does not apply to algorithms that inspect the circuit.
- [Page 16](coordinates.pdf#page=16) recovers a hidden shift by linear equations on observed polynomial sections. The shift can have arbitrary degree in the remaining input bits.

Finding suitable observations for a general circuit remains open.

## Rank, stored prefixes and oracle separation

[Research note, 8 pages](oracle.pdf) · [LaTeX source](oracle.tex) · [Algorithms and checks](check_oracle.py)

At each length a test either accepts no tapes or accepts exactly half. Suppose the hidden triangular change of the preceding note gives real rank at most $r$ at the image of the zero tape when it rejects on a yes instance. Its cost $w$ bounds one plus the number of full tapes needed to cover every prefix where the change flips a bit. The same results hold with a Fourier norm in place of that cost.

- [Pages 1–3](oracle.pdf#page=1) bound the optimal deterministic probe count $Q$. For the preceding Hamming ball of size $V$, put $D=\min(V,nrw)$. Then $D^{1/8}\le Q\le O(D^5)$. The upper list works without the bit order. The lower bound allows adaptive probes.
- [Pages 4–5](oracle.pdf#page=4) give a threshold for two tests per length with exactly one active side. Polynomial $D$ gives a uniform polynomial search. Otherwise, for computable budgets, there is a decidable oracle $A$ where identifying the active side belongs to $\mathsf{ZPP}^A\setminus\mathsf P^A$. Page 5 accounts for the time to compute answers.
- [Pages 6–7](oracle.pdf#page=6) encode this decision in one extra binary dimension. A fixed table of failures matches all joint frequencies through any fixed order $t$, even within each nonempty parity class. The last column needs oracle access. Every triple is uniform, so the table lacks the unique extension property of the [earlier replay problem](records.pdf#page=2).

The separation concerns this oracle model. It gives no separation of ordinary $\mathsf P$ and $\mathsf{RP}$.

## The first failed equation in a replay

[Research note, 10 pages](replay.pdf) · [LaTeX source](replay.tex) · [Algorithms and checks](check_replay.py)

In the explicit table problem, use the triples to recover a gate order. After checking the input columns, replace each gate whose column depends affinely on earlier columns of the failed table by that affine expression. Retain the original gate equations for comparison.

- [Page 2](replay.pdf#page=2) shows why the one-dimensional gap matters. On a yes instance, **one fixed discarded equation** gives the acceptance bit on every tape by comparing its two sides in the modified computation.
- [Pages 3–5](replay.pdf#page=3) associate a plane to each gate that increases rank, using the two parent columns modulo constants. If a subspace of dimension $k$ meets every plane nontrivially, exact search costs $3^k$ times a polynomial. With rejection density at most $2^{-d}$ on yes instances and $d\ge4$, a fixed list of $O(n^2 4^{\max(0,k-d)})$ tapes suffices. The list needs only a bound on the excess, even when the subspace and the favorable order are unknown.
- [Page 6](replay.pdf#page=6) shows that for $d=N^\alpha$ and any fixed rational $\alpha<\beta<1$, allowing $k\le N^\beta$ already recovers general promise derandomization by padding. This is a reduction. The range between this bound and $N^\alpha+O(\log N)$ remains open.
- [Pages 7–9](replay.pdf#page=7) construct yes instances with $k\le N^\alpha+O_t(\log N)$. Their triples reconstruct all gates and their local laws match separately on both parity classes.

## A degree hierarchy for replaying failures

[Research note, 15 pages](hierarchy.pdf) · [LaTeX source](hierarchy.tex) · [Algorithms and checks](check_hierarchy.py)

Which restrictions come from the input bits, and which depend on having recorded the internal wires? Here $N$ counts columns. The examples retain unique reconstruction from triples, the exact local laws and the one-dimensional gap.

- [Pages 2–3](hierarchy.pdf#page=2) eliminate gates backwards from one discrepancy. A polynomial list also suffices if some fixed-degree permutation of the inputs gives a partition into affine spaces of codimension at most $d+O(\log N)$ on which the answer is quadratic. The permutation and partition can both be unknown.
- [Pages 4–9](hierarchy.pdf#page=4) construct tables for each fixed $h\ge1$ with $d=N^\alpha$. Degree $h+1$ suffices for that partition. After any degree at most $h$ permutation, each quadratic cell meeting the failures needs codimension $\Omega(N)$.
- [Page 10](hierarchy.pdf#page=10) gives an exponential separation for an ordinary majority of polynomial signs recognizing rejection on the same inputs. With arbitrary real weights the lower bound is on total absolute weight at unit margin.
- [Pages 11–13](hierarchy.pdf#page=11) retain equivalence to $\mathsf{prP}=\mathsf{prBPP}$ even when the uniform law on all rejected inputs fools polynomial signs of degree $\lfloor N^\gamma\rfloor$ to error $2^{-\Omega(N^{1-2\gamma})}$ for $0<\gamma<(1-\alpha)/2$. For any fixed degree and inverse polynomial accuracy, the stored input rows can simultaneously fool those fixed-degree tests.
- [Page 14](hierarchy.pdf#page=14) constructs a polynomial from the table at any growing degree within that range. It vanishes on every stored row and equals one on almost every rejected input. When $\gamma<1/3$, every nonzero polynomial of degree at most $\lfloor N^\gamma\rfloor$ on the raw inputs fires on some rejected tape, even though a parity on the full record recognizes acceptance exactly.

The lower bounds concern tests on raw inputs. An algorithm can still use the recovered gates. The results leave $\mathsf P$ versus $\mathsf{RP}$ open.

## One equation beyond the triples

[Research note, 15 pages](implication.pdf) · [LaTeX source](implication.tex) · [Degree solver and checks](check_implication.py)

What remains after binary elimination of all affine equations witnessed on at most three columns? Let $\mathcal A(S)$ be the space of affine equations of the stored rows and $\mathcal A_j(S)$ the span of those using at most $j$ variable positions. The reduction can enforce
$\mathcal A(S)=\mathcal A_3(S)\oplus\langle p\rangle$ and $\mathcal A_3(S)=\mathcal A_t(S)$ in both cases. The single remaining parity $p$ is supplied. The unknown bit is whether it vanishes on the whole triple closure.

- [Pages 2–3](implication.pdf#page=2) separate two questions. For every polynomial-time generator producing valid tables on **all** inputs, does a deterministic polynomial-time decider for that generator exist? This is equivalent to $\mathsf P=\mathsf{RP}$. One algorithm receiving any promised table is equivalent to $\mathsf{prP}=\mathsf{prBPP}$.
- [Pages 4–7](implication.pdf#page=4) calculate the exact rank before and after sharing. The table consists of distinct failed runs with exact local frequencies and unique replay.
- [Pages 8–12](implication.pdf#page=8) construct consistent distributions on sets of up to $cN$ columns for a constant $c>0$. They give the right local frequencies through order $t$, joint uniformity on input sets in range and odd terminal parity, even on no instances. There is then no joint distribution on complete runs extending them.
- [Pages 13–14](implication.pdf#page=13) prove linear degree lower bounds for polynomial calculus over each field and for real sums of squares in the stated encoding. The fixed-degree algorithm can certify no on other examples. The lower bounds use redundant contradictory tests that an unrestricted algorithm could remove. They leave ordinary $\mathsf P$ versus $\mathsf{RP}$ open.

## Two levels of zero-error queries

[Research note, 12 pages](selectors.pdf) · [LaTeX source](selectors.tex) · [Finite checks](check_selectors.py)

A test returns a bit or abstains. A bit is forced if it appears with probability at least half and the opposite bit never occurs. A selector must return the forced bit whenever one exists. Second-level tests can query first-level selectors as well as the raw table.

- [Pages 2–7](selectors.pdf#page=2) prove a finite extension theorem. Fix reference answers before seeing the transcript. For any $q$ queried positions and at most $t$ reads per test path, at most $(64(q+1)(t+1))^{70}$ raw positions suffice for repairs. **Every filling outside those positions** extends to a legal table preserving all queried replies. Both the outer computation and the tests may be adaptive.
- [Pages 8–9](selectors.pdf#page=8) construct decidable oracles $A,B,C$ with $\mathsf{prZPP}^A\subseteq\mathsf{prP}^{A,B}$ and $\mathsf{prZPP}^{A,B}\subseteq\mathsf{prP}^{A,B,C}$, yet a unary language in $\mathsf{RP}^A$ lies outside $\mathsf{coNP}^{A,B,C}$. Its bit can be the single extra dimension in a masked table. The last column needs oracle access.
- [Pages 10–11](selectors.pdf#page=10) give a worked example and the scope of the result. The last selector need not answer tests that use it. [Fortnow's conjecture](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/2025-01/ACM%20SIGACT%202024.pdf#page=2) and ordinary $\mathsf P$ versus $\mathsf{RP}$ remain open here.

## A quadratic restriction of the entire history

[Research note, 21 pages](history.pdf) · [LaTeX source](history.tex) · [Algorithms](quadratic_history.py) · [Finite checks](check_history.py)

How much randomness can we keep while making **every recorded wire** quadratic on one affine space? Can we decide even when the final polynomial in those wires is unknown?

- [Pages 2–6](history.pdf#page=2) adapt [Mishra and Santhanam's gate elimination](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/) to the entire history. For $s$ binary gates on $m$ bits, `quadratic_flat` finds a space of dimension at least $\lceil(4m-s)/10\rceil$. For a readout of degree $r$ in this history and at most $2^h$ exceptions on yes instances, one evaluation suffices if the dimension exceeds $h+2r$. [Page 18](history.pdf#page=18) allows a different certificate for each success.
- [Pages 7 and 13](history.pdf#page=7) give circuits for the weight-above-two test with many cubic wires on every affine three-space. Even a logarithmic degree obstruction is possible at size $m^{1+\delta}$. Each listed product has a private witness.
- [Pages 8–12](history.pdf#page=8) reduce every ordinary $\mathsf{RP}$ language to deciding whether a circuit is zero or has at most $2^{\lfloor m^\epsilon\rfloor}$ zeros, with at most $m^{1+\delta}$ binary gates for any fixed rational $0<\epsilon,\delta<1$. The construction counts the cost of all the linear maps together. The decider may depend on the total generator.
- [Pages 14–17](history.pdf#page=14) retain the single missing equation, unique replay and exact local laws. Even the $m$ linear input coordinates controlling the answer and the circuit on them can be supplied, with $N^\alpha\le m\le N^\alpha+N^\gamma$ for any fixed rational $0<\gamma<\alpha<1$. This leaves the earlier question on covering pivot planes open.
- [Pages 18–20](history.pdf#page=18) show that the least degree of a nonzero polynomial supported on successes can simultaneously be the largest allowed by the exception budget on the $m$ bits. The terminal parity still certifies every success on recorded runs. The bounds concern particular methods and leave ordinary $\mathsf P$ versus $\mathsf{RP}$ open.

## A cubic word beyond twice the independence

[Research note, 12 pages](square-root.pdf) · [LaTeX source](square-root.tex) · [Finite checks](check_square.py)

Write $N=2^n$ and $t=\lfloor N^\tau\rfloor$ for fixed $0<\tau<2/3$. Identify the index with a field element in any binary basis. The word

$$
y_x=\operatorname{Tr}_{\mathbb F_{2^n}/\mathbb F_2}(x^7)
$$

gives at least a $1/6-o(1)$ fraction of witness seeds through **$b\le 2t+\sqrt t$**. The tables may be biased and the voters arbitrary. Any set of at most $t$ shifts within each group must be jointly uniform. No additional seed masks are required.

[Theorem 1](square-root.pdf#page=1) allows $b\le 2t+c\sqrt t$ for every fixed $0<c<\sqrt{2d}$ and positive integer $d$ with $\tau(d+1/2)<1$.

- [Pages 3–4](square-root.pdf#page=3) pair opposite corners of a square of translated inputs. This bounds the correlation with a parity times a low-degree polynomial in all the reads.
- [Pages 5–8](square-root.pdf#page=5) bound the remaining Fourier coefficients by counting weighted codewords. [Page 9](square-root.pdf#page=9) covers biased tables.
- [Page 10](square-root.pdf#page=10) gives a sufficient condition for wider voters using a cover of their Walsh support. [Page 11](square-root.pdf#page=11) constructs affine reads that recover the entire index on every seed at $2t+O_\tau(\sqrt t)$. This matches the order of the additive term for a fixed word against unrestricted voters. The constants differ.

## The earlier quadratic word

For sufficiently large sizes, take the same word for every instance in the following ranges.

$$
y_x=\bigoplus_{j=1}^{\lfloor n/2\rfloor}x_{2j-1}x_{2j}.
$$

| Hypotheses | Guarantee | Proof |
| --- | --- | --- |
| Arbitrary voters, balanced tables | $b\le(1+\sqrt{3}/2)t$ | [Theorem 1, pp. 5–6](main.pdf#page=5) |
| XOR voter, balanced tables | $b\le 2t$. At $2t+1$ an instance can leave at most one witness for this word. | [Proposition 2 and the matching upper bound, p. 7](main.pdf#page=7) |
| Affine tables, arbitrary voters | $b\le 2t+1$ | [Binary distance bound, p. 5](main.pdf#page=5) |

Theorem 1 bounds the squared Walsh correlations of all read parities together. Projecting one part of a support gives a sum of products of squared Fourier coefficients. Sampling one nonzero frequency per remaining coordinate turns this sum into an expected count. Bounding the average distance on the two parts separately gives the factor $1+\sqrt{3}/2$.

[Page 3](main.pdf#page=3) gives an existence bound for a single parity through $2t+1$ with any **common** voter. Computing this parity by enumerating the kernel can be expensive. [Page 4](main.pdf#page=4) gives an efficient sufficient test at any width. It chooses the parity bit by bit using ranks of projected spaces. In the seven-read example the initial bound is $7/31$ and the final bound is zero.

[Page 8](main.pdf#page=8) constructs affine reads that transmit the entire index just above $2t$. A selector that ignores the voter on all these instances would construct truth tables of circuit complexity above $N^\alpha/2$ in time polynomial in $N=2^n$.

## Derandomization and the remaining gap

[Theorem 3, pp. 9–15](main.pdf#page=9) proposes an equivalence between a deterministic polynomial-time solver on **all** promised inputs and $\mathsf{prP}=\mathsf{prBPP}$. Such a solver would imply $\mathsf P=\mathsf{RP}$. The reduction makes adaptive queries which can have far more than $2t$ reads. **The general solver remains open.**

1. [Pages 9–10](main.pdf#page=9) replace random bits one at a time. Every message changing acceptance too much can be recovered by a single random table with inverse polynomial probability.
2. [Page 11](main.pdf#page=11) tests each earlier block at one random point of its polynomial extension. A next block that preserves too much mass can be predicted as a whole.
3. [Pages 12–14](main.pdf#page=12) amplify this prediction by linear seed maps, compile affine lookups into balanced shifted tables, and account for the randomness, gate count and binary degree.
4. [Pages 15–16](main.pdf#page=15) give the explicit sampler variant and two sufficient degree conditions. [Pages 17–18](main.pdf#page=17) study a separate parity restriction on three input bits, with a cubic selector and a mixed-rank criterion for quartics.

### Links to Kernel R

- [Theorem J of PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/0e78d2f1e180e3cffb56c6dc8d941262e08d8e19/papers/randomized-boolean-branching-programs/candidate-first/avoidance.pdf) computes conditional moments for Toeplitz maps. The calculation on page 4 uses a different quantity, the conditional fraction of groups that can see a parity.
- [PR #103](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/103) retains earlier answers when forming the next walk query. Here earlier blocks enter the slice tests. Finding an absent word for those decoders remains a separate problem.
- [Local generators for growing degree](../../local-generators-growing-degree/README.md) provides the comparison for pinned distributions. [Mixed rank for quartics](../quartics.tex) motivates the test on page 18.
- [Lu, Oliveira, Ren and Santhanam, Sections 5.3–5.4](https://eccc.weizmann.ac.il/report/2024/115/download/#page=43) discuss Levin reductions and implicit samplers. Our reduction uses multiple adaptive queries and explicitly supplied tables. Conjecture 5.15 remains separate.

## Review questions

- In the [score differences note](score-intervals.pdf#page=3), check the order of the supremum and averaging, the child precision in (5), the paired event on page 12 and independence of the switch submatrix on page 16.
- In the [repeated scans note](block-reads.pdf#page=5), check how (4) handles dependence on the original suffix, how all live variables lose an incidence on page 6, the normalization at merges and the restrictions in the two lower bounds.
- In the [last-read note](last-reads.pdf#page=3), check contraction before compression, the four terms in the sign choice, synchronization of the two prefixes, the field extension on page 12 and conditioning on just one proposed message on page 13.
- In the [parallel query note](parallel-avoid.pdf#page=3), check how invalid answers are charged per round, the common suffix and shared directions on pages 6–10, the batched table reads on page 12 and the comparison of thresholds on page 16.
- In the [private input note](functional-cuts.pdf#page=4), check the simultaneous allocation in (1), the first blocked group on page 7, the rank after affine restriction on page 11 and the strict score margin on page 14.
- In the [circuit cut note](input-cuts.pdf#page=2), check the input counts after fixing a transcript, the directional charges in (2), deletion versus contraction on pages 6 and 9, and the partial selection bound on page 15.
- In the [output sampling note](output-cuts.pdf#page=3), check the first covering row, the dependent Fourier coefficients on page 8, the fresh inputs in (4), the independent windows on page 19 and the order of the mask tests on page 23.
- In the [affine leaves note](affine-leaves.pdf#page=4), check the walk replacements, the local comparison for a different group at each leaf and the restriction to any omitted prefix on page 9.
- In the [gate operand note](gate-boxes.pdf#page=4), check the common suffix basis, the count of distinct inputs, the use of invalid spliced words in (6) and the transfer on page 15.
- In [Low-weight Reed–Muller words](reed-muller.pdf#page=5), check the second mixture of dependencies, the trace and degree argument, preservation of coefficients in the mixed basis, the threshold for each field and the hyperplane estimate used in recovery.
- In the [history note](history.pdf#page=3), check the retirement of unused gates, both parameter exchanges, the cost of simultaneous evaluation, the guard on the zero word and the choice of length that leaves the certificate degree unchanged.
- In the [two-level query note](selectors.pdf#page=5), check the two descriptions for the same reply, the conditioning on an old draw and the distinction between an admissible intermediate table and a legal final table.
- In the [note on the last affine equation](implication.pdf#page=4), check the private copies and the independence of the parent products, the overlap argument on page 9 and the transfer of the local laws to recorded columns on page 12.
- In the [hierarchy note](hierarchy.pdf#page=4), check the input decoder, the product of spans on page 5, the normalization on page 8 and the order of the replacements on page 13.
- In the [replay note](replay.pdf#page=2), check why one equation works globally, why the parent directions stay independent along a branch and why the guard on page 8 spans all rows after erasing the output.
- In the [oracle note](oracle.pdf#page=3), check the exponent in the list bound, the frozen lengths on page 4 and why triple closure fails to determine the last column on page 7.
- In the [coordinate note](coordinates.pdf#page=4), check the restart count, the triangular interpolation on page 12 and the odd determinant on page 13.
- In the [escape note](escape.pdf#page=2), check the triangular minor in (2), the quotient on page 3 and the use of pair sums in the exceptional cosets on page 5.
- In the [failed-run note](records.pdf#page=6), check the joint law of probes on reused wires, the mask independence of the correction on page 7 and the full trace of a disabled block on page 14.
- In the [rare-zero note](fibers.pdf#page=3), check the degree of the weighted determinant, passage to singular fibers on page 4 and the two different projection choices on pages 4–5.
- In the [small-weight note](weight.pdf#page=3), check the collision cost for minimal subsets, the heavy cosets on page 6 and the cancellation of degrees on the charts on page 7.
- In the [partition note](partitions.pdf#page=3), check degree in the exposed seed, the cost of the changed rows on page 6, the radius on page 8 and the two orders of averaging on page 11.
- In the [reversible correction note](repairs.pdf#page=2), check the shared choice of each row across all tags, the second moment in each coset, and the degree in the tail coordinate index on page 8.
- In the [rank-two note](changes.pdf#page=3), check the translated average at every nonzero intermediate word, the common direction space and the quantifiers in the adaptive transcript on page 7.
- In the finite-field note, check the change of rank at the origin on page 2 and the order of the pointwise and distributional estimates on page 3.
- In the affine subspace note, check the strict distance bound on page 2 and the independent prefix and suffix seeds on pages 5–6.
- In the preprint, check the uniformity in the nonzero trace multiplier on page 7 and the two different losses in Fourier inversion on page 13.
- Can a prior result yield the same guarantees under the precise quantifiers in [the comparison](prior-work.md)?
- In the cubic note, does conditioning on both index directions leave enough randomness for the two opposite-corner identities on page 4?
- On pages 6–9, check the two distance cutoffs and the change of measure for biased reads.
- In Theorem 1 of the original note, does the random choice of the projected set cover every fixed support with the claimed probability?
- In Proposition 2, do the balancing error and the joint-rank union bounds hold for the same choice of matrices?
- In Theorem 3, check the use of a shared anchor, the independence of the next slice test, and the cost of generating mask blocks across **all** groups.
- Can a selector use the low binary degree of the voter when the rank test is inconclusive and the width is large?

## Reproduction

Run from this directory. All manuscripts use the [shared layout](../layout.tex). Use a TeX Live installation with pdfLaTeX and the packages in that file. The scripts use Python 3.10 or later with assertions enabled. Only the sampler checks require NumPy. The recorded runs used Python 3.12.16 and NumPy 2.3.5.

~~~sh
pdflatex -halt-on-error -interaction=nonstopmode consensus.tex
pdflatex -halt-on-error -interaction=nonstopmode consensus.tex
python3 check_projections.py | diff -u projections-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode voters.tex
pdflatex -halt-on-error -interaction=nonstopmode voters.tex
python3 check_voters.py | diff -u voter-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode quantified.tex
pdflatex -halt-on-error -interaction=nonstopmode quantified.tex
python3 check_common.py | diff -u common-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode changes.tex
pdflatex -halt-on-error -interaction=nonstopmode changes.tex
python3 check_changes.py | diff -u change-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode repairs.tex
pdflatex -halt-on-error -interaction=nonstopmode repairs.tex
python3 check_repairs.py | diff -u repair-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode partitions.tex
pdflatex -halt-on-error -interaction=nonstopmode partitions.tex
python3 check_partitions.py | diff -u partition-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode weight.tex
pdflatex -halt-on-error -interaction=nonstopmode weight.tex
python3 check_weight.py | diff -u weight-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode fibers.tex
pdflatex -halt-on-error -interaction=nonstopmode fibers.tex
python3 check_fibers.py | diff -u fiber-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode reed-muller.tex
pdflatex -halt-on-error -interaction=nonstopmode reed-muller.tex
python3 check_reed_muller.py | diff -u reed-muller-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode affine-leaves.tex
pdflatex -halt-on-error -interaction=nonstopmode affine-leaves.tex
python3 check_affine_leaves.py | diff -u affine-leaf-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode rank-prefixes.tex
pdflatex -halt-on-error -interaction=nonstopmode rank-prefixes.tex
python3 check_rank_prefixes.py | diff -u rank-prefix-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode rank-one.tex
pdflatex -halt-on-error -interaction=nonstopmode rank-one.tex
python3 check_rank_one.py | diff -u rank-one-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode gate-boxes.tex
pdflatex -halt-on-error -interaction=nonstopmode gate-boxes.tex
python3 check_gate_boxes.py | diff -u gate-box-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode output-cuts.tex
pdflatex -halt-on-error -interaction=nonstopmode output-cuts.tex
python3 check_output_cuts.py | diff -u output-cut-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode input-cuts.tex
pdflatex -halt-on-error -interaction=nonstopmode input-cuts.tex
python3 check_input_cuts.py | diff -u input-cut-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode functional-cuts.tex
pdflatex -halt-on-error -interaction=nonstopmode functional-cuts.tex
python3 check_functional_cuts.py | diff -u functional-cut-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode parallel-avoid.tex
pdflatex -halt-on-error -interaction=nonstopmode parallel-avoid.tex
python3 check_parallel_avoid.py | diff -u parallel-avoid-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode last-reads.tex
pdflatex -halt-on-error -interaction=nonstopmode last-reads.tex
python3 check_last_reads.py | diff -u last-read-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode block-reads.tex
pdflatex -halt-on-error -interaction=nonstopmode block-reads.tex
python3 check_block_reads.py | diff -u block-read-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode score-intervals.tex
pdflatex -halt-on-error -interaction=nonstopmode score-intervals.tex
python3 check_score_intervals.py | diff -u score-interval-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode records.tex
pdflatex -halt-on-error -interaction=nonstopmode records.tex
python3 check_records.py | diff -u record-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode escape.tex
pdflatex -halt-on-error -interaction=nonstopmode escape.tex
python3 check_escape.py | diff -u escape-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode coordinates.tex
pdflatex -halt-on-error -interaction=nonstopmode coordinates.tex
python3 check_coordinates.py | diff -u coordinate-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode oracle.tex
pdflatex -halt-on-error -interaction=nonstopmode oracle.tex
python3 check_oracle.py | diff -u oracle-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode replay.tex
pdflatex -halt-on-error -interaction=nonstopmode replay.tex
python3 check_replay.py | diff -u replay-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode hierarchy.tex
pdflatex -halt-on-error -interaction=nonstopmode hierarchy.tex
python3 check_hierarchy.py | diff -u hierarchy-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode implication.tex
pdflatex -halt-on-error -interaction=nonstopmode implication.tex
python3 check_implication.py | diff -u implication-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode selectors.tex
pdflatex -halt-on-error -interaction=nonstopmode selectors.tex
python3 check_selectors.py | diff -u selector-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode history.tex
pdflatex -halt-on-error -interaction=nonstopmode history.tex
python3 check_history.py | diff -u history-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode flats.tex
pdflatex -halt-on-error -interaction=nonstopmode flats.tex
python3 check_flats.py | diff -u flat-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode moments.tex
pdflatex -halt-on-error -interaction=nonstopmode moments.tex
python3 check_moments.py | diff -u moment-results.txt -
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode square-root.tex
pdflatex -halt-on-error -interaction=nonstopmode square-root.tex
python3 check_square.py | diff -u square-results.txt -
python3 check.py | diff -u results.txt -
python3 check_sampler.py | diff -u sampler-results.txt -
python3 check_triples.py | diff -u triples-results.txt -
~~~

| Check | What is compared | Output |
| --- | --- | --- |
| [Cubic projections](check_projections.py) | All nonzero trace multipliers in five fields, joint and conditional distances, inversion and high moments | [projections-results.txt](projections-results.txt) |
| [Voters](check_voters.py) | Restricted tables, shared test points, pairwise trials, mixed-group rank, witness counts, representative selection and Walsh energies | [voter-results.txt](voter-results.txt) |
| [Affine subspaces](check_flats.py) | Low-degree closure, affine pairs, three labels, common query points, both lower bounds, hash collisions and prefix rank | [flat-results.txt](flat-results.txt) |
| [Common points](check_common.py) | All pairs of four-bit flats, all admissible degree and threshold pairs, both fibers and all outer coefficient vectors | [common-results.txt](common-results.txt) |
| [Rank-two changes](check_changes.py) | Products of transvections, image laws, block deletion, score moments, shifted templates, fixed points and adaptive transcripts | [change-results.txt](change-results.txt) |
| [Reversible corrections](check_repairs.py) | Affine partitions, disjoint exchanges, pairwise score moments, tail parity and common fixed points | [repair-results.txt](repair-results.txt) |
| [Partitions](check_partitions.py) | Visible seeds, quadratic discrepancies, support ranks, variable radii, curve blocks, combined parts and swaps | [partition-results.txt](partition-results.txt) |
| [Small weight](check_weight.py) | Distances, minimal dependencies, convolution counts, additive energy, chart restrictions, full-rank examples and the inner code | [weight-results.txt](weight-results.txt) |
| [Rare zeros](check_fibers.py) | Weighted minors, singular fibers, tangent equations, projection counts, small fields and affine lists | [fiber-results.txt](fiber-results.txt) |
| [Low-weight Reed–Muller words](check_reed_muller.py) | Additive subspaces, dimensions of shortened codes, recovery with cancellations and first full affine rank | [reed-muller-results.txt](reed-muller-results.txt) |
| [Affine leaves](check_affine_leaves.py) | Cut ranks, local signs, affine conflicts, cycle certificates and a circuit with 50,625 inputs | [affine-leaf-results.txt](affine-leaf-results.txt) |
| [Rank tests](check_rank_prefixes.py) | Product law, shared projections, line cover, indexed tests, interpolation, nested kernels and prefix counts | [rank-prefix-results.txt](rank-prefix-results.txt) |
| [Rank-one changes](check_rank_one.py) | Shortened evaluation codes, surjectivity, deletions, repeated shifts, sparse tests and exact Fourier cost | [rank-one-results.txt](rank-one-results.txt) |
| [Gate operands](check_gate_boxes.py) | Suffix equations, witnesses, column choices, singular systems, cut rectangles, operand choices and private inputs | [gate-box-results.txt](gate-box-results.txt) |
| [Output sampling](check_output_cuts.py) | Visible rank, block inequalities, adaptive queries, field graphs, affine splits, interval equations and masks at two spacings | [output-cut-results.txt](output-cut-results.txt) |
| [Circuit cuts](check_input_cuts.py) | Transcript counts, public signals, directed separators, expansion after peeling, grid costs and partial selections | [input-cut-results.txt](input-cut-results.txt) |
| [Private inputs](check_functional_cuts.py) | Period spaces, optimal allocations, group selection, quadratic counts, reversible changes, affine restrictions and weight scores | [functional-cut-results.txt](functional-cut-results.txt) |
| [Parallel queries](check_parallel_avoid.py) | Quantile intervals, exact rank tails, error budgets, line anchors, weighted sampler and two replacements on all four-bit tables | [parallel-avoid-results.txt](parallel-avoid-results.txt) |
| [Last reads](check_last_reads.py) | 196,608 width-two programs, live distributions, recursive comparisons, a 96-bit witness and finite-field character bounds | [last-read-results.txt](last-read-results.txt) |
| [Repeated scans](check_block_reads.py) | Fresh suffix comparisons, 40,176 feasible partitions, adaptive merges, 494 reads per grid bit, rank and table reuse | [block-read-results.txt](block-read-results.txt) |
| [Score differences](check_score_intervals.py) | Shifted bins, 5,007 comparisons, a 241-bit weight, changing grid maps and 65,536 switch matrices | [score-interval-results.txt](score-interval-results.txt) |
| [Failed runs](check_records.py) | Rank gap, shared gates, mask cosets, triple replay, pairwise closure, tape edits, fresh observations and disabled blocks | [record-results.txt](record-results.txt) |
| [Escaping the span](check_escape.py) | Response ranks, shifts of recorded tapes, spectral bounds, cosets, small-bias lists, field examples and retained prefixes | [escape-results.txt](escape-results.txt) |
| [Changes of coordinates](check_coordinates.py) | Common moves, obstruction certificates, field graphs, hidden triangular changes and recovery of shifts | [coordinate-results.txt](coordinate-results.txt) |
| [Oracle separation](check_oracle.py) | Prefix costs, Fourier norms, optimal small lists, avoidance, conditional frequencies and augmented rank | [oracle-results.txt](oracle-results.txt) |
| [Replay equations](check_replay.py) | Triple recovery, fixed discrepancies, subspace search, affine restrictions, the guard and the code | [replay-results.txt](replay-results.txt) |
| [Degree hierarchy](check_hierarchy.py) | Backward elimination, masked inputs, code distance, transposition, count trees, votes, distinct sets and a test learned from stored rows | [hierarchy-results.txt](hierarchy-results.txt) |
| [One equation](check_implication.py) | Logical and shared ranks, last-gate projections, uniform inputs, local edge laws, character phases and polynomial calculus | [implication-results.txt](implication-results.txt) |
| [Two levels of zero-error queries](check_selectors.py) | Disjoint differences, silent tests, adaptive paths, nested queries, repairs on every exterior and parameter bounds | [selector-results.txt](selector-results.txt) |
| [Quadratic restriction](check_history.py) | Every wire on the returned spaces, certificate lists and degrees, padding, private terms, evaluation ranks, inner and outer codes and shared guard ranks | [history-results.txt](history-results.txt) |
| [Finite-field moments](check_moments.py) | Rank differences, degree reduction, extension-field projection, sums of small-bias samples, multipliers and Walsh comparisons | [moment-results.txt](moment-results.txt) |
| [Cubic word](check_square.py) | Opposite corners, linear corrections, trace differences, support weights, binary code bounds, changes of measure and affine decoding | [square-results.txt](square-results.txt) |
| [Shifted tables](check.py) | Lookup compilation, conditional slice tests, threshold bounds, Walsh coefficients, rank counts, correlation and distance bounds, interpolation and index recovery | [results.txt](results.txt) |
| [Explicit sampler](check_sampler.py) | Hybrid identity on all three-bit truth tables, small prefix laws, polynomial roots, line addressing and a sufficient output-parity certificate | [sampler-results.txt](sampler-results.txt) |
| [Triples](check_triples.py) | All four-bit truth tables, quadratic sign sums, grouped cubic spectra and one four-block quartic | [triples-results.txt](triples-results.txt) |

These are finite checks of individual steps. The small hybrid test uses exhaustive lists, and the direct prefix experiment is distinct from the one-point slice experiment. Some spectral tests need the rank hypothesis only within each group. The matrices in Proposition 2 of the original note (Proposition 4 of the preprint) are proved to exist by a probability estimate. The tests do not search for them at the asymptotic parameters. The preprints and the notes await independent review. There is no Lean verification of the new statements.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
