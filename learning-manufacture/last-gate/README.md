# The last gate: from Fisch(n) − 2 toward NP ⊄ P/poly through lived pasts

**Status: a living document, started on 2026-12-09.** It collects what the route has established so
far and will be extended as the route advances.

Tags:
- **[Lean]**: proved in Lean (`lean/ArrowPair.lean`, `lean/ForestCover.lean`, `lean/PeelCover.lean`,
  `lean/RegularRandom.lean`,
  `lean/CspGadget.lean`, `lean/CspGadgetMajXor.lean`, `lean/CspGadgetFilters.lean`), with no `sorry`
  and covered by `#audit_project`.
- **[paper]**: proved on paper. Where marked, it was also checked by brute force at small n with the
  scripts in this folder.
- **[measured]**: measured with the scripts in this folder.
- **[open]**: not proved.

**Nothing here proves NP ⊄ P/poly.** A statement marked "(⇒ NP ⊄ P/poly)" would imply it if it
were proved.

**The top-down route: [`TOPDOWN.md`](TOPDOWN.md).** It works on the same question from the circuit
side. It covers the chain from a general slice separator to monotone band functions (the band
recurrence: a band bound is a general bound up to N^b), the (b, β) chart of known monotone bounds,
the A₅ host and its prior work, the obstructions met so far, the barriers, Lemma T and the abelian
twin, and the requirements (E1)–(E10) that an escaping argument must meet. Its Lean modules
(`lean/SliceBand.lean`, `lean/SliceCircuit.lean`, `lean/ForcingSwitch.lean`, `lean/LatinHost.lean`) are audited (9,424 declarations, standard axioms only).

[Witness search, exact losses and finite lists](research-notes/2026-12-12-witness-search/README.md)
connects M2, row order and weak prediction to recovery of the hidden pivot bit.
The notes develop a two-list rank criterion, a conditional reduction to one exact loss
and an exponential sparsity bound. They study wire changes under a hidden-letter
switch. A cubic identity now connects the choice of two product tables to exact
reconstruction of the true bit using positive anchors. The reconstruction may require many anchors.
[Public recovery and pivot survival](research-notes/2026-12-12-witness-search/public-recovery-and-pivot-survival.md)
studies separator tests on clauses and proposes a transfer argument for overlapping
row families chosen before the random host.
[Nine slots and one exact loss](research-notes/2026-12-12-witness-search/nine-slots-and-one-exact-loss.md)
proposes a compiler that preserves quadratic transfer with later observations.
Its [six-slot supplement](research-notes/2026-12-12-witness-search/six-pulse-slots.md)
uses coefficients of Boolean polynomials to reduce the number of pulse slots.
The unrestricted lower bound remains open.

[The NP-completeness of Andreev’s problem](../../papers/andreev/Andreev.pdf)
gives a deterministic reduction from Circuit SAT to prime-field POLY with an
explicit matrix. The number of admissible polynomials equals the number of
satisfying inputs. The [proof guide and finite checks](../../papers/andreev/README.md)
cover the construction with one control orbit per variable. This is a paper proof.

[FischPoly and the last negation](research-notes/2026-12-15-fischpoly/README.md)
proposes a nonuniform reduction to Andreev's polynomial problem and counts changes
of the NOT vector on a chain of rejected inputs. The note includes finite checks
and a proposed restriction to matrices with the same number of ones per row.
Its [orbit supplement](research-notes/2026-12-15-fischpoly/orbits.pdf) proposes a
deterministic reduction that preserves the number of satisfying assignments on a
different sequence of primes. Both arguments await independent review.
The [dependency supplement](research-notes/2026-12-15-fischpoly/dependencies.pdf)
explains two new theorems in [FischPoly.lean](../lean/FischPoly.lean).
`fisch_profile_sharp` retains the lower bound at Fisch(n) − 1 NOT gates under a
condition on monotone response tables. `fisch_parallel_three_sharp` constructs
the tables when the final three NOT inputs are computable with the prefix NOTs.
The [trace supplement](research-notes/2026-12-15-fischpoly/traces.pdf) classifies
triples of missing dependencies. Lean checks 46 finite upper bounds and 16
longer sequences. The theorem `fisch_forbidden_sharp` transfers the upper
bounds to the circuit size under a condition on the NOT outputs. The general
converse and the circuit conversions remain paper arguments.
The [comparison supplement](research-notes/2026-12-15-fischpoly/cuts.pdf)
allows every NOT connection. Lean proves a common threshold for dense tests,
a bound on the chance of no change, and a finite criterion for a change on
one rejecting edge. The paper uses random restrictions to argue that a
polynomial-size circuit must respond to almost every matrix entry on such
edges. The moment argument awaits review.
The [rejecting-chain supplement](research-notes/2026-12-15-fischpoly/scales.pdf)
connects packed copies to the profile budget and proves a finite criterion
for some NOT gates to realize all their joint assignments on one chain.
An exact count of branching patterns shows that the chosen gates can
count down in order on a subsequence and lead each change there.
For a variant that differs only when every padding bit is one, Lean constructs
the packing at each scale. This forces a near-linear number of distinct NOT
vectors in any polynomial-size family for the variant. The unrestricted size
bound remains open for both functions.

## 0. Where this starts

`lean/FischPoly.lean` proves an exponential lower bound for an explicit NP function at Fisch(n) − 2
NOT gates, where Fisch(n) = ⌈log₂(n+1)⌉ (`lean/notes/FischGap.md`). One more gate would be enough:
a superpolynomial bound at Fisch(n) − 1 NOT gates for an NP family is equivalent to NP ⊄ P/poly
(Kardeş, arXiv 2612.00464, Thm 6.3).

This folder asks what that last gate pays for. The answer turns out to be a separator of a pair of
sets that the natural learner already defines: the states a lived past can produce, against the
states from which a lived future can still complete. We arrived at the problem from the learner, not
from the literature, and the route keeps building on the repo's own objects (`Plurality.lean`,
`SwitchFree.lean`, the Res / Res(⊕) / PC bounds).

## 1. Notation

- r is the number of NOT gates, and M = 2^r.
- L_{≤r}(f) is the minimum circuit size with at most r NOTs, and L(f) the unrestricted minimum.
- d(f) is the largest number of decreases (1 → 0) of f along a chain 0ⁿ → 1ⁿ. Markov: f has a
  circuit with r NOTs iff d(f) ≤ M − 1.
- **Hard case**: n = 2^m − 1, f(0ⁿ) = 1 and f(1ⁿ) = 0.
- φ = f ⊕ [|x| even] and Z = φ⁻¹(0).
- P₀ is the set of points reachable from 0ⁿ by a monotone path inside Z. P₂ is the set of points from
  which 1ⁿ is reachable inside Z. In the hard case with d(f) ≤ M − 1 they are disjoint NP sets.

## 2. What the last gate pays for

All results in this section are [paper], checked at n ≤ 7 by `lastgate_check.py` and
`lex_check.py`.

**Novelty check (2026-12-09, literature search; Jukna's book, Sung's thesis and Kardeş's ECCC
revision could not be reached and remain to be checked by hand).**
- Prop C is implicit in Kardeş's proof of Thm 6.3: her rank j and her remark on "one region too
  many" give it at once. She does not state it, so we credit it as extracted from her proof.
- The Last-Gate Theorem was not found anywhere. Its upper bound subsumes Kardeş's Thm 6.3:
  under NP ⊆ P/poly the reachability set is a polynomial invariant. Its lower bound uses the
  classical lex monotonicity of the NOT-vector (Markov; Kardeş Lemma 6.2).
- The gadget corollary of §3 was not found. No paper we reached links disjoint NP pairs with
  negation-limited circuits. Its converse direction is new: for example, NP ∩ coNP ⊄ P/poly would
  give a *single-output* function in P with a superpolynomial last-gate jump, a conditional
  single-output form of Sung–Tanaka.
- The area moves fast (Kardeş and a follow-up appeared on 2026-11-30), so arXiv and ECCC must be
  rechecked before any write-up.

- **Lex Lemma.** For a circuit C with r NOTs and NOT-vector z_C(x), the predicate
  [z_C(x) ≤_lex s] has a *monotone* circuit of size ≤ r(|C| + 1). The check covered 71k random
  circuit/input/s cases with no mismatch.
- **Lemma A (state compression).** If z_C takes K values on a domain D, then some circuit with
  ⌈log₂ K⌉ NOTs and size O(Kr|C|) + poly(K) agrees with C on D.
- **Prop C (unconditional; implicit in Kardeş's proof of Thm 6.3).** If n + 1 is not a power of
  2, or f(0ⁿ) = 0, or f(1ⁿ) = 1, then
  L_{≤Fisch(n)−1}(f) ≤ n^{O(1)}(L(f) + 1). So a gap at Fisch(n) − 1 can only exist in the hard case.
- **Last-Gate Theorem.** Take the hard case with d(f) ≤ M − 1, at r = Fisch(n) − 1. Let SepZ(f) be
  the least size of a circuit σ such that:
  - σ = 1 on P₀ and σ = 0 on P₂;
  - {σ = 1} is closed under cover steps whose two endpoints lie in Z.

  Then

  SepZ(f) ≤ O(nr · L_{≤r}(f)) and L_{≤r}(f) ≤ n^{O(1)}(SepZ(f) + L(f) + 1).

  **What this means.** At Fisch(n) − 1 nothing negation-specific is left. The last gate pays
  exactly for an *inductive invariant* for "1ⁿ is unreachable from 0ⁿ inside Z": a set that
  contains 0ⁿ, is closed under Z-steps, and excludes 1ⁿ. Every circuit C with ≤ Fisch(n) − 1 NOTs
  yields one such invariant through the Lex Lemma, namely [ℓ_C ≤ 0] with ℓ_C = |x| + 1 − f − 2ρ_C.
- **SepZ is the invariant complexity, with explicit factors.** [paper; checked by
  `invariant_check.py`, 2064/2064 random σ]
  - A circuit σ meets the SepZ conditions exactly when {σ = 1} is an inductive invariant, so
    SepZ(f) = Inv_Z(f).
  - In the hard case, with r = Fisch(n) − 1 and M = (n+1)/2:
    - Inv_Z(f) ≤ M·r·(|C| + 1) + |C| + O(n log² n) for every C computing f with r NOTs;
    - L_{≤r}(f) ≤ n^{6+c₀}·(Inv_Z(f) + L(f) + 1), where c₀ is the constant of Kardeş's Lemma 5.1.
  - Together: max(L(f), Inv_Z(f)/(n log n)) ≤ L_{≤Fisch−1}(f) ≤ n^{6+c₀}·(max(L(f), Inv_Z(f)) + 1).
    A family with superpolynomial Inv_Z would imply NP ⊄ P/poly.
- **Invariants from circuits need correctness.** [paper; checked by `invariant_check.py`] Take any
  C with r NOTs, C(0ⁿ) = 1 and C(1ⁿ) = 0, and let I_C = {ℓ_C ≤ 0}.
  - I_C is an invariant for Z_C = {x : C(x) = [|x| even]} by lex monotonicity alone (516/516).
  - It is a Z_f-invariant whenever C = f on Z_f (516/516).
  - When C is wrong at a single point of Z_f, I_C fails in 63 of 165 cases. So correctness is
    genuinely used.
- **Waste inequality: why forcing cannot do better.** On any subcube of dimension q, every admissible
  rank takes at least ⌈(q + 1 − W)/2⌉ values, where W = n + 2 + f(0ⁿ) − f(1ⁿ) − 2M (W = 2 in the
  hard case). Purely combinatorial forcing therefore leaves the residual problem at the same
  Fisch − 1 regime, one size down.
- **Remark: a two-output version is true but not new.** With F = [|x| odd] on the low weights and a
  monotone function H above, any program with ≤ m − 1 NOTs that contains both F and ¬F yields a
  monotone circuit for H. Checked by `twooutput_check.py`. This is very likely the mechanism of
  Sung–Tanaka (IPL 2002), so we do not claim it.

## 3. Every disjoint NP pair is a last-gate question

[paper; checked by `gadget_check.py`, `gadget_disjoint_check.py` and `separator_lift_check.py`]

- **Gadget theorem.** Take any disjoint NP pair (A, B) with verifiers V_A, V_B. Then there is
  f ∈ P on n = 2^m − 1 inputs such that:
  - the construction uses blocks u₀, v₀, u₁, v₁ and a distance-4 code, on n₀ = 10N + 2N_w live
    coordinates plus pads;
  - L_{≤Fisch(n)}(f) is polynomial;
  - L_{≤Fisch(n)−1}(f) equals the P/poly separation complexity of (A, B), up to n^{O(1)}.

  The two directions:
  - (Last-Gate Theorem) every circuit with Fisch(n) − 1 NOTs gives a separator;
  - (`separator_lift_check.py`) every separator τ of (A, B) lifts to a Z-closed separator of size
    |τ| + poly.
- **Corollary.** The following are equivalent:
  - some f ∈ P has a superpolynomial single-output jump from Fisch(n) to Fisch(n) − 1 NOTs;
  - some disjoint NP pair is P/poly-inseparable (⇒ NP ⊄ P/poly).

  This is a clean reformulation, not progress.
- **Learning reading.** P₀ is a lived past: the certificate is written first, and the lessons may
  grow toward it only while the verifier holds. P₂ is the mirror, a *lived future*: the free ports
  can still be covered exactly by the remaining lessons.
- **No NP-complete instance.** By Even–Selman–Yacobi, if the separation problem is restricted to a P
  domain inside P₀ ∪ P₂, it lies in NP ∩ coNP. Making it NP-hard would therefore force NP = coNP.
  Hardness has to be of the one-way kind, which is the repo's theme.
- **Interpolation runs one way only.** A short Resolution (or Cutting Planes) proof of disjointness
  gives a small separator. Inseparability therefore implies that Res proofs of disjointness are
  long, but Res lower bounds alone do not imply inseparability.

## 4. The pair the learner already defines: the arrow of time

Take the natural learner (`lean/Plurality.lean`) with target t = [n] and a curriculum C.

- **A_C**: the *packing unions*, i.e. the states some lived past produces (`kept_packing`,
  `kept_of_packing`).
- **B_C**: the complements of packing unions, i.e. the states from which the learner can still reach
  the full state (`cover_reachable`).
- **A_C ∩ B_C = ∅ iff C has no exact cover of [n].** [Lean, `arrow_disjoint_iff`, with no
  hypothesis on C] Disjointness is a coNP promise.

This is the round-2 pair with P₀ = lived past and P₂ = lived future, read directly on the learner,
with no gadget.

**Invariants in learning terms.** [paper] An invariant is a set I of states that:
- contains the blank state;
- is closed under lived steps w → w ⊔ L;
- excludes the full state.

The least invariant is A_C (states with a lived past). The greatest is the complement of B_C
(states with no lived future). Every invariant therefore separates (A_C, B_C). The converse, that a
small separator gives a small invariant, is open for the native pair, because a separator need not
be closed outside A_C ∪ B_C. The gadget of §3 closes it by writing the certificate first.

**The Goldreich learner gives the wrong pair.** [paper] Its pair is AC⁰-separable, because its
states record their past until the end. Interpolating from the repo's proof bounds therefore buys
nothing there. Hardness needs *opaque* states, and the natural A_C is opaque: membership in it is
Exact Cover by 3-Sets.

**The native pair is universal.** [Lean, `lean/UniversalPair.lean`]
- **Statement.** Take two CNFs φU(x, w), φV(x, w′) on shared inputs x. One curriculum C(φU, φV),
  which does not depend on x, and a literal projection x ↦ s(x) give:
  - s(x) ∈ A_C iff ∃w φU(x, w), and s(x) ∈ B_C iff ∃w′ φV(x, w′);
  - A_C ∩ B_C = ∅ iff the two projections are disjoint (`state_mem_arrowA_iff`,
    `state_mem_arrowB_iff`, `arrow_disjoint_iff_sol`).
- **Construction.** Two blocks of lessons share the input ports p_i^0, p_i^1, and the second block
  reads them reversed.
- **Consequence.** Through Cook–Levin (not formalised), every disjoint NP pair is a literal
  projection of a native pair, without the gadget of §3.
- **Injective f.** Take the curricula for {f(z) : z_i = 1} against {f(z) : z_i = 0}. Their
  separators recover z bit by bit (`separator_extracts_bit`). This is the Grollmann–Selman
  correspondence between disjoint NP pairs and injective one-way functions.
  The A₅ host map F_H is not such an f: it is never injective when 3 divides |G|, and no domain
  on which it is proved injective is known (`HOST-MAP.md` §§1 and 4.1).
- **Status.** As in §3, this is a clean reformulation, not progress. It also shows that a restricted
  rung is trivial on general curricula (plant PARITY or MOD_q). Lower bounds must therefore be for
  specific native families such as C_b.
  For De Morgan formulas, Andreev's function planted the same way gives
  L_sep = Ω(N³/(log² N·log log N)) on a linear-size curriculum (`FORMULA-RUNGS.md` §5.3).

## 5. The dictionary: cheap reasons ↔ small separators

| cheap reason that C has no exact cover | separator of (A_C, B_C) | class |
|---|---|---|
| an uncovered port; more generally a local obstruction | a literal; a junta | AC⁰ |
| ∃a: a(L) = 0 for every lesson, a([n]) ≠ 0 over F_q (⇔ Ax = 1 unsolvable over F_q) | w ↦ a(w), which is 0 on A and a([n]) on B | AC⁰[q] |
| ∃y: 2·max_P y(∪P) < y([n]) (⇔ ½·1 ∉ conv A_C) | one threshold gate [y(w) > max_P y(∪P)] | TC⁰, first gate |

- [Lean] Proved in `lean/ArrowPair.lean`:
  - the "⇒" direction of each row, i.e. the cheap reason gives the separator
    (`separates_of_free_port`, `linear_separates`, `threshold_separates`);
  - the GF(q) row *in both directions*: over a field, Ax = 1 is solvable iff no certificate a
    exists (`cover_eq_solvable_iff`, via Mathlib's dual-space separation; the double-counting half
    is `sum_eq_zero_of_cover_eq`);
  - the adaptive form of the first row: every separating decision tree has depth ≥ κ₁(C)
    (`kappaOne_le_depth`). Here κ₁(C) is the least size of a port set contained in no packing
    union.
- [paper] The remaining converses:
  - over F₂, every linear separator has the certificate form, because ∅ ∈ A_C;
  - for the threshold row, LP duality.
- LP infeasibility of {x ≥ 0, Ax = 1} is sufficient for the threshold row but not necessary. The Fano
  plane is LP-feasible, yet weight ≤ 3 vs ≥ 4 separates it [measured].

**Consequence.** A curriculum that is hard for these classes must have the following properties:
- be solvable over every GF(q);
- have the *half-weight packing property* (for every y some packing carries y([n])/2);
- have no local obstruction.

The ladder of relaxations maps onto the ladder of circuit classes.

## 6. First rung: decision trees on regular curricula

**The family.** Random d-regular 3-uniform curricula with d ∈ {4, 5}.
- [paper] The first-moment rate of exact covers is f(d) = ln d + (2/3)[(d−1)ln(d−1) − d ln d],
  which gives −0.113, −0.059, −0.011, +0.033 for d = 4, 5, 6, 7. With high probability there is no
  exact cover for d ≤ 6; this matches the repo's e^(−0.114 n).
- [paper] Filters:
  - GF(3) is solvable at d = 4 (x ≡ 1, since 4 ≡ 1 mod 3);
  - GF(2) and GF(3) are both solvable at d = 5;
  - the half-weight property follows from a 2d-edge-colouring of the lessons into packings. A
    fractional colouring is enough: ½·1 ∈ conv A_C follows from fractional chromatic index ≤ 2d.
    For a linear curriculum free of Berge triangles, the fractional Reed bound on the line graph
    gives ≤ 2d − 1 [paper, given that theorem]. Random d-regular curricula have these two properties
    only with probability bounded below, so a high-probability version is [open].
- [measured] Half-weight never failed. GF(2) at d = 4 failed in 1/70 instances at n = 18.

**Proved**
- [Lean] Every decision tree separating A_C from B_C has depth ≥ κ₁(C). Proof by the all-ones
  Delayer: answering 1 keeps [n] ∈ B_C alive, and also keeps alive any packing union containing the
  queried ports.
- [Lean, `ForestCover.lean`] Forest criterion: if a Berge-acyclic sub-curriculum gives every port of
  S degree ≥ 2, some packing union covers S (`forest_cover`). Girth corollary: if every sub-family
  of ≤ g lessons is acyclic and degrees lie in [2, d], every separating decision tree has depth
  greater than ⌊g/d⌋ (`div_lt_depth_of_girth`). So with Berge girth g₀, depth ≥ ⌊(g₀−1)/d⌋ + 1.
- [paper] In a random d-regular curriculum, connected sets of ≤ c·log n lessons carry at most one
  cycle, and deleting one lesson per cycle costs each port at most 1 ≤ d − 2. Hence depth Ω(log n)
  with high probability. This probabilistic step is derived, not fully written, and not in Lean.
- [paper] No local blocking: under (2−δ)-expansion of small lesson sets, every packing covering S − a
  can be augmented to cover a. The thresholds are δ < 1/5 at d = 4 and δ < 1/3 at d = 5. The
  expansion holds with high probability by a union bound shaped like `card_not_expands_le`.

**Round 8: Lemma 5's conclusion, by peeling and counting** [Lean, `PeelCover.lean`; the
probabilistic expansion step in `RegularRandom.lean`, for the layered model below; the Res bound
is derived on paper]
- **Setting.** Fix IN (a set of lessons, with Z = ∪IN) and OUT (a set of lessons). A lesson is
  *available* if it is not in OUT and misses Z. a(u) is the number of available lessons through u.
  An *obstruction* is a set G ⊆ V∖Z that no packing of available lessons covers. It is *minimal*
  if every G − u is covered. Every uncovered set contains a minimal obstruction.
- **Peel step.** Suppose G − u is covered, and some available L ∋ u has L∖{u} disjoint from every
  available lesson meeting G − u. Then G is covered: keep the lessons of the packing that meet
  G − u (none contains u, since G is uncovered) and add L. So in a minimal obstruction, every
  available lesson through u shares a port outside G with another available lesson meeting G. The
  forest criterion of `ForestCover.lean` is the special case of a leaf.
- **Key Lemma.** Assume 3-uniform lessons and 7|X| < 4|N(X)| for every family X of 1..s lessons
  (δ = 1/4, the repo's `Expands3` / `LessonExpanding 3`). Let G be a minimal obstruction whose
  available lessons H_G number at most s. Then Σ_{u∈G} a(u) + |F₂| < 4|G|, where F₂ is the set of
  lessons of H_G with ≥ 2 ports in G.
  - Proof: each lesson meeting G once has an outside port of degree ≥ 2 in H_G (peel step), so
    the outside ports absorb at least |F₁|/2 excess incidences. Double counting gives
    4|N(H_G)| + Σa + |F₂| ≤ 7|H_G| + 4|G|; then apply expansion.
  - [measured] 403 minimal obstructions on random 4- and 5-regular curricula (n = 15–36, random
    IN/OUT) all satisfy the expansion-free inequality 7|F| − 4|N(F)| ≥ Σ(a(u) − 4) + |F₂|
    (`keylemma_check.py`). Expansion itself fails at these sizes, as expected.
- **Lemma 5 (conclusion).** With minimum degree ≥ 4, maximum degree Δ and IN = OUT = ∅, every
  a(u) ≥ 4, which contradicts the Key Lemma. So every S with Δ|S| ≤ s is covered: **κ₁ > s/Δ**,
  and every separating decision tree has depth > s/Δ. It is linear in n whenever the expansion
  radius s is.
- **Lemma 5′, corrected.** The literal form is false (§8). The true form: if Δ|S| ≤ s and
  Σ_{u∈I}(a(u) − 4) ≥ 0 for every I ⊆ S∖Z (pointwise: each port of S∖Z has ≤ d − 4 lessons that are
  in OUT or meet Z), then S is covered.
- **Expansion of random regular curricula.** [Lean, `RegularRandom.lean`, layered model] Take
  n = 3q ports and d independent uniform permutations; layer k cuts the ports into the triples
  {σ_k(3i), σ_k(3i+1), σ_k(3i+2)}, and the curriculum is the union of the d layers (every degree
  is exactly d). In this model t lessons fall inside r ports with probability ≤ (r/n)^{3t}
  (`card_layerWiring_boxed3_le`), the bound of `card_boxed3_le`, so `term3_le` applies:
  `Expands3` holds up to s = ⌊n/M⌋, M = ⌈32K⁴⌉, K = 2e³d/3, outside a 64K⁴/n fraction. With
  `PeelCover.lean` this gives `depth_linear_random_regular`: for d ≥ 4 and n ≥ 2M, all but a
  64K⁴/n fraction of these curricula have every separating decision tree of depth > ⌊s/d⌋.
  M ≈ 2.6·10⁸ at d = 4 and 6.4·10⁸ at d = 5; the depth bound is about n/(1.1·10⁹) at d = 4:
  linear, with a tiny constant. [derived] The same count applies in the configuration model; the
  transfer between models, and to the filtered family, is not formalised.
- **Res for d ≥ 5.** [derived, round 8] Take the CSP whose constraint at port v is "at least one
  lesson through v" together with "at most one" at every port of N(H_v). A medium clause D of a
  refutation gives a minimal obstruction G (s′/2 < |G| ≤ s′, s′ = ⌊s/d⌋) with IN and OUT read off
  D. The budget (d − 4)|G| < 3|OUT| + 6(d − 1)|IN| then gives width > (d − 4)s′/(12(d − 1)), and
  `size_of_width` gives size exp(Ω(n)). The constants make the bound vacuous below about 10¹¹
  ports, which is consistent with the kill test of §8 (width d at n ≤ 120). At d = 4 the surplus
  d − 4 is 0, so only depth follows.

**Superseded** (the routes tried before round 8)
- [superseded] **Lemma 5** as first stated: every augmenting derivation can be pruned to a
  conflict-free one. With it, κ₁ is at least εn/(d+1), hence depth Ω(n). Round 8 reaches the
  conclusion without it.
- [Lean] `covered_of_expanding` needs the curriculum to list each lesson once (`c.Nodup`): with
  repeated lessons, degrees overcount and the statement fails (counterexample in `PeelCover.lean`).
  - [paper] For d ≥ 5 and δ < 1/5, every node of the augmentation tree has at least 2 successful
    alternatives. What is missing is a conflict-free choice among them: a 2-choice constraint
    problem on a sparse conflict graph, where odd conflict cycles are the danger.
  - [measured] (`lemma5_probe.py`, `lemma5_derivations.py`, random 4-regular curricula,
    n = 12–24, at minimal uncoverable sets):
    - the root has a successful derivation in 77–98% of cases, so most failures are conflicts;
    - minimal derivations are tiny (median 2–4 lessons);
    - blocked roots have witnesses covering almost the whole curriculum (|N(F)|/|F| ≤ 1.2), as
      the no-local-blocking lemma predicts.
  - [measured] (`expansion_check.py`) At n = 30 and 60, (2 − 0.19)-expansion holds only up to 2
    lessons. The lemma's hypothesis is therefore empty at brute-forceable sizes, so small instances
    can neither confirm nor refute it.
- [superseded; literal form false, corrected form above] **Lemma 5′** (lesson level): any ≤ εn
  ports can be covered while ≤ εn prescribed lessons are forced in and ≤ εn forced out. It contains Lemma 5's conclusion. Together with the
  Atserias–Dalmau game and the Ben-Sasson–Wigderson size–width relation, it would give Res width εn
  and Res size exp(3ε²n/64) for "this curriculum has an exact cover". **One lemma would give two
  rungs: Ω(n) decision-tree depth for the separator and an exponential Res bound for the natural
  encoding**, for which the repo has no bound yet.

**Measured** (`reg.py`, `dt2.c`, `kappa_cegar.py`, `prover_sim*.py`)

| d | n | exact DT depth | κ₁ |
|---|---|---|---|
| 4 | 9 | 5 | 4 |
| 4 | 12 | 6–7 | 5–6 |
| 4 | 15 | 6–8 | 5–7 |
| 4 | 18 | 7–9 (mode 9) | 6–9 |
| 5 | 18 | 10–11 | 9–11 |
| 6 | 15 | 9–10 | 9 |

- Depth − κ₁ is always 0, 1 or 2, so the all-ones Delayer is nearly optimal.
- Exact κ₁ at d = 4: n = 24 → 10–11, n = 30 → 13–14, n = 36 → 14–16, i.e. about 0.43 n.
- Heuristic Provers against the all-ones Delayer (each result is an upper bound on κ₁): n = 60 →
  30–34, n = 99 → 59–62, n = 150 → 94–96. No sublinear uncoverable set was found.

## 7. Counting curricula: an AC⁰ rung that is not opaque

[paper] Take the complete 3-uniform curriculum with 3 ∤ n. Then A = {|w| ≡ 0} and B = {|w| ≡ n}
(mod 3). Every subcube with ≥ 2 free ports is bichromatic, so Håstad's switching lemma gives
depth-d size exp(Ω(n^{1/(d−1)})). But this pair is in AC⁰[3]: the cheap reason is the GF(3) row of
the dictionary. [measured] Decision-tree depth = n for n = 8, 10, 11, 13.

## 8. Open items, and what would kill the route

- **Lemma 5 ⇒ Ω(n) decision-tree depth** for the filtered regular family (§6). Conclusion proved in
  round 8 (peeling and counting), in Lean (`PeelCover.lean`) given expansion. For the union of d
  independent uniform triple partitions, the expansion and the linear depth are in Lean
  (`RegularRandom.lean`, all but a 64K⁴/n fraction); the configuration model and the filtered
  family (conditioning on passing the filters) are not formalised.
- **Lemma 5′ ⇒ Ω(n) decision-tree depth and an exponential Res bound** for the natural encoding
  (§6). Its literal form is false at size d + 1 (kill test below). Round 8 proves a corrected form,
  which gives linear Res width for d ≥ 5 with tiny constants (§6).
- **Kill test: Res hardness of the natural encoding on the filtered regular family.** [measured,
  `killtests/`; the family passes GF(2) and GF(3), half-weight not checked] **Negative for §6.**
  - The minimal resolution width of the exact-cover CNF equals d, the width of its port clauses, at
    every size tested: d = 4 up to n = 120, d = 5 up to n = 36, on random and on girth-switched
    curricula. Width-d refutations have polynomial size; the measured sizes grow like n^2.4 (random)
    and n^2.75 (girth-switched).
  - This is not a small local obstruction: on the same unsatisfiable instances κ₁ ≈ 0.43–0.46 n
    (n ≤ 24). Static coverability (κ₁, decision trees on port states) does not control resolution
    width on lesson variables.
  - CDCL conflicts do grow exponentially (≈ 0.03 per port at d = 4, ≈ 0.07 at d = 5), but that is
    a solver effect: width-bounded saturation refutes the same instances in polynomial time.
  - Lemma 5′ as stated fails with S = {p}, IN = {K} (K blocks some lessons through p) and OUT = the
    other lessons through p: size d + 1, matching the measured width d. Weakened forms
    (compatibility levels C1, C2 in `killtests/t2.py`) held in samples up to about 0.2 n, with no
    proof.
  - Consequence: at the sizes tested, curricula without an embedded CSP are easy for resolution.
    Round 8's linear width bound for d ≥ 5 (§6) only starts to bite around 10¹¹ ports, so the two
    are consistent. In practice, the hardness used by the route comes from the CSP that the gadget
    of §8ter embeds.
- **Lift to AC⁰.** The obstruction:
  - a random restriction keeps a lesson only with probability ≈ p², so sparse curricula lose their
    degree and local reasons reappear;
  - dense random curricula have exact covers.

  A lift needs dense curricula with integrality-gap behaviour, plus a switching lemma for packing
  restrictions. High density does not help:
  - At codegree ≥ n/3 + γn, perfect matching is decidable in polynomial time, and the only
    obstructions are divisibility barriers (Keevash–Knox–Mycroft, 2015). A divisibility barrier is a
    GF(q) or lattice reason, so it falls in the AC⁰[q] row of the dictionary.
  - Space barriers sit just below n/3. They are threshold reasons.
  - So density at or above n/3 cannot lift the natural pair [paper].
  - Open regime: codegree between εn and (1/3 − ε)n, which is NP-hard in the worst case. The known
    hard instances there are padded sparse cores, which still lose degree under restriction. The
    lift needs "intrinsically dense" curricula, and we know of no construction.

## 8bis. The transfer to proofs (round 7)

- **Unrolling theorem.** [paper] Suppose every line of I(x′) has an S-derivation of size π from
  I(x) ∧ Step(x, x′). Then "a history of length T exists" has an S-refutation of size
  T·π + O(T·|I|).
  - A line is a clause for Res, a ⊕-clause for Res(⊕), a polynomial of degree ≤ d for PC, and any
    circuit for extended resolution.
  - Gadget cube steps give T = n; native learner steps give T = n/3, with lesson selectors.
- **What it rules out.** [paper] For the Goldreich learner, the history formula contains goldCSP(y).
  The repo's Res, DAG-like Res(⊕) and PC-degree bounds therefore rule out CNF, ⊕-CNF and low-degree
  invariants *with short closure proofs* in the matching system.
- **Consistency check.** The Goldreich pair does have an AC⁰ invariant (§4). But its closure at the
  last step says "post(f x) ≠ post(y) for every x", which is exactly a refutation of goldCSP(y).
  **Proof lower bounds kill provably closed invariants, never invariants as such.**
- **Theorem.** [paper, modulo a sketched Res derivation of lex monotonicity] Assume:
  - S p-simulates Res over the Tseitin variables of circuits (extended resolution does);
  - every S-refutation of "a Z-path from 0ⁿ to 1ⁿ exists" has size ≥ T.

  Then every circuit with ≤ Fisch(n) − 1 NOTs and size s needs S-proofs of its own correctness on Z
  of total size ≥ T − O(n²Ms).
- **Provable correctness cannot be dropped.** [paper] Apply the gadget to the Goldreich pair. The
  resulting f_G has polynomial circuits with Fisch(n) − 1 NOTs, because the pair has an AC⁰
  separator. Yet its path formula is exponentially hard for Res, DAG-like Res(⊕) and PC.
- **Reading.** The transfer of structure is real: last gate = inductive invariant = what proof
  systems refute. The gap between circuits and proofs is exactly the provability of correctness,
  and no reformulation tried so far closes it. In particular, using Z_C instead of Z only moves the
  gap: Z ⊆ Z_C *is* correctness on Z.
- **Kill tests.** Any of these would stop the route on this family:
  - a cheap reason missing from §5 that separates the filtered curricula;
  - a sublinear uncoverable port set;
  - a proof that Lemma 5 fails.

## 8ter. A filtered family that inherits the repo's bounds (round 8: transfer from the socle)

[derived on paper and measured. In Lean: the gadget, cover ⇔ sat and the decision-tree rung
(`lean/CspGadget.lean`, `lean/CspGadgetMajXor.lean`), and the filters (`lean/CspGadgetFilters.lean`).
The proof-system bounds are not in Lean. Scripts: `transfer/`]

The question was whether a bound already proved in the repository transfers to the exact-cover
encoding of a curriculum family that passes every filter of §5. **It does, for the MAJ5∘XOR₃
predicate** (`MajXor*.lean`, `PangBridge.lean`), without Lemma 5′.

- **The gadget.** It takes a CSP F (variables v, constraints j with scope S_j and target y_j) to a
  curriculum C_F.
  - Ports: X_v, C_j and q[v, j, b].
  - Lessons: Var[v, b] = {X_v} ∪ {q[v, j, b] : j ∋ v}, and Con[j, a] = {C_j} ∪ {q[S_j(i), j, 1 − a_i]}
    for every a with P_j(a) = y_j.
  - A 3-uniform version pads each lesson and replaces it by a rigid gadget on a cubic multigraph.
    That is a literal substitution, so every proof system is closed under it.
- **Exact cover ⇔ satisfiable.** [Lean, `exactCover_iff_sat`, `arrow_disjoint_iff_unsat`, for
  every CSP of `HardHalf.lean`; checked 300/300 on tiny instances] C_F has an exact
  cover iff F is satisfiable. For the learner's extended CNF of MAJ5∘XOR₃, that means iff y has a
  preimage. The arrow-of-time pair of C_F is disjoint exactly when y ∉ Im f.
- **The filters pull back to standard relaxations of F.**
  - [Lean, `coverSolvable_iff_affRelax`] Over any commutative ring, the cover equations of C_F are
    solvable iff the basic affine relaxation of F is. So the GF(q) filter is the GF(q)-affine
    relaxation of F.
  - [Lean, `fracCover_iff_basicLP`] Over an ordered field, a fractional exact cover of C_F is a basic
    LP solution of F, and conversely. LP feasibility is necessary for the half-weight property but
    not sufficient (the Fano plane, §5).
  - [Lean, `halfWeight_of_balanced`, `coverSolvable_of_balanced`, `coverSolvable_of_commonPoint`]
    For a balanced CSP (every constraint satisfiable, every marginal of its satisfying local
    assignments exactly ½), C_F has the half-weight property over every ordered field, so no
    threshold certificate exists. Its cover equations are solvable over every field of
    characteristic ≠ 2 in which the fibre sizes are nonzero. In characteristic 2 a common point of
    the fibres' affine hulls suffices.
  - [measured] An explicit half-weight certificate was also built and verified on every medium
    instance.
  - The local filter satisfies μ(F) ≤ κ₁(C_F), where μ(F) is the smallest unsatisfiable
    sub-CSP (checked 9/9 against the exact κ₁).
  - Predicates whose fibres are balanced and have full GF(2) affine hull pass all of them for every
    y. MAJ5∘XOR₃ and xorAnd qualify (`affhull.py`: dimension 15/15 and 5/5, marginals ½).
    [Lean, `gold_passesFilters`] For xorAnd this is proved for every wiring and every y, over every
    field (for GF(2), 00000 lies in the fibre of 0, and 10010 ⊕ 10001 ⊕ 00011 = 0 with all three in
    the fibre of 1). `gadget_filters_depth_linear` combines it with linear depth: for all but a
    128K⁴/n fraction of wirings and every y, C_F passes every filter and every separating tree is
    deeper than ⌊n/M⌋. MAJ5∘XOR₃ is not instantiated yet.
  - Controls fail as expected: maj5 fails half-weight (its LP is infeasible from density ≈ 0.7), and
    xor3 fails GF(2).
- **What C_F inherits.** [derived] For a MAJ5∘XOR₃ wiring meeting the hypotheses of
  `majXor3_pc_degree`, and for every y:
  - every decision tree separating the arrow-of-time pair has depth Ω(s), via κ₁ ≥ μ(F) > s and
    `kappaOne_le_depth`;
  - char-2 PC degree Ω(s), via `pc_subst`, on the pattern of `MajXorPC.ext_to_x`;
  - DAG-like Res(⊕) size, and hence Res size, exp(Ω(D²/N)), via `pangDegreeSize_holds`, which
    accepts any CNF.

  For random wirings, s = Θ(n) for all but an O(1/n) fraction.
- **Measured.**
  - Extended MAJ5∘XOR₃ at 1,235 ports: 3/3 unsatisfiable instances pass GF(2), GF(3), GF(5) and
    half-weight, with no exact cover.
  - The 3-uniform image of these instances (17k ports) was not filter-checked. Only tiny instances
    were.
- **What it does not give.** Interpolation still runs one way only, so this gives no
  inseparability. The arrow pair of C_F could still have a cheap reason outside the dictionary.
  Through §8bis it rules out invariants *with provable closure* only. And C_F is a gadget family,
  not the random regular family of §6 (where round 8 gives linear depth, in Lean for the layered
  random model of `RegularRandom.lean`).
- **Lean.** `lean/CspGadget.lean` (454 lines) formalises the gadget for every CSP of
  `HardHalf.lean`:
  - exact cover ⇔ satisfiable, and arrow pair disjoint ⇔ unsatisfiable;
  - s-local satisfiability ⇒ every set of ≤ s ports is covered ⇒ every separating tree is deeper
    than s, and κ₁ > s when the CSP is unsatisfiable;
  - for Goldreich's `xorAnd` learner (`HardHalfExpansion`): for all but a 128K⁴/n fraction of
    random wirings and every target y, separating depth > ⌊n/M⌋, linear in n
    (`gadget_depth_linear`).

  `lean/CspGadgetMajXor.lean` (321 lines) does the same for the 15-ary MAJ5∘XOR₃ CSP:
  - the gadget curriculum's arrow pair is disjoint iff y ∉ Im f (`mx_arrow_disjoint_iff`);
  - a forcing peel (`locallySat_of_force`): a constraint with private variables in 3 of its 5
    blocks can be forced, and expansion `Expands15` gives such a constraint in every small family
    (`exists_uniq13`, through `PCLower.uniq_count`), so `mxK_locallySat`;
  - for all but a 448K₁₅⁴/n fraction of random 15-ary wirings and every y, every separating tree
    is deeper than ⌊n/M₁₅⌋ (`mx_gadget_depth_linear`).

  `lean/CspGadgetFilters.lean` (787 lines) proves the filter rows above: the two pull-back
  identities, half-weight and GF(q) for balanced CSPs, and every filter for xorAnd.

  Still on paper:
  - the filters for MAJ5∘XOR₃ (balance follows from the block structure; not yet in Lean);
  - κ₁ ≥ μ(F) as such;
  - the PC-degree and Res(⊕) bounds, through `pc_subst`, `majXor3_pc_degree` and
    `pangDegreeSize_holds`;
  - the 3-uniform padding.

## 9. Barriers

- **Relativization.** The arguments here are restriction and adversary arguments on explicit
  functions, which do not relativize. The learning dichotomy itself does relativize
  (`lean/Oracle.lean`); the route does not rely on that part.
- **Natural proofs.** The AC⁰ and AC⁰[p] rungs may be natural, which is allowed. From TC⁰ of
  depth 4 on (ACC⁰ and TC⁰ of depth 2–3 are grey) the argument must be non-natural, for instance by
  using the specific structure of the curriculum. This is a constraint on the method, not a
  refutation.
- **Monotone is not an escape on the slice.** [paper, sketch, conditional on PRFs] The slice → band
  magnification line is the Razborov–Rudich line relative to slice functions: a natural proof of
  mon(f_b) ≥ 2^β with β > b·log₂N + ω(log N) would break pseudorandom functions, and pseudorandom
  slice functions are already monotone (1 above the slice, g on it). Monotonicity is not a refuge on
  the slice; the parameter of the barrier is the distance b to the slice, not the number of NOT
  gates. Details, locality, bounded arithmetic and a per-rung table: `TOPDOWN.md`, §5ter.
- **Algorithmic doors** (not independently reviewed). Checking that a given circuit
  is an invariant is equivalent to SAT for AND₂ of circuits of its class, and one lesson already
  makes it hard; CTI inference is at least exact learning; the range-avoidance door relativizes.
  The recommendation is to go no further there: `TOPDOWN.md`, §5ter, "Algorithmic doors".
- **Algebrization.** Not examined yet.

## 10. Scripts

Requirements: Python 3 with `numpy`, `scipy`, `python-sat` and `highspy`, plus a C compiler. Build the
decision-tree tools with `gcc -O2 -o dt dt.c && gcc -O2 -o dt2 dt2.c`.

| script | checks | example command |
|---|---|---|
| `lastgate_check.py` | Prop C, Last-Gate Theorem, waste inequality, at n ≤ 7 | `python3 lastgate_check.py` |
| `lex_check.py` | Lex Lemma on random circuits; the Last-Gate Theorem on more hard functions | `python3 lex_check.py` |
| `gadget_check.py`, `gadget_disjoint_check.py` | gadget: P₀ / P₂ on the code words ⇔ A / B; maximal chain in Z ⇔ A ∩ B ≠ ∅ | `python3 gadget_check.py` |
| `separator_lift_check.py` | every separator of (A, B) lifts to a Z-closed separator | `python3 separator_lift_check.py` |
| `twooutput_check.py` | two-output pinning; padded gadget hard case | `python3 twooutput_check.py` |
| `natpair.py`, `dt.c`, `linsep.py` | natural pair on random curricula: filters, DT depth, threshold / GF(3) separators | `python3 natpair.py 9 14 3000 2 1`; `python3 linsep.py 9 14 300 2 1 9` |
| `reg.py`, `dt2.c` | random d-regular curricula: filters, exact DT depth, κ₁ | `python3 reg.py 12 4 40 1` |
| `cover.py`, `kappa_cegar.py` | exact κ₁ by SAT + MaxSAT | `python3 kappa_cegar.py 30 4 5 30 90` |
| `prover_sim.py`, `prover_sim2.py` | heuristic Provers against the all-ones Delayer | `python3 prover_sim2.py 150 4 3 1` |
| `invariant_check.py` | SepZ = inductive invariant; I_C closed under Z_C-steps; correctness needed for Z_f | `python3 invariant_check.py` |
| `lemma5_probe.py`, `lemma5_derivations.py` | augmentation derivations at minimal uncoverable sets: successful vs blocked, derivation sizes | `python3 lemma5_probe.py 12,16,20 6 1` |
| `transfer/gadget.py`, `transfer/tiny_check.py`, `transfer/medium_check.py`, `transfer/kappa_check.py`, `transfer/affhull.py`, `transfer/blp_scan.py` | §8ter: CSP → curriculum gadget, cover ⇔ sat, filters ⇔ relaxations, κ₁ vs μ(F); raw outputs in `transfer/logs/` | `python3 transfer/tiny_check.py 1`; `python3 transfer/medium_check.py ext 115 120 3 1` |
| `killtests/` (`common.py`, `t1.py`, `t2.py`, `t3c.py`, `wsat.c`, summaries) | §8 kill test: CDCL conflicts, minimal resolution width by width-bounded saturation, Lemma 5′ compatibility levels; raw outputs in `killtests/logs/` | `gcc -O2 -o killtests/wsat killtests/wsat.c && python3 killtests/t3c.py 24 4 2 1 rand 7 60` |
| `a5-killtest/` (scripts, raw outputs in `a5-killtest/logs/`, exact commands in `a5-killtest/README.md`); `a5-killtest/gadget/` (the A₅ gadget, with its own `logs/` and `README.md`) | kill test of the selector-cube targets: 3-forcing predicates (model check, predicate census, vote + WalkSAT, CDCL, LP, GF(q) cover equations) against A₅ (CDCL, min-conflicts, pp-definitions, linear consequences, switch lemma, abelian twin). At the gadget level: step 0 at the letter, uniqueness of the planted past, certificate cores, local statistics, exact-cover LP, cover equations over every field, BP, min-conflicts, CDCL on the CSP and on the gadget CNF, guess-and-propagate, pair collisions | `cd a5-killtest && python3 control_a5_reg.py 5 12,24,36,48 4 600`; `cd a5-killtest/gadget && python3 step0b.py` |
| `a5-killtest/attacks/` (scripts, raw outputs in `a5-killtest/attacks/logs/`, exact commands and reruns in its README) | literature attacks on the A₅ target: CHVW's rank attack as reconstructed (rectangles, rank of the block matrix), an AOW-style spectral norm test and its check with an orthogonal representation, the Z₃ control by GF(3) Gauss | `cd a5-killtest/attacks && python3 z3control.py 30,60,120,240,480 5` |
| `keylemma_check.py` | round 8 Key Lemma at minimal (IN, OUT)-obstructions: misses ∪IN, no private lesson, 7\|F\| − 4\|N(F)\| ≥ Σ(a(u) − 4) + \|F₂\| (403/403) | `python3 keylemma_check.py` |
| `expansion_check.py` | largest s with (2 − 0.19)-expansion of all ≤ s lessons (MILP, needs `highspy`) | `python3 expansion_check.py 30 2 1` |
| [`LINEAR-INVARIANTS.md`](LINEAR-INVARIANTS.md) (a paper section, refereed; its scripts are in the working notes, not in this folder) | rung S2: rank-r linear invariants of the instance curriculum C_b. Its §9 summarises the checks on tiny hosts: marginal ranks, exact walk searches, the proof run as an algorithm, controls, adversarial searches | none (no script in the repository) |
| [`DEGREE-INVARIANTS.md`](DEGREE-INVARIANTS.md) (a paper section, refereed except the first attack on Conjecture B; its scripts are in the working notes, not in this folder) | rung S3: degree-d zero-set invariants of the instance curriculum C_b. Its §8 summarises the exact computations on tiny hosts: span tests at d ≤ 3, a degree-2 dual test, forced closure, unguarded controls; §6.3 and §6.5 the holed-marginal and nilpotence checks | none (no script in the repository) |
| [`CIRCUIT-RUNGS.md`](CIRCUIT-RUNGS.md) (a paper section, refereed, with an erratum to §5.5; its scripts are in the working notes, not in this folder, except `kp_theoremA_cex.py`) | rungs AC⁰ and AC⁰[p]: circuit separators and invariants of the instance curriculum C_b. Its §8 summarises the checks: the pinned-split theorem (random trials and full enumeration on tiny instances), the MOD_q embedding on the ladder host H_L, the Z₃ interpolant, the S₃ linear invariant, the promise reductions, the Braverman lift | none, except the next row |
| `kp_theoremA_cex.py` | `CIRCUIT-RUNGS.md` §5.5, erratum: the counterexample to Theorem A of §5.5 (4-regular host, injective scopes, L_J = 13, L_Jc = ∞, 3\|∂J\| = n + 3N/4), closing costs by Knuth's algorithm and by plain iteration, Lemma 3 at θ = 3, 4, 5, the boundary identity, the Lean bounds of `lean/KUniform.lean`, the corrected bound 12\|∂J\| ≤ 4n + τ₅, d_J and d_Jc; an independent re-check, separate from the code that found the counterexample and from the refereeing code of §5.5 | `python3 kp_theoremA_cex.py` (N = 4 and 8; `python3 kp_theoremA_cex.py 12` for N = 12) |
| [`HOST-MAP.md`](HOST-MAP.md) (a paper section, refereed; its scripts are in the working notes, not in this folder) | the host map F_H: collisions, stopping sets, inverting F_H at AC⁰ and AC⁰[p], the doubled host H_ext. Its §5 summarises the checks: Z₃-twist and P1/P3 collisions up to n = 60,000, kernel ranks over F₂, F₃, F₅, exact minimum stopping sets by CP-SAT, exact distributions for Lemma 2.1, degree-1 annihilators, Theorem 2.1 on mixed-arity curricula | none (no script in the repository) |
| [`FORMULA-RUNGS.md`](FORMULA-RUNGS.md) (a paper section, refereed; its scripts are in the working notes, not in this folder) | De Morgan formula size of separators of (A_C, B_C): the linear bound, the caps from Lemma H′, the polynomial route, the transported bounds, the odd cycle. Its §9 summarises the checks: the odd cycle for N = 3, …, 21 on all inputs and leaf counts up to N = 4,097, Proposition 4.2 and Lemma N1 by full enumeration on Z₃ and S₃ instances with MinDel = 2, coded parity and the adversary bound on toy codes | none (no script in the repository) |
| [`TWO-HOST.md`](TWO-HOST.md) (a paper section, refereed; its scripts are in the working notes, not in this folder) | two independent Layers hosts: for every finite group and Δ ≥ 7, w.h.p. only constant collisions of the host maps, so the pinned two-host system is unsatisfiable when g³ ≠ g′³; the AC⁰ bound on the two-host doubled host, for A₅, Z₅ and Z₃ with two pins (not specific to A₅). Its §9 summarises the checks: exact P₁ against Lemma 2, Lemma 1 against Monte Carlo, Lemma 6 on every small collision, joint expansion, the variational survey, the n₀ values | none (no script in the repository) |

## Changelog

- 2026-12-09: first version. Covers the Last-Gate Theorem, the gadget, the arrow-of-time pair, the
  dictionary, the decision-tree rung (depth ≥ κ₁ in Lean, Ω(log n) on paper) and the measurements.
- 2026-12-09: §8ter, the transfer of the repo's MAJ5∘XOR₃ bounds to a filtered exact-cover family
  (paper and measured).
- 2026-12-09: novelty check of §2–§3 (Prop C implicit in Kardeş; the Last-Gate Theorem and the
  gadget corollary not found).
- 2026-12-09: the forest criterion and the girth corollary in Lean (`ForestCover.lean`); depth
  greater than ⌊g/d⌋ for local acyclicity up to g lessons. Only the probabilistic girth step of Ω(log n)
  remains on paper.
- 2026-12-09: the CSP-to-curriculum gadget in Lean (`CspGadget.lean`): cover ⇔ sat for every CSP,
  and linear separating depth for the gadget curricula of Goldreich's `xorAnd` learner on almost
  all wirings.
- 2026-12-09: Lemma 5 in Lean (`PeelCover.lean`): peel step, Key Lemma, coverability of small sets
  under 7/4 expansion with degrees ≥ 4, linear depth and κ₁, corrected Lemma 5′. No gap found in
  the paper proof; `c.Nodup` is necessary.
- 2026-12-09: the probabilistic step of Lemma 5 in Lean (`RegularRandom.lean`): for the union of d ≥ 4
  independent uniform triple partitions of n = 3q ports, all but a 64K⁴/n fraction (K = 2e³d/3)
  have no repeated lesson, degrees d, 7/4 expansion up to ⌊n/M⌋ and separating depth > ⌊⌊n/M⌋/d⌋.
- 2026-12-09: the filters in Lean (`CspGadgetFilters.lean`): cover equations ⇔ basic affine
  relaxation, fractional cover ⇔ basic LP, balanced CSPs pass half-weight and GF(q), and the xorAnd
  gadget curricula pass every filter with linear separating depth on almost all wirings.
- 2026-12-09: MAJ5∘XOR₃ gadget in Lean (`CspGadgetMajXor.lean`): forcing peel, local satisfiability
  from expansion, linear separating depth on almost all 15-ary wirings.
- 2026-12-09: kill test of §6 (`killtests/`): the natural encoding of the filtered regular family has
  resolution width d at every size tested, so it is easy for resolution there; Lemma 5′ as stated is
  false.
- 2026-12-09: round 8 (sparring): Lemma 5's conclusion proved on paper by peeling and counting
  under the repo's 7/4 lesson expansion, so κ₁ and separating depth are linear on random regular
  curricula of minimum degree 4; corrected Lemma 5′; linear Res width for d ≥ 5 (tiny constants).
- 2026-12-09: round 7 added. Covers SepZ = Inv_Z with explicit factors, invariants in learning terms,
  the transfer to proofs (unrolling, and the provable-correctness condition that cannot be dropped),
  Lemma 5 and Lemma 5′, fractional half-weight, and the high-density check (Keevash–Knox–Mycroft).
- 2026-12-09: kill test of the selector-cube targets (`a5-killtest/`). The 3-forcing predicates fall in the
  average case: single-input vote + WalkSAT inverts planted right-hand sides (all of them for PA and PB, all but
  one for maj5). A₅ survives at the sizes tested (n ≤ 64). Its abelian twin over Z₃ is at least as rigid and is
  solved by Gauss, so rigidity does not explain the survival.
- 2026-12-09: `TOPDOWN.md`, the top-down route. It covers Berkowitz on the slice and the band
  recurrence (in Lean: `SliceBand.lean`, `SliceCircuit.lean`), the line β > b·log₂(eN/b) + ω(log N),
  the (b, β) chart, the A₅ host, obstructions A, C, E, F, H, K, D, J, L, M, Q, the handle table,
  requirements (E1)–(E10), Lemma T (`ForcingSwitch.lean`), latin hosts and the abelian twin
  (`LatinHost.lean`), and the relation to PR #43. The four Lean modules are audited (9,424 declarations, standard axioms only).
- 2026-12-09: the A₅ gadget, built and kill-tested (`a5-killtest/gadget/`). Step 0 checks lived ⇔
  exact cover ⇔ solution at the letter (18 states, 0 mismatches). The planted past is unique up to
  n = 30 (d = 4). Local statistics of degree 1 and 2 are at exact chance. The LP, Sherali–Adams
  level 3 and the cover equations over every field never refute. CDCL and guess-and-propagate are
  exponential, with small constants. Pair collisions kill only at m ≳ 0.8·n^{3/2}. Still open: a
  proof lower bound, SoS, and CDCL on the gadget beyond n = 12.
- 2026-12-09: prior work, literature attacks and barriers. The A₅ target is the BBKK block-local PRG
  candidate (`../RESULTS.md`, "Prior work"). CHVW's rank attack, as reconstructed, needs pair
  collisions and finds nothing on linear hosts; an AOW-style spectral test refutes nothing at
  m = Θ(n) (`a5-killtest/attacks/`). §9: the magnification line is the Razborov–Rudich line relative
  to slice functions, so monotonicity is not a refuge on the slice [sketch, conditional on PRFs];
  details in `TOPDOWN.md`, §5ter.
- 2026-12-09: rung S2 of the invariant ladder, written up as a refereed paper section
  (`LINEAR-INVARIANTS.md`; not in Lean). If Hom(G, F₂) = 0 and b is
  unsatisfiable, the least number of F₂-linear forms of an invariant of the instance curriculum C_b
  lies between ⌊s/Δ⌋ + 1 and (2 + 3|G|)(s + 1), with s the satisfiability width. An F_p version holds
  modulo Alon–Linial–Meshulam, with a weaker self-contained Fourier version. One form suffices for
  Z₃ over F₃. Added to the table of §10.
- 2026-12-10: rung S3 of the invariant ladder, written up as a paper section
  (`DEGREE-INVARIANTS.md`; refereed, except the attack on Conjecture B, which is not refereed;
  with experiments; not in Lean). For q ∤ |G|, the instance curriculum C_b has designs of degree
  Ω(n) on random hosts, so no zero-set invariant of degree o(n) exists over F_q (Theorem A, classical
  in substance). The modular case, which contains A₅ over F₂, F₃ and F₅, is open (Conjecture B).
  Added to the table of §10. Later the same day: the integer affine route and Proposition B, a
  refereed no-go for constructions whose constraint laws are all pairwise independent (§6.7 there).
- 2026-12-10: §9, a pointer to the block "Algorithmic doors" in `TOPDOWN.md`, §5ter.
- 2026-12-10: rungs AC⁰ and AC⁰[p] of the invariant ladder, written up as a refereed paper section
  (`CIRCUIT-RUNGS.md`; not in Lean). Separating the lived states of C_b from
  their complements is, up to small AC⁰ reductions, computing a Craig interpolant for every
  constraint cut. On a ladder host with s_sat = m − 1 the AC⁰ and AC⁰[p] bounds follow from Håstad
  and Smolensky for every G that is not a p-group, with nothing specific to A₅; on expanding hosts
  only the exact-degree depth-2 slice is proved (from Theorem A of `DEGREE-INVARIANTS.md`), and
  (K), (P_p), (SD_q) are open. Added to the table of §10; the AC⁰, AC⁰[p] row of `TOPDOWN.md` §5ter
  is amended.
- 2026-12-10: §4, the universal projection lemma, in Lean
  (`UniversalPair.lean`). For two CNFs on shared inputs, one curriculum independent of the input
  and a literal projection put the two projections into (A_C, B_C). Exact covers are exactly the
  inputs with both witnesses. For injective f, every separator extracts the input bit by bit. It is
  a reformulation, not progress. The audit checks 10,294 declarations, standard axioms only.
- 2026-12-10: obstructions to (K), §5.5 of `CIRCUIT-RUNGS.md` (refereed; not in Lean). Two-sided
  peeling gives at most 11-wise uniform cuts on every 4-regular host
  (at most 2-wise on every host tested), and every certificate valid for all b, with both sides
  satisfiable for all b, stops at k ≤ 11 under incidence girth > 20, or w.h.p. on random hosts when
  |G| is even. For a fixed random b, (K) is not refuted: a witness needs sides with 2-cores,
  |∂J| ≤ n/3, an excess of 2k and k ≤ 0.113n for A₅. On random b, Barrington-type embeddings by
  projections carry O(1) bits. The repairs (Theorem B with girth > 20 and Lemma 4′, the repaired
  Theorem C) are included. (Partly superseded by the erratum below: Theorem A there is false, so
  k ≤ 11 becomes k ≤ max(11, n/39), |∂J| ≤ n/3 becomes 5n/13 and 0.113n becomes 0.1385n;
  Corollary A, "at most 11-wise" for peeling, is open.)
- 2026-12-10: rung S3, the deterministic core in Lean (`DegreeDesign.lean`): the design duality,
  Theorem A over every field in which |G| is invertible (expansion as a hypothesis), Proposition 3 and
  steps (i), (ii), (iv) of Proposition B. The audit checks 10,484 declarations, standard axioms only.
- 2026-12-10: the deterministic core of `CIRCUIT-RUNGS.md` §§1–3 in Lean (`PinnedSplit.lean`):
  Theorem 2.1 (|G| ≥ 2 suffices), the fixed-cut literal projection, the ladder host with MOD_q
  through pins, Theorem 3.3 in conditional form, and the bounds of §1.3.
- 2026-12-10: lesson switching in Lean (`LessonSwitch.lean`). Fix a block of pairwise disjoint
  lessons. Restricting a separator to that block gives separators of the residual curriculum, and
  its value on residual packing unions and their complements does not depend on how the block is
  split between past and future. This is the elementary case of the pinned splits of
  `CIRCUIT-RUNGS.md` §2. On the odd cycle, parity satisfies every such identity, so the identities
  alone give no lower bound.
- 2026-12-10: the circuit side of the rungs in Lean (`ACCircuit.lean`, `CircuitTransfer.lean`,
  `CircuitRungs.lean`). The files define AC⁰ and AC⁰[p] programs, with transfer along literal
  projections at exact size and depth. They prove the promise-to-MOD_q reduction of
  `CIRCUIT-RUNGS.md` §3 and the decision-tree rung. They also prove the AC⁰ and AC⁰[p] rungs
  through a MOD_q projection, with Håstad and Razborov–Smolensky as explicit hypotheses. The ladder
  projection is not wired in yet.
- 2026-12-10: the spine in Lean (`SpineProof.lean`, `Spine.lean`). It is one chain from the
  learner's cell to `spine_ec` (Exact Cover ∉ P/poly), `np_not_in_ppoly` and `p_ne_np`, with one
  open hypothesis, `MissingLowerBound` (no polynomial-size separator on a sequence of A₅
  instances). Exact Cover ∈ NP and P ⊆ P/poly are explicit classical hypotheses, with P and NP on
  Mathlib's Turing machines. This is a reduction pipeline: all the difficulty is in the open
  hypothesis.
- 2026-12-10: the host map F_H in Lean (`HostMap.lean`; refereed). F_H is never
  injective when 3 divides |G| (the Z₃ twist), so never for A₅. Host-independent twists are
  x ↦ x·s with s central and s³ = 1. Variables only in the first or only in the last position are
  free in collisions. A non-trivial degree-1 annihilator of the image exists iff
  Hom(G, (K, +)) ≠ 0, so none for A₅.
- 2026-12-10: erratum to §5.5 of `CIRCUIT-RUNGS.md`. Theorem A there (|∂J| ≤ n/3 when both closing
  costs are ≥ 13) is false: the gap (one terminal count used for two thresholds) and a
  4-regular counterexample with 3|∂J| = n + 3N/4 were found while formalising §5.5 in Lean
  (`lean/KUniform.lean`), and re-checked with independent code (`kp_theoremA_cex.py`,
  added). Lemmas 1–3, (PEEL) and the counting bound stand. The corrected bound |∂J| ≤ 5n/13
  gives k ≤ max(11, n/39) for two-sided peeling, Theorem B and the repaired Theorem C, and 0.1385·n
  in Corollary B′. Corollary A (k ≤ 11) is open; (K) stays open.
- 2026-12-10: the host map F_H, written up as a refereed paper section (`HOST-MAP.md`; the
  elementary part in Lean, `HostMap.lean`). F_H is never injective when 3 | |G|, and by position
  freedom (§1.4 there, not re-refereed) not even on inputs two of whose coordinates generate A₅.
  Collisions live on stopping sets of linear size. Inverting F_H is AC⁰-hard for every G,
  folklore in substance; at AC⁰[p] the rung reduces to a robust low-degree statement, open for
  A₅. A doubled host H_ext has Θ(n)-uniform cuts, but its rung holds for Z₅ too, and it is not
  the rung of `CIRCUIT-RUNGS.md` §10. Added to the table of §10.
- 2026-12-10: the corrected Theorem A of `CIRCUIT-RUNGS.md` §5.5 and the peeling cap in Lean
  (`PeelCap.lean`, from `KUniform.lean`). On 4-regular hosts with injective scopes,
  min(L_J, L_Jc) ≥ 13 gives 12|∂J| ≤ 4n + τ₅, hence |∂J| ≤ 5n/13; two-sided peeling with
  k ≥ 12 forces τ₅ ≥ 24k and 39k ≤ n. Corollary A (k ≤ 11) stays open.
- 2026-12-10: the odd cycle in Lean (`OddRun.lean`, from the refereed separator of
  `FORMULA-RUNGS.md` §6). For k ≥ 1 the packing unions of the odd cycle are exactly the states
  with no odd cyclic run of ports on, so a DNF of (2k+1)k + 1 terms, or its dual CNF, separates
  the pair in AC⁰ of depth 2 with at most (2k+1)³ + 2 entries. The parity separator of
  `LessonSwitch.lean` overstates the cost of this pair, and the lesson-switching identities
  alone give no lower bound beyond it.
- 2026-12-10: De Morgan formulas for the pair (A_C, B_C), written up as a refereed paper section
  (`FORMULA-RUNGS.md`; the odd-cycle separator in Lean, `OddRun.lean`). For
  A₅ on random hosts only L_sep ≥ s_sat + 1 = Ω(N) is proved, and it is tight as a block count.
  Lemma H′ caps the positive-weight adversaries (the barrier of Høyer–Lee–Špalek),
  Karchmer–Wigderson covers and Nechiporuk's method, so (NR_ε) (§3.4 there) is false. The
  quadratic bounds on H_L and H_ext and the cubic bound for general curricula are transported,
  with nothing specific to A₅. The odd cycle has a separator with O(N log N) leaves. (TD) and
  the KKN LP are open. Added to the table of §10.
- 2026-12-10: De Morgan formulas in Lean (`DeMorgan.lean`, `OddRunFormula.lean`, from
  `FORMULA-RUNGS.md`). A separator of an instance curriculum reads ports of an unsatisfiable set
  of blocks, so L_sep ≥ s_sat + 1, and this is tight as a block count; Proposition 4.2 holds for
  every finite group. The odd cycle has a formula separator with at most 2N⌈log₂ N⌉ + 5N leaves,
  and every separator of it has at least N leaves.
- 2026-12-10: Theorem A′ of `CIRCUIT-RUNGS.md` §5.5 in Lean (`PeelScale.lean`). On 4-regular
  hosts with injective scopes, min(L_J, L_Jc) ≥ 13 gives 51|∂J| ≤ 19n (better than 5n/13);
  two-sided peeling past k ≥ 12 forces 51k ≤ n, so Corollary A holds on hosts with n < 612; a
  multiscale form shows that two-sided peeling certifies only k = O(n^{0.387}), which still
  allows k = n^{Ω(1)}.
- 2026-12-10: the two-host theorem (`TWO-HOST.md`; refereed) and its deterministic
  core in Lean (`TwoHost.lean`). For every finite group and Δ ≥ 7, two independent
  Layers hosts identified block by block have w.h.p. only constant collisions (h·1, h′·1) with
  h³ = h′³, so the pinned two-host system is unsatisfiable when g³ ≠ g′³; the resulting AC⁰ bound
  holds for Z₅ too and is not the A₅ rung of `CIRCUIT-RUNGS.md` §10.
- 2026-12-10: binary cores, local deficiency and the sign obstruction in Lean
  (`CoreDeficiency.lean`): support obstructions to k-wise uniformity of a cut side, for
  every G and every b.
- 2026-12-10: moving one constraint across the cut in Lean (`CutTransition.lean`): the
  transition of cut states, lesson commutation for every separator, and freedom on
  neutral cut states, so that lesson commutation is the only relation all separators share.
- 2026-12-10: the image bridge in Lean (`ImageBridge.lean`; `HOST-MAP.md` §1.10): membership
  in Im F_H is a projection of the native function, by constants and input bits, so a lower
  bound for it refutes NativeInPpoly and gives NP ⊄ P/poly with ECinNP. It does not give
  MemLowerBound for a fixed C_b.
- 2026-12-10: degree 1 robustly for F_H (`HOST-MAP.md` §3.2′; refereed): if Hom(G, Z_p) = 0,
  F_H(U) is exp(−Ω(k_H))-biased against one-hot F_p-characters, so it fools every system of
  equations, and a union of q systems equal to Im F_H needs q ≥ 1/(|G|^{n−m} + η). Classical in
  substance; it holds for Z₃ at p = 2, so it is a modular statement, not a non-abelian one.
  General degree 2 is open.
- 2026-12-10: AI_p(2) for F_H exactly (`HOST-MAP.md` §3.2″; refereed): if Hom(G, F_p) = 0, no
  non-zero function of degree ≤ 2 vanishes on Im F_H, w.h.p. on random hosts (A₅ at every p); a
  stuck set of 4 constraints must be excluded. Zero-error only, and it holds for Z₃ at p = 2 too.
- 2026-12-10: the Lean of `HOST-MAP.md` §§3.2′ and 3.2″: the local lemma (L) and the bounds
  ζ_p, ρ_p (`AffineLocal.lean`), selection and conditioning (`AffineSelect.lean`),
  the consequences of the bias bound, taken as a hypothesis: systems fooled, covering, compression
  (`AffineCover.lean`), and the local lemmas of AI_p(2) with the stuck 4-set
  (`DegreeTwoLocal.lean`). The bias bound and the host-level argument stay on paper.
- 2026-12-10: degree 2 robustly for F_H (`HOST-MAP.md` §3.2‴; refereed):
  if Hom(G, Z_p) = 0, F_H(U) fools degree-2 systems on a matching and degree-2 characters of
  bounded interaction degree, w.h.p. on random hosts. It holds for Z₃ at p = 2 too; a check of
  the claw shows that perfectness first matters at degree 4. Unbounded interaction degree is open.
- 2026-12-10: Lemma 3.2‴ in Lean: the pair-unit lemma (P) and the class lemma (K), with density
  ≤ 1/2 for every G and ≤ 1/5 for A₅ (`MatchingLocal.lean`), and the locality lemma (G)
  with a selection count and sharpness examples (`BergeLocal.lean`).
- 2026-12-10: (K) is false w.h.p. (`CIRCUIT-RUNGS.md` §5.5; refereed): on random
  4-regular hosts every cut has min(L_J, L_Jc) ≤ 5 with probability 1 − O(1/n), by a first moment
  over a coarse labelling certified twice with interval arithmetic. For |G| even, A₅ included, no
  cut has both boundary projections 5-wise uniform, for any b, and two-sided peeling certifies at
  most 4-wise uniformity for every G. |G| odd and other host families are open.
- 2026-12-10: the local form of the closing costs in Lean (`CostLocal.lean`, on top of
  `KUniform.lean`): the values 2 and 3 of c(v, j), cost 3, 4 and ≤ 5, and L_S ≥ 4, 5, 6 as in
  `CIRCUIT-RUNGS.md` §5.5, with hosts where L_S = 5 and 6 exactly.
- 2026-12-10: credits and attributions removed from every document, script comment and Lean
  docstring; statuses (refereed, independently re-checked, not re-refereed, Lean) are kept.
- 2026-12-10: degree 2 for A₅, numerically (`HOST-MAP.md` §3.2‴; two separate implementations):
  every distinguisher found lives on a small stuck set (advantage up to 0.22 at n = 30 on natural
  hosts, 0.996 on a planted stuck 4-set), the bounds fall from 0.055 at n = 30 to 1.25·10⁻⁴ at
  n = 120 (medians), and nothing global is seen for A₅; Z₃ at p = 2 behaves alike. Not a proof.
- 2026-12-10: solvable twins and designed hosts (`HOST-MAP.md` §§1.11–1.12; refereed). On random
  hosts membership in Im F_H is in P for S₃ and D₅ (two linear systems, modulo full F₂-rank), so a
  hardness proof there must use non-solvability. On designed hosts it is NP-complete for every
  non-abelian centreless G, so `ImageMissingLowerBound` ⟺ NP ⊄ P/poly. Theorem M1 magnifies Gap
  bounds m^{1+γ} for hosts of growing arity to NP ⊄ P/poly; the techniques of the host map
  localise below its threshold; (DISC₂) is false, (DISC₂′) is a conjecture. The claw dimensions
  and the calibration of `HOST-MAP.md` §3.4 corrected.
- 2026-12-10: the layer linearisation of `HOST-MAP.md` §1.11 in Lean (`lean/DihedralTwin.lean`):
  over DihedralGroup k and every host, membership in Im F_H is a sign system over F₂ followed by
  a twisted system over ZMod k, with no branching when ker_{F₂} M = 0.
- 2026-12-10: the slice degree bound (`HOST-MAP.md` §3.3′; refereed; Lean,
  `lean/SliceDegree.lean`): on a cyclic slice K^m of order prime to p, an annihilator of Im F_H of
  degree ≤ k_H/2 vanishes on all of K^m, so deg(1_{Im F_H}) ≥ ⌊k_H/2⌋ + 1 for A₅ at every p; the
  density bound α ≥ q^{−3d}, and AC⁰[p] reduced to the threshold statement (THR), open beyond
  degree O(log n).
- 2026-12-10: circuit bounds at AC⁰[p] for the host map (`HOST-MAP.md` §3.3″; refereed; linear core
  in Lean, `lean/ImageRung.lean`): on random hosts, Im F_H ∉ AC⁰[p] and inverting F_H is
  AC⁰[p]-hard, for A₅ at every p, by planting MOD_q on a tree and projecting it coset by coset, with
  coset rigidity and a gauge that keeps the witness uniform; the Z_q twins are hard at p ≠ q, and
  nothing is specific to A₅. Degree 2 with unbounded interaction degree (`HOST-MAP.md` §3.2‴D;
  refereed): F_H(U) fools every degree-2 test when Hom(G, Z_p) = 0. Kernels and reductions
  (`HOST-MAP.md` §1.13; refereed): ker_{F_q} M = {a·1 : 3a = 0} w.h.p. for every q, membership with
  a witness in a proper subgroup in P, the unique planted witness, rare quasi-collisions, and a
  membership oracle that inverts F_H with O(n) queries, so inversion with success 1 − 2n·e^{−c₂n/2},
  or one-bit prediction with error e^{−√n}, is a sufficient target for NP ⊄ P/poly.
- 2026-12-10: word programs in the image of the host map (`HOST-MAP.md` §3.3‴; refereed): rigidity
  off closed sublinear regions, word gadgets on tree balls and a killer gadget; MOD_q projects into
  Im F_H for every G that is not a p-group, and the word problem of A₅ projects, so Im F_H is
  NC¹-hard under projections and Im F_H ∉ ACC⁰ unless NC¹ ⊆ ACC⁰. Second refereeing of Proposition
  3.2‴C_q: proved.
- 2026-12-10: the inversion rung of `HOST-MAP.md` §3.3″ in Lean (`lean/InversionRung.lean`): an
  AC⁰[p] inverter of F_H computes MOD_q through the gauge on a ternary tree, given Proposition P at
  the constraint and a robust approximation bound.
- 2026-12-10: the word rung of `HOST-MAP.md` §3.3‴ in Lean (`lean/WordRung.lean`): word programs
  project into Im F_H given a ternary tree, rigidity off its region and killers, with the MOD_q
  projection and the AC⁰[p] and AC⁰ rungs.
- 2026-12-10: `HOST-MAP.md` §3.6, the erased bit b(Y_j) (refereed): error 1/2 − o(1) at AC⁰ and
  AC⁰[p] for every p, product tests, MAJ∘THR and THR∘MAJ, the NC¹-bit lemma and the NC¹ ceiling,
  rank across a cut, monomials, and the hosts H′ and H″ as design constraints. In Lean: the word
  gauge and the planted bits (`lean/WordGauge.lean`, `lean/PlantedRectangle.lean`), Lindsey's lemma
  (`lean/Lindsey.lean`), a wire triangle (`lean/WireTriangle.lean`) and a resolution bound for the
  erased-bit formula under expansion (`lean/BitResolution.lean`).
- 2026-12-11: designed hosts and the erased bit (`HOST-MAP.md` §1.12; refereed; repaired): on one
  designed family of A₅ hosts, the bit on unique completions is equivalent to NP ⊄ P/poly, and so
  are the existential bit, image and two-value lower bounds. The guarded-clause gadget, the reads,
  the repaired padding and the greedy self-reduction are in Lean (`lean/ClauseGadget.lean`,
  `lean/DesignedGadgets.lean`, `lean/SelfReduction.lean`). A reformulation, not a lower bound, and
  nothing on random hosts.
- 2026-12-11: `HOST-MAP.md` §3.6: the compilation lemma (refereed; `lean/Compilation.lean`), (J1)
  under its hypotheses (refereed; `lean/FreeFamily.lean`), with a failure at cyclomatic number 3,
  and in Lean the two-value and bit rungs (`lean/TwoWorlds.lean`, `lean/UniqueBit.lean`), parity
  witnesses (`lean/ParityWitness.lean`), the table bound (`lean/TableBound.lean`) and the AND-gate
  bound of Corollary 3.2′(vi) (`lean/AndFourier.lean`). (J1) excludes decoders that guess one
  letter and then apply an identity of F(V); it does not exclude A₅-specific words or circuits, and
  gives no advantage bound.
- 2026-12-11: `HOST-MAP.md` §1.13: bounded repair sets (refereed). W.h.p., for every finite
  group, every impossible word has at most K repairing vertices, with K independent of n. The
  patching, one-touch, entropy and pigeonhole steps and the majority over masked predictors are
  in Lean (`lean/RepairBound.lean`), with the bound as a hypothesis. It excludes a star of Θ(n)
  repairs around one impossible word; it does not exclude any circuit for the bit, and the Z₂
  twin has the same bound.
- 2026-12-11: `HOST-MAP.md` §3.7: balls, anchors, ports and letter tests (six notes, refereed). The
  anchor lemma (repaired) with bounded repair sets makes the good seeds of every letter connected,
  given Proposition P; every Hamming ball of radius δn has an exact non-uniform decoder and every
  fibre has at most K elements, so hardness of the bit must be non-local; given A–C, Im F_H ∈ P/poly
  iff the bits at the minority ports, or a fixed coset triple of (123), or one bit on four letters,
  have a common polynomial bound; votes of modular tests in one recoding need exp(Ω(n)) gates
  (classical in substance); AND directions beyond pairs of outputs give a linear bound, and the A₄
  control shows that a superpolynomial bound must use non-solvability. Deterministic cores in Lean
  (`lean/AnchorCube.lean`, `lean/BallDecoder.lean`, `lean/PortInversion.lean`,
  `lean/CosetReading.lean`, `lean/FourLetters.lean`, `lean/BeyondQuadratic.lean`). It excludes
  hardness confined to a ball and image hardness with uniformly polynomial port bits; it does not
  exclude Im F_H ∈ P/poly.
- 2026-12-11: `HOST-MAP.md` §3.8: planted cubes, direct products and normalised symbols (four notes,
  refereed). With the gauge of R2 planted on r separated tree balls (repaired: the planting fills
  the whole ball), polynomial-size AC⁰[2] circuits with a advice bits find all centre letters with
  probability ≤ (100/99)·2^a·p^r, p = 1/2 + o(1) (classical in substance); at a fixed seed the
  target is a MOD₃ of literals, so every per-seed or per-cube argument stops below AC⁰[3]; each cube
  is recognised in AC⁰ and decoded in linear AC⁰[3]; the gauge orbits are free with a unique
  representative; the normalised symbols cost (59/30)s reads with every other letter given and,
  cross-normalised on outer motifs, are equivalent to inversion. S₃ and A₄ pass every step.
  Deterministic cores in Lean (`lean/DirectProduct.lean`, `lean/PlantedReads.lean`,
  `lean/MaskCubes.lean`, `lean/OrbitPivots.lean`, `lean/CrossNormal.lean`). It excludes per-cube
  lower bounds and compressions that do not use non-solvability; it does not exclude a polynomial
  inverter for A₅.
- 2026-12-11: `HOST-MAP.md` §3.8: robust rigidity and random roots (two notes, refereed). Outside
  e^{−γn/2} of the seeds, every word with t ≤ αm violated equations is within 2t/3 of the witness,
  by an entropy gap on pair types (classical in substance, re-proving Proposition P on expanding
  hosts with a weaker constant); simultaneous puncturing keeps d ≤ 2t; drawing the roots at random,
  the direct product then bounds AC⁰[2] decoders that output words with o(n) violated equations, and
  a Hamming form needs no rigidity. Deterministic cores in Lean (`lean/RobustRigidity.lean`,
  `lean/RootSampling.lean`). It closes the transfer of the direct product; it does not separate A₅
  from S₃, A₄ or D₅.
- 2026-12-11: `HOST-MAP.md` §1.12: Theorem M2, one-sample magnification (refereed; classical in
  substance). A fixed sample of outputs, a search for a sample witness and a full verification give
  Gap circuits of size O(n·ℓ^c) + O(κm) under NP ⊆ P/poly, so ω(m), or (C_{G,A} + γ)m, suffices for
  κ-ary hosts with n = m^δ, with an exact form at high stretch. Z₂, Z₃ and S₃ meet these targets
  unconditionally, and the kernel class localises. Deterministic cores in Lean
  (`lean/OneSample.lean`). It is a sufficient target, not a lower bound.
- 2026-12-11: `HOST-MAP.md` §1.12: counting and calibration at high stretch (refereed; classical in
  substance). Distinct image languages give an unconditional linear bound (3 − 3/a)m against a
  calibrated verifier of 4m + o(m); counting localises, so it cannot close the gap. The two-chunk
  decoder makes exact membership linear for every G when κ = 2r < 2a. Deterministic cores in Lean
  (`lean/ChunkThreshold.lean`).
- 2026-12-11: `HOST-MAP.md` §1.12: controls for the coefficient target (refereed; classical in
  substance): the predict-and-compare class ((4 − 3/a)m, below the verifier), masked verification,
  and a derived-word control showing that the twin test is necessary, not sufficient. The target of
  M2 is unchanged.
- 2026-12-11: `HOST-MAP.md` §1.12: the controls in Lean (`lean/DerivedWord.lean`): derived words
  vanish on every solvable group of order 60, the A₅ probes separate uv from vu, masked
  verification holds at the gate level, and the comparator needs 2L − 1 gates.
- 2026-12-11: `HOST-MAP.md` §3.2⁗: AI_p(4) exactly (refereed): if Hom(G, K) = 0, no non-zero
  function of degree ≤ 4 vanishes on Im F_H, w.h.p. on random hosts, for A₅ at every p; the claw
  is handled by varying its centre. Correction: perfectness does not enter exact AI at degree 4.
  Local cores in Lean (`lean/DegreeFourLocal.lean`). Degree ≥ 5 is open.
- 2026-12-12: `HOST-MAP.md` §3.2‴D written up as a paper with full proofs,
  [`papers/quadratic-tests`](../../papers/quadratic-tests/main.pdf), refereed again; the constant at
  p = 2 improves to 7.3·10⁻³⁶.
- 2026-12-12: `HOST-MAP.md` §§1.12–1.13, 3.3″–3.3‴ and 3.6 written up as a paper with full proofs,
  [`papers/image-hardness`](../../papers/image-hardness/main.pdf), refereed again. It covers
  AC⁰[p] at every prime for A₅, NC¹-hardness under projections, the erased bit, and the
  equivalence on designed hosts. It also brings corrections: c₂ = 7.876·10⁻⁵, the two-world pair
  for the bit, and the padding of the designed hosts.
