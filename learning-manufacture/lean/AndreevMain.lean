module

public import AndreevControlBound
public import AndreevUniform
public import AndreevMachineComplete
public import AndreevTowerBound
public import AndreevSubstitution
public import AndreevRate
public import AndreevDecomposition
public import AndreevLevels
public import ArithWeilTranslate
public import AndreevTowerFamilies
public import Mathlib.NumberTheory.PrimesCongruentOne

/-! # Polynomial-time parsimonious reductions over prime fields

The quadratic character estimate follows from the quadratic level counts
in the arithmetic library of this project. The construction uses a larger
constant in the field threshold to accommodate the loss in that estimate.
The proof constructs the rotation decomposition and
uses a second moment to choose the variable cosets. A cubic substitution
reduces the auxiliary search to quadratic discrepancy, which also supplies
the control estimates and the forcing argument for the enlarged lists.

Theorems equal_complete and rate_complete give NP-completeness and
parsimonious counting completeness on finite-control binary stack machines.
Theorems equal_program and rate_program combine the exact witness
bijections with the cost and output bounds for the same two programs.
The least-prime theorem in AndreevTowerBound suffices for both and
for the polynomial-size projections at the end of this file.
-/

@[expose] public section
namespace Andreev

variable {a b e n v : ℕ}

theorem primes : PrimeSupply := by
  intro M hm
  obtain ⟨p, hp, _, h⟩ := Nat.exists_prime_gt_modEq_one M (show M ≠ 0 by omega)
  exact ⟨p, hp, (Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm⟩

/-- The two quadratic levels are controlled by the multiplicity argument
at a simple root in the splitting field. -/
theorem weil_bound (K : Type) [Field K] [Fintype K] (odd : ringChar K ≠ 2) : WeilBound K := by
  classical
  apply Weil.of_levels
  intro f a ha hu ht u hn
  let : Fintype f.SplittingField := Fintype.ofFinite _
  exact Arithmetic.Weil.level_count odd (le_refl f.natDegree) ha hu ht (Nat.sqrt_le' _) hn

theorem quadratic_bound (p : ℕ) [Fact p.Prime] (hm : p % 12 = 1) : QuadraticBound (ZMod p) :=
  WeilBound.quadratic hm (weil_bound _ (by rw [ZMod.ringChar_zmod_n]; omega))

open scoped _root_.Andreev.Cyclotomic in
theorem search
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p)) : OrbitSearch := by
  intro v D p _ hp power lo div size ζ hz c t
  obtain ⟨h, hd⟩ := power
  have three : 3 ∣ D := by
    have ne : h ≠ 0 := by intro e; simp [hd, e] at lo
    exact hd ▸ dvd_pow_self 3 ne
  let P := Cyclotomic.decomposition v hd
  have onto := Cyclotomic.onto v hd
  have large : modulus (v+1) D < Fintype.card (ZMod p) := by rw [ZMod.card]; exact size
  have dvd : D ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    exact dvd_trans (dvd_mul_left _ 4) div
  obtain ⟨r, hr⟩ := Roots.exists_roots t Tableau.covers three dvd large
  have twelve : 12 ∣ p - 1 := dvd_trans (Nat.mul_dvd_mul (dvd_refl 4) three) div
  have hm : p % 12 = 1 := ((Nat.modEq_iff_dvd' hp.out.one_lt.le).mpr twelve).symm
  have hl := hp.out.one_lt
  have hn : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → (n : ZMod p) ≠ 0 := by
    intro n h₁ h₂ e
    have := Nat.le_of_dvd h₁ ((ZMod.natCast_eq_zero_iff n p).mp e)
    omega
  have h₂ : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by decide)
  have h₃ : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by decide)
  obtain ⟨b, hb⟩ := r.auxiliary c Tableau.covers
    (r.fresh_quadratic c (bound p hm) h₂ h₃ (dvd_trans three dvd) large lo)
  have : ∀ i, FiniteDimensional Rank.Bit (Cyclotomic.Fields h i) :=
    Cyclotomic.finite_component
  rw [Sites.compute_eq]
  dsimp only
  rw [← hr, ← hb]
  exact b.controls P (Cyclotomic.stable v hd) Cyclotomic.component_degree Tableau.covers
    hz hd lo large (b.control_bound hz hd three P onto (bound p hm))

/-- Intermediate interface for the field construction. -/
def LocalConstruction : Prop :=
  ∀ {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [Fact p.Prime],
    Parameters (w+1) G.length d k p → Nonempty (LocalData G d (ZMod p))

theorem OrbitSearch.construct (find : OrbitSearch) : LocalConstruction := by
  intro w G d k p _ hp h
  have div : d ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    exact dvd_trans (dvd_mul_left _ 4) h.divides
  let m := Fintype.card (ZMod p) - 1
  let g := Generator.generator (Tableau.elems p) m
  have hg : IsPrimitiveRoot g m := (Generator.generator_spec Tableau.covers (dvd_refl m)).1
  have hm : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hz : IsPrimitiveRoot (g ^ (m / d)) d := hg.pow hm (Nat.div_mul_cancel div).symm
  have three : 3 ∣ d := by
    obtain ⟨m, hm⟩ := h.power
    have ne : m ≠ 0 := by
      intro he
      have := h.three
      simp [hm, he] at this
    exact hm ▸ dvd_pow_self 3 ne
  let c := Coord.ofGenerator (by decide : 0 < 2)
    (by rw [ZMod.card]; exact dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) d) h.divides) g hg
  let t := Coord.ofGenerator (by decide : 0 < 3) (dvd_trans three div) g hg
  have ok := find w d p h.power h.three h.divides h.large _ hz c t
  exact Sites.assemble ok hz h.power three h.enough

theorem LocalConstruction.realizations (build : LocalConstruction)
    {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [hp : Fact p.Prime]
    (params : Parameters (w+1) G.length d k p) : Nonempty (Realization G d (ZMod p)) := by
  obtain ⟨o⟩ := build G params
  obtain ⟨h₂, hm⟩ := field_tests (params.mod_twelve hp.out)
  exact ⟨o.realize h₂ hm⟩

open BitProgram in
/-- The actual matrix returned by the deterministic forward function.
No time bound on either search is needed for this statement. -/
theorem equal_computed (g : Circuit n v) :
    let z := Forward.reduce (Gates.encode g)
    ∃ hp : z.1.Prime, letI : Fact z.1.Prime := ⟨hp⟩
      z.1 % 12 = 1 ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧ (8*z.2.1)^2 < z.1 ∧
      z.2.1 ≤ 127*(v+1)^2 ∧ Forward.Correct g z.1 z.2.1 z.2.2 :=
  Forward.sound (search quadratic_bound) quadratic_bound g

open BitProgram in
/-- Fixed-rate counterpart for the matrix built by ordered padding. -/
theorem rate_computed (g : Circuit n v) (ha : 0 < a) (hab : a < b) :
    let z := Pad.reduce a b (Gates.encode g)
    z.1.Prime ∧ z.1 % 12 = 1 ∧ z.2.1 = a*z.1/b ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
      Nonempty ({x // g.Accept x} ≃ Forward.Accepted z.1 z.2.1 z.2.2) :=
  Pad.sound (search quadratic_bound) quadratic_bound g ha hab

open BitProgram in
/-- The equal-list reduction from fan-in-two circuits. The target includes
the precise list sizes and both inequalities on the dimension. -/
theorem equal_program : Parsimonious equalTarget Forward.reduce :=
  equal_of_estimate (search quadratic_bound) quadratic_bound Tower.linnik

open BitProgram in
/-- The parsimonious reduction for every fixed rational rate in (0,1).
Each fixed pair of parameters gives one program for all circuit sizes. -/
theorem rate_program (ha : 0 < a) (hab : a < b) :
    Parsimonious (rateTarget a b) (Pad.reduce a b) :=
  rate_of_estimate (search quadratic_bound) quadratic_bound Tower.linnik ha hab

open BitProgram in
/-- Uniform reduction from generated verifier circuits to equal lists,
including the verifier on arbitrary input and certificate tables. -/
theorem equal_uniform : UniformReduction equalTarget Verifier.equal Forward.reduce :=
  equal_program.uniform equal_allows Verifier.fast_equal

open BitProgram in
/-- Uniform reduction to a fixed rate with unrestricted lists. -/
theorem rate_uniform (ha : 0 < a) (hab : a < b) :
    UniformReduction (rateTarget a b) (Verifier.rate a b) (Pad.reduce a b) :=
  (rate_program ha hab).uniform (rate_allows a b) (Verifier.fast_rate a b)

open BitProgram in
/-- Theorem 1 on binary strings. Every source checker has one polynomial-time
transducer and a bijection from its certificates to the graph polynomials. -/
theorem equal_complete : Machine.Complete equalTarget Verifier.equal :=
  Machine.complete equal_program equal_allows Verifier.fast_equal

open BitProgram in
/-- Theorem 2 for each fixed rational rate strictly between zero and one. -/
theorem rate_complete (ha : 0 < a) (hab : a < b) :
    Machine.Complete (rateTarget a b) (Verifier.rate a b) :=
  Machine.complete (rate_program ha hab) (rate_allows a b) (Verifier.fast_rate a b)

open BitProgram Machine in
theorem equal_np_complete : NPComplete (Decision Verifier.equal) :=
  equal_complete.decision

open BitProgram Machine in
theorem equal_sharpP_complete : SharpPComplete (Counting Verifier.equal) :=
  equal_complete.counting

open BitProgram Machine in
theorem rate_np_complete (ha : 0 < a) (hab : a < b) :
    NPComplete (Decision (Verifier.rate a b)) :=
  (rate_complete ha hab).decision

open BitProgram Machine in
theorem rate_sharpP_complete (ha : 0 < a) (hab : a < b) :
    SharpPComplete (Counting (Verifier.rate a b)) :=
  (rate_complete ha hab).counting

/-- Boolean-matrix version of the finite part of Theorem 1. -/
theorem equal_lists (circuit : Circuit n v) :
    ∃ (p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Matrix p, p % 12 = 1 ∧ Uniform p (marked Y) ∧ 1 ≤ t ∧ t ≤ p ∧
        (8 * t) ^ 2 < p ∧ t ≤ 127 * (v + 1) ^ 2 ∧
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) ∧
        (Nonempty (Witness t (marked Y)) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness t (marked Y)) = Nat.card {x // circuit.Accept x} ∧
        Nat.card {w : Words t p // verify Y w = true} = Nat.card {x // circuit.Accept x} ∧
        Nat.card (Tableau.Accepting t Y) = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness t (marked Y)) := by
  have data : LocalConstruction := OrbitSearch.construct (search quadratic_bound)
  have reduce : TripleReduction :=
    triple_reduction_of_realization quadratic_bound (LocalConstruction.realizations data)
  obtain ⟨p, t, hp, A, hm, hy, lo, hi, slack, dimBound, fieldBound, iffSat, count, bij⟩ :=
    equal_lists_of_triples primes reduce circuit
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, t, hp, matrixOf A, hm, ?_⟩
  rw [marked_matrixOf]
  exact ⟨hy, lo, hi, slack, dimBound, fieldBound, iffSat, count,
    (certificate_count lo A).trans count, (Tableau.count_rows lo A).trans count, bij⟩

/-- Boolean-matrix version of the finite part of Theorem 2. -/
theorem rational_rate (ha : 0 < a) (hab : a < b)
    (circuit : Circuit n v) :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Matrix p,
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + b + 1) ^ 3) ^ 2) ^ L) ∧
        1 ≤ a * p / b ∧ a * p / b ≤ p ∧
        (Nonempty (Witness (a * p / b) (marked Y)) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness (a * p / b) (marked Y)) = Nat.card {x // circuit.Accept x} ∧
        Nat.card {w : Words (a * p / b) p // verify Y w = true} = Nat.card {x // circuit.Accept x} ∧
        Nat.card (Tableau.Accepting (a * p / b) Y) = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness (a * p / b) (marked Y)) := by
  have data : LocalConstruction := OrbitSearch.construct (search quadratic_bound)
  obtain ⟨p, hp, A, size, lo, hi, iffSat, count, bij⟩ :=
    fixed_rate ha hab primes quadratic_bound (LocalConstruction.realizations data) circuit
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, matrixOf A, size, lo, hi, ?_⟩
  rw [marked_matrixOf]
  exact ⟨iffSat, count, (certificate_count lo A).trans count, (Tableau.count_rows lo A).trans count, bij⟩

/-- A single matrix of literals works for all external inputs. Each
specialization has equal list sizes and preserves the witness count. -/
theorem equal_projection (circuit : Circuit (e+n) v) :
    ∃ (p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Projection e p, p % 12 = 1 ∧ (∀ x, Uniform p (marked (Y.eval x))) ∧
        1 ≤ t ∧ t ≤ p ∧ (8 * t) ^ 2 < p ∧ t ≤ 127 * (v + 1) ^ 2 ∧
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) ∧
        Pins.Realizes circuit t Y := by
  obtain ⟨d, t, p, hp, params, dimBound, fieldBound⟩ := equal_parameters
    (v := v) (m := (Pins.full circuit).length) primes (by have := Pins.length circuit; omega)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by have := params.three; omega⟩
  have build : LocalConstruction := OrbitSearch.construct (search quadratic_bound)
  obtain ⟨o⟩ := build (Pins.full circuit) params
  have hm := params.mod_twelve hp
  obtain ⟨Y, unif, ok⟩ := Pins.equal circuit o params (quadratic_bound p hm)
  exact ⟨p, t, hp, Y, hm, unif, params.valid.1, params.valid.2,
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) params.upper, dimBound, fieldBound, ok⟩

/-- At a prescribed rational rate the padding positions are independent
of the external input, so the very same projection property holds. -/
theorem rate_projection (ha : 0 < a) (hab : a < b) (circuit : Circuit (e+n) v) :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Projection e p, p % 12 = 1 ∧ 1 ≤ a*p/b ∧ a*p/b ≤ p ∧
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + b + 1) ^ 3) ^ 2) ^ L) ∧
        Pins.Realizes circuit (a*p/b) Y := by
  obtain ⟨d, p, hp, hd, _, params, size⟩ := parameters_for
    (v := v) (m := (Pins.full circuit).length) primes (by have := Pins.length circuit; omega) b
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by have := params.three; omega⟩
  have build : LocalConstruction := OrbitSearch.construct (search quadratic_bound)
  obtain ⟨o⟩ := build (Pins.full circuit) params
  have hm := params.mod_twelve hp
  obtain ⟨Y, ok⟩ := Pins.rate circuit o params (quadratic_bound p hm) ha hab hd
  have lo := floor_large params.positive ha hab hd params.large
  have hi := floor_room ha hab hd p
  exact ⟨p, hp, Y, hm, params.valid.1.trans lo, (Nat.le_add_right _ _).trans hi, size, ok⟩

namespace Families

variable {c L : ℕ}

/-- Only residue one modulo 12 times a power of three is needed. -/
theorem equal_on_tower (bound : Tower.Estimate c L) : Reduction Instance.equalLists := by
  refine Tower.equal ?_ quadratic_bound bound
  intro w d k p _ _ F h
  exact OrbitSearch.construct (search quadratic_bound) F h

theorem rate_on_tower (bound : Tower.Estimate c L) (ha : 0 < a) (hab : a < b) :
    Reduction (Instance.rate a b) := by
  refine Tower.rate ?_ quadratic_bound bound ha hab
  intro w d k p _ _ F h
  exact OrbitSearch.construct (search quadratic_bound) F h

/-- Apply `Reduction.counting` or `Reduction.decision` for the two characterizations. -/
theorem equal_reduction (bound : PrimeBound c L) : Reduction Instance.equalLists :=
  equal_on_tower (Tower.of_general bound)

theorem rate_reduction (bound : PrimeBound c L) (ha : 0 < a) (hab : a < b) :
    Reduction (Instance.rate a b) :=
  rate_on_tower (Tower.of_general bound) ha hab

/-- Polynomial-size projections, with no arithmetic hypotheses. -/
theorem equal : Reduction Instance.equalLists := by
  obtain ⟨_,_,bound⟩ := Tower.linnik
  exact equal_on_tower bound

theorem rate (ha : 0 < a) (hab : a < b) : Reduction (Instance.rate a b) := by
  obtain ⟨_,_,bound⟩ := Tower.linnik
  exact rate_on_tower bound ha hab

end Families
end Andreev
