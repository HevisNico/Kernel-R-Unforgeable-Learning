import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A balanced sensor on cycles

Equation (9) and the finite symmetries in Theorem 4 of *When can one network certify
a memory law for all networks?* (pp. 16–17). A bit represents a sign, with false
representing +1. The source of an edge can be either endpoint. The product identity
works for every permutation of the cycle indices, including a disjoint union of cycles.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset

abbrev State := Bool × Bool

/-- Sign associated with a bit. -/
def sgn (x : Bool) : ℝ := if x then -1 else 1

theorem sgn_xor (x y : Bool) : sgn (x ^^ y) = sgn x * sgn y := by
  cases x <;> cases y <;> simp [sgn]

theorem sgn_mul_self (x : Bool) : sgn x * sgn x = 1 := by
  cases x <;> simp [sgn]

/-- First letter D transports the first bit exactly. B contains a noisy source bit. -/
def report (x y : State) (z : Bool) : State :=
  (x.1 ^^ y.1, x.1 ^^ x.2 ^^ y.2 ^^ z)

theorem reverse_report : ∀ (x y : State) (z : Bool),
    report y x z = ((report x y z).1, (report x y z).1 ^^ (report x y z).2) := by
  decide

/-- Law of a fresh sign with mean η. -/
def noise (η : ℝ) (z : Bool) : ℝ := (1 + η * sgn z) / 2

theorem noise_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (z : Bool) :
    0 ≤ noise η z := by
  cases z <;> simp [noise, sgn] <;> linarith

theorem noise_sum (η : ℝ) : ∑ z, noise η z = 1 := by
  simp [noise, sgn]
  ring

theorem noise_mean (η : ℝ) : ∑ z, noise η z * sgn z = η := by
  simp [noise, sgn]
  ring

/-- The probability of a report conditional on both endpoints. -/
def channel (η : ℝ) (x y a : State) : ℝ :=
  if a.1 = (x.1 ^^ y.1) then noise η ((x.1 ^^ x.2 ^^ y.2) ^^ a.2) else 0

theorem channel_eq (η : ℝ) (x y a : State) :
    channel η x y a = ∑ z, if report x y z = a then noise η z else 0 := by
  obtain ⟨d, b⟩ := a
  unfold channel report
  simp only [Fintype.sum_bool, Prod.mk.injEq]
  generalize (x.1 ^^ x.2 ^^ y.2) = s
  generalize (x.1 ^^ y.1) = t
  cases s <;> cases t <;> cases b <;> cases d <;> simp

theorem channel_sum (η : ℝ) (x y : State) : ∑ a, channel η x y a = 1 := by
  simp_rw [channel_eq]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq, noise_sum]

theorem channel_pos_iff {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) (x y a : State) :
    0 < channel η x y a ↔ a.1 = (x.1 ^^ y.1) := by
  have hp (z : Bool) : 0 < noise η z := by
    cases z <;> simp [noise, sgn] <;> linarith
  unfold channel
  split
  · exact iff_of_true (hp _) (by assumption)
  · exact iff_of_false (lt_irrefl _) (by assumption)

private theorem sum_xor (η : ℝ) (g v b : Bool) :
    ∑ u : Bool, noise η (g ^^ u ^^ v ^^ b) = 1 := by
  cases g <;> cases v <;> cases b <;> simp [noise, sgn] <;> ring

private theorem sum_xor' (η : ℝ) (g u b : Bool) :
    ∑ v : Bool, noise η (g ^^ u ^^ v ^^ b) = 1 := by
  cases g <;> cases u <;> cases b <;> simp [noise, sgn] <;> ring

/-- Uniform averaging over either endpoint gives each output probability 1/4. -/
theorem balanced (η : ℝ) (x a : State) :
    (∑ y, channel η x y a) / 4 = 1 / 4 ∧
    (∑ y, channel η y x a) / 4 = 1 / 4 := by
  obtain ⟨g, u⟩ := x
  obtain ⟨d, b⟩ := a
  simp only [Fintype.sum_prod_type, channel, ← ite_sum_zero, sum_xor, sum_xor']
  cases g <;> cases d <;> simp

private theorem row_squares (η : ℝ) (x y : State) :
    ∑ a, channel η x y a ^ 2 / (1 / 4) = 2 * (1 + η ^ 2) := by
  simp only [Fintype.sum_prod_type, channel, Fintype.sum_bool]
  generalize (x.1 ^^ x.2 ^^ y.2) = s
  generalize (x.1 ^^ y.1) = t
  cases s <;> cases t <;> simp [noise, sgn] <;> ring

/-- The scale from p. 2, using the uniform marginal proved in `balanced`. -/
theorem kappa (η : ℝ) :
    (∑ x : State, ∑ y : State, ∑ a, channel η x y a ^ 2 / (1 / 4)) / 16 =
      2 * (1 + η ^ 2) := by
  simp_rw [row_squares]
  simp
  ring

/-- At zero bias, B is private fair randomness. -/
theorem channel_zero (x y a : State) :
    channel 0 x y a = if a.1 = (x.1 ^^ y.1) then 1 / 2 else 0 := by
  simp [channel, noise]

/-- Recover relative signs by multiplying D along a walk. -/
def relative (g : Bool) : List Bool → Bool
  | [] => false
  | h :: t => (g ^^ h) ^^ relative h t

theorem relative_eq (g : Bool) (t : List Bool) :
    relative g t = (g ^^ t.getLastD g) := by
  induction t generalizing g with
  | nil => simp [relative]
  | cons h t ih =>
    rw [relative, ih]
    rw [List.getLastD_cons]
    simp

/-- Reverse an edge if requested, then align B using the relative sign of its source. -/
def aligned (x y : State) (root rev z : Bool) : ℝ :=
  let src := if rev then y else x
  let dst := if rev then x else y
  sgn (report src dst z).2 * sgn (src.1 ^^ root)

private theorem aligned_eq (x y : State) (root rev z : Bool) :
    aligned x y root rev z = sgn root * (sgn x.2 * sgn y.2) * sgn z := by
  cases rev <;> simp only [aligned, Bool.false_eq_true, ite_false, ite_true, report, sgn_xor]
  · calc
      _ = (sgn x.1 * sgn x.1) * (sgn root * (sgn x.2 * sgn y.2) * sgn z) := by ring
      _ = _ := by rw [sgn_mul_self, one_mul]
  · calc
      _ = (sgn y.1 * sgn y.1) * (sgn root * (sgn x.2 * sgn y.2) * sgn z) := by ring
      _ = _ := by rw [sgn_mul_self, one_mul]

/-- Product of the independent noise signs around a cycle. -/
def parity {l : ℕ} (z : Fin l → Bool) : ℝ := ∏ i, sgn (z i)

/-- Theorem 4, p. 16. The auxiliary vertex bits cancel in pairs for any orientation. -/
theorem cycle_product {l : ℕ} (σ : Equiv.Perm (Fin l))
    (x : Fin l → State) (root : Bool) (rev z : Fin l → Bool) :
    ∏ i, aligned (x i) (x (σ i)) root (rev i) (z i) = sgn root ^ l * parity z := by
  have h : (∏ i, sgn (x i).2) * (∏ i, sgn (x i).2) = 1 := by
    rw [← prod_mul_distrib]
    simp [sgn_mul_self]
  simp_rw [aligned_eq, prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i ↦ sgn (x i).2), h, mul_one]
  simp [parity]

theorem odd_cycle {l : ℕ} (hl : Odd l) (σ : Equiv.Perm (Fin l))
    (x : Fin l → State) (root : Bool) (rev z : Fin l → Bool) :
    ∏ i, aligned (x i) (x (σ i)) root (rev i) (z i) = sgn root * parity z := by
  rw [cycle_product]
  cases root <;> simp [sgn, hl.neg_one_pow]

theorem even_cycle {l : ℕ} (hl : Even l) (σ : Equiv.Perm (Fin l))
    (x : Fin l → State) (root : Bool) (rev z : Fin l → Bool) :
    ∏ i, aligned (x i) (x (σ i)) root (rev i) (z i) = parity z := by
  rw [cycle_product]
  cases root <;> simp [sgn, hl.neg_one_pow]

end MemoryProbe.Parity
