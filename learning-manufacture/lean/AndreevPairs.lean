module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring

/-! # The two square tests and normalized factorizations, Section 4

The degree parameter is positive in both constructions, so the natural
degree convention also admits the zero polynomial. -/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial

variable {K : Type} [Field K] {P f : K[X]} {t : ℕ}

abbrev Rows (K : Type) := K → Finset K

def Meets (Y : Rows K) (f : K[X]) : Prop := ∀ x, f.eval x ∈ Y x

abbrev Witness (t : ℕ) (Y : Rows K) := {f : K[X] // f.natDegree < t ∧ Meets Y f}

def Sq {R : Type} [Monoid R] (y : R) : Prop := ∃ a : R, y = a ^ 2

def Both (c y : K) : Prop := Sq y ∧ Sq (y + c)

structure Pair (P : K[X]) where
  u : K[X]
  v : K[X]
  prod : u * v = P
  left : u.eval 0 = 1
  right : v.eval 0 = 1

namespace Pair

def swap (q : Pair P) : Pair P := ⟨q.v, q.u, (mul_comm _ _).trans q.prod, q.right, q.left⟩

def halfDiff (q : Pair P) : K[X] := C (2 : K)⁻¹ * (q.u - q.v)
def halfSum (q : Pair P) : K[X] := C (2 : K)⁻¹ * (q.u + q.v)
def graph (q : Pair P) : K[X] := q.halfDiff ^ 2

theorem swap_graph (q : Pair P) : q.swap.graph = q.graph := by
  simp only [graph, halfDiff, swap]
  ring

theorem anchor (q : Pair P) : q.graph.eval 0 = 0 := by
  simp [graph, halfDiff, q.left, q.right]

theorem sum_anchor (h₂ : (2 : K) ≠ 0) (q : Pair P) : q.halfSum.eval 0 = 1 := by
  simp [halfSum, q.left, q.right, one_add_one_eq_two, inv_mul_cancel₀ h₂]

private theorem cancel (h₂ : (2 : K) ≠ 0) : C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
  simpa only [map_mul, map_one, map_ofNat] using congrArg (C : K →+* K[X]) (inv_mul_cancel₀ h₂)

theorem recover (h₂ : (2 : K) ≠ 0) (q : Pair P) :
    q.halfSum + q.halfDiff = q.u ∧ q.halfSum - q.halfDiff = q.v := by
  unfold halfSum halfDiff
  constructor
  · calc
      _ = C (2 : K)⁻¹ * 2 * q.u := by ring
      _ = _ := by rw [cancel h₂, one_mul]
  · calc
      _ = C (2 : K)⁻¹ * 2 * q.v := by ring
      _ = _ := by rw [cancel h₂, one_mul]

theorem second (h₂ : (2 : K) ≠ 0) (q : Pair P) : q.graph + P = q.halfSum ^ 2 := by
  calc
    _ = q.halfDiff ^ 2 + (q.halfSum + q.halfDiff) * (q.halfSum - q.halfDiff) := by
      rw [(q.recover h₂).1, (q.recover h₂).2, q.prod]
      rfl
    _ = _ := by ring

theorem tests (h₂ : (2 : K) ≠ 0) (q : Pair P) (x : K) :
    Both (P.eval x) (q.graph.eval x) := by
  refine ⟨⟨q.halfDiff.eval x, eval_pow _⟩, q.halfSum.eval x, ?_⟩
  rw [← eval_add, q.second h₂, eval_pow]

theorem small (q : Pair P) (hd : 2 * P.natDegree < t) : q.graph.natDegree < t := by
  have hu : q.u ≠ 0 := fun h => by simpa [h] using q.left
  have hv : q.v ≠ 0 := fun h => by simpa [h] using q.right
  have e := natDegree_mul hu hv
  rw [q.prod] at e
  have le := (natDegree_C_mul_le (2 : K)⁻¹ (q.u - q.v)).trans (natDegree_sub_le _ _)
  rw [graph, natDegree_pow, halfDiff]
  omega

/-- Two anchored square roots produce the required normalized factors.
The sign of the second root is fixed at zero. -/
theorem exists_graph (h₂ : (2 : K) ≠ 0) (hp : P.eval 0 = 1)
    (hf : f.eval 0 = 0) (ha : Sq f) (hc : Sq (f + P)) :
    ∃ q : Pair P, q.graph = f := by
  obtain ⟨a, ha⟩ := ha
  have ha0 : a.eval 0 = 0 := by
    rw [ha, eval_pow] at hf
    exact sq_eq_zero_iff.mp hf
  obtain ⟨c, hc⟩ := hc
  have hc0 : c.eval 0 ^ 2 = (1 : K) ^ 2 := by
    rw [← eval_pow, ← hc, eval_add, hf, hp, zero_add, one_pow]
  have normalized : ∃ b : K[X], f + P = b ^ 2 ∧ b.eval 0 = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc0 with e | e
    · exact ⟨c, hc, e⟩
    · exact ⟨-c, by rw [neg_sq, hc], by rw [eval_neg, e, neg_neg]⟩
  obtain ⟨b, hb, hb0⟩ := normalized
  have mul : (b + a) * (b - a) = P := by
    rw [← sq_sub_sq, ← hb, ← ha, add_comm f, add_sub_cancel_right]
  let q : Pair P := ⟨b + a, b - a, mul, by simp [hb0, ha0], by simp [hb0, ha0]⟩
  have e : q.halfDiff = a := by
    change C (2 : K)⁻¹ * (b + a - (b - a)) = a
    calc
      _ = C (2 : K)⁻¹ * 2 * a := by ring
      _ = _ := by rw [cancel h₂, one_mul]
  exact ⟨q, by rw [graph, e, ← ha]⟩

private theorem ext_pair (q r : Pair P) (hu : q.u = r.u) (hv : q.v = r.v) : q = r := by
  cases q
  cases r
  congr

/-- The only ambiguity is the order of the factors, also when the first
square is zero. -/
theorem graph_eq_iff (h₂ : (2 : K) ≠ 0) (q r : Pair P) :
    q.graph = r.graph ↔ q = r ∨ q = r.swap := by
  refine ⟨fun h => ?_, fun h => h.elim (fun e => by rw [e]) (fun e => by rw [e, swap_graph])⟩
  have hs : q.halfSum = r.halfSum := by
    have e : q.halfSum ^ 2 = r.halfSum ^ 2 := by rw [← q.second h₂, ← r.second h₂, h]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with eq | neg
    · exact eq
    · have h0 := congrArg (eval (0 : K)) neg
      rw [q.sum_anchor h₂, eval_neg, r.sum_anchor h₂] at h0
      exact False.elim (h₂ (by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp h0]))
  obtain ⟨qu, qv⟩ := q.recover h₂
  obtain ⟨ru, rv⟩ := r.recover h₂
  rcases eq_or_eq_neg_of_sq_eq_sq q.halfDiff r.halfDiff h with eq | neg
  · left
    exact ext_pair q r (by rw [← qu, ← ru, hs, eq]) (by rw [← qv, ← rv, hs, eq])
  · right
    apply ext_pair
    · change q.u = r.v
      rw [← qu, ← rv, hs, neg, sub_eq_add_neg]
    · change q.v = r.u
      rw [← qv, ← ru, hs, neg, sub_neg_eq_add]

end Pair
end Andreev
