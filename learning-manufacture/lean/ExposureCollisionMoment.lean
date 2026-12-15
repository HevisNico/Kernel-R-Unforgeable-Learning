module

public import ExposureCollisions

/-! Ordered collision moments and their transferred tail probabilities.
All tuples with too many vertices vanish before the estimates are applied. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J X : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]
  [Fintype X] [Nonempty X] {m t : ℕ} {a : ℝ}

def collision (z : J → V) := ∑ e, edge e z

def graphCost (m : ℕ) := (m:ℝ)^(2*m+1)*2^m

theorem independent_collision (hm : 0 < m) (hq : Fintype.card V ≤ Fintype.card J) :
    (𝔼 z : J → V, collision z ^ m) ≤ graphCost m *
      ((Fintype.card J:ℝ) / Real.sqrt (Fintype.card V))^m := by
  let v := fun p : Fin m → Edge J => (vertices univ p).card
  have hn (p : Fin m → Edge J) (_ : p ∈ univ) (h : productMean V p ≠ 0) :
      v p ∈ Icc 1 m := by
    have hu : v p ≤ m := le_of_not_gt (fun he => h (many_vertices
      (by rw [card_univ,Fintype.card_fin]; exact he)))
    have hh := card_le_card (endpoints (p := p) ⟨0,hm⟩ (mem_univ _))
    rw [ends_card] at hh
    exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hh,hu⟩
  have he : (𝔼 z : J → V, collision z ^ m) = ∑ p : Fin m → Edge J, productMean V p := by
    simp only [collision,Fintype.sum_pow,productMean,sum_avg]
  rw [he,← sum_filter_of_ne hn,← sum_fiberwise_eq_sum_filter]
  refine (sum_le_sum (fun j hj => slice_bound (mem_Icc.mp hj).2 hq)).trans ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,graphCost,pow_succ]
  exact le_of_eq (by ring)

variable [Module F V]

theorem collision_moment {T : X → J → V} (h : Sparse T (4*t) a) (ha : 0 ≤ a)
    (ht : 0 < t) (hq : Fintype.card V ≤ Fintype.card J) :
    (𝔼 x, collision (T x) ^ (2*t)) ≤ graphCost (2*t) *
      ((Fintype.card J:ℝ)/Real.sqrt (Fintype.card V))^(2*t) + (Fintype.card J:ℝ)^(4*t)*a := by
  have hb : (Fintype.card (Edge J):ℝ) ≤ (Fintype.card J:ℝ)^2 := by
    have he := Fintype.card_le_of_injective (fun e : Edge J => e.val) Subtype.val_injective
    rw [Fintype.card_prod,← sq] at he
    exact_mod_cast he
  refine (moment_compare edge (fun i => collision_mixture i.val.1 i.val.2)
    (T := T) (n := 2*t) (by rwa [show 2*t*2 = 4*t by omega]) ha).trans ?_
  refine add_le_add (independent_collision (by omega) hq) (mul_le_mul_of_nonneg_right ?_ ha)
  exact (pow_le_pow_left₀ (by positivity) hb _).trans_eq (by rw [← pow_mul]; ring_nf)

omit [Nonempty X] in
theorem power_tail (g : X → ℝ) (t : ℕ) {b : ℝ} (hb : 0 < b) :
    prob (fun x => b < |g x|) ≤ (𝔼 x, g x ^ (2*t)) / b^(2*t) := by
  rw [le_div_iff₀ (by positivity),prob,expect_mul]
  apply expect_le_expect
  intro x _
  unfold ind
  split
  next h =>
    rw [one_mul]
    exact (pow_le_pow_left₀ hb.le h.le _).trans_eq ((even_two_mul _).pow_abs _)
  rw [zero_mul]; exact (even_two_mul _).pow_nonneg _

theorem collision_tail [Nonempty J] {T : X → J → V} (h : Sparse T (4*t) a)
    (ha : 0 ≤ a) (ht : 0 < t) (hq : Fintype.card V ≤ Fintype.card J) :
    prob (fun x => (Fintype.card J:ℝ) < |collision (T x)|) ≤
      graphCost (2*t)/(Fintype.card V:ℝ)^t + (Fintype.card J:ℝ)^(2*t)*a := by
  refine (power_tail (fun x => collision (T x)) t (by positivity)).trans
    ((div_le_div_of_nonneg_right (collision_moment h ha ht hq) (by positivity)).trans ?_)
  rw [div_pow,pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity),
    show 4*t = 2*t+2*t by omega,pow_add]
  field_simp
  exact le_of_eq (by ring)

end Exposure
