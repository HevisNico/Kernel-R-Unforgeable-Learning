module

public import BallSize

/-! A collision exposes two slots in a ball independent of their row. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped Classical BigOperators
open Function
variable {n m R : ℕ}

def crash (H : Host n m) (j : Fin m) (R : ℕ) (K : ℝ)
    (z : Fin m × Fin 5 × Fin 5) :=
  let B := ball H j {z.1} (R+1)
  z.1 ≠ j ∧ z.2.1 ≠ z.2.2 ∧ (B.card:ℝ) ≤ K ∧ H z.1 z.2.1 ∈ B ∧ H z.1 z.2.2 ∈ B

theorem crash_bound (hn : 5 ≤ n) (j : Fin m) (R : ℕ) (K : ℝ)
    (z : Fin m × Fin 5 × Fin 5) :
    (𝔼 H : Host n m, flag (crash H j R K z)) ≤ K^2 * (2/(n:ℝ)^2) := by
  let : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  obtain ⟨k,a,b⟩ := z
  rw [refresh hn k,← Fintype.expect_const (ι := Host n m) (K^2 * (2/(n:ℝ)^2))]
  refine Finset.expect_le_expect fun H _ => ?_
  by_cases ne : k = j
  · simp [crash,ne,flag]; positivity
  simp only [crash,unchanged H ne,update_self]
  by_cases eq : a = b
  · simp [eq,flag]; positivity
  by_cases low : ((ball H j {k} (R+1)).card:ℝ) ≤ K
  · simp [ne,eq,low]
    exact (touch_two hn eq _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) low _) (by positivity))
  simp [low,flag]; positivity

theorem clean_risk (hn : 5 ≤ n) (j : Fin (2*n)) (R : ℕ) {K : ℝ} (pos : 0 < K) :
    (𝔼 H : Host n (2*n), flag (¬ Clean H j R)) ≤
      5 * 64^(R+1) / K + 100*K^2/n := by
  let E := fun H : Host n (2*n) => ∃ z, crash H j R K z
  have p := union_bound E (fun H z => crash H j R K z)
    (fun _ h => h) _ (crash_bound hn j R K)
  refine le_trans (b := 𝔼 H : Host n (2*n), (((ball H j ∅ (R+1)).card:ℝ)/K + flag (E H)))
    (Finset.expect_le_expect ?_) ?_
  · intro H _
    have nn := flag_nonneg (E H)
    by_cases h : Clean H j R
    · rw [show flag (¬ Clean H j R) = 0 by simp [flag,h]]
      positivity
    rw [show flag (¬ Clean H j R) = 1 by simp [flag,h]]
    by_cases large : K ≤ (ball H j ∅ (R+1)).card
    · exact (one_le_div pos |>.mpr large).trans (le_add_of_nonneg_right nn)
    unfold Clean at h
    push Not at h
    obtain ⟨k,ne,a,b,ha,hb,d⟩ := h
    have pe : E H := by
      refine ⟨(k,a,b),ne,d,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.extend (by rfl) (by omega)⟩⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card (deletion H j k (R+1))) ((lt_of_not_ge large).le)
    rw [show flag (E H) = 1 by simp [flag,pe]]
    exact le_add_of_nonneg_left (by positivity)
  simp only [Finset.expect_add_distrib,div_eq_mul_inv,← Finset.expect_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (ball_bound hn j _) (by positivity)) (p.trans_eq ?_)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  push_cast
  field_simp
  ring

end GrowingDegree.TriSum
