module

public import M2Bias

/-! One fixed linear-length list of products meets the entire rank window. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {n k : ℕ} {E : Encoder n}

theorem fix_series [NeZero n] (codeE : Code E) (small : slack^k ≤ 1/3) :
    ∃ p : Fin (k*n) → Pick n, Good (series E p) := by
  let s := admissible n 3 (Binary.scale n)
  have length : n ≤ Fintype.card Trit ^ Binary.scale n := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_left Fintype.one_lt_card _)
  have hp : 2 ≤ Fintype.card Trit := Fintype.one_lt_card
  obtain ⟨l,w⟩ := make_window (L := Binary.scale n) hp (by decide : 0 < 3) (Nat.succ_pos _) length
    (by omega : n ≤ 3*n)
  have bad (j : ℕ) (hj : j ∈ s) :
      prob (fun p : Fin (k*n) → Pick n => ¬ Strong (series E p) j) ≤
        failureRate n (Fintype.card Trit) j (trials (l j)) := by
    have count := restriction_count (I := Fin n) (F := Trit) (k := j)
      (by rw [Fintype.card_fin]; exact w.upper j hj)
    rw [Fintype.card_fin] at count
    have tiny : ((3:ℝ)^n)⁻¹ ≤ ((Fintype.card Trit:ℝ)^(4*j*trials (l j)))⁻¹ := by
      rw [show Fintype.card Trit = 3 from ZMod.card 3,Nat.cast_ofNat]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by have := w.seed j hj; omega))
    exact (strong_failure faithful (series_bias codeE small) (by positivity)
      (w.columns j hj) tiny).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity))
  have cover' (p : Fin (k*n) → Pick n) (h : ¬ Good (series E p)) :
      ∃ j : ↥s, ¬ Strong (series E p) j.val := by
    unfold Good at h
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    exact ⟨⟨j,hj⟩,h⟩
  have t := Sampling.union_bound _ (fun j : ↥s => fun p => ¬ Strong (series E p) j.val) cover'
  have u := window_sum hp w
  rw [← Finset.sum_attach s] at u
  have v := ((t.trans (Finset.sum_le_sum fun j _ => bad j.val j.property)).trans u).trans_lt
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast Fintype.one_lt_card (α := Trit))
      w.positive.ne'))
  by_contra! h
  rw [Sampling.indicator] at v
  simp [h] at v

end ProbeBounds.Time.Deletion
