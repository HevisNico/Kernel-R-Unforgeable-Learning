module

public import ExposureScale

/-! The optimal candidate-first length. The two thresholds are uniform in
the numbers of unread and read bits. No arithmetic estimate enters this result. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

abbrev Word (n : ℕ) := Bits (Fin n)

def attainable (ε : ℝ) (n k : ℕ) : Set ℕ :=
  {r | ∃ f : Word n → Word r, Secure (n-k) f ε}

def optimal (ε : ℝ) (n k : ℕ) : ℕ := sSup (attainable ε n k)

variable {ε : ℝ} {k d r h C : ℕ}

theorem thresholds (he : 0 < ε) (he' : ε < 1) :
    ∃ h C : ℕ, 0 < h ∧ 32 < 2^C * ε^2 ∧
      2 / (2:ℝ)^h + 2*2^h / 2^C < 1-ε := by
  let δ := (1-ε)/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2/δ) (show (1:ℝ) < 2 by norm_num)
  let h := j+1
  have hh : 2 / (2:ℝ)^h < δ := by
    rw [div_lt_iff₀ (by positivity),mul_comm δ]
    exact (div_lt_iff₀ hd).mp (hj.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ h)))
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (max (32/ε^2) (2*2^h/δ)) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hc
  refine ⟨h,c,by omega,(div_lt_iff₀ (by positivity)).mp hu,?_⟩
  have hv' : 2*2^h / (2:ℝ)^c < δ := by
    rw [div_lt_iff₀ (by positivity),mul_comm δ]
    exact (div_lt_iff₀ hd).mp hv
  exact (add_lt_add hh hv').trans_eq (by unfold δ; ring)

theorem attainable_of_loss (he : 0 < ε) (he' : ε ≤ 1) (hk : 2 ≤ k)
    (hc : 32 < 2^C * ε^2) (hr : r+loss k+C ≤ k) :
    r ∈ attainable ε (k+d) k := by
  have hs := sufficient hk hc hr
  have hc' : Fintype.card (Word r) = 2^r := by simp [Word,Bits]
  obtain ⟨f,hf⟩ := existence (I := Fin (k+d)) (Y := Word r) (Fintype.card_fin (k+d))
    he he' (by rwa [hc',Nat.cast_pow,Nat.cast_ofNat])
  exact ⟨f,by simpa using hf⟩

theorem upper_length (hh : 0 < h) (hd : h ≤ d) (hk : 2 ≤ k)
    (hl : 2*h ≤ Nat.log 2 k) (hc : 2 / (2:ℝ)^h + 2*2^h / 2^C < 1-ε)
    (hr : r ∈ attainable ε (k+d) k) : r + loss k < k+C := by
  obtain ⟨f,hf⟩ := hr
  rw [Nat.add_sub_cancel_left] at hf
  obtain ⟨a,ha,ha'⟩ := column_parameters hk hl
  have hs := converse hf (Fintype.card_fin (k+d)) hd ha hh
  rw [show Fintype.card (Word r) = 2^r by simp [Word,Bits]] at hs
  by_contra! hbad
  linarith [budget_small (h := h) ha' hbad]

/-- Theorem 13. With k unread and d read positions the maximum is attained
and differs from k minus the double logarithm by at most a constant depending
only on the error. Both k and d have independent lower thresholds. -/
theorem optimal_output_length (he : 0 < ε) (he' : ε < 1) :
    ∃ C K H : ℕ, ∀ k ≥ K, ∀ d ≥ H,
      optimal ε (k+d) k ∈ attainable ε (k+d) k ∧
      k ≤ optimal ε (k+d) k + loss k + C ∧
      optimal ε (k+d) k + loss k ≤ k+C := by
  obtain ⟨h,c,hh,hc,hb⟩ := thresholds he he'
  refine ⟨c,2+2*c+2^(2*h),h,fun k hk d hd => ?_⟩
  have hsize : 2+2*c ≤ k := (Nat.le_add_right _ _).trans hk
  have hl := loss_small (k := k) (by omega)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(2*h) ≤ k by omega)
  have hu : ∀ r ∈ attainable ε (k+d) k, r + loss k < k+c :=
    fun _ => upper_length hh hd (by omega) ht hb
  have ha : k-loss k-c ∈ attainable ε (k+d) k :=
    attainable_of_loss he he'.le (by omega) hc (by omega)
  have bound : BddAbove (attainable ε (k+d) k) :=
    ⟨k+c,fun r hr => (Nat.le_add_right r (loss k)).trans (hu r hr).le⟩
  have hm : optimal ε (k+d) k ∈ attainable ε (k+d) k := Nat.sSup_mem ⟨_,ha⟩ bound
  have : k-loss k-c ≤ optimal ε (k+d) k := le_csSup bound ha
  exact ⟨hm,by omega,(hu _ hm).le⟩

end Exposure
