import MemoryProbeParityChain
import MemoryProbeParityLaw

/-! # Expected log score after a fixed bridge cut

For each retained word and pin record, the prediction can be an arbitrary positive
distribution on the four states. The proof sums the logarithmic inequality against
the posterior. It then integrates the pin count in the block of the scored vertex.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset Real

/-- A strictly positive prediction, to keep all log scores finite. -/
structure Prediction where
  q : State → ℝ
  pos : ∀ a, 0 < q a
  total : ∑ a, q a = 1

/-- Conditional mean log score relative to the uniform four-state prior, in bits. -/
def gain (posterior : State → ℝ) (r : Prediction) : ℝ :=
  (∑ a, posterior a * log (4 * r.q a)) / log 2

private theorem score_point {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hc : 0 < C)
    (hb : 4 * p ≤ C) :
    p * log (4 * q) ≤ p * log C + (q - p) := by
  have ht := log_le_sub_one_of_pos (show 0 < 4 * q / C by positivity)
  rw [log_div (by positivity) hc.ne'] at ht
  have hl : p * (4 * q / C) ≤ q := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hb hq.le]
  linarith [mul_le_mul_of_nonneg_left ht hp]

/-- A posterior with largest atom at most 2^b/4 allows at most b bits for
any prediction. -/
theorem gain_le {p : State → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (b : ℕ) (hb : ∀ a, 4 * p a ≤ 2 ^ b) (r : Prediction) :
    gain p r ≤ b := by
  rw [gain, div_le_iff₀ (log_pos one_lt_two)]
  refine (sum_le_sum (s := univ) (fun a _ ↦
    score_point (hp a) (r.pos a) (by positivity) (hb a))).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hs, r.total, sub_self, add_zero,
    one_mul, log_pow]

namespace Observation

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {o : Observation V E} {η : ℝ} {v : V}

/-- Positivity of the total suffices because every channel and pin factor is
nonnegative. -/
theorem posterior_gain_le (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η)
    (b : ℕ) (hb : ∀ a, 4 * o.posterior η v a ≤ 2 ^ b) (r : Prediction) :
    gain (o.posterior η v) r ≤ b := by
  refine gain_le (fun a ↦ div_nonneg (o.mass_nonneg h₀ h₁ v a) ht.le) ?_ b hb r
  simp only [div_eq_mul_inv, ← sum_mul, sum_mass, mul_inv_cancel₀ ht.ne']

theorem gain_le_two (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η)
    (v : V) (r : Prediction) : gain (o.posterior η v) r ≤ 2 := by
  have hm (a : State) : o.mass η v a ≤ o.total η := by
    rw [← o.sum_mass η v]
    exact single_le_sum (fun i _ ↦ o.mass_nonneg h₀ h₁ v i) (mem_univ a)
  have he (a) : 4 * o.posterior η v a ≤ 2 ^ (2 : ℕ) := by
    have hp : o.posterior η v a ≤ 1 := (div_le_one ht).mpr (hm a)
    linarith
  simpa using posterior_gain_le h₀ h₁ ht 2 he r

theorem gain_unpinned {inside : V → Bool} (h : o.Unpinned inside v)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η) (r : Prediction) :
    gain (o.posterior η v) r ≤ 1 := by
  have he (a) : 4 * o.posterior η v a ≤ 2 ^ (1 : ℕ) := by
    linarith [posterior_le_half h h₀ h₁ ht a]
  simpa using posterior_gain_le h₀ h₁ ht 1 he r

theorem gain_control {inside : V → Bool} (h : o.Unpinned inside v)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η) (r : Prediction)
    (colour : V → Bool) (hc : η = 0 ∨ ∀ e, colour (o.src e) ≠ colour (o.dst e)) :
    gain (o.posterior η v) r ≤ 0 := by
  have he (a) : 4 * o.posterior η v a ≤ 2 ^ (0 : ℕ) := by
    rw [posterior_uniform h ht colour (hc.imp_right fun H e _ ↦ H e)]
    norm_num
  simpa using posterior_gain_le h₀ h₁ ht 0 he r

/-- Charge the full extra loss to a visible site in the block, if there is one. -/
theorem block_bound {B : Finset V} (hv : v ∈ B)
    (hB : ∀ e, o.src e ∈ B ↔ o.dst e ∈ B)
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η) (r : Prediction)
    (c : ℝ) (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ ∃ col : V → Bool,
      ∀ e, col (o.src e) ≠ col (o.dst e)))) :
    gain (o.posterior η v) r ≤ c + (2 - c) * ∑ i ∈ B, seen (o.pins i) := by
  by_cases hh : ∀ i ∈ B, o.pins i = none
  · have hu : o.Unpinned (fun i ↦ decide (i ∈ B)) v :=
      ⟨by simpa using hv, fun e ↦ by simp [hB e], fun i hi ↦ hh i (by simpa using hi)⟩
    have hz : (∑ i ∈ B, seen (o.pins i)) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [seen, hh i hi]
    rw [hz, mul_zero, add_zero]
    rcases hc with rfl | ⟨rfl, h | ⟨col, h⟩⟩
    · exact gain_unpinned hu h₀ h₁ ht r
    · exact gain_control hu h₀ h₁ ht r (fun _ ↦ false) (Or.inl h)
    · exact gain_control hu h₀ h₁ ht r col (Or.inr h)
  · push Not at hh
    obtain ⟨i, hi, hpin⟩ := hh
    have hseen : 1 ≤ ∑ j ∈ B, seen (o.pins j) := by
      have h := single_le_sum (f := fun j ↦ seen (o.pins j))
        (fun _ _ ↦ ite_nonneg le_rfl zero_le_one) hi
      simpa only [seen, ite_eq_right hpin] using h
    refine (gain_le_two h₀ h₁ ht v r).trans ?_
    rcases hc with rfl | ⟨rfl, _⟩ <;> linarith

end Observation

section Word

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (src dst : E → V)

/-- Expected gain of a reader on a single site, summing over the entire record.
The conditional law is the likelihood normalized over all hidden assignments. -/
def siteGain (η β : ℝ) (v : V) (r : Data V E → Prediction) : ℝ :=
  ∑ y, weight src dst η β y * gain ((dataObs src dst y).posterior η v) (r y)

omit [DecidableEq E] in
private theorem total_pos {η β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1) (y : Data V E)
    (hw : 0 < weight src dst η β y) : 0 < (dataObs src dst y).total η := by
  by_contra! h
  have hr : 0 ≤ ∏ i, rate β (y.2 i) :=
    prod_nonneg fun _ _ ↦ ite_nonneg (sub_nonneg.mpr hb') hb
  rw [weight_eq] at hw
  exact hw.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h hr) (by positivity))

private theorem expected_count (η β : ℝ) (B : Finset V) :
    (∑ y, weight src dst η β y * ∑ i ∈ B, seen (y.2 i)) = #B * β := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [weight_seen, sum_const, nsmul_eq_mul]

theorem siteGain_bound {η β : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (v : V) (r : Data V E → Prediction)
    (B : Finset V) (hv : v ∈ B) (hB : ∀ e, src e ∈ B ↔ dst e ∈ B)
    (c : ℝ) (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ ∃ col : V → Bool,
      ∀ e, col (src e) ≠ col (dst e)))) :
    siteGain src dst η β v r ≤ c + (2 - c) * (#B * β) := by
  calc
    _ ≤ ∑ y, weight src dst η β y * (c + (2 - c) * ∑ i ∈ B, seen (y.2 i)) := by
      apply sum_le_sum
      intro y _
      rcases (weight_nonneg src dst h₀ h₁ hb hb' y).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (Observation.block_bound hv hB h₀ h₁
          (total_pos src dst hb hb' y h) (r y) c hc) h.le
    _ = _ := by
      simp only [mul_add, mul_left_comm (weight src dst η β _) (2 - c)]
      rw [sum_add_distrib, ← sum_mul, weight_sum, one_mul, ← mul_sum, expected_count]

end Word

namespace Chain

variable {E : Type} [Fintype E] [DecidableEq E] {l n : ℕ}

/-- An orientation of the retained graph. The bound also holds when some
retained reports are discarded, or when some are sampled more than once. -/
structure Retained (p : Ports l) (δ : ℝ) (n : ℕ) (E : Type) where
  src : E → Site l n
  dst : E → Site l n
  adj : ∀ e, (graph p n).Adj (src e) (dst e)
  kept : ∀ e, label p (width δ) (src e) = label p (width δ) (dst e)

/-- Uniform upper bound for the cut on p. 17. Choosing c = 1 gives the odd-cycle
bound. Choosing c = 0 handles either η = 0 or the even-cycle control. -/
theorem cut_upper {η β δ : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hb : 0 ≤ β)
    (hb' : β ≤ 1) (hδ : 0 < δ) {p : Ports l} (t : Retained p δ n E)
    (v : Site l n) (r : Data (Site l n) E → Prediction)
    (c : ℝ) (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ Even l))) :
    siteGain t.src t.dst η β v r ≤ c + (2 - c) * ((width δ * l : ℕ) * β) := by
  let B := univ.filter fun i : Site l n ↦ label p (width δ) i = label p (width δ) v
  have hv : v ∈ B := by simp [B]
  have hB (e : E) : t.src e ∈ B ↔ t.dst e ∈ B := by simp [B, t.kept e]
  have hsize : #B ≤ width δ * l := block_size p (width_pos hδ) _
  have hpos : 0 ≤ 2 - c := by rcases hc with rfl | ⟨rfl, _⟩ <;> norm_num
  refine (siteGain_bound t.src t.dst h₀ h₁ hb hb' v r B hv hB c ?_).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hb) hpos) _)
  exact hc.imp_right fun h ↦ ⟨h.1, h.2.imp_right fun he ↦
    ⟨colour p, fun e ↦ even_bipartite p he _ _ (t.adj e)⟩⟩

end Chain
end MemoryProbe.Parity
