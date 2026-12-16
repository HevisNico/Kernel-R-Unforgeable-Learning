module

public import SixFifthsTestHBase
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum

/-! Sums over admissible frequencies in the proof of test H. Grouping the
frequencies of a set `F` by valuation `v`, at most `2H/2^v` of them have
modulus below `H`, so the summability (10) bounds `Σ_h 2^{D_{ν(h)}}` by `8H`.
Grouping further by bands `2^s ≤ |h| < 2^{s+1}` gives the band sum (14):
`Σ_h 2^{D_{ν(h)}} 2^{(1-δ)(P-s)} ≪ 2^P q^{P-M+1}` for bands `s < M ≤ P`,
with `q = 2^{-δ}`, `δ = 1/100`. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators

/-- The summability (10) summed over the frequencies themselves. -/
theorem sum_topSet_le {n e H : ℕ} (he : e ≤ 1) {VA : Finset ℕ} (hVA : VA ⊆ range n)
    (F : Finset ℤ) (hF : ∀ h ∈ F, h ≠ 0 ∧ h.natAbs < H ∧ nu h ∈ admissible n e VA) :
    ∑ h ∈ F, (2:ℝ)^(topSet n (nu h) VA).card ≤ 8 * H := by
  have hmaps : ∀ h ∈ F, nu h ∈ admissible n e VA := fun h hh => (hF h hh).2.2
  rw [← sum_fiberwise_of_maps_to' hmaps (fun v => (2:ℝ)^(topSet n v VA).card)]
  calc ∑ v ∈ admissible n e VA, ∑ h ∈ F with nu h = v, (2:ℝ)^(topSet n v VA).card
      = ∑ v ∈ admissible n e VA,
          ((F.filter fun h => nu h = v).card : ℝ) * 2^(topSet n v VA).card := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ admissible n e VA, (2 * H / 2^v) * (2:ℝ)^(topSet n v VA).card := by
        refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        apply card_mult_le
        intro h hh
        obtain ⟨hhF,hv⟩ := mem_filter.mp hh
        exact ⟨(hF h hhF).1,hv ▸ nu_dvd h,(hF h hhF).2.1⟩
    _ = 2 * H * ∑ v ∈ admissible n e VA, (2:ℝ)^(topSet n v VA).card / 2^v := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => by ring
    _ ≤ 2 * H * 4 := by
        gcongr
        exact summability_all he hVA
    _ = 8 * H := by ring

/-! ### The loss `δ = 1/100` as a geometric ratio -/

/-- The ratio `q = 2^{-δ}`. -/
def qd : ℝ := (2:ℝ)^(-(1/100 : ℝ))

theorem qd_pos : 0 < qd := by unfold qd; positivity

theorem qd_le : qd ≤ 199/200 := by
  unfold qd
  rw [Real.rpow_neg (by norm_num)]
  have h1 : (200/199 : ℝ) ≤ (2:ℝ)^(1/100 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have := Real.add_one_le_exp (Real.log 2 * (1/100))
    have := Real.log_two_gt_d9
    linarith
  have h2 : (0:ℝ) < (2:ℝ)^(1/100 : ℝ) := by positivity
  rw [inv_le_comm₀ h2 (by norm_num)]
  calc (199/200 : ℝ)⁻¹ = 200/199 := by norm_num
    _ ≤ _ := h1

theorem qd_lt_one : qd < 1 := lt_of_le_of_lt qd_le (by norm_num)

theorem rpow_99 (k : ℕ) : (2:ℝ)^((1 - 1/100) * (k : ℝ)) = 2^k * qd^k := by
  unfold qd
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
  congr 1; ring

theorem geom_qd (M : ℕ) : ∑ i ∈ range M, qd^i ≤ 200 := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) qd_pos.le qd_lt_one
  rw [← range_eq_Ico,pow_zero] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith [qd_le])]
  linarith [qd_le]

/-- The band sum (14): for frequencies in bands `s < M ≤ P`,
`Σ_h 2^{D_{ν(h)}} 2^{(1-δ)(P-s)} ≤ 3200 · 2^P q^{P-M+1}`. -/
theorem band_sum {n e P M : ℕ} (he : e ≤ 1) {VA : Finset ℕ} (hVA : VA ⊆ range n) (hMP : M ≤ P)
    (F : Finset ℤ) (hF : ∀ h ∈ F, h ≠ 0 ∧ band h < M ∧ nu h ∈ admissible n e VA) :
    ∑ h ∈ F, (2:ℝ)^(topSet n (nu h) VA).card * 2^((1 - 1/100) * ((P - band h : ℕ) : ℝ)) ≤
      3200 * 2^P * qd^(P - M + 1) := by
  have hmaps : ∀ h ∈ F, band h ∈ range M := fun h hh => mem_range.mpr (hF h hh).2.1
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hband : ∀ s ∈ range M, ∑ h ∈ F with band h = s,
      (2:ℝ)^(topSet n (nu h) VA).card * 2^((1 - 1/100) * ((P - band h : ℕ) : ℝ)) ≤
      16 * 2^P * qd^(P - s) := by
    intro s hs
    have hsM := mem_range.mp hs
    have h1 : ∑ h ∈ F with band h = s,
        (2:ℝ)^(topSet n (nu h) VA).card * 2^((1 - 1/100) * ((P - band h : ℕ) : ℝ)) =
        (∑ h ∈ F with band h = s, (2:ℝ)^(topSet n (nu h) VA).card) *
          (2^(P - s) * qd^(P - s)) := by
      rw [sum_mul]
      refine sum_congr rfl fun h hh => ?_
      rw [(mem_filter.mp hh).2,rpow_99]
    have h2 : ∑ h ∈ F with band h = s, (2:ℝ)^(topSet n (nu h) VA).card ≤ 8 * (2^(s+1) : ℕ) :=
      sum_topSet_le he hVA _ fun h hh => by
        obtain ⟨hhF,hs'⟩ := mem_filter.mp hh
        obtain ⟨h0,-,ha⟩ := hF h hhF
        exact ⟨h0,hs' ▸ (band_spec h0).2,ha⟩
    rw [h1]
    have h3 : (2:ℝ)^(s+1) * 2^(P - s) = 2 * 2^P := by
      rw [← pow_add,← pow_succ']; congr 1; omega
    calc _ ≤ (8 * (2^(s+1) : ℕ) : ℝ) * (2^(P - s) * qd^(P - s)) :=
          mul_le_mul_of_nonneg_right h2 (by have := qd_pos; positivity)
      _ = 8 * (2^(s+1) * 2^(P - s)) * qd^(P - s) := by push_cast; ring
      _ = 16 * 2^P * qd^(P - s) := by rw [h3]; ring
  refine (sum_le_sum hband).trans ?_
  have hrefl : ∑ s ∈ range M, qd^(P - s) = qd^(P - M + 1) * ∑ i ∈ range M, qd^i := by
    rw [mul_sum,← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [← pow_add]; congr 1; omega
  rw [← mul_sum,hrefl]
  have := geom_qd M
  have hq : 0 ≤ qd^(P - M + 1) := pow_nonneg qd_pos.le _
  calc 16 * 2^P * (qd^(P - M + 1) * ∑ i ∈ range M, qd^i) ≤ 16 * 2^P * (qd^(P - M + 1) * 200) := by
        gcongr
    _ = 3200 * 2^P * qd^(P - M + 1) := by ring

end SixFifths.HTest
