import HiddenActionDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# First crossings of the nominal cell

The impulse response on page 3 of *When can a hidden past still choose an
action?* grows until age one. This controls the entire past of a candidate
crossing, even when only one pulse has arrived. We treat residual charge
separately because it decreases.
-/

noncomputable section

namespace HiddenAction

open Real Set

theorem h_zero : h 0 = 0 := by simp [h]

theorem continuous_h : Continuous h := by unfold h; fun_prop

theorem h_deriv (u : ℝ) :
    HasDerivAt h (alpha / (alpha - 1/2) *
      (alpha * exp (-alpha * u) - exp (-u/2)/2)) u := by
  have hd := (((hasDerivAt_id' u).neg.div_const (2 : ℝ)).exp.sub
    ((hasDerivAt_id' u).const_mul (-alpha)).exp).const_mul (alpha / (alpha - 1/2))
  convert hd using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

/-- After factoring out the input exponential, the competing leak term
is largest at age one. The bound exp(1/2) ≥ 3/2 suffices. -/
theorem h_strictMono : StrictMonoOn h (Icc 0 1) := by
  have ha : 4/3 < alpha := by
    unfold alpha
    rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  have hw : 0 < alpha - 1/2 := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_h.continuousOn
  intro u hu
  have hu1 : u ≤ 1 := (interior_subset hu).2
  have he : exp ((alpha - 1/2) * u) ≤ 8/3 := by
    refine (exp_le_exp.mpr (mul_le_of_le_one_right hw.le hu1)).trans ?_
    rw [exp_sub, show exp alpha = 4 from exp_log (by norm_num)]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith [add_one_le_exp (1/2)]
  rw [(h_deriv u).deriv]
  refine mul_pos (div_pos (by linarith) hw) (sub_pos.mpr ?_)
  rw [show -u/2 = (alpha - 1/2) * u + -alpha * u by ring, exp_add]
  nlinarith only [mul_lt_mul_of_pos_right (show exp ((alpha - 1/2) * u) < 2*alpha by
    linarith) (exp_pos (-alpha * u))]

theorem h_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ h u := by
  simpa only [h_zero] using h_strictMono.monotoneOn
    (left_mem_Icc.mpr zero_le_one) ⟨hu,hu'⟩ hu

theorem pulse_eq {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : pulse u = h u := by
  simp [pulse, hu.not_gt, hu']

theorem pulse_tail {u : ℝ} (hu : 1 ≤ u) : pulse u = h 1 * exp (-(u-1)/2) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [pulse]
  simp [pulse, hu.not_ge, (zero_le_one.trans hu.le).not_gt]

theorem pulse_nonneg (u : ℝ) : 0 ≤ pulse u := by
  rcases lt_or_ge u 0 with hu | hu
  · simp [pulse, hu]
  rcases le_total u 1 with hu' | hu'
  · rw [pulse_eq hu hu']
    exact h_nonneg hu hu'
  rw [pulse_tail hu']
  exact mul_nonneg (h_nonneg zero_le_one le_rfl) (exp_nonneg _)

theorem pulse_mono {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1) : pulse u ≤ pulse v := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [show pulse u = 0 from ite_eq_left hu]
    exact pulse_nonneg v
  have hv0 := hu.trans huv
  rw [pulse_eq hu (huv.trans hv), pulse_eq hv0 hv]
  exact h_strictMono.monotoneOn ⟨hu,huv.trans hv⟩ ⟨hv0,hv⟩ huv

theorem pulse_le (u : ℝ) : pulse u ≤ h 1 := by
  rcases le_total u 1 with hu | hu
  · exact (pulse_mono hu le_rfl).trans_eq (pulse_eq zero_le_one le_rfl)
  rw [pulse_tail hu]
  exact mul_le_of_le_one_right (h_nonneg zero_le_one le_rfl) (exp_le_one_iff.mpr (by linarith))

theorem continuous_pulse : Continuous pulse := by
  have e : pulse = fun u : ℝ => h (min 1 (max 0 u)) * exp (-(max 0 (u-1))/2) := by
    funext u
    rcases lt_or_ge u 0 with hu | hu
    · simp [pulse, hu, max_eq_left hu.le, h_zero]
    rw [max_eq_right hu]
    rcases le_total u 1 with hu' | hu'
    · simp [pulse_eq hu hu', min_eq_right hu', max_eq_left (sub_nonpos.mpr hu')]
    rw [pulse_tail hu', min_eq_left hu', max_eq_right (sub_nonneg.mpr hu')]
  rw [e]
  exact (continuous_h.comp (by fun_prop)).mul (by fun_prop)

theorem continuous_charge (x a b s t : ℝ) : Continuous (charge x a b s t) := by
  unfold charge
  have hs : Continuous (fun u => pulse (u-s)) := continuous_pulse.comp (continuous_id.sub continuous_const)
  have ht : Continuous (fun u => pulse (u-t)) := continuous_pulse.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.mul (by fun_prop)).add (continuous_const.mul hs)).add
    (continuous_const.mul ht)

theorem First.unique {f : ℝ → ℝ} {r t : ℝ} (hr : First f r) (ht : First f t) : r = t := by
  rcases lt_trichotomy r t with hrt | e | htr
  · exact False.elim ((ht.2.2 r hr.1 hrt).ne hr.2.1)
  · exact e
  · exact False.elim ((hr.2.2 t ht.1 htr).ne ht.2.1)

theorem date_first {f : ℝ → ℝ} {r : ℝ} (hr : First f r) : date f = r := by
  have he : ∃ t, First f t := ⟨r, hr⟩
  rw [date, dite_eq_left he]
  exact First.unique (Classical.choose_spec he) hr

/-- Select the earliest contact with the threshold, using continuity also
to rule out a strict overshoot before it. -/
theorem first_of_bracket {f : ℝ → ℝ} {lo hi : ℝ}
    (hc : Continuous f) (h0 : 0 ≤ lo) (hlt : lo < hi)
    (hlo : ∀ u, 0 ≤ u → u ≤ lo → f u < 0.9) (hhi : 0.9 < f hi) :
    First f (date f) ∧ lo < date f ∧ date f < hi := by
  let S := Ici (0 : ℝ) ∩ {u | f u = 0.9}
  have closed : IsClosed S := isClosed_Ici.inter (isClosed_eq hc continuous_const)
  obtain ⟨v,hv,he⟩ := intermediate_value_Ico hlt.le hc.continuousOn
    (show (0.9 : ℝ) ∈ Ico (f lo) (f hi) from ⟨(hlo lo h0 le_rfl).le, hhi⟩)
  have hvS : v ∈ S := ⟨h0.trans hv.1, he⟩
  have hs : IsLeast S (sInf S) :=
    closed.isLeast_csInf ⟨_,hvS⟩ ⟨0,fun _ hu => hu.1⟩
  have hf : First f (sInf S) := by
    refine ⟨hs.1.1,hs.1.2,?_⟩
    intro u hu hu'
    by_contra! h
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hu hc.continuousOn
      (show (0.9 : ℝ) ∈ Icc (f 0) (f u) from ⟨(hlo 0 le_rfl h0).le,h⟩)
    exact hu'.not_ge ((hs.2 (show w ∈ S from ⟨hw.1,hw'⟩)).trans hw.2)
  rw [date_first hf]
  exact ⟨hf,lt_of_not_ge (fun h => (hlo _ hf.1 h).ne hf.2.1),
    (hs.2 hvS).trans_lt hv.2⟩

/-- The upper bound at the left endpoint uses the full starting residual.
The right endpoint needs only the new charge. -/
theorem charge_first {x a b s t lo hi : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ lo) (hlt : lo < hi)
    (hsa : s ≤ lo) (htb : t ≤ lo) (hs : hi-s ≤ 1) (ht : hi-t ≤ 1)
    (hlo : x + a * h (lo-s) + b * h (lo-t) < 0.9)
    (hhi : 0.9 < a * h (hi-s) + b * h (hi-t)) :
    First (charge x a b s t) (date (charge x a b s t)) ∧
      lo < date (charge x a b s t) ∧ date (charge x a b s t) < hi := by
  apply first_of_bracket (continuous_charge _ _ _ _ _) h0 hlt
  · intro u hu hu'
    have hh {r : ℝ} (hr : r ≤ lo) (hr' : hi-r ≤ 1) : pulse (u-r) ≤ h (lo-r) := by
      have hw : lo-r ≤ 1 := (sub_le_sub hlt.le (le_refl r)).trans hr'
      exact (pulse_mono (sub_le_sub hu' (le_refl r)) hw).trans_eq (pulse_eq (sub_nonneg.mpr hr) hw)
    have hres := mul_le_of_le_one_right hx (exp_le_one_iff.mpr (show -u/2 ≤ 0 by linarith))
    exact (add_le_add (add_le_add hres (mul_le_mul_of_nonneg_left (hh hsa hs) ha))
      (mul_le_mul_of_nonneg_left (hh htb ht) hb)).trans_lt hlo
  unfold charge
  rw [pulse_eq (sub_nonneg.mpr (hsa.trans hlt.le)) hs,
    pulse_eq (sub_nonneg.mpr (htb.trans hlt.le)) ht, add_assoc]
  exact hhi.trans_le (le_add_of_nonneg_left (mul_nonneg hx (exp_nonneg _)))

end HiddenAction
