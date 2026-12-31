import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Total correlation of a probe and its equality case

Equation (4) of *When can one network certify a memory law for all networks?*
in natural logarithms. A word has reference weight `q w`, a hidden assignment
has prior `p x`, and the likelihood ratios split into a tree factor `T w x`
and one factor `R w x c` for each chord `c`. The hypotheses isolate the tree
normalization, total mass and common chord moment.

The proof decomposes the deficit into nonnegative terms, one for each word
and assignment. It keeps assignments on which the tree alone is feasible,
even when some chord has zero likelihood.
-/

namespace MemoryProbe

noncomputable section

open Finset Real

variable {C : Type} [Fintype C]

/-- Difference between the tangent at `b` and the logarithm at `a`. -/
private def logSlack (a b : ℝ) : ℝ := a / b - 1 - (log a - log b)

private theorem logSlack_spec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ logSlack a b ∧ (logSlack a b = 0 ↔ a = b) := by
  unfold logSlack
  rw [← log_div ha.ne' hb.ne']
  refine ⟨sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos ha hb)), ?_⟩
  constructor
  · intro h
    by_contra hne
    have hlt := log_lt_sub_one_of_pos (div_pos ha hb) (mt (div_eq_one_iff_eq hb.ne').mp hne)
    exact hlt.ne (sub_eq_zero.mp h).symm
  · rintro rfl
    simp [ha.ne']

/-- The expected contribution of these centred chord factors will vanish. -/
private def centred (κ : ℝ) (r : C → ℝ) : ℝ := ∑ c, (r c / κ - 1)

/-- The deficit before weighting by the tree likelihood, word and prior. -/
private def wordGap (κ d : ℝ) (r : C → ℝ) : ℝ :=
  d - (∏ c, r c) + (∏ c, r c) * (Fintype.card C * log κ + centred κ r - log d)

private theorem wordGap_split (κ d : ℝ) (r : C → ℝ) (hu : 0 < ∏ c, r c) :
    wordGap κ d r =
      (∏ c, r c) * (logSlack d (∏ c, r c) + ∑ c, logSlack (r c) κ) := by
  have hn : ∀ c ∈ univ, r c ≠ 0 := fun _ hc h => hu.ne' (prod_eq_zero hc h)
  have he : (∑ c, logSlack (r c) κ) =
      centred κ r - (log (∏ c, r c) - Fintype.card C * log κ) := by
    simp only [logSlack, centred, log_prod hn, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [he]
  simp only [wordGap, logSlack, mul_add, mul_sub, mul_div_cancel₀ _ hu.ne']
  ring

private theorem wordGap_spec {κ d : ℝ} (r : C → ℝ) (hκ : 0 < κ)
    (hr : ∀ c, 0 ≤ r c) (hd : 0 ≤ d) (hs : 0 < ∏ c, r c → 0 < d) :
    0 ≤ wordGap κ d r ∧
      (wordGap κ d r = 0 ↔ (∏ c, r c) = d ∧ (0 < d → ∀ c, r c = κ)) := by
  rcases (prod_nonneg (s := univ) (fun c _ => hr c)).eq_or_lt with hu | hu
  · have he : wordGap κ d r = d := by simp [wordGap, ← hu]
    rw [he]
    refine ⟨hd, ?_⟩
    constructor
    · intro h
      exact ⟨hu.symm.trans h.symm, fun hpos => (hpos.ne' h).elim⟩
    · exact fun h => h.1.symm.trans hu.symm
  · have hp : ∀ c, 0 < r c :=
      fun c => (hr c).lt_of_ne fun h => hu.ne' (prod_eq_zero (mem_univ c) h.symm)
    have h₁ := logSlack_spec (hs hu) hu
    have h₂ (c : C) := logSlack_spec (hp c) hκ
    have hn : 0 ≤ ∑ c, logSlack (r c) κ := sum_nonneg (fun c _ => (h₂ c).1)
    rw [wordGap_split κ d r hu]
    refine ⟨mul_nonneg hu.le (add_nonneg h₁.1 hn), ?_⟩
    rw [mul_eq_zero, or_iff_right hu.ne', add_eq_zero_iff_of_nonneg h₁.1 hn, h₁.2,
      sum_eq_zero_iff_of_nonneg (fun c _ => (h₂ c).1)]
    constructor
    · exact fun h => ⟨h.1.symm, fun _ c => (h₂ c).2.mp (h.2 c (mem_univ c))⟩
    · exact fun h => ⟨h.1.symm, fun c _ => (h₂ c).2.mpr (h.2 (hs hu) c)⟩

variable {Ω W : Type} [Fintype Ω] [Fintype W]
    (p : Ω → ℝ) (q : W → ℝ) (T : W → Ω → ℝ) (R : W → Ω → C → ℝ)

/-- Joint weight of a word and a hidden assignment. -/
def joint (w : W) (x : Ω) : ℝ := q w * p x * T w x * ∏ c, R w x c

/-- Density of the word law relative to its product reference law. -/
def density (w : W) : ℝ := ∑ x, p x * T w x * ∏ c, R w x c

/-- Total correlation in nats when `q` is the product of the letter marginals. -/
def totalCorrelation : ℝ := ∑ w, q w * density p T R w * log (density p T R w)

variable (κ : ℝ)

private theorem centred_mean (htotal : ∑ w, ∑ x, joint p q T R w x = 1) (hκ : 0 < κ)
    (hmom : ∀ c, ∑ w, ∑ x, joint p q T R w x * R w x c = κ) :
    ∑ w, ∑ x, joint p q T R w x * centred κ (R w x) = 0 := by
  calc
    _ = ∑ c, ((∑ w, ∑ x, joint p q T R w x * R w x c) * κ⁻¹ -
        ∑ w, ∑ x, joint p q T R w x) := by
      simp only [centred, div_eq_mul_inv, mul_sum, sum_mul, ← sum_sub_distrib,
        mul_sub, mul_one, mul_assoc]
      simp_rw [sum_comm (γ := Ω) (α := C)]
      rw [sum_comm]
    _ = 0 := by simp [hmom, htotal, hκ.ne']

private theorem sum_wordGap (htree : ∀ w, ∑ x, p x * T w x = 1)
    (htotal : ∑ w, ∑ x, joint p q T R w x = 1) (hκ : 0 < κ)
    (hmom : ∀ c, ∑ w, ∑ x, joint p q T R w x * R w x c = κ) :
    ∑ w, ∑ x, q w * p x * T w x * wordGap κ (density p T R w) (R w x) =
      Fintype.card C * log κ - totalCorrelation p q T R := by
  have hmass (w : W) : ∑ x, joint p q T R w x = q w * density p T R w := by
    simp only [joint, density, mul_sum, mul_assoc]
  have hrow (w : W) :
      ∑ x, q w * p x * T w x * wordGap κ (density p T R w) (R w x) =
      (∑ x, joint p q T R w x) * (Fintype.card C * log κ) +
        (∑ x, joint p q T R w x * centred κ (R w x)) -
        q w * density p T R w * log (density p T R w) := by
    have he (x : Ω) : q w * p x * T w x * wordGap κ (density p T R w) (R w x) =
        q w * (p x * T w x) * density p T R w - joint p q T R w x +
        joint p q T R w x * (Fintype.card C * log κ) +
        joint p q T R w x * centred κ (R w x) -
        joint p q T R w x * log (density p T R w) := by
      unfold wordGap joint
      ring
    simp only [he, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
    rw [htree, hmass]
    ring
  simp_rw [hrow]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, htotal,
    centred_mean p q T R κ htotal hκ hmom, one_mul, add_zero, totalCorrelation]

variable (hp : ∀ x, 0 < p x) (hq : ∀ w, 0 < q w)
    (hT : ∀ w x, 0 ≤ T w x) (hR : ∀ w x c, 0 ≤ R w x c)
    (htree : ∀ w, ∑ x, p x * T w x = 1) (htotal : ∑ w, ∑ x, joint p q T R w x = 1)
    (hκ : 0 < κ) (hmom : ∀ c, ∑ w, ∑ x, joint p q T R w x * R w x c = κ)

omit [Fintype W] in
include hp hq hT hR hκ in
private theorem weighted_wordGap (w : W) (x : Ω) :
    0 ≤ q w * p x * T w x * wordGap κ (density p T R w) (R w x) ∧
    (q w * p x * T w x * wordGap κ (density p T R w) (R w x) = 0 ↔
      (0 < T w x → (∏ c, R w x c) = density p T R w ∧
        (0 < density p T R w → ∀ c, R w x c = κ))) := by
  rcases (hT w x).eq_or_lt with ht | ht
  · simp [← ht]
  have hn (y : Ω) (_ : y ∈ univ) : 0 ≤ p y * T w y * ∏ c, R w y c :=
    mul_nonneg (mul_nonneg (hp y).le (hT w y)) (prod_nonneg fun c _ => hR w y c)
  have hd : 0 ≤ density p T R w := sum_nonneg hn
  have hs : 0 < ∏ c, R w x c → 0 < density p T R w :=
    fun hu => (mul_pos (mul_pos (hp x) ht) hu).trans_le (single_le_sum hn (mem_univ x))
  have hg := wordGap_spec (R w x) hκ (hR w x) hd hs
  have hw := mul_pos (mul_pos (hq w) (hp x)) ht
  refine ⟨mul_nonneg hw.le hg.1, ?_⟩
  rw [mul_eq_zero, or_iff_right hw.ne', hg.2]
  exact ⟨fun h _ => h, fun h => h ht⟩

include hp hq hT hR htree htotal hκ hmom

/-- The total correlation is at most the number of chords times `log κ`.
The argument also applies when there are no chords. -/
theorem totalCorrelation_le :
    totalCorrelation p q T R ≤ Fintype.card C * log κ := by
  rw [← sub_nonneg, ← sum_wordGap p q T R κ htree htotal hκ hmom]
  exact sum_nonneg fun w _ => sum_nonneg fun x _ =>
    (weighted_wordGap p q T R κ hp hq hT hR hκ w x).1

/-- Equality forces the product of the chord factors to be constant over
all tree-compatible assignments. On every word of positive density each
chord factor then equals the common moment. These conditions suffice too. -/
theorem totalCorrelation_eq_iff :
    totalCorrelation p q T R = Fintype.card C * log κ ↔
      ∀ w x, 0 < T w x → (∏ c, R w x c) = density p T R w ∧
        (0 < density p T R w → ∀ c, R w x c = κ) := by
  have hg := weighted_wordGap p q T R κ hp hq hT hR hκ
  rw [eq_comm, ← sub_eq_zero, ← sum_wordGap p q T R κ htree htotal hκ hmom,
    sum_eq_zero_iff_of_nonneg (fun w _ => sum_nonneg fun x _ => (hg w x).1)]
  constructor
  · intro h w x
    have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => (hg w x).1)).mp (h w (mem_univ w))
    exact (hg w x).2.mp (hz x (mem_univ x))
  · intro h w _
    exact sum_eq_zero fun x _ => (hg w x).2.mpr (h w x)

end

end MemoryProbe
