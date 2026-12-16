module

public import ExposureTranscript

/-! Decompose the advantage before conditioning on any candidate. The
variance cost for each fixed candidate is the inverse alphabet size. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y : Type} [Fintype Y] [Nonempty Y] {e d k : ℕ} {a t δ : ℝ}

def symbol (y : Y) (b : Bool) (z : Y) :=
  if b then (if z = y then (1:ℝ) else 0) - (Fintype.card Y : ℝ)⁻¹ else 0

omit [Nonempty Y] in
theorem single_mean (y : Y) :
    (𝔼 z : Y, if z = y then (1:ℝ) else 0) = (Fintype.card Y : ℝ)⁻¹ := by
  simp [expect_eq_sum_div_card]

theorem symbol_centered (y : Y) : Centered (symbol y) (Fintype.card Y : ℝ)⁻¹ := by
  let p := (Fintype.card Y:ℝ)⁻¹
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Y))
  constructor
  · intro b z
    cases b
    · simp [symbol]
    change |(if z = y then (1:ℝ) else 0) - p| ≤ 1
    split <;> rw [abs_le] <;> constructor <;> linarith
  · intro b
    cases b
    · simp [symbol]
    simp only [symbol,ite_true,expect_sub_distrib,single_mean,Fintype.expect_const,sub_self]
  intro b
  cases b
  · simp [symbol]
  let v := fun z : Y => if z = y then (1:ℝ) else 0
  have he (z) : (symbol y true z)^2 = v z * (1-2*p) + p^2 := by
    change (v z-p)^2 = _
    unfold v
    split <;> ring
  simp only [he,expect_add_distrib,← expect_mul,Fintype.expect_const]
  rw [show (𝔼 z, v z) = p from single_mean y]
  change p * (1-2*p) + p^2 ≤ p
  nlinarith [sq_nonneg p]

omit [Nonempty Y] in
theorem score_eq (b : Y → Test I) (x : Bits I) (z : Y) :
    score b x z = ∑ y, symbol y (b y x) z := by
  have he (y) : symbol y (b y x) z =
      (if z = y then flag (b y x) else 0) - flag (b y x)*(Fintype.card Y:ℝ)⁻¹ := by
    cases h : b y x <;> simp [symbol,flag]
  simp only [he,sum_sub_distrib,← sum_mul,score,expect_eq_sum_div_card,card_univ,
    div_eq_mul_inv]
  simp

variable [Fintype I]

omit [Nonempty Y] in
theorem by_symbol {f : Bits I → Y}
    (h : ∀ (y : Y) (b : Test I), Reads I d b → |𝔼 x, symbol y (b x) (f x)| ≤ a) :
    Secure d f (Fintype.card Y * a) := by
  intro b hb
  rw [gap]
  simp_rw [score_eq]
  rw [← sum_avg (fun y x => symbol y (b y x) (f x))]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => h y _ (hb y))).trans
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

variable [DecidableEq I]

theorem candidate_first {f : Bits I → Y} (hl : TableLaw f (k+e) δ)
    (hi : Fintype.card I = k+e+d) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) :
    Secure (d+e) f (Fintype.card Y *
      cost (Fintype.card I) k e 2 (Fintype.card Y:ℝ)⁻¹ t a δ) := by
  apply by_symbol
  intro y b hb
  have hw := table_transfer hl hi (symbol_centered y) ht ht' ha hb.policy
  rw [Fintype.card_bool] at hw
  convert hw using 4

end Exposure
