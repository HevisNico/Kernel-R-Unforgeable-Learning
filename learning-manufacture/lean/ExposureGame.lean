module

public import ExposureTail

/-! The candidate is available before the first read. A different tree can
be chosen for every symbol, with full knowledge of the function. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I X Y : Type} [Fintype I] [Fintype Y] [Nonempty Y] {d k r : ℕ} {ε : ℝ}

def flag (b : Bool) : ℝ := if b then 1 else 0

theorem flag_bounds (b : Bool) : 0 ≤ flag b ∧ flag b ≤ 1 := by cases b <;> simp [flag]

def score (b : Y → Test I) (x : Bits I) (y : Y) : ℝ :=
  flag (b y x) - 𝔼 z, flag (b z x)

omit [Fintype I] in
theorem score_bound (b : Y → Test I) (x : Bits I) (y : Y) :
    |score b x y| ≤ 1 := by
  have h : (𝔼 z, flag (b z x)) ≤ 1 :=
    (expect_le_expect (s := univ) (fun z _ => (flag_bounds (b z x)).2)).trans
      (Fintype.expect_const _).le
  have h' : 0 ≤ 𝔼 z, flag (b z x) := expect_nonneg fun z _ => (flag_bounds _).1
  unfold score
  exact abs_le.mpr ⟨by linarith [(flag_bounds (b y x)).1],
    by linarith [(flag_bounds (b y x)).2]⟩

omit [Fintype I] in
theorem score_zero (b : Y → Test I) (x : Bits I) : (𝔼 y, score b x y) = 0 := by
  simp only [score,expect_sub_distrib,Fintype.expect_const,sub_self]

def gap (f : Bits I → Y) (b : Y → Test I) : ℝ := 𝔼 x, score b x (f x)

omit [Nonempty Y] in
theorem gap_eq (f : Bits I → Y) (b : Y → Test I) :
    gap f b = (𝔼 x, flag (b (f x) x)) - 𝔼 x, 𝔼 y, flag (b y x) :=
  expect_sub_distrib _ _ _

def Secure (d : ℕ) (f : Bits I → Y) (ε : ℝ) : Prop :=
  ∀ b : Y → Test I, (∀ y, Reads I d (b y)) → |gap f b| ≤ ε

omit [Nonempty Y] in
theorem randomized {f : Bits I → Y} (hf : Secure d f ε)
    [Fintype X] [Nonempty X] (b : X → Y → Test I) (h : ∀ c y, Reads I d (b c y)) :
    |𝔼 c, gap f (b c)| ≤ ε := by
  have hi := fun c => abs_le.mp (hf _ (h c))
  apply abs_le.mpr
  constructor
  · exact (Fintype.expect_const (ι := X) _).symm.le.trans (expect_le_expect fun c _ => (hi c).1)
  exact (expect_le_expect fun c _ => (hi c).2).trans (Fintype.expect_const _).le

theorem random_table (h : Fintype.card I = k+d) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 2 * ((2*((k:ℝ)+2))^(2^d))^(Fintype.card Y) <
      Real.exp ((2:ℝ)^(k+d)*ε^2/4)) :
    ∃ f : Bits I → Y, Secure d f ε := by
  let B := tests (univ : Finset I) d
  have hc : B.card ≤ (2*(k+2))^(2^d) :=
    (tests_card (s := univ) (k := k) (d := d) (by rwa [card_univ])).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans count_le)
  have size : 2 * (Fintype.card (Y → ↥B) : ℝ) <
      Real.exp (Fintype.card (Bits I) * ε^2 / 4) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,h]
    push_cast
    refine lt_of_le_of_lt ?_ hs
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hc) _) (by norm_num)
  obtain ⟨f,hf⟩ := simultaneous (B := Y → ↥B) (fun b => score (fun y => (b y).val))
    (fun _ => score_bound _) (fun _ => score_zero _) he he' size
  refine ⟨f,fun b hb => ?_⟩
  let b' : Y → ↥B := fun y => ⟨b y,enumeration (hb y) (by omega)⟩
  rw [gap,expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),
    mul_comm ε]
  exact hf b'

/-- The factor 8 includes room for both signs of the gap. -/
theorem existence (h : Fintype.card I = k+d) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 8 * (Fintype.card Y:ℝ) * Real.log (2*(k+2:ℝ)) < 2^k * ε^2) :
    ∃ f : Bits I → Y, Secure d f ε := by
  apply random_table h he he'
  let a := Real.log (2*(k+2:ℝ))
  have ha : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) k)])
  have hq : (1:ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hd : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hc : Real.log 2 ≤ Fintype.card Y * (2^d*a) :=
    ha.trans (le_trans (le_mul_of_one_le_left (by exact le_trans (Real.log_nonneg (by norm_num)) ha) hd)
      (le_mul_of_one_le_left (mul_nonneg (by positivity)
        ((Real.log_nonneg (by norm_num)).trans ha)) hq))
  apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,pow_add]
  push_cast
  change Real.log 2 + Fintype.card Y * (2^d*a) < _
  change 8 * (Fintype.card Y:ℝ) * a < _ at hs
  linarith only [hc,mul_lt_mul_of_pos_right hs (show (0:ℝ) < 2^d by positivity)]

end Exposure
