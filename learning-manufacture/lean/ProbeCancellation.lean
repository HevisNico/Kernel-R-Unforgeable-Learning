module

public import ProbeMarks

/-! Average over a fresh completion of the common unread set.
The exchange is an involution even though the set depends on the input. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators ComplexConjugate

variable {I A Z : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]
  {U : Finset I} {d a : ℕ} {β r : ℝ}

structure Profile (U : Finset I) (A Z : Type) (d : ℕ) (r : ℝ) where
  B : (I → A) → Z → ℂ
  H : (I → A) → Z → Finset I
  le : ∀ x z, ‖B x z‖ ≤ 1
  sub : ∀ x z, H x z ⊆ U
  mass : ∀ x z, B x z ≠ 0 → density (H x z) U ^ d = r
  stable : ∀ x y z, (∀ i ∉ H x z, y i = x i) → B y z = B x z ∧ H y z = H x z

def Bias (U : Finset I) (a : ℕ) (β : ℝ) (f : (I → A) → Z → ℂ) :=
  ∀ z w, z ≠ w → ∀ S ⊆ U, a ≤ S.card → ∀ x,
    ‖𝔼 y, f (replace S x y) z * conj (f (replace S x y) w)‖ ≤ β

namespace Profile
variable (P : Profile U A Z d r) (f : (I → A) → Z → ℂ)

def term (x : I → A) (z : Z) := P.B x z * f x z
def common (z w : Z) (x : I → A) := P.H x z ∩ P.H x w

omit [Fintype I] [Fintype A] [Nonempty A] in
theorem unchanged (z w : Z) (x y : I → A) :
    P.common z w (replace (P.common z w x) x y) = P.common z w x ∧
    P.B (replace (P.common z w x) x y) z = P.B x z ∧
    P.B (replace (P.common z w x) x y) w = P.B x w := by
  have e := P.stable x (replace (P.common z w x) x y) z
    (by intro i hi; simp [replace,common,hi])
  have g := P.stable x (replace (P.common z w x) x y) w
    (by intro i hi; simp [replace,common,hi])
  exact ⟨congrArg₂ (fun s t : Finset I => s ∩ t) e.2 g.2,e.1,g.1⟩

omit [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A] in
theorem term_le (unit : ∀ x z, ‖f x z‖ ≤ 1) (x z) : ‖P.term f x z‖ ≤ 1 := by
  rw [term,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.le x z)).trans (unit x z)

theorem off_diagonal (unit : ∀ x z, ‖f x z‖ ≤ 1) (hb : 0 ≤ β) (bias : Bias U a β f)
    (z w : Z) (ne : z ≠ w) :
    ‖𝔼 x, kernel U d (P.H x) (P.term f x) z w‖ ≤ ((a:ℝ)/U.card)^d + β := by
  rw [resample (P.common z w) (fun x y => (P.unchanged z w x y).1)]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  let S := P.common z w x
  have sub : S ⊆ U := Finset.inter_subset_left.trans (P.sub x z)
  have dn : 0 ≤ density S U := by unfold density; positivity
  have dl : density S U ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Finset.card_le_card sub) (by positivity)
  let c := (↑(density S U ^ d) : ℂ) * (P.B x z * conj (P.B x w))
  have lc : ‖c‖ ≤ density S U ^ d := by
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg dn _),norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) (P.le x z)).trans (P.le x w))
  let p := fun y => f (replace S x y) z * conj (f (replace S x y) w)
  have eq (y : I → A) :
      kernel U d (P.H (replace S x y)) (P.term f (replace S x y)) z w = c * p y := by
    obtain ⟨e,h,g⟩ := P.unchanged z w x y
    change P.H (replace S x y) z ∩ P.H (replace S x y) w = S at e
    unfold kernel term
    rw [e,h,g,map_mul]
    unfold c p
    ring
  change ‖𝔼 y, kernel U d (P.H (replace S x y)) (P.term f (replace S x y)) z w‖ ≤ _
  simp_rw [eq]
  rw [← Finset.mul_expect,norm_mul]
  by_cases big : a ≤ S.card
  · have one := lc.trans (pow_le_one₀ dn dl)
    exact (mul_le_of_le_one_left (norm_nonneg _) one).trans
      ((bias z w ne S sub big x).trans (le_add_of_nonneg_left (by positivity)))
  have lp : ‖𝔼 y, p y‖ ≤ 1 := by
    refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    intro y _
    simp only [p,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit _ _)).trans (unit _ _)
  refine (mul_le_of_le_one_right (norm_nonneg _) lp).trans
    (lc.trans (le_add_of_le_of_nonneg ?_ hb))
  exact pow_le_pow_left₀ dn (div_le_div_of_nonneg_right
    (by exact_mod_cast le_of_not_ge big) (by positivity)) _

end Profile
end ProbeBounds
