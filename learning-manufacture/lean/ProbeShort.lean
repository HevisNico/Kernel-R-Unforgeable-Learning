module

public import ProbeLeaves

/-! Inverse probability weighting for the short tree. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators Classical

abbrev Panel (I : Type) [Fintype I] (b : ℕ) :=
  ↥(Finset.powersetCard b (Finset.univ : Finset I))

variable {I A : Type} [Fintype I] {b s : ℕ}

theorem Panel.size (D : Panel I b) : D.val.card = b :=
  (Finset.mem_powersetCard.mp D.property).2

def avoids (S : Finset I) (D : Panel I b) := D.val ⊆ S

theorem avoid_prob (S : Finset I) :
    prob (avoids (b := b) S) =
      (S.card.choose b : ℝ) / (Fintype.card I).choose b := by
  let e : {D : Panel I b // avoids S D} ≃ ↥(S.powersetCard b) := {
    toFun := fun D => ⟨D.val.val,Finset.mem_powersetCard.mpr ⟨D.property,Panel.size _⟩⟩
    invFun := fun D =>
      ⟨⟨D.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.mem_powersetCard.mp D.property).2⟩⟩,(Finset.mem_powersetCard.mp D.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [prob,Fintype.card_congr e]
  simp only [Panel,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

def price (n s b : ℕ) : ℝ := ((n-s).choose b : ℝ) / n.choose b

theorem price_pos {n : ℕ} (h : b ≤ n-s) : 0 < price n s b :=
  div_pos (by exact_mod_cast Nat.choose_pos h)
    (by exact_mod_cast Nat.choose_pos (h.trans (Nat.sub_le _ _)))

variable [DecidableEq I] {T : Tree I A}

def Tree.short (T : Tree I A) (s : ℕ) := ∀ x, ((T.unread x)ᶜ).card ≤ s

theorem lower (bound : T.short s) (x) :
    price (Fintype.card I) s b ≤ prob (avoids (b := b) (T.unread x)) := by
  rw [avoid_prob,price]
  have h := bound x
  rw [Finset.card_compl] at h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose b (show Fintype.card I - s ≤ (T.unread x).card by omega)

def weight (T : Tree I A) (D : Panel I b) (x : I → A) : ℂ :=
  if avoids (T.unread x) D then
    T.run x / (prob (avoids (b := b) (T.unread x)) : ℂ)
  else 0

theorem weight_avg (bound : T.short s) (h : b ≤ Fintype.card I-s) (x) :
    (𝔼 D : Panel I b, weight T D x) = T.run x := by
  have p := (price_pos h).trans_le (lower bound x)
  unfold weight
  rw [gate,mul_div_cancel₀ _ (by exact_mod_cast p.ne')]

theorem weight_sq (bt : T.bounded) (bound : T.short s) (h : b ≤ Fintype.card I-s) (x) :
    (𝔼 D : Panel I b, ‖weight T D x‖^2) ≤ (price (Fintype.card I) s b)⁻¹ := by
  let p := prob (avoids (b := b) (T.unread x))
  have pos : 0 < p := (price_pos h).trans_le (lower bound x)
  have e (D : Panel I b) : ‖weight T D x‖^2 =
      if avoids (T.unread x) D then (‖T.run x‖/p)^2 else 0 := by
    unfold weight
    split <;> simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,← show p = prob (avoids (b := b) (T.unread x)) from rfl]
  simp_rw [e]
  rw [real_gate]
  change p * _ ≤ _
  calc
    _ = ‖T.run x‖^2 * p⁻¹ := by field_simp
    _ ≤ 1 * (price (Fintype.card I) s b)⁻¹ := by
      exact mul_le_mul (pow_le_one₀ (norm_nonneg _) (bt x))
        (by simpa only [one_div] using one_div_le_one_div_of_le (price_pos h) (lower bound x)) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem weight_stable (T : Tree I A) (D : Panel I b) (x) (z : ↥D.val → A) :
    weight T D (fill D.val x z) = weight T D x := by
  by_cases a : avoids (T.unread x) D
  · have eq := T.stable (x := x) (y := fill D.val x z) (by
      intro i hi
      simp [fill,show i ∉ D.val from fun e => hi (a e)])
    rw [weight,eq.1,eq.2,weight]
  have g : ¬ avoids (T.unread (fill D.val x z)) D := by
    intro h
    have eq := T.stable (x := fill D.val x z) (y := x) (by
      intro i hi
      simp [fill,show i ∉ D.val from fun e => hi (h e)])
    exact a (by rw [eq.2]; exact h)
  simp [weight,g,a]

end ProbeBounds
