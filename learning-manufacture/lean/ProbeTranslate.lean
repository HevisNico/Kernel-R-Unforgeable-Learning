module

public import ProbeExceptional

/-! Two possibly overlapping translations on a single adaptive path. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [One A]
  {m b : ℕ} {R : Tree I A}

def shift (i j : Panel I b) (t : I) : A :=
  (if t ∈ i.val then 1 else 0) + (if t ∈ j.val then 1 else 0)

def mass (n m b : ℕ) : ℝ := (m.choose b : ℝ) / n.choose b

theorem mass_pos {n : ℕ} (bm : b ≤ m) (mn : m ≤ n) : 0 < mass n m b :=
  div_pos (by exact_mod_cast Nat.choose_pos bm) (by exact_mod_cast Nat.choose_pos (bm.trans mn))

def panelWeight (S : Finset I) (i : Panel I b) : ℂ :=
  if avoids S i then ((mass (Fintype.card I) S.card b)⁻¹ : ℝ) else 0

omit [DecidableEq I] in
theorem weight_mean (S : Finset I) (h : b ≤ S.card) :
    (𝔼 i : Panel I b, panelWeight S i) = 1 := by
  have pos := mass_pos h (Finset.card_le_univ S)
  unfold panelWeight
  rw [gate,avoid_prob,← Complex.ofReal_mul]
  exact_mod_cast mul_inv_cancel₀ pos.ne'

omit [DecidableEq I] in
theorem weight_square (S : Finset I) (h : b ≤ S.card) :
    (𝔼 i : Panel I b, ‖panelWeight S i‖^2) = (mass (Fintype.card I) S.card b)⁻¹ := by
  have pos := mass_pos h (Finset.card_le_univ S)
  simp only [panelWeight,apply_ite norm,norm_zero,Complex.norm_real,Real.norm_eq_abs,
    ite_pow,zero_pow (by decide : 2 ≠ 0),sq_abs]
  rw [real_gate,avoid_prob]
  change mass _ _ _ * _ = _
  field_simp

def coeff (R : Tree I A) (m : ℕ) (i j : Panel I b) (x : I → A) :=
  R.run x * (panelWeight (trim m (R.unread x)) i * panelWeight (trim m (R.unread x)) j)

theorem coeff_move (R : Tree I A) (m : ℕ) (i j : Panel I b) (x : I → A) :
    coeff R m i j (x + shift i j) = coeff R m i j x := by
  let y := x + shift i j
  have outside (t : I) (hi : t ∉ i.val) (hj : t ∉ j.val) : y t = x t := by
    simp [y,shift,hi,hj]
  have changePath (z w : I → A) (eq : ∀ t, t ∉ i.val → t ∉ j.val → w t = z t)
      (hi : avoids (trim m (R.unread z)) i) (hj : avoids (trim m (R.unread z)) j) :
      coeff R m i j w = coeff R m i j z := by
    obtain ⟨e,f⟩ := R.stable (x := z) (y := w) fun t ht =>
      eq t (fun h => ht (trim_sub _ _ (hi h))) (fun h => ht (trim_sub _ _ (hj h)))
    simp only [coeff,e,f]
  change coeff R m i j y = _
  by_cases hx : avoids (trim m (R.unread x)) i ∧ avoids (trim m (R.unread x)) j
  · exact changePath x y outside hx.1 hx.2
  by_cases hy : avoids (trim m (R.unread y)) i ∧ avoids (trim m (R.unread y)) j
  · exact (changePath y x (fun t h k => (outside t h k).symm) hy.1 hy.2).symm
  unfold coeff panelWeight
  split_ifs <;> simp_all

variable [Fintype A]

theorem double_translation (miss : R.misses m) (bm : b ≤ m) (g : (I → A) → ℂ) :
    (𝔼 x, R.run x * g x) =
    𝔼 x, 𝔼 i : Panel I b, 𝔼 j : Panel I b, coeff R m i j x * g (x + shift i j) := by
  calc
    _ = 𝔼 x, 𝔼 i : Panel I b, 𝔼 j : Panel I b, coeff R m i j x * g x := by
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases h : R.run x = 0
      · simp [coeff,h]
      have hm := weight_mean (trim m (R.unread x)) (bm.trans_eq (trim_card (miss x h)).symm)
      simp_rw [coeff,← Finset.expect_mul,← Finset.mul_expect,hm,mul_one,hm,mul_one]
    _ = _ := by
      rw [Finset.expect_comm, Finset.expect_comm (f := fun x i =>
        𝔼 j : Panel I b, coeff R m i j x * g (x + shift i j))]
      refine Finset.expect_congr rfl fun i _ => ?_
      rw [Finset.expect_comm, Finset.expect_comm (f := fun x j =>
        coeff R m i j x * g (x + shift i j))]
      refine Finset.expect_congr rfl fun j _ => Eq.symm ?_
      exact Fintype.expect_equiv (Equiv.addRight (shift i j)) _ _ fun x => by
        simp only [Equiv.coe_addRight,coeff_move]

end ProbeBounds.Quartic
