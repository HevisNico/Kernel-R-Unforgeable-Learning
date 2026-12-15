module

public import TimeSampling
public import KernelTail

/-! Sample H addresses and select one with small incidence if possible.
The selection depends only on the recorded visit vectors. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open scoped BigOperators Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {P : J → Finset I} {B D m H : ℕ} [NeZero H]

def pick (D : ℕ) (u : Fin H → Finset J) : Fin H :=
  if h : ∃ i, (u i).card ≤ D then Classical.choose h else 0

def anchor (P : J → Finset I) (D : ℕ) (x : Fin H → I) :=
  x (pick D (fun i => visits P (x i)))

omit [NeZero H] [DecidableEq I] in
theorem coordinate (a : Fin H) (f : I → ℝ) :
    (𝔼 x : Fin H → I, f (x a)) = 𝔼 i, f i := by
  let swap : (Fin H → I) × I → (Fin H → I) × I := fun p =>
    (Function.update p.1 a p.2,p.1 a)
  have inv : Function.Involutive swap := by
    rintro ⟨x,i⟩
    simp [swap]
  have e := Fintype.expect_equiv inv.toPerm (fun p => f (p.1 a)) (fun p => f p.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at e
  simpa using e

omit [DecidableEq J] in
theorem dominate (P : J → Finset I) (D : ℕ) (f : I → ℝ) (pos : ∀ i, 0 ≤ f i) :
    (𝔼 x : Fin H → I, f (anchor P D x)) ≤ H * (𝔼 i, f i) := by
  have t : (𝔼 x : Fin H → I, f (anchor P D x)) ≤ 𝔼 x : Fin H → I, ∑ j, f (x j) :=
    Finset.expect_le_expect fun x _ => Finset.single_le_sum (f := fun j => f (x j))
      (fun j _ => pos _) (Finset.mem_univ _)
  rw [sum_avg] at t
  simpa only [coordinate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using t

omit [Nonempty I] [DecidableEq I] [NeZero H] in
theorem all_bad (p : I → Prop) :
    prob (fun x : Fin H → I => ∀ j, p (x j)) = prob p ^ H := by
  let e : {x : Fin H → I // ∀ j, p (x j)} ≃ (Fin H → {i // p i}) := {
    toFun x j := ⟨x.val j,x.property j⟩
    invFun y := ⟨fun j => (y j).val,fun j => (y j).property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have card {X Y : Type} [Fintype X] [Fintype Y] (q : X → Prop) (g : {x // q x} ≃ Y) :
      prob q = (Fintype.card Y : ℝ) / Fintype.card X := by rw [prob,Fintype.card_congr g]
  rw [card _ e,prob]
  simp [div_pow]

def missRate (n r B D H : ℕ) : ℝ := ((r:ℝ)*(B/n)/D)^H

omit [Nonempty I] [DecidableEq J] in
theorem miss_bound (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D) :
    (𝔼 x : Fin H → I, if (visits P (anchor P D x)).card ≤ D then (0:ℝ) else 1) ≤
      missRate (Fintype.card I) (Fintype.card J) B D H := by
  let bad (i : I) := ¬ (visits P i).card ≤ D
  have z : prob bad ≤ (Fintype.card J:ℝ)*(B/Fintype.card I)/D := by
    rw [Sampling.indicator,div_eq_mul_inv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (degrees cap) (by positivity))
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun i _ => ?_
    split
    next h =>
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast le_of_not_ge (show ¬ (visits P i).card ≤ D from h)
    positivity
  have u := pow_le_pow_left₀ (show 0 ≤ prob bad by unfold prob; positivity) z H
  rw [← all_bad,Sampling.indicator] at u
  refine le_trans (Finset.expect_le_expect fun x _ => ?_) u
  split
  · split <;> norm_num
  next h =>
    have e : ∀ j, bad (x j) := by
      intro j hj
      have ex : ∃ a, (visits P (x a)).card ≤ D := ⟨j,hj⟩
      apply h
      rw [anchor,pick,dite_eq_left ex]
      exact Classical.choose_spec ex
    rw [ite_eq_left e]

end ProbeBounds.Time.Sharp
