module

public import FixedSample

/-! A linear bound on the loss from fixing the number of draws. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Events
open scoped Classical BigOperators
open Real

variable {α : Type} {m : ℕ}

private theorem ratio (m : ℕ) :
    (m:ℝ)^(m+1) * exp 1 ≤ ((m:ℝ)+1)^(m+1) := by
  let x := -(1/((m:ℝ)+1))
  have g : (m:ℝ) ≤ ((m:ℝ)+1)*exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp x) (by positivity))
    unfold x
    field_simp
    linarith
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) g (m+1)) (exp_pos 1).le
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add] at t
  have e : (↑(m+1 : ℕ):ℝ)*x + 1 = 0 := by
    unfold x
    push_cast
    field_simp
    ring
  rwa [e,exp_zero,mul_one] at t

theorem factorial_cost (hm : 1 ≤ m) :
    (m.factorial:ℝ) * exp m ≤ 3*m*(m:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => simpa using exp_one_lt_three.le
  | succ k _ ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [exp_add]
    calc
      _ = ((k:ℝ)+1) * ((k.factorial:ℝ)*exp k) * exp 1 := by ring
      _ ≤ ((k:ℝ)+1) * (3*k*(k:ℝ)^k) * exp 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)
      _ = 3*((k:ℝ)+1)*((k:ℝ)^(k+1)*exp 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ratio k) (by positivity)

theorem comparison [Fintype α] (hm : 1 ≤ m) (A : Event α)
    {a : ℝ} (ha : 0 ≤ a) (eq : Fintype.card α * a = (m:ℝ)) :
    (𝔼 f : Fin m → α, flag (Function.Injective f ∧ A (sample f))) ≤
      3*m*prob (a/(1+a)) Finset.univ.toList A := by
  let N := Fintype.card α
  let K := Fintype.card {s // layer A m s}
  let P := prob (a/(1+a)) (Finset.univ : Finset α).toList A
  have pos : 0 < (m:ℝ) := by positivity
  have np : 0 < (N:ℝ) := by
    change 0 < (Fintype.card α:ℝ)
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h ha]
  have nn : 0 ≤ P := (Events.range (by positivity : 0 ≤ a/(1+a))
    (div_le_one_of_le₀ (by linarith) (by positivity)) _ _).1
  have t : (K:ℝ) * a^m ≤ exp m * P := by
    refine (layer_bound A m ha).trans (mul_le_mul_of_nonneg_right ?_ nn)
    rw [← eq,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _
  have g : (K:ℝ)*(m:ℝ)^m ≤ exp m * P * (N:ℝ)^m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (N:ℝ)^m))
    rw [mul_assoc,← mul_pow,mul_comm a,show (N:ℝ)*a = m from eq]
  rw [flag_prob,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply (div_le_iff₀ (pow_pos np m)).mpr
  have c : (Fintype.card {f : Fin m → α // Function.Injective f ∧ A (sample f)}:ℝ) ≤
      (K:ℝ)*m.factorial := by exact_mod_cast orderings A m
  refine le_trans (b := (K:ℝ)*m.factorial) ?_ ?_
  · convert c using 3
  apply le_of_mul_le_mul_right _ (pow_pos pos m)
  calc
    _ = (K*(m:ℝ)^m)*m.factorial := by ring
    _ ≤ exp m * P * (N:ℝ)^m * m.factorial := mul_le_mul_of_nonneg_right g (by positivity)
    _ = (m.factorial * exp (m:ℝ)) * (P*(N:ℝ)^m) := by ring
    _ ≤ (3*m*(m:ℝ)^m) * (P*(N:ℝ)^m) :=
      mul_le_mul_of_nonneg_right (factorial_cost hm) (by positivity)
    _ = 3*m*P*(N:ℝ)^m*(m:ℝ)^m := by ring

end GrowingDegree.TriSum.Events
