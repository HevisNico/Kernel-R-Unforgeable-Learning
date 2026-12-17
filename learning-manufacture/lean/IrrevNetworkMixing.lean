import IrrevNetworkSystems

/-! # Mixing of the network systems (Theorem 2, item 3, second sentence)

* `nstep_shift`, `tvUnif_shift`: the `t`-step law of the rule `πg` from `x` is the `t`-step law of
  the reversible rule from `x` read through `τ^{-t}`, so the two rules have the same total
  variation distance to stationarity from every start at each time.
* `nstep_of_tri`, `tvUnif_of_tri`: after at least one step the network chain is the three-group
  chain times independent fair reset bits, so its distance to stationarity is that of the
  three-group chain.
* `mixing_cyc`: with the cyclic part's `mixing_subspaceNoise`, the cyclic system is within
  `3m (15/16)^t / 2` of stationarity after `t ≥ 1` steps, hence within `1/4` once
  `6n ≤ (16/15)^t`, that is after `O(log n)` steps.
-/

noncomputable section

open scoped Matrix

namespace Irrev
namespace Network

open Finset

section Shift

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
variable {G : SimpleGraph V} {R : ℕ}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}

/-- The `t`-step law of the rule `πg` is the `t`-step law of the reversible rule, read through
`τ^{-t}`. -/
theorem nstep_shift {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    {hτ' : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)} (t : ℕ) (x y : Config V) :
    Cyclic.nstep (linDyn e B A₁ G R πg hτ hsrc).kernel t x y =
      Cyclic.nstep (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel t x
        (fun v => y ((sitePermOf e πg ^ t)⁻¹ v)) := by
  induction t generalizing y with
  | zero => simp [Cyclic.nstep]
  | succ t ih =>
    simp only [Cyclic.nstep]
    refine Fintype.sum_equiv (Equiv.arrowCongr (sitePermOf e πg ^ t) (Equiv.refl Bool)) _ _
      fun z => ?_
    rw [ih z, ← kernel_shift e B A₁ (hτ := hτ) (hτ' := hτ') t z y]
    rfl

/-- **Same distance to stationarity.** The rule `πg` and the reversible rule have the same total
variation distance to the uniform law from every start at each time. -/
theorem tvUnif_shift {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    {hτ' : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)} (t : ℕ) (x : Config V) :
    Cyclic.tvUnif (linDyn e B A₁ G R πg hτ hsrc).kernel t x =
      Cyclic.tvUnif (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel t x := by
  unfold Cyclic.tvUnif
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr (sitePermOf e πg ^ t) (Equiv.refl Bool)) _ _
    fun y => ?_
  rw [nstep_shift e B A₁ (hτ := hτ) (hτ' := hτ') t x y]
  rfl

end Shift

section Closed

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs)
variable (K : Cyclic.Tri (Cyclic.Word m) → Cyclic.Tri (Cyclic.Word m) → ℝ)
  (P : Config V → Config V → ℝ)
  (hP : ∀ x y, P x y = (1 / 2 : ℝ) ^ Fintype.card Rs * K (triOf e x) (triOf e y))

include hP in
/-- After `t + 1` steps the network chain is the three-group chain times fair reset bits. -/
theorem nstep_of_tri (t : ℕ) (x y : Config V) :
    Cyclic.nstep P (t + 1) x y =
      (1 / 2 : ℝ) ^ Fintype.card Rs * Cyclic.nstep K (t + 1) (triOf e x) (triOf e y) := by
  induction t generalizing y with
  | zero => simp [Cyclic.nstep, hP]
  | succ t ih =>
    rw [Cyclic.nstep, Cyclic.nstep]
    simp_rw [ih, hP]
    rw [sum_triOf e (fun a => (1 / 2 : ℝ) ^ Fintype.card Rs *
      Cyclic.nstep K (t + 1) (triOf e x) a * ((1 / 2 : ℝ) ^ Fintype.card Rs * K a (triOf e y))),
      mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have h2 : (2 : ℝ) ^ Fintype.card Rs * (1 / 2) ^ Fintype.card Rs = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((1 / 2 : ℝ) ^ Fintype.card Rs * Cyclic.nstep K (t + 1) (triOf e x) a *
      K a (triOf e y)) * h2

include hP in
/-- After at least one step, the distance to stationarity of the network chain is that of the
three-group chain. -/
theorem tvUnif_of_tri (t : ℕ) (x : Config V) :
    Cyclic.tvUnif P (t + 1) x = Cyclic.tvUnif K (t + 1) (triOf e x) := by
  unfold Cyclic.tvUnif
  congr 1
  have hu : ∀ y : Config V, Cyclic.unif (Config V) y =
      (1 / 2 : ℝ) ^ Fintype.card Rs * Cyclic.unif (Cyclic.Tri (Cyclic.Word m)) (triOf e y) := by
    intro y
    rw [unif_tri]
    simp only [Cyclic.unif, Fintype.card_fun, Fintype.card_bool]
    rw [card_eq_layout e]
    push_cast
    rw [pow_add]
    field_simp
    rw [← mul_pow]
    norm_num
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card Rs := by positivity
  simp_rw [nstep_of_tri e K P hP, hu, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [← mul_sum, sum_triOf e (fun a =>
    |Cyclic.nstep K (t + 1) (triOf e x) a - Cyclic.unif (Cyclic.Tri (Cyclic.Word m)) a|),
    ← mul_assoc, ← mul_pow]
  norm_num

end Closed

section Mixing

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
variable {G : SimpleGraph V} {R : ℕ}
  (hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c)

/-- **Mixing of the cyclic system**: within `3m (15/16)^t / 2` of stationarity after `t ≥ 1`
steps, from every start, and within `1/4` once `6n ≤ (16/15)^t` (`O(log n)` steps). -/
theorem mixing_cyc (hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)) (t : ℕ) (x : Config V) :
    Cyclic.tvUnif (linDyn e B A₁ G R cycPerm hτ hsrc).kernel (t + 1) x ≤
        3 * m * (1 - 2 / 32) ^ (t + 1) / 2 ∧
      (6 * (Fintype.card V : ℝ) ≤ (16 / 15 : ℝ) ^ (t + 1) →
        Cyclic.tvUnif (linDyn e B A₁ G R cycPerm hτ hsrc).kernel (t + 1) x ≤ 1 / 4) := by
  classical
  rw [tvUnif_of_tri e _ _ (fun x y => linDyn_kernel_cyc e B A₁ x y),
    groupNoise_eq_subspaceNoise]
  obtain ⟨-, h1, h2⟩ := Cyclic.mixing_subspaceNoise (LinearMap.range A₁.mulVecLin) (t + 1)
    (triOf e x)
  refine ⟨h1, fun hT => (h2 (le_trans ?_ hT)).2⟩
  have : (m : ℝ) ≤ Fintype.card V := by
    have := card_eq_layout e
    exact_mod_cast (show m ≤ Fintype.card V by omega)
  linarith

end Mixing

end Network
end Irrev
