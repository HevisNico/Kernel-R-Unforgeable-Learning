import IrrevBridgeLocalGerber
import IrrevBridgeLocalNoise

/-! # Lemma 3: localized entropy contraction (abstract form)

Section "An effective number of sites for every input law", Lemma 3 of `bridge.tex`, stated for
an abstract ideal kernel `K` on `{0,1}^V` and a set `I` of sites:

* `K` is doubly stochastic (`uK = u`),
* `Z_I` is uniform given every input (`cylMass K x I w = 2^{-|I|}`),

and the transition `P = K N_p` (ideal update then independent rate-`p` flips). Then for every
joint law of `(U, X)` before the transition (`deficit_step_le`),
`𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))`, `N = |V \ I|`, with both deficits measured on all `n`
coordinates, given the interface (mgl) (`GerberBound`) and the monotonicity of the curve.

Proof (as in the paper): `𝖣(Z | U) ≤ 𝖣(X | U)` (`uK = u`, data processing); the chain rule and
the uniformity of `Z_I` give `H(Z | U) = |I| + H(Z_{J₀} | U, Z_I)` and
`H(Y | U) = |I| + H(Y_{J₀} | U, Y_I) ≥ |I| + H(Y_{J₀} | U, Z_I)` (`Y_I` is a noisy copy of `Z_I`,
independent of the rest: a garbling of the side information); finally (mgl) on the `N`
coordinates `J₀ = V \ I` with side information `(U, Z_I)`.

The split `{0,1}^V ≃ {0,1}^I × {0,1}^{V \ I}` is `splitEquiv I` (Mathlib's
`Equiv.piEquivPiSubtypeProd`).
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real Irrev Irrev.Positive Irrev.Cap.Upper

universe u v

/-! ## Splitting the sites -/

section Split

variable {V : Type v} [Fintype V] [DecidableEq V] (I : Finset V)

/-- `{0,1}^V ≃ {0,1}^I × {0,1}^{V \ I}`. -/
abbrev splitEquiv : Config V ≃ (↥I → Bool) × ({x // x ∉ I} → Bool) :=
  Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Bool)

theorem sum_split (f : Config V → ℝ) :
    ∑ z, f z = ∑ a, ∑ w, f ((splitEquiv I).symm (a, w)) := by
  rw [← Equiv.sum_comp (splitEquiv I).symm, Fintype.sum_prod_type]

omit [Fintype V] in
theorem splitEquiv_symm_mem (a : ↥I → Bool) (w : {x // x ∉ I} → Bool) (i : ↥I) :
    (splitEquiv I).symm (a, w) i = a i := by
  simp [i.2]

omit [Fintype V] in
theorem splitEquiv_symm_not_mem (a : ↥I → Bool) (w : {x // x ∉ I} → Bool) (i : {x // x ∉ I}) :
    (splitEquiv I).symm (a, w) i = w i := by
  simp [i.2]

theorem flipLaw_split (p : ℝ) (a b : ↥I → Bool) (w w' : {x // x ∉ I} → Bool) :
    flipLaw p ((splitEquiv I).symm (a, w)) ((splitEquiv I).symm (b, w')) =
      flipLaw p a b * flipLaw p w w' := by
  unfold flipLaw
  rw [← prod_mul_prod_compl I, ← Finset.prod_coe_sort I,
    Finset.prod_subtype Iᶜ (p := (· ∉ I)) (fun x => mem_compl)]
  congr 1
  · exact prod_congr rfl fun i _ => by
      rw [splitEquiv_symm_mem, splitEquiv_symm_mem]
  · exact prod_congr rfl fun i _ => by
      rw [splitEquiv_symm_not_mem, splitEquiv_symm_not_mem]

theorem card_not_mem : Fintype.card {x // x ∉ I} = #Iᶜ := by
  rw [Fintype.card_subtype]
  congr 1
  ext
  simp

omit [Fintype V] in
theorem agree_split_iff (a a' : ↥I → Bool) (w w' : {x // x ∉ I} → Bool) :
    Agree I ((splitEquiv I).symm (a', w')) ((splitEquiv I).symm (a, w)) ↔ a' = a := by
  constructor
  · intro h
    funext i
    have := h i i.2
    rwa [splitEquiv_symm_mem, splitEquiv_symm_mem] at this
  · rintro rfl v hv
    rw [splitEquiv_symm_mem I a' w' ⟨v, hv⟩, splitEquiv_symm_mem I a' w ⟨v, hv⟩]

/-- The `I`-marginal of a law on `{0,1}^V`, read through the split. -/
theorem sum_split_eq_cylMass (K : Config V → Config V → ℝ) (x : Config V) (a : ↥I → Bool)
    (w₀ : {x // x ∉ I} → Bool) :
    ∑ w, K x ((splitEquiv I).symm (a, w)) = cylMass K x I ((splitEquiv I).symm (a, w₀)) := by
  unfold cylMass
  rw [sum_split I]
  simp_rw [agree_split_iff]
  rw [sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · simp

omit [Fintype V] in
theorem card_fun_kept : (Fintype.card (↥I → Bool) : ℝ) = 2 ^ #I := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; push_cast; rfl

end Split

/-! ## Lemma 3 -/

section Sums

theorem sum_prod_ite_fst {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] (b₀ : β)
    (f : β × γ → ℝ) : ∑ q : β × γ, (if q.1 = b₀ then f q else 0) = ∑ c, f (b₀, c) := by
  rw [Fintype.sum_prod_type, sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_prod_ite_fst' {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] (b₀ : β)
    (f : β × γ → ℝ) : ∑ q : β × γ, (if b₀ = q.1 then f q else 0) = ∑ c, f (b₀, c) := by
  simp_rw [eq_comm (a := b₀)]
  exact sum_prod_ite_fst b₀ f

end Sums

section Lemma

variable {V : Type v} [Fintype V] [DecidableEq V] {U : Type u} [Fintype U]

theorem isJointLaw_pushKernel {α γ : Type*} [Fintype α] [Fintype γ] {φ : U → α → ℝ}
    (hφ : IsJointLaw φ) {K : α → γ → ℝ} (hK : ∀ a c, 0 ≤ K a c) (hrow : ∀ a, ∑ c, K a c = 1) :
    IsJointLaw (pushKernel K φ) where
  nonneg b c := sum_nonneg fun a _ => mul_nonneg (hφ.nonneg b a) (hK a c)
  sum_eq_one := by
    unfold pushKernel
    simp_rw [sum_comm (γ := γ), ← mul_sum, hrow, mul_one]
    exact hφ.sum_eq_one

/-- **Lemma 3, abstract form.** -/
theorem deficit_step_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F)
    (K : Config V → Config V → ℝ) (hK : ∀ x z, 0 ≤ K x z) (hrow : ∀ x, ∑ z, K x z = 1)
    (hcol : ∀ z, ∑ x, K x z = 1) (I : Finset V) (hI : ∀ x w, cylMass K x I w = (2 ^ #I)⁻¹)
    (ρ : U → Config V → ℝ) (hρ : IsJointLaw ρ) :
    deficit (pushKernel (fun x y => ∑ z, K x z * flipLaw p z y) ρ) ≤
      F (#Iᶜ : ℕ) 1 (deficit ρ) := by
  classical
  -- the ideal output `Z` and the noisy output `Y`
  set σ := pushKernel K ρ with hσdef
  have hσ : IsJointLaw σ := isJointLaw_pushKernel hρ hK hrow
  set τ := pushKernel (flipLaw p) σ with hτdef
  have hτeq : pushKernel (fun x y => ∑ z, K x z * flipLaw p z y) ρ = τ := by
    funext u y
    simp only [τ, σ, pushKernel, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  rw [hτeq]
  have hσρ : deficit σ ≤ deficit ρ := by
    unfold deficit
    linarith [condEnt_le_push hρ.nonneg K hK hrow hcol]
  -- the mass of the side variable
  set m : U → ℝ := fun u => ∑ x, ρ u x
  have hm : ∑ u, m u = 1 := hρ.sum_eq_one
  have hcardI : (Fintype.card (↥I → Bool) : ℝ)⁻¹ = (2 ^ #I)⁻¹ := by rw [card_fun_kept]
  have hlogI : logb 2 (Fintype.card (↥I → Bool)) = #I := by
    rw [logb_card_config, Fintype.card_coe]
  have hn : (Fintype.card V : ℝ) = #I + #Iᶜ := by
    rw [← card_add_card_compl I]; push_cast; ring
  have hW : (Fintype.card {x // x ∉ I} : ℝ) = #Iᶜ := by rw [card_not_mem]
  -- `Z_I` is uniform and independent of `U`
  have hσI : ∀ u a, ∑ w, σ u ((splitEquiv I).symm (a, w)) =
      m u * (Fintype.card (↥I → Bool) : ℝ)⁻¹ := by
    intro u a
    simp only [σ, pushKernel, m, hcardI]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_split_eq_cylMass I K x a (fun _ => false), hI]
  -- the chain rule for `Z`: `H(Z | U) = |I| + H(Z_{J₀} | U, Z_I)`
  set ρ' : U × (↥I → Bool) → ({x // x ∉ I} → Bool) → ℝ :=
    fun q w => σ q.1 ((splitEquiv I).symm (q.2, w))
  have hchainZ : condEnt σ = #I + condEnt ρ' := by
    rw [← condEnt_equiv_target (splitEquiv I) σ, condEnt_prod]
    have h1 : (fun u a => ∑ w, σ u ((splitEquiv I).symm (a, w))) =
        fun u (_ : ↥I → Bool) => m u * (Fintype.card (↥I → Bool) : ℝ)⁻¹ := by
      funext u a; exact hσI u a
    rw [h1, condEnt_uniform, hm, one_mul, hlogI]
  have hρ' : IsJointLaw ρ' := by
    refine ⟨fun q w => hσ.nonneg _ _, ?_⟩
    simp only [ρ']
    rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun u _ => ?_).trans hσ.sum_eq_one
    exact (sum_split I (σ u)).symm
  have hdefρ' : deficit ρ' = deficit σ := by
    unfold deficit
    rw [hW, hchainZ, hn]
    ring
  -- the chain rule for `Y`: `H(Y | U) = |I| + H(Y_{J₀} | U, Y_I)`
  have hτI : ∀ u b, ∑ w', τ u ((splitEquiv I).symm (b, w')) =
      m u * (Fintype.card (↥I → Bool) : ℝ)⁻¹ := by
    intro u b
    have e1 : ∀ w', τ u ((splitEquiv I).symm (b, w')) =
        ∑ a, ∑ w, σ u ((splitEquiv I).symm (a, w)) * (flipLaw p a b * flipLaw p w w') := by
      intro w'
      simp only [τ, pushKernel]
      rw [sum_split I]
      simp_rw [flipLaw_split]
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ a, ∑ w', ∑ w, σ u ((splitEquiv I).symm (a, w)) * (flipLaw p a b * flipLaw p w w') =
        (∑ w, σ u ((splitEquiv I).symm (a, w))) * flipLaw p a b := by
      intro a
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      simp_rw [← mul_assoc, ← mul_sum]
      rw [sum_flipLaw, mul_one]
    simp_rw [e2, hσI, ← mul_sum]
    rw [show ∑ a, flipLaw p a b = 1 by simp_rw [flipLaw_comm p _ b]; exact sum_flipLaw p b,
      mul_one]
  set τ'' : U × (↥I → Bool) → ({x // x ∉ I} → Bool) → ℝ :=
    fun q w' => τ q.1 ((splitEquiv I).symm (q.2, w'))
  have hchainY : condEnt τ = #I + condEnt τ'' := by
    rw [← condEnt_equiv_target (splitEquiv I) τ, condEnt_prod]
    have h1 : (fun u b => ∑ w', τ u ((splitEquiv I).symm (b, w'))) =
        fun u (_ : ↥I → Bool) => m u * (Fintype.card (↥I → Bool) : ℝ)⁻¹ := by
      funext u b; exact hτI u b
    rw [h1, condEnt_uniform, hm, one_mul, hlogI]
  -- `Y_I` is a noisy copy of `Z_I`: a garbling of the side information `(U, Z_I)`
  set μ := flipOut p ρ'
  have hgarble : condEnt μ ≤ condEnt τ'' := by
    have hμ : ∀ q w', 0 ≤ μ q w' := flipOut_nonneg hp0 hp1 hρ'.nonneg
    have h := condEnt_le_garble hμ
      (fun (q q' : U × (↥I → Bool)) => if q'.1 = q.1 then flipLaw p q.2 q'.2 else 0)
      (fun q q' => by split_ifs; exacts [flipLaw_nonneg hp0 hp1 _ _, le_rfl])
      (fun q => by
        rw [sum_prod_ite_fst q.1 (fun q' => flipLaw p q.2 q'.2)]
        exact sum_flipLaw p q.2)
    refine h.trans (le_of_eq ?_)
    congr 1
    funext q' w'
    simp_rw [ite_mul, zero_mul]
    rw [sum_prod_ite_fst' q'.1 (fun q => flipLaw p q.2 q'.2 * μ q w')]
    simp only [μ, τ'', flipOut, pushKernel, ρ', τ]
    rw [sum_split I]
    simp only [flipLaw_split]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by ring
  -- (mgl) on the `N` remaining coordinates with side information `(U, Z_I)`
  have hmgl := hF (U × (↥I → Bool)) {x // x ∉ I} ρ' hρ'
  rw [hdefρ', hW] at hmgl
  have hstep : deficit τ ≤ deficit μ := by
    unfold deficit
    rw [hchainY, hn, hW]
    linarith
  have hσ0 := deficit_nonneg hσ
  have hρ0 := deficit_nonneg hρ
  calc deficit τ ≤ deficit μ := hstep
    _ ≤ F (#Iᶜ : ℕ) 1 (deficit σ) := hmgl
    _ ≤ F (#Iᶜ : ℕ) 1 (deficit ρ) :=
        hmono _ 1 (Nat.cast_nonneg _) hσ0 hρ0 hσρ

end Lemma

end Irrev.Bridge.Local
