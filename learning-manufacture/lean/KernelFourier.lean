module

public import KernelSampling

/-! A surjective linear image of a small-bias source has little mass at zero. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Sampling
open scoped BigOperators Classical
variable {F E V Y : Type} [Field F] [Fintype F]
  [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup Y] [Module F Y] [Fintype Y]
variable {Ω T : Type} [Fintype Ω] [AddCommGroup T] [Module F T]
  {χ : AddChar F ℂ} {ε : ℝ} {C : Ω → T}

def Fooled (χ : AddChar F ℂ) (C : Ω → T) (ε : ℝ) :=
  ∀ l : T →ₗ[F] F, l ≠ 0 → ‖𝔼 s, χ (l (C s))‖ ≤ ε

omit [Fintype V] [Fintype F] in
theorem pullback (bias : Fooled χ C ε) (L : T →ₗ[F] V) (onto : Function.Surjective L) :
    Fooled χ (fun s => L (C s)) ε := by
  intro l ne
  apply bias (l.comp L)
  intro h
  apply ne
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := onto v
  exact DFunLike.congr_fun h x

theorem orthogonal (hχ : χ ≠ 0) (v : V) :
    (𝔼 l : V →ₗ[F] F, χ (l v)) = if v = 0 then 1 else 0 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [ite_eq_right hv]
  let L : (V →ₗ[F] F) →ₗ[F] F := { toFun := fun l => l v
                                   map_add' := fun _ _ => rfl
                                   map_smul' := fun _ _ => rfl }
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hv
  have ne : L ≠ 0 := fun h => one_ne_zero (hl.symm.trans (DFunLike.congr_fun h l))
  exact cancel χ (fun l : V →ₗ[F] F => l v) hχ L ne id
    (by intro x w; exact add_sub_cancel_left _ _)

variable [Nonempty Ω]

theorem zero_bound (hχ : χ ≠ 0) {X : Ω → V} (bias : Fooled χ X ε) (pos : 0 ≤ ε) :
    prob (fun s => X s = 0) ≤ (Fintype.card V : ℝ)⁻¹ + ε := by
  have eq : (↑(prob (fun s => X s = 0)) : ℂ) =
      𝔼 l : V →ₗ[F] F, 𝔼 s, χ (l (X s)) := by
    rw [Finset.expect_comm]
    simp_rw [orthogonal hχ]
    rw [gate,mul_one]
  have aux : (𝔼 l : V →ₗ[F] F, if l = 0 then (1:ℝ) else 0) = (Fintype.card V : ℝ)⁻¹ := by
    simp [Finset.expect_eq_sum_div_card,maps_card,Module.card_eq_pow_finrank (K := F) (V := V)]
  have l (r : ℝ) : r ≤ ‖(r : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  refine (l _).trans ?_
  rw [eq]
  refine (norm_avg _).trans ?_
  rw [← aux,← Fintype.expect_const (ι := V →ₗ[F] F) ε,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ => ?_
  by_cases h : l = 0
  · simpa [h] using pos
  simpa [h] using bias l h

def test (L : T →ₗ[F] (V →ₗ[F] Y)) (U : E →ₗ[F] V) :
    T →ₗ[F] (E →ₗ[F] Y) where
  toFun x := (L x).comp U
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

omit [Fintype E] [Fintype V] [Fintype Y] [Fintype F] in
theorem test_onto {L : T →ₗ[F] (V →ₗ[F] Y)} (onto : Function.Surjective L)
    {U : E →ₗ[F] V} (inj : Function.Injective U) : Function.Surjective (test L U) := by
  obtain ⟨P,h⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  intro M
  obtain ⟨x,e⟩ := onto (M.comp P)
  exact ⟨x,by change (L x).comp U = M; rw [e,LinearMap.comp_assoc,h]; rfl⟩

omit [Fintype V] in
theorem upper (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    {L : T →ₗ[F] (V →ₗ[F] Y)} (onto : Function.Surjective L) (U : E →ₗ[F] V) :
    prob (fun s => pass (L (C s)) U) ≤
      ((Fintype.card Y : ℝ)^Module.finrank F E)⁻¹ + ε := by
  by_cases inj : Function.Injective U
  · have t := zero_bound hχ (pullback bias (test L U) (test_onto onto inj)) pos
    rw [maps_card,Nat.cast_pow] at t
    simpa only [pass,inj,true_and,test,LinearMap.coe_mk,AddHom.coe_mk] using t
  have e : (fun s => pass (L (C s)) U) = (fun _ : Ω => False) := by
    funext s
    simp [pass,inj]
  rw [e]
  have z := real_gate (fun _ : Ω => False) 1
  simp only [ite_false,Fintype.expect_const,mul_one] at z
  rw [← z]
  positivity

end ProbeBounds.Sampling
