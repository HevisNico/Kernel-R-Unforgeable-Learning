import IrrevBridgeLocalLemma

/-! # Lemma 3 on the graph, eq. (peeling) and the iteration over `T` steps

Sections "Dynamics, messages and preparation" and "An effective number of sites for every input
law" of `bridge.tex`.

* Model (dyn): `IsFlipSystem G R p P uniformLaw` (the capacity part's model (1): an ideal local
  update `Z_i = f_i(X_{B_R(i)}, U_{B_R(i)})` with fresh site seeds, then independent rate-`p`
  flips, `Y_i = Z_i ⊕ E_i`; `uP = u` is stationarity of the uniform law) and the `k`-wise privacy
  (privacy) `Private k P`.
* The partition is the removal partition `IsRemoval G a k c S` of the capacity part (peeling at
  threshold `a` with parts of at most `k` sites); `I = keptInterior G R c S = ⋃_F I_F`,
  `I_F = {i : B_R(i) ⊆ F}`, and `J₀ = missing G R c S = V \ I`, `N = |J₀|`.
* `lemma3`: **Lemma 3, eq. (local)**, `𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))` for every law of `(U, X)`
  before a fresh transition, both deficits on all `n` coordinates.
* `card_missing_le'`: **eq. (peeling)**, `N ≤ (s_{a,k}(G) + 2 v_R a) n`, `v_R = (D+1)^R`.
* `lemma3_peeling`: the two together, for one partition used for the entire run.
* `deficit_iterate_le`, `deficit_iterate_le_curve`: iteration over `T` steps of the
  time-homogeneous chain, `𝖣(X_T | M) ≤ (F_{N,1})^T(𝖣(X_0 | M)) = F_{N,T}(𝖣(X_0 | M))` (the last
  equality by eq. (semigroup)).
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real Irrev Irrev.Positive Irrev.Cap.Upper

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]

/-! ## Lemma 3 -/

section Graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {R k : ℕ}

/-- **Lemma 3, eq. (local).** For the local dynamics (dyn) with `uP = u` and `k`-wise privacy
(privacy), `p ≠ 1/2`, the removal partition `(c, S)`, and every law of `(U, X)` before a fresh
transition, `𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))` with `N = |J₀|` (deficits on all `n` coordinates). -/
theorem lemma3 {p : ℝ} (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ}
    (hF : GerberBound.{max u v, v} p F) (hmono : CurveMono F) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P) {a : ℝ} {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) {U : Type u} [Fintype U]
    (ρ : U → Config V → ℝ) (hρ : IsJointLaw ρ) :
    deficit (pushKernel P ρ) ≤ F #(missing G R c S) 1 (deficit ρ) := by
  obtain ⟨T, hp0, hp1, hker, hst⟩ := hsys
  subst hker
  have hP : (flipDyn T p hp0 hp1).kernel = fun x y => ∑ z, T.kernel x z * flipLaw p z y := by
    funext x y; exact flipDyn_kernel T hp0 hp1 x y
  have hI := ideal_kept_uniform T hp0 hp1 hp hpriv hrem
  rw [hP]
  exact deficit_step_le hp0 hp1 hF hmono T.kernel T.kernel_nonneg T.sum_kernel
    (ideal_col_sum T hp0 hp1 hp hst) (keptInterior G R c S) hI ρ hρ

/-- **Eq. (peeling)**: `N / n ≤ s_{a,k}(G) + 2 v_R a`, written `N ≤ (s_{a,k}(G) + 2 v_R a) n`. -/
theorem card_missing_le' {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) :
    (#(missing G R c S) : ℝ) ≤ (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V :=
  card_missing_le hD ha hrem

/-- **Lemma 3 with eq. (peeling)**: one partition, depending only on `G, a, k, R`, serves every
system, every law and every step. -/
theorem lemma3_peeling {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    ∃ N : ℕ, (N : ℝ) ≤ (sFrac G a k + 2 * (D + 1) ^ R * a) * Fintype.card V ∧
      ∀ {p : ℝ}, p ≠ 1 / 2 → ∀ {F : ℝ → ℕ → ℝ → ℝ}, GerberBound.{max u v, v} p F → CurveMono F →
        ∀ {P : Config V → Config V → ℝ}, IsFlipSystem G R p P uniformLaw → Private k P →
          ∀ (U : Type u) [Fintype U] (ρ : U → Config V → ℝ), IsJointLaw ρ →
            deficit (pushKernel P ρ) ≤ F N 1 (deficit ρ) := by
  obtain ⟨c, S, hrem⟩ := exists_removal (G := G) a hk
  exact ⟨#(missing G R c S), card_missing_le hD ha hrem,
    fun hp _ hF hmono _ hsys hpriv U _ ρ hρ => lemma3 hp hF hmono hsys hpriv hrem ρ hρ⟩

end Graph

/-! ## Iteration over `T` steps -/

section Iterate

variable {U : Type u} [Fintype U]

theorem isJointLaw_iterate {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {φ : U → Config V → ℝ} (hφ : IsJointLaw φ) (T : ℕ) :
    IsJointLaw ((pushKernel P)^[T] φ) := by
  induction T with
  | zero => exact hφ
  | succ T ih =>
    rw [Function.iterate_succ_apply']
    exact isJointLaw_pushKernel ih hP hP1

/-- Iteration of a one-step bound along the time-homogeneous chain:
`𝖣(X_T | M) ≤ f^T(𝖣(X_0 | M))` for a curve `f` nondecreasing on `z ≥ 0`. -/
theorem deficit_iterate_le {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    (hstep : ∀ φ : U → Config V → ℝ, IsJointLaw φ → deficit (pushKernel P φ) ≤ f (deficit φ))
    {φ : U → Config V → ℝ} (hφ : IsJointLaw φ) (T : ℕ) :
    deficit ((pushKernel P)^[T] φ) ≤ f^[T] (deficit φ) := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hT := isJointLaw_iterate hP hP1 hφ T
    have h0 := deficit_nonneg hT
    exact (hstep _ hT).trans (hf h0 (h0.trans ih) ih)

/-- **`T` steps**: `𝖣(X_T | M) ≤ F_{N,T}(𝖣(X_0 | M))` for `T ≥ 1`, from Lemma 3, the
monotonicity of the curve and eq. (semigroup). -/
theorem deficit_iterate_le_curve {G : SimpleGraph V} [DecidableRel G.Adj] {R k : ℕ} {p : ℝ}
    (hp : p ≠ 1 / 2) {F : ℝ → ℕ → ℝ → ℝ} (hF : GerberBound.{max u v, v} p F)
    (hmono : CurveMono F) (hsemi : CurveSemigroup F) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Private k P) {a : ℝ} {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) {φ : U → Config V → ℝ} (hφ : IsJointLaw φ)
    {T : ℕ} (hT : 1 ≤ T) :
    deficit ((pushKernel P)^[T] φ) ≤ F #(missing G R c S) T (deficit φ) := by
  obtain ⟨T', hp0, hp1, hker, _⟩ := id hsys
  have hP : ∀ x y, 0 ≤ P x y := fun x y => hker ▸ (flipDyn T' p hp0 hp1).kernel_nonneg x y
  have hP1 : ∀ x, ∑ y, P x y = 1 := fun x => hker ▸ (flipDyn T' p hp0 hp1).sum_kernel x
  have h := deficit_iterate_le hP hP1 (hmono _ 1 (Nat.cast_nonneg _))
    (fun ψ hψ => lemma3 hp hF hmono hsys hpriv hrem ψ hψ) hφ T
  rwa [hsemi.iterate (Nat.cast_nonneg _) (deficit_nonneg hφ) hT] at h

end Iterate

end Irrev.Bridge.Local
