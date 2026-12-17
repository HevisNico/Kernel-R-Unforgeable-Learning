import IrrevBridgeConverse
import IrrevBridgeGerber
import IrrevCapQuant

/-! # Joining the entropy curve and the localized converse

Assembly of the converse of `bridge.tex` ("The cost of hidden memory on graphs"), first step.
The localized part (`Irrev.Bridge.Local`) proves Lemma 3, its iteration and the weak (Fano)
converse for an abstract curve `F` subject to six named interface propositions (eq. (mgl), the
monotonicity, eq. (semigroup), homogeneity, monotonicity in the size and the saturation value).
The entropy-curve part proves all of them for the paper's curve `F_{s,t}` of eq. (function),
`curveF p`. This file discharges the six interfaces and restates the results of the localized
part without any interface hypothesis.

* `local_gerberBound`, `local_curveMono`, `local_curveSemigroup`, `local_curveHomog`,
  `local_curveMonoSize`, `local_curveSaturation`: the six interfaces for `F = curveF p`.
* `lemma3_curveF`: **Lemma 3, eq. (local)**, `𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))` for every law of
  `(U, X)` before a fresh transition, with `N = |J₀|` from the removal partition.
* `deficit_iterate_curveF`: `𝖣(X_T | U) ≤ F_{N,T}(𝖣(X_0 | U))` for `T ≥ 1`.
* `converse_site`: the weak converse on one graph per site, with eq. (peeling) in the form of the
  geometry part, `s_{a,k}(G) = sAK G a k`:
  `(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)` for every `B ≥ B_avg`.
* `converse_site_sat`: the same with the saturated value `(s_{a,k}(G) + 2 v_R a)(1 - h(p_T))`.
* `recur_link_curveF`: one link of the recursion (recur), weak form, for the paper's curve.
-/

noncomputable section

namespace Irrev.Bridge

open Finset Real Irrev Irrev.Positive Irrev.Cap Irrev.Cap.Upper

universe u v

/-! ## The six interfaces for the paper's curve -/

section Interfaces

variable {p : ℝ}

/-- Eq. (mgl) in the form of the localized part's interface. -/
theorem local_gerberBound (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Local.GerberBound.{u, v} p (curveF p) := by
  intro U _ W _ _ φ hφ
  exact mgl_cent hp0 hp1 φ hφ.nonneg hφ.sum_eq_one

theorem local_curveMono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Local.CurveMono (curveF p) :=
  curveF_monotoneOn hp0 hp1

theorem local_curveSemigroup (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Local.CurveSemigroup (curveF p) :=
  curveF_semigroup' hp0 hp1

theorem local_curveHomog : Local.CurveHomog (curveF p) := curveF_homog

theorem local_curveMonoSize (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Local.CurveMonoSize (curveF p) :=
  curveF_monoSize hp0 hp1

theorem local_curveSaturation (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Local.CurveSaturation p (curveF p) :=
  curveF_saturation hp0 hp1

/-- The two forms of `p_t` agree. -/
theorem pT_eq_ptime (p : ℝ) (t : ℕ) : Local.pT p t = ptime p t := rfl

end Interfaces

/-! ## Lemma 3 and its iteration for the paper's curve -/

section Graph

variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R k : ℕ}

omit [DecidableRel G.Adj] in
theorem flipSystem_p_mem {p : ℝ} {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) : 0 ≤ p ∧ p ≤ 1 := by
  obtain ⟨_, hp0, hp1, -, -⟩ := hsys
  exact ⟨hp0, hp1⟩

/-- **Lemma 3, eq. (local)**, for the curve of eq. (function): for the dynamics (dyn) with
`uP = u` and the `k`-wise privacy (privacy), `p ≠ 1/2`, the removal partition `(c, S)` at
threshold `a` and every law of `(U, X)` before a fresh transition,
`𝖣(Y | U) ≤ F_{N,1}(𝖣(X | U))` with `N = |J₀|`, both deficits on all `n` coordinates. -/
theorem lemma3_curveF {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) {a : ℝ} {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) {U : Type u} [Fintype U]
    (ρ : U → Config V → ℝ) (hρ : Local.IsJointLaw ρ) :
    Local.deficit (Local.pushKernel P ρ) ≤
      curveF p #(missing G R c S) 1 (Local.deficit ρ) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  exact Local.lemma3 hp (local_gerberBound hp0 hp1) (local_curveMono hp0 hp1) hsys hpriv hrem
    ρ hρ

/-- `T` steps of the time-homogeneous chain: `𝖣(X_T | U) ≤ F_{N,T}(𝖣(X_0 | U))`, `T ≥ 1`. -/
theorem deficit_iterate_curveF {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) {a : ℝ} {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) {U : Type u} [Fintype U]
    {φ : U → Config V → ℝ} (hφ : Local.IsJointLaw φ) {T : ℕ} (hT : 1 ≤ T) :
    Local.deficit ((Local.pushKernel P)^[T] φ) ≤
      curveF p #(missing G R c S) T (Local.deficit φ) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  exact Local.deficit_iterate_le_curve hp (local_gerberBound hp0 hp1) (local_curveMono hp0 hp1)
    (local_curveSemigroup hp0 hp1) hsys hpriv hrem hφ hT

/-- **Eq. (peeling)** with the geometry part's `s_{a,k}(G)`: the removal partition at threshold
`a ≥ 0` and parts of at most `k ≥ 1` sites leaves `N ≤ (s_{a,k}(G) + 2 v_R a) n` sites. -/
theorem exists_partition {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    ∃ (c : V → V) (S : Finset V), IsRemoval G a k c S ∧
      (#(missing G R c S) : ℝ) ≤ (sAK G a k + 2 * (D + 1) ^ R * a) * Fintype.card V := by
  obtain ⟨c, S, hrem⟩ := exists_removal (G := G) a hk
  refine ⟨c, S, hrem, ?_⟩
  have h := Local.card_missing_le' (R := R) hD ha hrem
  rwa [sFrac_eq_sAK] at h

end Graph

/-! ## The weak converse on one graph -/

section Converse

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R k : ℕ} {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]

/-- **The weak converse on one graph, per site.** A message `M` uniform on `β`
(`m = log₂ |β|` bits), prepared laws `ν`, a decoder `dec` reading `X_T` with average error `ε`
and a budget `B ≥ B_avg` (in particular `B = B_avg` or `B = B_peak`) satisfy
`(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)` for every threshold `a ≥ 0`. -/
theorem converse_site [Nonempty V] {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) (hk : 1 ≤ k)
    {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {ν : β → Config V → ℝ}
    (hν : Local.IsPrep ν) {B : ℝ} (hB : Local.avgBudget ν ≤ B) (dec : Config V → β) {T : ℕ}
    (hT : 1 ≤ T) :
    (logb 2 (Fintype.card β) *
        (1 - Local.errProb dec ((Local.pushKernel P)^[T] (Local.prepLaw ν))) - 1) /
        Fintype.card V ≤
      curveF p (sAK G a k + 2 * (D + 1) ^ R * a) T (B / Fintype.card V) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  obtain ⟨c, S, hrem⟩ := exists_removal (G := G) a hk
  have h := Local.weak_converse_per_site hp (local_gerberBound hp0 hp1) (local_curveMono hp0 hp1)
    (local_curveSemigroup hp0 hp1) local_curveHomog (local_curveMonoSize hp0 hp1) hsys hpriv hD
    ha hrem hν hB dec hT
  rwa [sFrac_eq_sAK] at h

/-- **The weak converse on one graph, saturated form**: whatever the budget,
`(m(1 - ε) - 1)/n ≤ (s_{a,k}(G) + 2 v_R a)(1 - h(p_T))`. -/
theorem converse_site_sat [Nonempty V] {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) (hk : 1 ≤ k)
    {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {ν : β → Config V → ℝ}
    (hν : Local.IsPrep ν) (dec : Config V → β) {T : ℕ} (hT : 1 ≤ T) :
    (logb 2 (Fintype.card β) *
        (1 - Local.errProb dec ((Local.pushKernel P)^[T] (Local.prepLaw ν))) - 1) /
        Fintype.card V ≤
      (sAK G a k + 2 * (D + 1) ^ R * a) * (1 - binEntBits (ptime p T)) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  have h := converse_site hp hsys hpriv hk hD ha hν le_rfl dec hT
  have hs : 0 ≤ sAK G a k + 2 * (D + 1) ^ R * a := add_nonneg (sAK_nonneg a k) (by positivity)
  exact h.trans (curveF_le_sat hp0 hp1 hs T _)

/-- **One link of the recursion (recur), weak form**, for the paper's curve: for the law `ψ` of
`((M_i, M_{>i}), X_{T_{i-1}})` with `M_i` uniform on `β₁` and independent of `M_{>i}`, and a
decoder of `M_i` reading `X_{T_i}`, `T_i = T_{i-1} + Δ`, with average error `ε_i`,
`m_i(1 - ε_i) - 1 + 𝖣(X_{T_i} | M_{>i}) ≤ F_{N,Δ}(𝖣(X_{T_{i-1}} | M_i, M_{>i}))`. -/
theorem recur_link_curveF {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) {a : ℝ} {c : V → V}
    {S : Finset V} (hrem : IsRemoval G a k c S) {β₁ β₂ : Type} [Fintype β₁] [DecidableEq β₁]
    [Fintype β₂] {ψ : β₁ × β₂ → Config V → ℝ} (hψ : Local.IsJointLaw ψ)
    (hunif : ∀ b₁ b₂, ∑ x, ψ (b₁, b₂) x = (Fintype.card β₁ : ℝ)⁻¹ * ∑ b₁', ∑ x, ψ (b₁', b₂) x)
    (dec : Config V → β₁) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    logb 2 (Fintype.card β₁) *
        (1 - Local.errProb dec (Local.marg₁ ((Local.pushKernel P)^[Δ] ψ))) - 1 +
        Local.deficit (Local.marg₂ ((Local.pushKernel P)^[Δ] ψ)) ≤
      curveF p #(missing G R c S) Δ (Local.deficit ψ) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  exact Local.recur_link hp (local_gerberBound hp0 hp1) (local_curveMono hp0 hp1)
    (local_curveSemigroup hp0 hp1) hsys hpriv hrem hψ hunif dec hΔ

end Converse

end Irrev.Bridge
