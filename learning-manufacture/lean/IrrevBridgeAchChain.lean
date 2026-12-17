import IrrevBridgeAchChainScheme
import IrrevBridgeArrow

/-! # The graph side of the attainability

Sections "Local masks on almost all of the expanding part", "From the matrix to an autonomous
memory" and "The effective observations at each deadline" of `bridge.tex`: every effective code
on the active sites is realized by a scheme of the model (dyn) on the graph, with the same errors
and the expected costs.

The rule is the masked rule of the capacity construction (`cycIdeal`): on a layout
`e : V ≃ (Fin 3 × Fin m) ⊕ Rs` with sources `B` and a matrix `A₁`, the active site `(i, t)`
reads `X_{(πg i, t)}` and adds `(A₁ S_i)_t` for fresh source bits `S_i`, one source word per
coordinate group; reset sites get fresh fair bits; final flips of rate `p` everywhere.

* `maskMap A₁`, `maskSub A₁`: the masks `(A₁ S_0, A₁ S_1, A₁ S_2)` and the subspace `W` they
  span; `finrank_maskSub_le`: `dim W ≤ 3 dim im A₁`; `invW_maskSub`: `L₀ W = W`.
* `sum_linearMap_unif`: the image of a uniform law under a linear map is uniform on the range.
* `prod_noiseLaw`: the three independent noise words `A₁ U_i + E_i` form the noise `nz W p` of
  the effective channel.
* `splitKernel_layout`: the rule is the rule (construction) after splitting the configurations
  into the active word and the reset bits (`layoutSp`), for Copy (`πg = 1`) and Cycle.
* `realize_on_graph`: **the graph side of the attainability.** For `D ≥ 1`, `a > 0`,
  `0 < η < 1/4`, `0 < p < 1/2` there are `K₀`, `R` and `C ≥ 1` such that on every graph of
  maximum degree at most `D`, for `K ≥ K₀` and nonempty `S` satisfying (expansion), there are
  `(1 - η)(|S| - 2|S|/(K+1)) ≤ 3m ≤ |S|` active sites, a subspace `W` with `dim W ≤ η 3m` and one
  system `P` of (dyn) at radius `R` with `uP = u` and (privacy) at width `⌊K/C⌋` such that every
  effective code (any deadlines, prepared sets of the same size `c`, word decoders) is a
  `DeadlineScheme` with the system `P`, the errors `effErrs W p` of the code and both costs
  `3m - log₂ c`.
* `realize_on_graph_storage`: the same for one deadline with `StorageScheme`.
-/

noncomputable section

open scoped Matrix

namespace Irrev.Bridge.Ach.Chain

open Finset Real Irrev Irrev.Cap Irrev.Network

/-! ## The image of a uniform law under a linear map -/

section Image

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
  [Fintype M]

/-- The image of the uniform law under a linear map is uniform on its range. -/
theorem sum_linearMap_unif (Φ : M →ₗ[ZMod 2] Word ι) (f : Word ι → ℝ) :
    ∑ u, (Fintype.card M : ℝ)⁻¹ * f (Φ u) = ∑ w, unifSub (LinearMap.range Φ) w * f w := by
  classical
  rw [← Finset.sum_fiberwise univ Φ (fun u => (Fintype.card M : ℝ)⁻¹ * f (Φ u))]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
  unfold unifSub
  split_ifs with hw
  · have hfib := Matrix.card_fiber_mul_card Φ.rangeRestrict Φ.surjective_rangeRestrict ⟨w, hw⟩
    have hset : (univ.filter fun u => Φ.rangeRestrict u = ⟨w, hw⟩) =
        univ.filter fun u => Φ u = w := by
      ext u
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff, LinearMap.codRestrict_apply,
        LinearMap.rangeRestrict]
    rw [hset] at hfib
    have hR : (0 : ℝ) < Fintype.card (LinearMap.range Φ) := by
      exact_mod_cast Fintype.card_pos
    have hfib' : ((univ.filter fun u => Φ u = w).card : ℝ) *
        Fintype.card (LinearMap.range Φ) = Fintype.card M := by exact_mod_cast hfib
    have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    have hF : ((univ.filter fun u => Φ u = w).card : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hfib'
      exact hM.ne' hfib'.symm
    rw [Nat.card_eq_fintype_card, ← hfib']
    field_simp
  · have : (univ.filter fun u => Φ u = w) = ∅ :=
      filter_eq_empty_iff.2 fun u _ h => hw ⟨u, h⟩
    rw [this, card_empty, Nat.cast_zero, zero_mul, zero_mul]

end Image

/-! ## The mask space -/

section Mask

variable {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (A₁ : Matrix (Fin m) β (ZMod 2))

/-- The masks of the rule: `A₁` applied to independent source words, one per coordinate group. -/
def maskMap : (Fin 3 → β → ZMod 2) →ₗ[ZMod 2] Word (Fin 3 × Fin m) where
  toFun U q := (A₁ *ᵥ U q.1) q.2
  map_add' U U' := by
    funext q
    simp [Matrix.mulVec_add]
  map_smul' c U := by
    funext q
    simp [Matrix.mulVec_smul]

/-- The mask space `W`: the words whose three groups lie in the image of `A₁`. -/
def maskSub : Submodule (ZMod 2) (Word (Fin 3 × Fin m)) := LinearMap.range (maskMap A₁)

omit [DecidableEq β] in
theorem mem_maskSub (w : Word (Fin 3 × Fin m)) :
    w ∈ maskSub A₁ ↔ ∀ i, (fun t => w (i, t)) ∈ LinearMap.range A₁.mulVecLin := by
  constructor
  · rintro ⟨U, rfl⟩ i
    exact ⟨U i, rfl⟩
  · intro h
    choose U hU using h
    exact ⟨U, funext fun q => congrFun (hU q.1) q.2⟩

omit [DecidableEq β] in
/-- `L₀ W = W` for the permutation `(i, t) ↦ (πg i, t)` of the active sites. -/
theorem invW_maskSub (πg : Equiv.Perm (Fin 3)) :
    InvW (maskSub A₁) (Equiv.prodCongr πg (Equiv.refl (Fin m))) := by
  intro w
  rw [mem_maskSub, mem_maskSub]
  constructor
  · intro h i
    have := h (πg.symm i)
    simpa using this
  · intro h i
    exact h (πg i)

omit [DecidableEq β] in
/-- `dim W ≤ 3 dim im A₁`. -/
theorem finrank_maskSub_le :
    Module.finrank (ZMod 2) (maskSub A₁) ≤
      3 * Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) := by
  let g : maskSub A₁ → Fin 3 → LinearMap.range A₁.mulVecLin := fun w i =>
    ⟨fun t => (w : Word (Fin 3 × Fin m)) (i, t), (mem_maskSub A₁ w).1 w.2 i⟩
  have hg : Function.Injective g := by
    intro w w' h
    refine Subtype.ext (funext fun q => ?_)
    have := congrArg Subtype.val (congrFun h q.1)
    exact congrFun this q.2
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range A₁.mulVecLin),
    Nat.card_zmod, ← pow_mul] at hcard
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard
  linarith

/-- **The noise of the rule**: the three independent noise words `A₁ U_i + E_i` form the noise
`w ⊕ e` of the effective channel, `w` uniform on `W`. -/
theorem prod_noiseLaw (p : ℝ) (v : Word (Fin 3 × Fin m)) :
    ∏ i, Matrix.noiseLaw A₁ (Matrix.bernProd p) (fun t => v (i, t)) = nz (maskSub A₁) p v := by
  classical
  unfold Matrix.noiseLaw
  rw [Fintype.prod_sum]
  have hterm : ∀ U : Fin 3 → β → ZMod 2,
      ∏ i, ((2 : ℝ) ^ Fintype.card β)⁻¹ * Matrix.bernProd p ((fun t => v (i, t)) - A₁ *ᵥ U i) =
        (Fintype.card (Fin 3 → β → ZMod 2) : ℝ)⁻¹ * bern p (v - maskMap A₁ U) := by
    intro U
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    congr 1
    · push_cast
      rw [inv_pow, ← pow_mul]
    · unfold bern Matrix.bernProd
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => prod_congr rfl fun t _ => ?_
      change (if v (i, t) - (A₁ *ᵥ U i) t = 1 then p else 1 - p) =
        if v (i, t) - (A₁ *ᵥ U i) t = 0 then 1 - p else p
      rcases zmod2_cases (v (i, t) - (A₁ *ᵥ U i) t) with h | h <;> rw [h] <;> simp
  rw [sum_congr rfl fun U _ => hterm U]
  exact sum_linearMap_unif (maskMap A₁) (fun w => bern p (v - w))

end Mask

/-! ## The rule on a layout -/

section Layout

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type} [Fintype Rs] [DecidableEq Rs]

/-- A configuration as its word on the active sites and its bits on the reset sites. -/
def layoutSp (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) : Config V ≃ Word (Fin 3 × Fin m) × (Rs → ZMod 2) :=
  (cfgWord e).trans (Equiv.sumArrowEquivProdArrow _ _ _)

variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
  {G : SimpleGraph V} {R : ℕ} {πg : Equiv.Perm (Fin 3)}
  {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
  {hsrc : ∀ (q : Fin 3 × Fin m) (c : B), A₁ q.2 c ≠ 0 → InBall G R (e.symm (.inl q)) c}
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- **The masked rule is the rule (construction)**: on the active sites
`X_{t+1} = L₀ X_t ⊕ U_t ⊕ E_t` with `L₀ x = x ∘ (πg × id)` and `U_t` uniform on `W = maskSub A₁`;
the reset sites get fair bits. -/
theorem splitKernel_layout :
    SplitKernel (layoutSp e) (maskSub A₁) p (Equiv.prodCongr πg (Equiv.refl (Fin m)))
      (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel := by
  intro x y
  rw [cycKernel_groups e B A₁ hp0 hp1, Fintype.card_fun, ZMod.card, ← prod_noiseLaw]
  push_cast
  rw [one_div, inv_pow]
  rfl

end Layout

end Irrev.Bridge.Ach.Chain

/-! ## Every effective code on the active sites is a scheme on the graph -/

namespace Irrev.Bridge.Ach

open Finset Real Irrev Irrev.Cap Irrev.Network Irrev.Bridge.Ach.Chain

/-- **The graph side of the attainability** (Sections "Local masks on almost all of the expanding
part" to "The effective observations at each deadline"). Fix `D ≥ 1`, `a > 0`, `0 < η < 1/4`
and `0 < p < 1/2`. There are `K₀`, a radius `R` and `C ≥ 1` such that on every graph of maximum
degree at most `D`, for every `K ≥ K₀` and every nonempty `S` satisfying (expansion) at `(a, K)`,
there are `m` disjoint triples in `S`, `(1 - η)(|S| - 2|S|/(K+1)) ≤ 3m ≤ |S|`, a subspace `W`
of the words on the `3m` active sites with `dim W ≤ η · 3m`, and one system `P` of (dyn) at
radius `R` (the masked Cycle rule with final flips) with `uP = u` and (privacy) at width
`⌊K/C⌋`, such that for every
list `L` of pairs `(|M_i|, Δ_i)` (`|M_i| ≥ 1`, `Δ_i ≥ 1`), all prepared sets `prep a` of the same
size `c > 0` and all word decoders `ds`, some `DeadlineScheme` with the system `P` has the errors
`effErrs W p L 0 (prepJoint prep) ds` of the word code on the effective channel (eq. (effective))
and both costs (average) and (peak) equal to `3m - log₂ c`. -/
theorem realize_on_graph (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < 1 / 4) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ K₀ R C : ℕ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
      ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → S.Nonempty → LocallyExpanding G a K S →
      ∃ (m : ℕ) (W : Submodule (ZMod 2) (Word (Fin 3 × Fin m)))
        (P : Config V → Config V → ℝ),
        (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧ 3 * m ≤ #S ∧
        (Module.finrank (ZMod 2) W : ℝ) ≤ η * (3 * m) ∧
        Upper.IsFlipSystem G R p P uniformLaw ∧ Local.Private (K / C) P ∧
        ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, 0 < x.1) → (∀ x ∈ L, 1 ≤ x.2) →
          ∀ (prep : Msg L → Finset (Word (Fin 3 × Fin m))) {c : ℕ}, 0 < c →
          (∀ a, #(prep a) = c) → ∀ ds : WDecs (Fin 3 × Fin m) L,
          ∃ s : DeadlineScheme G p R (K / C) L, s.P = P ∧
            s.errs = effErrs W p L 0 (prepJoint prep) ds ∧
            ∀ cc : PrepCost, s.cost cc = 3 * m - logb 2 c := by
  obtain ⟨K₀, r, C, hC1, -, h4⟩ := lemma4.{0} D hD0 ha hη0 hη
  refine ⟨K₀, r + 4, C, hC1, ?_⟩
  intro V _ _ G _ hD K S hK hSne hS
  classical
  obtain ⟨P, hP, h11, -, -, -, B, -, -, A, -, hA4, hind, hrank⟩ := h4 G hD K S hK hSne hS
  obtain ⟨Rs, _, _, e, A₁, hτ, hsrc, hind', hrank'⟩ := exists_layout hP A hA4
  have hp1 : p < 1 := by linarith
  have hd : (Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) : ℝ) ≤ η * #P := by
    rw [hrank']; exact hrank
  have hA₁ := hind' _ hind
  have hfresh := kWiseFresh_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le hA₁
  have hsys := isFlipSystem_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le
  have hpriv := private_of_kWiseFresh hfresh.1
  have hsplit := splitKernel_layout e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le
  have hW : (Module.finrank (ZMod 2) (maskSub A₁) : ℝ) ≤ η * (3 * #P) := by
    have h3 : (Module.finrank (ZMod 2) (maskSub A₁) : ℝ) ≤
        3 * Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) := by
      exact_mod_cast finrank_maskSub_le A₁
    linarith
  have hle : 3 * #P ≤ #S := by
    have := hP.card_sdiff_add
    omega
  refine ⟨#P, maskSub A₁, _, h11, hle, hW, hsys, hpriv, fun L hw hg prep c hc0 hc ds => ?_⟩
  obtain ⟨s, hsP, herrs, hcost⟩ := exists_deadlineScheme G hsys hpriv (invW_maskSub A₁ cycPerm)
    hsplit L hw hg prep hc0 hc ds
  refine ⟨s, hsP, herrs, fun cc => ?_⟩
  rw [hcost cc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

/-- **The graph side of the attainability, one deadline** (Theorem 1): with the system `P` of
`realize_on_graph`, every effective code for one deadline `T ≥ 1` (`M ≥ 1` messages) is a
`StorageScheme` with the system `P`, `M` messages, error at `T` equal to the effective error and
both costs `3m - log₂ c`. -/
theorem realize_on_graph_storage (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < 1 / 4) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ K₀ R C : ℕ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
      ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → S.Nonempty → LocallyExpanding G a K S →
      ∃ (m : ℕ) (W : Submodule (ZMod 2) (Word (Fin 3 × Fin m)))
        (P : Config V → Config V → ℝ),
        (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧ 3 * m ≤ #S ∧
        (Module.finrank (ZMod 2) W : ℝ) ≤ η * (3 * m) ∧
        Upper.IsFlipSystem G R p P uniformLaw ∧ Local.Private (K / C) P ∧
        ∀ (M T : ℕ), 0 < M → 1 ≤ T →
          ∀ (prep : Msg [(M, T)] → Finset (Word (Fin 3 × Fin m))) {c : ℕ}, 0 < c →
          (∀ a, #(prep a) = c) → ∀ ds : WDecs (Fin 3 × Fin m) [(M, T)],
          ∃ s : StorageScheme G p R (K / C), s.M = M ∧ s.P = P ∧
            [s.err T] = effErrs W p [(M, T)] 0 (prepJoint prep) ds ∧
            ∀ cc : PrepCost, s.cost cc = 3 * m - logb 2 c := by
  obtain ⟨K₀, R, C, hC1, h⟩ := realize_on_graph D hD0 ha hη0 hη hp0 hp
  refine ⟨K₀, R, C, hC1, ?_⟩
  intro V _ _ G _ hD K S hK hSne hS
  obtain ⟨m, W, P, hm, hmS, hW, hsys, hpriv, hall⟩ := h G hD K S hK hSne hS
  refine ⟨m, W, P, hm, hmS, hW, hsys, hpriv, fun M T hM hT prep c hc0 hc ds => ?_⟩
  obtain ⟨s, hsP, herrs, hcost⟩ := hall [(M, T)] (by simpa using hM) (by simpa using hT) prep
    hc0 hc ds
  refine ⟨toStorage s, rfl, hsP, ?_, fun cc => (cost_toStorage s cc).trans (hcost cc)⟩
  rw [← errs_toStorage, herrs]

end Irrev.Bridge.Ach
