import IrrevShareMaskLemma11

/-!
# Half reset on every edgeless graph with an even number of sites

"When does shared randomness change what a graph can hide?", section "Attaining both
time-asymmetry bounds":

> On the edgeless graph split the sites into equal halves and use
> `Y₀ = A₀U ⊕ E₀`, `Y₁ = X₁ ⊕ A₁U ⊕ E₁`. [...] Therefore
> `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`.

The construction of `IrrevShareMaskHalf` lives on the sites `Fin 2 × Fin m`. The family of all
edgeless graphs of Theorem 10 is indexed by sizes, so this module moves the construction to any
finite type `W` with `2m` elements, along a labelling `e : W ≃ Fin 2 × Fin m`: the projection
`Π₁` becomes `keepHalfAt e`, the mask `A` becomes `A.submatrix e id`, and the relabelled kernel
and stationary law are the original ones read through `e` (`boolKernel_keepHalfAt`,
`resetLaw_keepHalfAt`). Time asymmetry does not depend on the labels
(`timeAsymmetry_relabel`), while the shared-system and coin-record properties are proved again
on `W` from the generic statements of `IrrevShareMaskAffine` and `IrrevShareMaskHalf`.

## Definitions
* `relabelCfg e`: configurations on `W` read on `V` along `e : W ≃ V`, `x ↦ x ∘ e.symm`.
* `keepHalfAt e`: `Π₁` on `W`, keeping the sites `w` with `(e w).1 = 1`.

## Main results
* `timeAsymmetry_relabel`: `σ` is invariant under relabelling the sites.
* `noiseLaw_submatrix`, `rowsIndependent_submatrix`: the mask read through `e`.
* `halfReset_bound`: the bound of `Mask.halfReset_attains` for the explicit half-reset system.
* `halfReset_attains_relabel`: the half-reset rule on the edgeless graph on `W` is a shared system
  at every range under the bit budget `d`, with coin records at budget `k`, and
  `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`.
* `halfReset_le_asymSh_edgeless`: the same lower bound for `asymCoinSh` and `asymSh` under the
  finite condition of Lemma 11.
* `lemma11_halfReset_edgeless`: in the regime of Lemma 11 (`c` large, then `k` large), on every
  edgeless graph with `n = 2ck` sites under the bit budget `d = Lk`.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

/-! ## Relabelling the sites -/

section Relabel

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Configurations on `W` read on `V` along `e : W ≃ V`: `x ↦ x ∘ e.symm`. -/
def relabelCfg (e : W ≃ V) : Config W ≃ Config V := e.arrowCongr (Equiv.refl Bool)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem relabelCfg_apply (e : W ≃ V) (x : Config W) (v : V) :
    relabelCfg e x v = x (e.symm v) := rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem cz_relabelCfg (e : W ≃ V) (x : Config W) : cz (relabelCfg e x) = cz x ∘ e.symm := rfl

theorem sum_sum_relabel (e : W ≃ V) (f : Config V → Config V → ℝ) :
    ∑ x, ∑ y, f (relabelCfg e x) (relabelCfg e y) = ∑ x, ∑ y, f x y := by
  rw [← (relabelCfg e).sum_comp (fun x => ∑ y, f x y)]
  exact sum_congr rfl fun x _ => (relabelCfg e).sum_comp (f (relabelCfg e x))

/-- **Time asymmetry does not depend on the labels of the sites.** -/
theorem timeAsymmetry_relabel (e : W ≃ V) (P : Config V → Config V → ℝ) (π : Config V → ℝ) :
    timeAsymmetry (fun x y => P (relabelCfg e x) (relabelCfg e y)) (fun x => π (relabelCfg e x))
      = timeAsymmetry P π := by
  unfold timeAsymmetry jointLaw
  rw [Fintype.card_congr e]
  congr 1
  exact sum_sum_relabel e fun x y => π x * P x y * Real.logb 2 (π x * P x y / (π y * P y x))

variable {β : Type} [Fintype β] [DecidableEq β]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq β] in
theorem mulVec_submatrix_apply (A : Matrix V β (ZMod 2)) (e : W ≃ V) (u : β → ZMod 2) (w : W) :
    (A.submatrix e id *ᵥ u) w = (A *ᵥ u) (e w) := rfl

omit [DecidableEq V] [DecidableEq W] in
theorem bernProd_comp (e : W ≃ V) (p : ℝ) (f : V → ZMod 2) :
    Irrev.Matrix.bernProd p (f ∘ e) = Irrev.Matrix.bernProd p f := by
  unfold Irrev.Matrix.bernProd
  exact e.prod_comp fun i => if f i = 1 then p else 1 - p

omit [DecidableEq V] [DecidableEq W] in
/-- The noise word of the relabelled mask is the noise word read through `e`. -/
theorem noiseLaw_submatrix (A : Matrix V β (ZMod 2)) (e : W ≃ V) (p : ℝ) (z : W → ZMod 2) :
    Irrev.Matrix.noiseLaw (A.submatrix e id) (Irrev.Matrix.bernProd p) z =
      Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) (z ∘ e.symm) := by
  unfold Irrev.Matrix.noiseLaw
  refine sum_congr rfl fun u _ => ?_
  congr 1
  rw [← bernProd_comp e p (z ∘ e.symm - A *ᵥ u)]
  congr 1
  funext w
  simp only [Pi.sub_apply, Function.comp_apply, Equiv.symm_apply_apply, mulVec_submatrix_apply]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype β] [DecidableEq β] in
/-- Relabelling the rows keeps every set of at most `k` rows independent. -/
theorem rowsIndependent_submatrix {k : ℕ} {A : Matrix V β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (e : W ≃ V) :
    Irrev.Matrix.RowsIndependent k (A.submatrix e id) := by
  intro S hS
  have h := hA (S.map e.toEmbedding) (by rwa [card_map])
  let f : S → S.map e.toEmbedding := fun i => ⟨e i, mem_map_of_mem _ i.2⟩
  have hf : Function.Injective f := fun i j hij =>
    Subtype.ext (e.injective (congrArg Subtype.val hij))
  exact h.comp f hf

end Relabel

/-! ## The halves read through a labelling -/

section Halves

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] (e : W ≃ Fin 2 × Fin m)

/-- `Π₁` on `W`: keep the sites labelled in the second half, clear the others. -/
def keepHalfAt : Observer.Cfg W →+ Observer.Cfg W where
  toFun x w := if (e w).1 = 1 then x w else 0
  map_zero' := by
    funext w
    simp
  map_add' x y := by
    funext w
    simp only [Pi.add_apply]
    split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem keepHalfAt_apply (x : Observer.Cfg W) (w : W) :
    keepHalfAt e x w = if (e w).1 = 1 then x w else 0 := rfl

omit [Fintype W] [DecidableEq W] in
theorem keepHalfAt_keepHalfAt (x : Observer.Cfg W) :
    keepHalfAt e (keepHalfAt e x) = keepHalfAt e x := by
  funext w
  simp only [keepHalfAt_apply]
  split_ifs <;> rfl

omit [DecidableEq W] in
/-- `keepHalfAt e` reads only the site itself (range zero). -/
theorem keepHalfAt_local {G : SimpleGraph W} {R : ℕ} (v : W) (x x' : Observer.Cfg W)
    (h : ∀ w ∈ ball G R v, x w = x' w) : keepHalfAt e x v = keepHalfAt e x' v := by
  simp only [keepHalfAt_apply, h v (mem_ball_self G R v)]

variable {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq W] in
/-- The relabelled half-reset kernel is the half-reset kernel read through `e`. -/
theorem boolKernel_keepHalfAt (A : Matrix (Fin 2 × Fin m) β (ZMod 2)) (p : ℝ) (x y : Config W) :
    boolKernel (keepHalfAt e) (Irrev.Matrix.noiseLaw (A.submatrix e id)
        (Irrev.Matrix.bernProd p)) x y =
      boolKernel keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))
        (relabelCfg e x) (relabelCfg e y) := by
  unfold boolKernel
  rw [noiseLaw_submatrix, cz_relabelCfg, cz_relabelCfg]
  congr 1
  funext v
  simp only [Function.comp_apply, Pi.sub_apply, keepHalfAt_apply, keepHalf_apply,
    Equiv.apply_symm_apply]

/-- The relabelled reset law is the reset law read through `e`. -/
theorem resetLaw_keepHalfAt (A : Matrix (Fin 2 × Fin m) β (ZMod 2)) (p : ℝ) (y : Config W) :
    resetLaw (keepHalfAt e) (Irrev.Matrix.noiseLaw (A.submatrix e id)
        (Irrev.Matrix.bernProd p)) y =
      resetLaw keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) (relabelCfg e y) := by
  unfold resetLaw
  rw [Fintype.card_congr e, cz_relabelCfg]
  congr 1
  simp only [noiseLaw_submatrix]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x => ?_
  congr 1
  funext v
  simp only [Function.comp_apply, Pi.sub_apply, keepHalfAt_apply, keepHalf_apply,
    Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Equiv.apply_symm_apply]

end Halves

/-! ## The bound -/

section Bound

variable {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- **The half-reset bound** for the explicit system of `Mask.halfReset_attains`:
`σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`, `n = 2m`. -/
theorem halfReset_bound (hm : 0 < m) {A : Matrix (Fin 2 × Fin m) β (ZMod 2)} {ε : ℝ}
    (hbal : ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 → (1 / 2 - ε) * m ≤ #{r | (A *ᵥ u) (i, r) ≠ 0})
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (1 - ((2 : ℝ) ^ Fintype.card β)⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
        Fintype.card β / (2 * m) -
        Upper.logOdds p * √(Fintype.card β * Real.log 2 / (2 * (2 * m))) ≤
      timeAsymmetry (boolKernel keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))
        (resetLaw keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) := by
  have hp1 : p < 1 := by linarith
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  have hst : IsStationary (boolKernel keepHalf q) (resetLaw keepHalf q) :=
    isStationary_resetLaw keepHalf keepHalf_keepHalf hq
  have h1 := timeAsymmetry_boolKernel_ge A hp0 hp hst
  have h2 := revExp_minDist_ge hbal hp0.le hp
  have hℓ : 0 ≤ Upper.logOdds p := Upper.logOdds_nonneg hp0 hp
  have hΓ := Upper.asymConst_eq hp0 hp1
  have hn : (Fintype.card (Fin 2 × Fin m) : ℝ) = 2 * m := by
    rw [card_halves]
    push_cast
    ring
  rw [hn] at h1 h2
  set d : ℝ := (Fintype.card β : ℝ)
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹
  set ℓ := Upper.logOdds p
  set h := Upper.binEntBits p
  set g := Real.logb 2 (1 - p)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < 2 * m := by positivity
  have hsq : √(2 * m * (d * Real.log 2) / 2) = 2 * m * √(d * Real.log 2 / (2 * (2 * m))) := by
    have := sqrt_div_card (n := 2 * m) (by omega) (d * Real.log 2)
    push_cast at this
    rw [← this]
    field_simp
  rw [hsq] at h2
  set s := √(d * Real.log 2 / (2 * (2 * m)))
  refine le_trans ?_ h1
  rw [le_div_iff₀ hnR]
  have h3 := mul_le_mul_of_nonneg_left h2 hℓ
  have e5 : ((1 - c) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) - ℓ * s) * (2 * m) =
      (1 - c) * (1 / 2 - ε) * Upper.asymConst p * (2 * m) - d - ℓ * (2 * m * s) := by
    field_simp
  have e6 : (2 * m) * (-g + ℓ / 2 - h) = (2 * m) * ((1 / 2 - p) * ℓ) := by
    rw [hΓ, Upper.asymConst]
  rw [e5, Upper.asymConst]
  linarith

end Bound

/-! ## Half reset on any edgeless graph with `2m` sites -/

section Attain

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **Half reset, half permutation, on any labelled edgeless graph.** For a labelling
`e : W ≃ Fin 2 × Fin m`, a mask with `k`-wise independent rows whose nonzero words have at least
`(1/2 - ε) m` nonzero coordinates on each half, and `0 < p ≤ 1/2`, the half-reset rule is a
shared system on the edgeless graph on `W` at every range under the bit budget `d`, with coin
records at budget `k`, and `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem halfReset_attains_relabel (e : W ≃ Fin 2 × Fin m) (hm : 0 < m) (R : ℕ) {β : Type}
    [Fintype β] [DecidableEq β] {k : ℕ} {A : Matrix (Fin 2 × Fin m) β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) {ε : ℝ}
    (hbal : ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 → (1 / 2 - ε) * m ≤ #{r | (A *ᵥ u) (i, r) ≠ 0})
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ (P : Config W → Config W → ℝ) (π : Config W → ℝ),
      IsSharedSystem (⊥ : SimpleGraph W) R p (bitBudget (Fintype.card β)) P π ∧
      CoinRecords k P π ∧
      (1 - ((2 : ℝ) ^ Fintype.card β)⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          Fintype.card β / (2 * m) -
          Upper.logOdds p * √(Fintype.card β * Real.log 2 / (2 * (2 * m))) ≤
        timeAsymmetry P π := by
  have hp1 : p < 1 := by linarith
  have hA' := rowsIndependent_submatrix hA e
  set q' := Irrev.Matrix.noiseLaw (A.submatrix e id) (Irrev.Matrix.bernProd p)
  have hq' : IsLaw q' := isLaw_noise _ hp0.le hp1.le
  have hst : IsStationary (boolKernel (keepHalfAt e) q') (resetLaw (keepHalfAt e) q') :=
    isStationary_resetLaw (keepHalfAt e) (keepHalfAt_keepHalfAt e) hq'
  refine ⟨_, _, isSharedSystem_boolKernel (keepHalfAt e) (keepHalfAt_local e) (A.submatrix e id)
    hp0.le hp1.le hst, coinRecords_boolKernel (keepHalfAt e) hA' p
      (kWiseUniform_resetLaw (keepHalfAt e) (kWiseUniform_noiseLaw hA' p)), ?_⟩
  have hσ : timeAsymmetry (boolKernel (keepHalfAt e) q') (resetLaw (keepHalfAt e) q') =
      timeAsymmetry (boolKernel keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))
        (resetLaw keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) := by
    rw [← timeAsymmetry_relabel e]
    congr 1
    · funext x y
      exact boolKernel_keepHalfAt e A p x y
    · funext y
      exact resetLaw_keepHalfAt e A p y
  rw [hσ]
  exact halfReset_bound hm hbal hp0 hp

/-- **Half reset on the suprema of any edgeless graph with `2m` sites.** Under the finite
condition of Lemma 11, both `asymCoinSh` and `asymSh` of the edgeless graph on `W`, under the bit
budget `d`, at any range, are at least `(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem halfReset_le_asymSh_edgeless (hm : 0 < m) (hW : Fintype.card W = 2 * m) (R : ℕ)
    {d k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) / 2 ^ d +
      4 * 2 ^ d * Real.exp (-2 * m * ε ^ 2) < 1)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (1 - ((2 : ℝ) ^ d)⁻¹) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) -
        Upper.logOdds p * √(d * Real.log 2 / (2 * (2 * m))) ≤
      asymCoinSh (⊥ : SimpleGraph W) p (bitBudget d) R k ∧
    (1 - ((2 : ℝ) ^ d)⁻¹) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) -
        Upper.logOdds p * √(d * Real.log 2 / (2 * (2 * m))) ≤
      asymSh (⊥ : SimpleGraph W) p (bitBudget d) R k := by
  have e : W ≃ Fin 2 × Fin m := Fintype.equivOfCardEq (by rw [hW]; simp)
  obtain ⟨A, hA, hbal⟩ := exists_balanced (β := Fin d) hε (by simpa using h)
  obtain ⟨P, π, hP, hc, hσ⟩ := halfReset_attains_relabel e hm R hA (ε := ε) (fun i u hu => by
      have := (abs_le.1 (hbal i u hu)).1
      linarith) hp0 hp
  simp only [Fintype.card_fin] at hP hσ
  exact ⟨hσ.trans (le_asymCoinSh hp0 hp hP hc), hσ.trans (le_asymSh_of_coinRecords hp0 hp hP hc)⟩

end Attain

/-- **Half reset in the regime of Lemma 11, on every edgeless graph with `2ck` sites.** For every
`ε > 0` and `0 < p ≤ 1/2`, for sufficiently large `c` and then large `k`, on the edgeless graph on
any `W` with `n = 2ck` sites under the bit budget `d = Lk`, `L = ⌈log₂(2ec)⌉ + 2`, at every range,
`(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))` is at most `asymCoinSh` and `asymSh`. -/
theorem lemma11_halfReset_edgeless {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (W : Type) [Fintype W] [DecidableEq W],
      Fintype.card W = 2 * (c * k) → ∀ R : ℕ,
      (1 - ((2 : ℝ) ^ (widthRatio c * k))⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          (widthRatio c * k : ℕ) / (2 * (c * k : ℕ)) -
          Upper.logOdds p * √((widthRatio c * k : ℕ) * Real.log 2 / (2 * (2 * (c * k : ℕ)))) ≤
        asymCoinSh (⊥ : SimpleGraph W) p (bitBudget (widthRatio c * k : ℕ)) R k ∧
      (1 - ((2 : ℝ) ^ (widthRatio c * k))⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          (widthRatio c * k : ℕ) / (2 * (c * k : ℕ)) -
          Upper.logOdds p * √((widthRatio c * k : ℕ) * Real.log 2 / (2 * (2 * (c * k : ℕ)))) ≤
        asymSh (⊥ : SimpleGraph W) p (bitBudget (widthRatio c * k : ℕ)) R k := by
  obtain ⟨c₀, hc₀⟩ := lemma11_condition hε
  refine ⟨c₀ + 1, fun c hc => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ c (by omega)
  refine ⟨k₀ + 1, fun k hk W _ _ hW R => ?_⟩
  have hck : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  have h := halfReset_le_asymSh_edgeless (W := W) hck hW R (d := widthRatio c * k) (k := k)
    hε.le (by simpa using hk₀ k (by omega)) hp0 hp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end Irrev.Share.Thm10
