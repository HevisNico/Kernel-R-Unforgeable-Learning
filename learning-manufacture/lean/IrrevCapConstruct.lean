import IrrevCapCycle
import IrrevNetworkPlace
import IrrevCapPackLemma4
import IrrevCapSatCode
import IrrevCapPredBound
import IrrevCapUpperCodes
import IrrevCapTheta

/-!
# The construction of Theorem 1 on one graph

Assembly of the formalization of Theorem 1 of `capacity.tex` (sections "One matrix, two dynamics
and a code" and "Approaching both limits with one process"). From Lemma 4 (`lemma4`, packing
part) on a region `S` satisfying (4), the triples become a layout of the sites
(`exists_layout`), the matrix gives the rule Cycle of (12) with final flips
(`IrrevCapCycle`) and the code `(W^⊥)³ × {0}` with one parity check per group and source.

## Main results
* `exists_layout`: a packing of triples of diameter at most four in `G[S]` and a matrix whose
  nonzero entries are within `r + 4` of their triples give a layout on which Cycle has range
  `r + 4`.
* `cycle_bounds`: on a layout, Cycle has the uniform stationary law,
  `3m (Γ - η - ℓ √(η ln 2 / 2)) ≤ n σ` (15), `3m (C₁ - η) ≤ n m₁` (13) and `m₁ = 1 - h`.
* `IsParityCode`: codes defined by parity checks of radius `R`, a special case of
  `Upper.IsCheckCode`; `cycCode_spec`: the code of the construction is defined by parity checks,
  has minimum distance greater than `k` when every `k` rows of the matrix are independent, and
  `log₂ |C| ≥ 3m (1 - η)` (16).
* `construction`: everything on one graph from Lemma 4: for `K ≥ K₀` and nonempty `S`
  satisfying (4) there is a system of model (1) at range `R` with coin records at budget
  `⌊K/C⌋`, the bounds (13), (15), the prediction bound (16) for every order, and a parity-check
  code of distance `> ⌊K/C⌋`, with `3m ≥ (1 - η)(|S| - 2|S|/(K+1))` active sites.
-/

noncomputable section

open scoped Matrix ENNReal

namespace Irrev
namespace Cap

open Finset Irrev.Network

universe u

/-! ## The layout of a packing -/

section Layout

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem inBall_of_mem_peelBall {S : Finset V} {j : ℕ} {x b : V}
    (h : b ∈ Peel.ball (Peel.restrict G S) j {x}) : InBall G j x b := by
  obtain ⟨w, hw⟩ := walk_of_mem_ball h
  exact inBall_of_walk Peel.restrict_le w hw

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem inBall_mono {R R' : ℕ} {v w : V} (h : InBall G R v w) (hR : R ≤ R') :
    InBall G R' v w := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.trans hR⟩

/-- **The layout of the construction.** The triples of a packing of `G[S]` become the three
groups (member `i` of triple `t` is the site `e⁻¹ (inl (i, t))`), the other sites are reset, and
the matrix of Lemma 4 is read with rows `Fin m`. Cycle reads within the triple (diameter at most
four) and the sources within `r + 4`. -/
theorem exists_layout {S : Finset V} {P : Finset (Finset V)}
    (hP : Pack.IsPacking (Peel.restrict G S) S P) {B : Finset V}
    (A : Matrix {t // t ∈ P} {b // b ∈ B} (ZMod 2)) {r : ℕ}
    (hA : ∀ t b, A t b ≠ 0 → ∀ x ∈ t.1, (b : V) ∈ Peel.ball (Peel.restrict G S) (r + 4) {x}) :
    ∃ (Rs : Type u) (_ : Fintype Rs) (_ : DecidableEq Rs) (e : V ≃ (Fin 3 × Fin #P) ⊕ Rs)
      (A₁ : Matrix (Fin #P) B (ZMod 2)),
      (∀ v, InBall G (r + 4) v (sitePermOf e cycPerm v)) ∧
      (∀ (q : Fin 3 × Fin #P) (c : B), A₁ q.2 c ≠ 0 → InBall G (r + 4) (e.symm (.inl q)) c) ∧
      (∀ k, Matrix.RowsIndependent k A → Matrix.RowsIndependent k A₁) ∧
      Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := by
  classical
  let eT : {t // t ∈ P} ≃ Fin #P := P.equivFin
  let tri : ∀ t : {t // t ∈ P}, Fin 3 ≃ {x // x ∈ t.1} := fun t =>
    (t.1.equivFinOfCardEq (hP.card_eq t.1 t.2)).symm
  let φ : Fin 3 × Fin #P → V := fun q => (tri (eT.symm q.2) q.1 : V)
  have hφmem : ∀ q, φ q ∈ (eT.symm q.2).1 := fun q => (tri (eT.symm q.2) q.1).2
  have hφ : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hjj : j = j' := by
      by_contra hne
      have hne' : (eT.symm j).1 ≠ (eT.symm j').1 := fun h' =>
        hne (eT.symm.injective (Subtype.ext h'))
      have hdisj := hP.disjoint (mem_coe.2 (eT.symm j).2) (mem_coe.2 (eT.symm j').2) hne'
      have h1 := hφmem (i, j)
      have h2 := hφmem (i', j')
      have h' : φ (i, j) = φ (i', j') := h
      rw [h'] at h1
      exact Finset.disjoint_left.1 hdisj h1 h2
    subst hjj
    have : tri (eT.symm j) i = tri (eT.symm j) i' := Subtype.ext h
    rw [(tri (eT.symm j)).injective this]
  let Rs := {v : V // v ∉ Set.range φ}
  let e : V ≃ (Fin 3 × Fin #P) ⊕ Rs :=
    (Equiv.sumCompl (fun v => v ∈ Set.range φ)).symm.trans
      ((Equiv.ofInjective φ hφ).symm.sumCongr (Equiv.refl _))
  have he : ∀ q, e.symm (.inl q) = φ q := by
    intro q
    simp [e]
  refine ⟨Rs, inferInstance, inferInstance, e, A.submatrix eT.symm id, ?_, ?_,
    fun k hk => Saturate.rowsIndependent_submatrix hk eT.symm,
    Saturate.finrank_range_submatrix A eT.symm⟩
  · intro v
    rcases hv : e v with q | s
    · have hv' : v = φ q := by rw [← he q, ← hv, Equiv.symm_apply_apply]
      have hsp : sitePermOf e cycPerm v = φ (cycPerm q.1, q.2) := by
        rw [hv', ← he, sitePermOf_inl, he]
      rw [hsp, hv']
      have h4 := hP.diam_le_four (eT.symm q.2).2 (hφmem q) (hφmem (cycPerm q.1, q.2))
      exact inBall_mono (inBall_of_mem_peelBall h4) (by omega)
    · have hv' : v = e.symm (.inr s) := by rw [← hv, Equiv.symm_apply_apply]
      rw [hv', sitePermOf_inr]
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro q c hc
    rw [he]
    exact inBall_of_mem_peelBall (hA (eT.symm q.2) c hc (φ q) (hφmem q))

end Layout

/-! ## Information quantities of Cycle on a layout -/

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With the uniform stationary law, `H(Y) = n`. -/
theorem outEntropy_uniform {P : Config V → Config V → ℝ} (hπ : IsStationary P uniformLaw) :
    Upper.outEntropy P uniformLaw = Fintype.card V := by
  unfold Upper.outEntropy
  simp only [Upper.outLaw_eq hπ, uniformLaw, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  push_cast
  field_simp

/-- `m₁ = 1 - h` for a positive kernel with the uniform stationary law. -/
theorem memoryRate_eq_one_sub [Nonempty V] {P : Config V → Config V → ℝ}
    (hπ : IsStationary P uniformLaw) (hP : ∀ x y, 0 < P x y) :
    Upper.memoryRate P uniformLaw = 1 - entropyRate P uniformLaw := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold Upper.memoryRate entropyRate
  rw [Upper.mutualInfo_eq hπ hP, outEntropy_uniform hπ]
  field_simp

variable {m : ℕ} {Rs : Type*} [Fintype Rs] [DecidableEq Rs]
  (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
  {G : SimpleGraph V} {R : ℕ} {hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)}
  {hsrc : ∀ (q : Fin 3 × Fin m) (c : B), A₁ q.2 c ≠ 0 → InBall G R (e.symm (.inl q)) c}
  {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)

/-- **The bounds (13) and (15) for Cycle on a layout.** With `q = noiseLaw A₁ (bernProd p)` and
`d = dim im A₁ ≤ η m`: the stationary law is uniform, `3m (Γ - η - ℓ √(η ln 2 / 2)) ≤ n σ`,
`3m (C₁ - η) ≤ n m₁` and `m₁ = 1 - h`. -/
theorem cycle_bounds [Nonempty V] {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) : ℝ) ≤ η * m) :
    let P := (Upper.flipDyn (cycIdeal e B A₁ G R cycPerm hτ hsrc) p hp0.le
      (by linarith)).kernel
    3 * m * (Upper.asymConst p - η - Upper.logOdds p * √(η * Real.log 2 / 2)) ≤
        Fintype.card V * timeAsymmetry P uniformLaw ∧
      3 * m * (capAlpha 1 p - η) ≤ Fintype.card V * Upper.memoryRate P uniformLaw ∧
      Upper.memoryRate P uniformLaw = 1 - entropyRate P uniformLaw := by
  intro P
  classical
  have hp1 : p < 1 := by linarith
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set q := Matrix.noiseLaw A₁ (Matrix.bernProd p)
  obtain ⟨hqlaw, hqpos⟩ := Saturate.matrixNoise_isLaw_pos A₁ hp0 hp1
  have hsat := Saturate.saturate_bounds A₁ hp0 hp.le hd
  have hP : ∀ x y, P x y = (1 / 2 : ℝ) ^ Fintype.card Rs *
      Cyclic.kCyc q (triOf e x) (triOf e y) := cycKernel_cyc e B A₁ hp0.le hp1.le
  have hK : ∀ a b, 0 < Cyclic.kCyc q a b := fun a b => by
    simp only [Cyclic.kCyc, Cyclic.noise3_apply]
    exact mul_pos (hqpos _) (mul_pos (hqpos _) (hqpos _))
  have hrow : ∀ a, ∑ b, Cyclic.kCyc q a b = 1 := Cyclic.kCyc_row_sum hqlaw
  have hπ : IsStationary P uniformLaw := isStationary_cycKernel e B A₁ hp0.le hp1.le
  have hPpos : ∀ x y, 0 < P x y := Upper.flipDyn_kernel_pos _ hp0 hp1
  have hσ := timeAsymmetry_of_tri e (Cyclic.kCyc q) P hP
  have hH := condEntropy_of_tri e (Cyclic.kCyc q) P hP hK hrow
  have hlay : (Fintype.card V : ℝ) = 3 * m + Fintype.card Rs := by
    exact_mod_cast card_eq_layout e
  have hm1 := memoryRate_eq_one_sub hπ hPpos
  refine ⟨?_, ?_, hm1⟩
  · rw [hσ, mul_div_cancel₀ _ hn.ne']
    have := hsat.1.1
    unfold Upper.asymConst Upper.logOdds
    exact this
  · have hI : Upper.mutualInfo P uniformLaw = Cyclic.mutualInfo (Saturate.cycJ q) := by
      rw [Upper.mutualInfo_eq hπ hPpos, outEntropy_uniform hπ, hH, hlay]
      obtain ⟨-, -, ⟨h1, h2, h3, -, -⟩, -⟩ := hsat
      rw [show Cyclic.condEnt (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m)))
        (Cyclic.kCyc q)) = Cyclic.condEnt (Saturate.cycJ q) from rfl, h1, h2]
      linarith
    unfold Upper.memoryRate
    rw [mul_div_cancel₀ _ hn.ne', hI]
    have h4 := hsat.2.2.1.2.2.2.1
    rw [← hsat.2.2.1.1] at h4
    have hC : capAlpha 1 p = capC1 p := by
      rw [capAlpha_one, capC1, Cyclic.binEnt]
      ring
    rw [hC]
    exact h4

end Bounds

/-! ## Codes defined by parity checks -/

section Parity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A code defined by **parity checks of radius `R`**: all assignments satisfying a collection of
parity checks `∑_v c_v x_v = 0` over `𝔽₂`, each supported in one radius-`R` ball. -/
def IsParityCode (G : SimpleGraph V) (R : ℕ) (C : Finset (Config V)) : Prop :=
  ∃ Q : Set (V × (V → ZMod 2)), (∀ q ∈ Q, ∀ v, q.2 v ≠ 0 → v ∈ ball G R q.1) ∧
    ∀ x, x ∈ C ↔ ∀ q ∈ Q, ∑ v, q.2 v * bz (x v) = 0

omit [DecidableEq V] in
/-- Parity checks are checks of radius `R`. -/
theorem IsParityCode.isCheckCode {G : SimpleGraph V} {R : ℕ} {C : Finset (Config V)}
    (h : IsParityCode G R C) : Upper.IsCheckCode G R C := by
  obtain ⟨Q, hQ, hC⟩ := h
  refine ⟨(fun q => (q.1, fun x : Config V => ∑ v, q.2 v * bz (x v) = 0)) '' Q, ?_, fun x => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ x x' hxx'
    have : ∑ v, q.2 v * bz (x v) = ∑ v, q.2 v * bz (x' v) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : q.2 v = 0
      · simp [hv]
      · rw [hxx' v (hQ q hq v hv)]
    show (∑ v, q.2 v * bz (x v) = 0) ↔ (∑ v, q.2 v * bz (x' v) = 0)
    rw [this]
  · rw [hC x]
    constructor
    · rintro h _ ⟨q, hq, rfl⟩
      exact h q hq
    · intro h q hq
      exact h _ ⟨q, hq, rfl⟩

variable {m : ℕ} {Rs : Type*} [Fintype Rs] [DecidableEq Rs]
  (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))

/-- **The code of the construction**: on each group `j` the word `t ↦ x_{(j,t)}` lies in
`W^⊥ = ker A₁ᵀ` (one parity check per group and source), and every reset site is `0`. -/
def cycCode : Finset (Config V) :=
  univ.filter fun x => (∀ (j : Fin 3) (b : B), ∑ t, A₁ t b * bz (x (e.symm (.inl (j, t)))) = 0) ∧
    ∀ r, x (e.symm (.inr r)) = false

/-- Configurations as words of the network code of the saturation part. -/
def cfgWord : Config V ≃ ((Fin 3 × Fin m) ⊕ Rs → ZMod 2) :=
  cz.trans (Equiv.arrowCongr e (Equiv.refl (ZMod 2)))

omit [Fintype V] [DecidableEq V] [Fintype Rs] [DecidableEq Rs] in
theorem cfgWord_apply (x : Config V) (w : (Fin 3 × Fin m) ⊕ Rs) :
    cfgWord e x w = bz (x (e.symm w)) := rfl

omit [DecidableEq Rs] in
theorem mem_cycCode_iff (x : Config V) :
    x ∈ cycCode e B A₁ ↔ cfgWord e x ∈ Saturate.netCode A₁ Rs := by
  rw [Saturate.mem_netCode_iff]
  simp only [cycCode, mem_filter, mem_univ, true_and, cfgWord_apply]
  refine and_congr Iff.rfl (forall_congr' fun r => ?_)
  cases x (e.symm (.inr r)) <;> decide

omit [DecidableEq V] [DecidableEq Rs] in
theorem hammingDist_cfgWord (x y : Config V) :
    hammingDist (cfgWord e x) (cfgWord e y) = hammingDist x y := by
  unfold hammingDist
  refine (Finset.card_equiv e.symm fun w => ?_).symm.symm
  simp [cfgWord_apply]

variable {G : SimpleGraph V} {R : ℕ}

omit [DecidableEq Rs] in
/-- **The code of the construction (16).** It contains `0`, is defined by parity checks of
radius `R`, its minimum distance exceeds `k` when every `k` rows of `A₁` are independent, and
`log₂ |C| ≥ 3m (1 - η)` when `dim im A₁ ≤ η m`. -/
theorem cycCode_spec
    (hsrc : ∀ (q : Fin 3 × Fin m) (c : B), A₁ q.2 c ≠ 0 → InBall G R (e.symm (.inl q)) c)
    {k : ℕ} (hA : Matrix.RowsIndependent k A₁) {η : ℝ}
    (hd : (Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) : ℝ) ≤ η * m) :
    (fun _ => false) ∈ cycCode e B A₁ ∧ IsParityCode G R (cycCode e B A₁) ∧
      Upper.MinDistGT k (cycCode e B A₁) ∧ 3 * m * (1 - η) ≤ Real.logb 2 #(cycCode e B A₁) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cycCode, mem_filter, mem_univ, true_and]
    refine ⟨fun j b => ?_, fun r => trivial⟩
    exact sum_eq_zero fun t _ => by rw [show bz false = 0 from rfl, mul_zero]
  · -- the parity checks
    let chk : (Fin 3 × B) ⊕ Rs → V × (V → ZMod 2) := fun c => Sum.elim
      (fun jb => ((jb.2 : V), fun v => Sum.elim
        (fun it : Fin 3 × Fin m => if it.1 = jb.1 then A₁ it.2 jb.2 else 0) (fun _ => 0) (e v)))
      (fun r => (e.symm (.inr r), Pi.single (e.symm (.inr r)) 1)) c
    refine ⟨Set.range chk, ?_, fun x => ?_⟩
    · rintro _ ⟨c | r, rfl⟩ v hv
      · simp only [chk, Sum.elim_inl] at hv ⊢
        rcases hev : e v with it | s
        · rw [hev] at hv
          simp only [Sum.elim_inl] at hv
          by_cases hj : it.1 = c.1
          swap
          · simp only [hj, ↓reduceIte] at hv
            exact absurd rfl hv
          simp only [hj, ↓reduceIte] at hv
          have hv' : v = e.symm (.inl it) := by rw [← hev, Equiv.symm_apply_apply]
          rw [hv']
          exact mem_ball_comm.1 (mem_ball.2 (hsrc it c.2 hv))
        · rw [hev] at hv
          exact absurd rfl hv
      · simp only [chk, Sum.elim_inr] at hv ⊢
        by_cases hvr : v = e.symm (.inr r)
        · rw [hvr]; exact mem_ball_self G R _
        · exact absurd (by simp [hvr]) hv
    · simp only [cycCode, mem_filter, mem_univ, true_and, Set.forall_mem_range, Sum.forall, chk,
        Sum.elim_inl, Sum.elim_inr, Prod.forall]
      refine and_congr (forall_congr' fun j => forall_congr' fun b => ?_)
        (forall_congr' fun r => ?_)
      · rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero,
          add_zero, ite_mul]
        rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, ite_true]
      · rw [Fintype.sum_eq_single (e.symm (.inr r)) (fun v hv => by
          simp [hv])]
        simp only [Pi.single_eq_same, one_mul]
        cases x (e.symm (.inr r)) <;> decide
  · -- the distance
    intro x hx y hy hxy
    rw [← hammingDist_cfgWord e]
    exact Saturate.lt_hammingDist_of_mem_netCode A₁ Rs hA ((mem_cycCode_iff e B A₁ x).1 hx)
      ((mem_cycCode_iff e B A₁ y).1 hy) fun h => hxy ((cfgWord e).injective h)
  · -- the rate
    have hcard : #(cycCode e B A₁) = Fintype.card (Saturate.netCode A₁ Rs) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ((cfgWord e).subtypeEquiv fun x => mem_cycCode_iff e B A₁ x)
    rw [hcard]
    have h := (Saturate.logb_card_netCode_ge A₁ Rs (η := η) (by rw [Fintype.card_fin]; exact hd)).2
    rw [Fintype.card_fin] at h
    exact h

end Parity

/-! ## The construction on one graph -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs] (e : V ≃ (Fin 3 × Fin m) ⊕ Rs)

/-- A configuration as its three group words and its reset bits. -/
def layoutSplit : Config V ≃ (Fin 3 → Fin m → ZMod 2) × (Rs → ZMod 2) :=
  (cfgWord e).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.refl _)))

omit [Fintype V] [DecidableEq V] [Fintype Rs] [DecidableEq Rs] in
theorem layoutSplit_fst (y : Config V) (i : Fin 3) :
    (layoutSplit e y).1 i = groupPart e (cz y) i := rfl

/-- The output law of Cycle at the input `0` is three independent noise words and fair reset
bits ("three independent `q` words and fair remaining coordinates"). -/
theorem cycKernel_zero (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2)) {G : SimpleGraph V}
    {R : ℕ} {hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)}
    {hsrc : ∀ (q : Fin 3 × Fin m) (c : B), A₁ q.2 c ≠ 0 → InBall G R (e.symm (.inl q)) c}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Upper.flipDyn (cycIdeal e B A₁ G R cycPerm hτ hsrc) p hp0 hp1).kernel (fun _ => false) =
      tripleLaw Rs (Matrix.noiseLaw A₁ (Matrix.bernProd p)) ∘ layoutSplit e := by
  funext y
  rw [cycKernel_groups e B A₁ hp0 hp1]
  have h0 : ∀ j, groupPart e (cz (fun _ : V => false)) j = 0 := fun j => by
    funext t
    rfl
  simp only [h0, sub_zero, Function.comp_apply, tripleLaw, pairLaw, piLaw, unifLaw,
    Fintype.card_fun, ZMod.card, layoutSplit_fst]
  push_cast
  rw [mul_comm, one_div, inv_pow]

end Main

/-- **The construction of Theorem 1 on one graph.** Fix `D ≥ 1`, `a > 0`, `0 < η < 1/4` and
`0 < p < 1/2`. There are a range `R` and constants `K₀`, `C ≥ 1` such that on every graph of
maximum degree at most `D`, for every `K ≥ K₀` and every nonempty `S` satisfying (4), there are
`m` triples with `3m ≥ (1 - η)(|S| - 2|S|/(K+1))` and
* a system `P` of model (1) at range `R` (Cycle with final flips, uniform stationary law) with
  coin records at budget `⌊K/C⌋`, `n σ ≥ 3m (Γ - η - ℓ √(η ln 2 / 2))` (15),
  `n m₁ ≥ 3m (C₁ - η)` (13) and `m₁ = 1 - h`;
* for every order `0 < α ≤ ∞`, risk (3) at budget `⌊K/C⌋` at least `(3m/n)(C_α - η)` (16);
* a code containing `0`, defined by parity checks of radius `R`, with minimum distance greater
  than `⌊K/C⌋` and `log₂ |C| ≥ 3m (1 - η)`. -/
theorem construction (D : ℕ) (hD0 : 0 < D) {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < 1 / 4) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ K₀ R C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
      ∀ (K : ℕ) (S : Finset V), K₀ ≤ K → S.Nonempty → LocallyExpanding G a K S →
      ∃ (m : ℕ) (P : Config V → Config V → ℝ) (Cd : Finset (Config V)),
        (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧
        Upper.IsFlipSystem G R p P uniformLaw ∧ CoinRecords (K / C) P uniformLaw ∧
        3 * m * (Upper.asymConst p - η - Upper.logOdds p * √(η * Real.log 2 / 2)) ≤
          Fintype.card V * timeAsymmetry P uniformLaw ∧
        3 * m * (capAlpha 1 p - η) ≤ Fintype.card V * Upper.memoryRate P uniformLaw ∧
        Upper.memoryRate P uniformLaw = 1 - entropyRate P uniformLaw ∧
        (∀ α : ℝ≥0∞, α ≠ 0 → ENNReal.ofReal (3 * m / Fintype.card V * (capAlpha α p - η)) ≤
          predRisk α (Upper.IsFlipSystem G R p) (K / C)) ∧
        (fun _ => false) ∈ Cd ∧ IsParityCode G R Cd ∧ Upper.MinDistGT (K / C) Cd ∧
        3 * m * (1 - η) ≤ Real.logb 2 #Cd := by
  obtain ⟨K₀, r, C, hC1, -, h4⟩ := lemma4.{u} D hD0 ha hη0 hη
  refine ⟨K₀, r + 4, C, hC1, ?_⟩
  intro V _ _ _ G _ hD K S hK hSne hS
  classical
  obtain ⟨P, hP, h11, -, -, -, B, -, -, A, -, hA4, hind, hrank⟩ := h4 G hD K S hK hSne hS
  obtain ⟨Rs, _, _, e, A₁, hτ, hsrc, hind', hrank'⟩ := exists_layout hP A hA4
  have hp1 : p < 1 := by linarith
  have hd : (Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) : ℝ) ≤ η * #P := by
    rw [hrank']; exact hrank
  have hA₁ := hind' _ hind
  obtain ⟨hσ, hmem, hm1⟩ := cycle_bounds e B A₁ (hτ := hτ) (hsrc := hsrc) hp0 hp hd
  have hfresh := kWiseFresh_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le hA₁
  have hsys := isFlipSystem_cycKernel e B A₁ (hτ := hτ) (hsrc := hsrc) hp0.le hp1.le
  obtain ⟨h0, hpar, hdist, hrate⟩ := cycCode_spec e B A₁ hsrc hA₁ hd
  refine ⟨#P, _, cycCode e B A₁, h11, hsys, coinRecords_of_kWiseFresh hfresh.1, hσ, hmem, hm1,
    fun α hα => ?_, h0, hpar, hdist, hrate⟩
  have hKF : KFreshOutputs (K / C)
      (Upper.flipDyn (cycIdeal e B A₁ G (r + 4) cycPerm hτ hsrc) p hp0.le hp1.le).kernel :=
    fun x B' hB' y => by rw [cylMass_of_kWiseFresh hfresh.1 hB' x y, one_div, inv_pow]
  have h16 := predRisk_ge_eq16 hα (C := Upper.IsFlipSystem G (r + 4) p)
    (fun z => isFlipSystem_maskKernel hsys z) hKF (fun _ => false) (layoutSplit e) A₁ hp0.le
    hp1.le (cycKernel_zero e B A₁ hp0.le hp1.le) (by rw [Fintype.card_fin]; exact hd)
  rwa [Fintype.card_fin] at h16

end Cap
end Irrev
