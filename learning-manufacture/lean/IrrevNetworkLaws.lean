import IrrevNetworkKernel
import IrrevPositiveMaxEnt

/-! # Laws of the network systems

Continuation of `IrrevNetworkKernel` (assembly of `arrow.tex`, "Putting the systems on the
network"): the closed form of the noise law and its consequences.

* `noiseLawN_closed`: `N(z) = 2^{-|reset|} ∏_{i<3} q(z_i)` with `q = groupNoise` the law of
  `A₁ U + E` on one group (`U` uniform on `𝔽₂^B`, `E` independent flips of rate `1/32`), and
  `groupNoise_eq_codeNoise`: `q` is the cyclic part's noise of (11) for `W = im A₁`.
* `kWiseUniform_noiseLawN`: if `q` is `k`-wise uniform (Lemma 5), so is `N`; hence the forward
  and reversed kernels are `k`-wise fresh (`kWiseFresh_linDyn`).
* `localData_eq_fresh`: such kernels have exactly the local data of fresh noise at budget `k`;
  `patternFeasible_rev`: the reversed path law satisfies every pattern constraint of (7).
* `linDyn_kernel_cyc`, `linDyn_kernel_rev`: the network kernels are `2^{-|reset|}` times the
  cyclic part's kernels `kCyc q`, `kRev q` on the three groups, and `timeAsymmetry_of_tri`,
  `condEntropy_of_tri`, `orderError_of_tri` transfer `σ`, `H(Y | X)` and the order test.
* `multiset_pathLaw_eq`: the two rules have the same multiset of path masses, for every length
  (frame-wise rotation of the sites).
-/

noncomputable section

open scoped Matrix

namespace Irrev
namespace Network

open Finset

section Relabel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k`-wise uniformity is invariant under relabelling the sites. -/
theorem kWiseUniform_relabel {V' : Type*} [Fintype V'] [DecidableEq V'] (e : V ≃ V') {k : ℕ}
    {μ : Observer.Cfg V' → ℝ} (h : Observer.KWiseUniform k μ) :
    Observer.KWiseUniform k (fun z : Observer.Cfg V => μ (fun w => z (e.symm w))) := by
  intro S hS a
  have hS' : (S.map e.toEmbedding).card ≤ k := by rw [card_map]; exact hS
  have h' := h (S.map e.toEmbedding) hS' (fun w => a (e.symm w))
  rw [card_map] at h'
  rw [← h']
  unfold Observer.cylMass Observer.cyl
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun y => ?_
  have hc : (∀ v ∈ S, y v = a v) ↔
      ∀ w ∈ S.map e.toEmbedding, (Equiv.arrowCongr e (Equiv.refl _) y) w = a (e.symm w) := by
    simp only [mem_map_equiv, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    constructor
    · intro hy w hw; exact hy _ hw
    · intro hy v hv; simpa using hy (e v) (by simpa using hv)
  rw [if_congr hc rfl rfl]
  rfl

/-- A uniform average over all configurations of a function of the sites of `B` only. -/
theorem sum_restrict_avg (B : Finset V) (F : (B → ZMod 2) → ℝ) :
    ∑ S : V → ZMod 2, ((2 : ℝ) ^ Fintype.card V)⁻¹ * F (fun c => S c) =
      ∑ U : B → ZMod 2, ((2 : ℝ) ^ #B)⁻¹ * F U := by
  refine (Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ B) (fun _ : V => ZMod 2)) _
    (fun p => ((2 : ℝ) ^ Fintype.card V)⁻¹ * F p.1) (fun S => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card]
  refine sum_congr rfl fun U _ => ?_
  have hc : Fintype.card V = #B + Fintype.card {v // v ∉ B} := by
    rw [← Fintype.card_coe B, ← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl (· ∈ B))).symm
  rw [hc, pow_add]
  push_cast
  field_simp

end Relabel

section Closed

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))

/-- The noise law `q` of one group: `A₁ U + E` with `U` uniform on `𝔽₂^B` and independent flips
`E` of rate `1/32` (matrix part's `noiseLaw`). -/
def groupNoise : Cyclic.Word m → ℝ := Matrix.noiseLaw A₁ (Matrix.bernProd (1 / 32))

omit [Fintype V] [DecidableEq V] [Fintype Rs] [DecidableEq Rs] in
/-- The restriction of a configuration to group `i` (sites `e.symm (inl (i, t))`). -/
def groupPart (z : Observer.Cfg V) (i : Fin 3) : Cyclic.Word m :=
  fun t => z (e.symm (.inl (i, t)))

omit [DecidableEq Rs] in
/-- **Closed form of the noise law**: independent groups with law `q` and fair bits on the reset
sites. -/
theorem noiseLawN_closed (z : Observer.Cfg V) :
    noiseLawN e B A₁ z =
      (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3, groupNoise B A₁ (groupPart e z i) := by
  rw [noiseLawN_eq]
  have hprod : ∀ s : V → Fin 3 → ZMod 2,
      ∏ v, Cyclic.bern (rate e v) (z v - mixPart e B A₁ s v) =
        (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3,
          Matrix.bernProd (1 / 32) (groupPart e z i - A₁ *ᵥ (fun c : B => s c i)) := by
    intro s
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, mul_comm]
    congr 1
    · simp only [rate, mixPart, Equiv.apply_symm_apply, Sum.elim_inr, sub_zero, bern_half,
        prod_const, card_univ]
    · rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => ?_
      unfold Matrix.bernProd
      refine prod_congr rfl fun t _ => ?_
      simp [rate, mixPart, groupPart, bern_eq_ite, Matrix.mulVec, dotProduct]
  simp_rw [hprod]
  have h8 : ∀ s : V → Fin 3 → ZMod 2, (1 / 8 : ℝ) ^ Fintype.card V *
      ((1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3,
        Matrix.bernProd (1 / 32) (groupPart e z i - A₁ *ᵥ (fun c : B => s c i))) =
      (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3, (((2 : ℝ) ^ Fintype.card V)⁻¹ *
        Matrix.bernProd (1 / 32) (groupPart e z i - A₁ *ᵥ (fun c : B => s c i))) := by
    intro s
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have : (1 / 8 : ℝ) ^ Fintype.card V = (((2 : ℝ) ^ Fintype.card V)⁻¹) ^ 3 := by
      rw [← inv_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [this]; ring
  simp_rw [h8]
  rw [← mul_sum]
  congr 1
  rw [← (Equiv.piComm (fun (_ : V) (_ : Fin 3) => ZMod 2)).symm.sum_comp]
  simp only [Equiv.piComm_symm, Equiv.piComm_apply]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (S : V → ZMod 2) => ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    Matrix.bernProd (1 / 32) (groupPart e z i - A₁ *ᵥ (fun c : B => S c)))]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_restrict_avg B (fun U => Matrix.bernProd (1 / 32) (groupPart e z i - A₁ *ᵥ U))]
  unfold groupNoise Matrix.noiseLaw
  rw [Fintype.card_coe]

omit [DecidableEq Rs] in
/-- The closed form written with the observer part's product laws, relabelled by `e`. -/
theorem noiseLawN_eq_sumLaw (z : Observer.Cfg V) :
    noiseLawN e B A₁ z = Observer.sumLaw (Observer.blockLaw fun _ : Fin 3 => groupNoise B A₁)
      (Observer.uniformLaw Rs) (fun w => z (e.symm w)) := by
  rw [noiseLawN_closed, mul_comm]
  rfl

/-- **`k`-wise uniformity on the network.** If the group noise `q` is `k`-wise uniform, so is
the noise law of the network. -/
theorem kWiseUniform_noiseLawN {k : ℕ} (hq : Observer.KWiseUniform k (groupNoise B A₁)) :
    Observer.KWiseUniform k (noiseLawN e B A₁) := by
  have h := kWiseUniform_relabel e (Observer.kWiseUniform_sumLaw
    (Observer.kWiseUniform_blockLaw (fun _ : Fin 3 => hq))
    (Observer.kWiseUniform_uniformLaw (V := Rs) k))
  have hfun : noiseLawN e B A₁ = fun z => Observer.sumLaw
      (Observer.blockLaw fun _ : Fin 3 => groupNoise B A₁) (Observer.uniformLaw Rs)
      (fun w => z (e.symm w)) := funext (noiseLawN_eq_sumLaw e B A₁)
  rw [hfun]
  exact h

variable {G : SimpleGraph V} {R : ℕ} {πg : Equiv.Perm (Fin 3)}
  {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}

omit [Fintype Rs] [DecidableEq Rs] in
/-- On `ZMod 2` configurations the rule is the observer part's additive rule
`Y = σ X + Z`, `Z ∼ N`. -/
theorem zK_linDyn : zK (linDyn e B A₁ G R πg hτ hsrc).kernel =
    Observer.addKernel ⇑(Observer.sitePerm (sitePermOf e πg)) (noiseLawN e B A₁) := by
  funext x y
  simp [zK, linDyn_kernel, Observer.addKernel]

/-- **Theorem 2 item 2, one step, on the network.** For every input and every set of at most `k`
sites the next values are independent fair bits, and the same holds for the reversed chain. -/
theorem kWiseFresh_linDyn {k : ℕ} (hq : Observer.KWiseUniform k (groupNoise B A₁)) :
    Observer.KWiseFresh k (zK (linDyn e B A₁ G R πg hτ hsrc).kernel) ∧
      Observer.KWiseFresh k (Observer.revKernel (zK (linDyn e B A₁ G R πg hτ hsrc).kernel)) := by
  rw [zK_linDyn]
  exact Observer.theorem2_item2_additive _ (kWiseUniform_noiseLawN e B A₁ hq)

end Closed

/-! ## Local data and pattern constraints of `k`-wise fresh systems -/

section Fresh

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cylMass_eq_zK (P : Config V → Config V → ℝ) (x : Config V) (C : Finset V)
    (y : Config V) :
    Positive.cylMass P x C y = Observer.cylMass (zK P (cz x)) C (cz y) := by
  unfold Positive.cylMass Observer.cylMass Observer.cyl zK
  rw [sum_filter]
  refine Fintype.sum_equiv cz _ _ fun y' => ?_
  have hc : Agree C y' y ↔ ∀ v ∈ C, cz y' v = cz y v := by
    simp only [Agree, cz_apply, bz.apply_eq_iff_eq]
  simp only [if_congr hc rfl rfl, Equiv.symm_apply_apply]

omit [DecidableEq V] in
/-- The fresh-noise kernel on `ZMod 2` configurations is the observer part's fresh kernel. -/
theorem zK_fresh : zK (fun (_ _ : Config V) => ((2 : ℝ) ^ Fintype.card V)⁻¹) =
    Observer.freshKernel := by
  funext x y
  simp [zK, Observer.freshKernel, Observer.uniformLaw]

theorem cylMass_of_kWiseFresh {k : ℕ} {P : Config V → Config V → ℝ}
    (hP : Observer.KWiseFresh k (zK P)) {C : Finset V} (hC : C.card ≤ k) (x y : Config V) :
    Positive.cylMass P x C y = (1 / 2 : ℝ) ^ C.card := by
  rw [cylMass_eq_zK]
  exact hP _ C hC _

/-- **Identical local data.** A `k`-wise fresh kernel has, under the uniform law, exactly the
local data of fresh noise at budget `k`. -/
theorem localData_eq_fresh {k : ℕ} {P : Config V → Config V → ℝ}
    (hP : Observer.KWiseFresh k (zK P)) :
    localData k P uniformLaw =
      localData k (fun _ _ => ((2 : ℝ) ^ Fintype.card V)⁻¹) uniformLaw := by
  refine Positive.localData_eq_of_cylMass_eq fun C hC x y => ?_
  rw [cylMass_of_kWiseFresh hP hC, cylMass_of_kWiseFresh (P := fun _ _ => _) ?_ hC]
  rw [zK_fresh]
  exact Observer.kWiseFresh_freshKernel k

theorem localData_mono {k k' : ℕ} (hk : k' ≤ k) {P₁ P₂ : Config V → Config V → ℝ}
    {π₁ π₂ : Config V → ℝ} (h : localData k P₁ π₁ = localData k P₂ π₂) :
    localData k' P₁ π₁ = localData k' P₂ π₂ := by
  rw [localData_eq_iff] at h ⊢
  exact fun C hC => h C (hC.trans hk)

omit [DecidableEq V] in
/-- The path law of a kernel on `Bool` configurations is the observer part's chain law. -/
theorem pathLaw_eq_chainLaw (P : Config V → Config V → ℝ) (T : ℕ) (ω : Path V T) :
    pathLaw P uniformLaw T ω =
      Observer.chainLaw (Observer.uniformLaw V) (zK P) T (fun t => cz (ω t)) := by
  simp [pathLaw, Observer.chainLaw, zK, uniformLaw, Observer.uniformLaw]

theorem patternProb_eq_recordMass {T : ℕ} (ρ : (Fin (T + 1) → Observer.Cfg V) → ℝ)
    (S : Fin (T + 1) → Finset V) (z : Path V T) :
    patternProb (fun ω : Path V T => ρ (fun t => cz (ω t))) S z =
      Observer.recordMass ρ S (fun t => cz (z t)) := by
  unfold patternProb Observer.recordMass
  rw [sum_filter]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => cz) _ _ fun ω => ?_
  have hc : (∀ t, Agree (S t) (ω t) (z t)) ↔
      ∀ t, ∀ v ∈ S t, (Equiv.piCongrRight (fun _ => cz) ω) t v = cz (z t) v := by
    simp only [Agree, Equiv.piCongrRight_apply, Pi.map_apply, cz_apply, Equiv.apply_eq_iff_eq]
  by_cases h : ∀ t, Agree (S t) (ω t) (z t)
  · rw [ite_eq_left h, ite_eq_left (hc.1 h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.2 h'))]

/-- **The reversed path law satisfies the constraints of (7).** For a `k`-wise fresh kernel
with `k`-wise fresh reversal, every pattern on at most `k` sites per frame has the same
probability under `M` and `M^rev`. -/
theorem patternFeasible_rev {k k' : ℕ} (hk : k' ≤ k) {P : Config V → Config V → ℝ}
    (hP : Observer.KWiseFresh k (zK P)) (hP' : Observer.KWiseFresh k (Observer.revKernel (zK P)))
    (hnn : ∀ x y, 0 ≤ P x y) (T : ℕ) :
    PatternFeasible k' T (pathLaw P uniformLaw T) (pathLawRev P uniformLaw T) := by
  have hf := Observer.uniformRecords_chainLaw (Observer.kWiseUniform_uniformLaw k) hP T
  have hr := Observer.uniformRecords_revPath hP' T
  have hM : pathLaw P uniformLaw T = fun ω : Path V T =>
      Observer.chainLaw (Observer.uniformLaw V) (zK P) T (fun t => cz (ω t)) :=
    funext (pathLaw_eq_chainLaw P T)
  have hMr : pathLawRev P uniformLaw T = fun ω : Path V T =>
      Observer.revPath (Observer.chainLaw (Observer.uniformLaw V) (zK P) T)
        (fun t => cz (ω t)) := by
    funext ω
    rw [pathLawRev, pathLaw_eq_chainLaw]
    rfl
  have hpat : ∀ S : Fin (T + 1) → Finset V, (∀ t, (S t).card ≤ k) → ∀ z,
      patternProb (pathLawRev P uniformLaw T) S z = ∏ t, (1 / 2 : ℝ) ^ (S t).card ∧
        patternProb (pathLaw P uniformLaw T) S z = ∏ t, (1 / 2 : ℝ) ^ (S t).card := by
    intro S hS z
    rw [hM, hMr, patternProb_eq_recordMass, patternProb_eq_recordMass]
    exact ⟨hr S hS _, hf S hS _⟩
  refine ⟨⟨fun ω => ?_, ?_⟩, fun S hS z => ?_⟩
  · unfold pathLawRev pathLaw uniformLaw
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => hnn _ _)
  · have h0 := (hpat (fun _ => ∅) (fun _ => by simp) (fun _ => fun _ => false)).1
    simp only [card_empty, pow_zero, prod_const_one] at h0
    rw [← h0]
    unfold patternProb
    simp [Agree]
  · obtain ⟨h1, h2⟩ := hpat S (fun t => (hS t).trans hk) z
    rw [h1, h2]

end Fresh

/-! ## Transfer of `σ`, `h` and the order test from the three groups -/

section Tri

variable {V : Type*} {m : ℕ} {Rs : Type*} (e : V ≃ (Fin 3 × Fin m) ⊕ Rs)

/-- The three groups of a configuration, as a triple of words (the cyclic part's state). -/
def triOf (x : Config V) : Cyclic.Tri (Cyclic.Word m) :=
  (groupPart e (cz x) 0, groupPart e (cz x) 1, groupPart e (cz x) 2)

include e in
theorem card_eq_layout [Fintype V] [Fintype Rs] : Fintype.card V = 3 * m + Fintype.card Rs := by
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Splitting a configuration into its three groups and its reset part. -/
def triSplit : Config V ≃ Cyclic.Tri (Cyclic.Word m) × (Rs → ZMod 2) :=
  cz.trans ((Equiv.arrowCongr e (Equiv.refl (ZMod 2))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Observer.triEquiv (Fin m)).toEquiv.prodCongr (Equiv.refl _))))

theorem triSplit_fst (x : Config V) : (triSplit e x).1 = triOf e x := rfl

omit e in
theorem unif_tri : Cyclic.unif (Cyclic.Tri (Cyclic.Word m)) =
    fun _ => ((2 : ℝ) ^ (3 * m))⁻¹ := by
  funext a
  simp [Cyclic.unif, Fintype.card_prod, ZMod.card]
  ring

variable [Fintype V] [DecidableEq V] [Fintype Rs] [DecidableEq Rs]

/-- Every triple of words is the triple of exactly `2^{|reset|}` configurations. -/
theorem sum_triOf (F : Cyclic.Tri (Cyclic.Word m) → ℝ) :
    ∑ x : Config V, F (triOf e x) = (2 : ℝ) ^ Fintype.card Rs * ∑ a, F a := by
  calc ∑ x : Config V, F (triOf e x) = ∑ p : Cyclic.Tri (Cyclic.Word m) × (Rs → ZMod 2), F p.1 :=
        Fintype.sum_equiv (triSplit e) _ _ fun _ => rfl
    _ = (2 : ℝ) ^ Fintype.card Rs * ∑ a, F a := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_sum]
      push_cast
      rfl

/-- Sums of the stationary pair law over configurations reduce to sums over triples. -/
theorem pairSum (F : Cyclic.Tri (Cyclic.Word m) → Cyclic.Tri (Cyclic.Word m) → ℝ) :
    ∑ x : Config V, ∑ y : Config V, ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        ((1 / 2 : ℝ) ^ Fintype.card Rs * F (triOf e x) (triOf e y)) =
      ∑ a, ∑ b, Cyclic.unif (Cyclic.Tri (Cyclic.Word m)) a * F a b := by
  have hn := card_eq_layout e
  have h1 : ∀ x : Config V, ∑ y : Config V, F (triOf e x) (triOf e y) =
      (2 : ℝ) ^ Fintype.card Rs * ∑ b, F (triOf e x) b := fun x =>
    sum_triOf e (F (triOf e x))
  have h2 : ∑ x : Config V, ∑ b, F (triOf e x) b = (2 : ℝ) ^ Fintype.card Rs * ∑ a, ∑ b, F a b :=
    sum_triOf e (fun a => ∑ b, F a b)
  simp_rw [← mul_assoc, ← mul_sum, h1, ← mul_sum, h2, unif_tri, ← mul_sum]
  rw [hn, pow_add]
  field_simp
  rw [← mul_pow]
  norm_num

end Tri

section TriKernel

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs)
variable (K : Cyclic.Tri (Cyclic.Word m) → Cyclic.Tri (Cyclic.Word m) → ℝ)
  (P : Config V → Config V → ℝ)
  (hP : ∀ x y, P x y = (1 / 2 : ℝ) ^ Fintype.card Rs * K (triOf e x) (triOf e y))

include hP in
omit [DecidableEq V] [DecidableEq Rs] in
theorem jointLaw_of_tri (x y : Config V) :
    jointLaw P uniformLaw x y = ((2 : ℝ) ^ Fintype.card V)⁻¹ *
      ((1 / 2 : ℝ) ^ Fintype.card Rs * K (triOf e x) (triOf e y)) := by
  rw [jointLaw, hP]; rfl

include hP in
/-- `σ` of the network system is `KL(J ‖ J^rev) / n` of the three-group system. -/
theorem timeAsymmetry_of_tri :
    timeAsymmetry P uniformLaw =
      Cyclic.asym (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m))) K) /
        Fintype.card V := by
  unfold timeAsymmetry
  congr 1
  have hc : (0 : ℝ) < ((2 : ℝ) ^ Fintype.card V)⁻¹ * (1 / 2 : ℝ) ^ Fintype.card Rs := by
    positivity
  have hr : ∀ x y, jointLaw P uniformLaw x y / jointLaw P uniformLaw y x =
      K (triOf e x) (triOf e y) / K (triOf e y) (triOf e x) := by
    intro x y
    rw [jointLaw_of_tri e K P hP, jointLaw_of_tri e K P hP, ← mul_assoc, ← mul_assoc,
      mul_div_mul_left _ _ hc.ne']
  simp_rw [hr, jointLaw_of_tri e K P hP, mul_assoc]
  rw [pairSum e (fun a b => K a b * Real.logb 2 (K a b / K b a))]
  unfold Cyclic.asym Cyclic.kl Cyclic.rev Cyclic.joint
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, unif_tri]
  rw [mul_div_mul_left _ _ (by positivity)]
  ring

include hP in
/-- `H(Y | X)` of the network system: the three groups plus one bit per reset site. -/
theorem condEntropy_of_tri (hK : ∀ a b, 0 < K a b) (hrow : ∀ a, ∑ b, K a b = 1) :
    condEntropy P uniformLaw =
      Cyclic.condEnt (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m))) K) +
        Fintype.card Rs := by
  unfold condEntropy
  have hlog : ∀ x y, Real.logb 2 (P x y) =
      Real.logb 2 (K (triOf e x) (triOf e y)) - Fintype.card Rs := by
    intro x y
    rw [hP, Real.logb_mul (by positivity) (hK _ _).ne', Real.logb_pow, one_div, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two]
    ring
  simp_rw [hlog, jointLaw_of_tri e K P hP, mul_assoc]
  rw [pairSum e (fun a b => K a b * (Real.logb 2 (K a b) - Fintype.card Rs))]
  rw [Cyclic.condEnt_joint hrow]
  unfold Cyclic.ent
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hrow, unif_tri, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    mul_neg, sum_neg_distrib]
  push_cast
  field_simp
  ring

include hP in
theorem probOf_of_tri (E : Cyclic.Tri (Cyclic.Word m) × Cyclic.Tri (Cyclic.Word m) → Prop)
    [DecidablePred E] :
    Cyclic.probOf (fun p : Config V × Config V => jointLaw P uniformLaw p.1 p.2)
        (fun p => E (triOf e p.1, triOf e p.2)) =
      Cyclic.probOf (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m))) K) E := by
  unfold Cyclic.probOf
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h : ∀ x y : Config V, (if E (triOf e x, triOf e y) then jointLaw P uniformLaw x y else 0)
      = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ((1 / 2 : ℝ) ^ Fintype.card Rs *
        (if E (triOf e x, triOf e y) then K (triOf e x) (triOf e y) else 0)) := by
    intro x y
    rw [jointLaw_of_tri e K P hP]
    split_ifs <;> simp
  simp_rw [h]
  rw [pairSum e (fun a b => if E (a, b) then K a b else 0)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold Cyclic.joint
  split_ifs <;> simp

include hP in
theorem probOf_rev_of_tri (E : Cyclic.Tri (Cyclic.Word m) × Cyclic.Tri (Cyclic.Word m) → Prop)
    [DecidablePred E] :
    Cyclic.probOf (Cyclic.rev fun p : Config V × Config V => jointLaw P uniformLaw p.1 p.2)
        (fun p => E (triOf e p.1, triOf e p.2)) =
      Cyclic.probOf (Cyclic.rev (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m))) K))
        E := by
  unfold Cyclic.probOf Cyclic.rev
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h : ∀ x y : Config V,
      (if E (triOf e x, triOf e y) then jointLaw P uniformLaw (x, y).swap.1 (x, y).swap.2 else 0)
      = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ((1 / 2 : ℝ) ^ Fintype.card Rs *
        (if E (triOf e x, triOf e y) then K (triOf e y) (triOf e x) else 0)) := by
    intro x y
    simp only [Prod.swap]
    rw [jointLaw_of_tri e K P hP]
    split_ifs <;> simp
  simp_rw [h]
  rw [pairSum e (fun a b => if E (a, b) then K b a else 0)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold Cyclic.joint
  simp only [Prod.swap, unif_tri]
  split_ifs <;> simp

include hP in
/-- The order test of two full frames has the same error on the network as on the three
groups. -/
theorem orderError_of_tri (E : Cyclic.Tri (Cyclic.Word m) × Cyclic.Tri (Cyclic.Word m) → Prop)
    [DecidablePred E] :
    Cyclic.orderError (fun p : Config V × Config V => jointLaw P uniformLaw p.1 p.2)
        (fun p => E (triOf e p.1, triOf e p.2)) =
      Cyclic.orderError (Cyclic.joint (Cyclic.unif (Cyclic.Tri (Cyclic.Word m))) K) E := by
  unfold Cyclic.orderError
  rw [probOf_rev_of_tri e K P hP E, probOf_of_tri e K P hP (fun p => ¬ E p)]

end TriKernel

end Network
end Irrev
