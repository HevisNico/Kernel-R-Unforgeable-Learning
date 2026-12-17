import IrrevNetworkLaws

/-! # The three systems of Theorem 2 on a layout

Continuation of `IrrevNetworkLaws`. A *layout* of the sites is a bijection
`e : V ≃ (Fin 3 × Fin m) ⊕ Rs` (site `e⁻¹ (inl (i, t))` is member `i` of triple `t`, the sites of
`Rs` are reset), a set `B` of sources and a matrix `A₁ : 𝔽₂^{m × B}`. On it:

* `linDyn_kernel_cyc`, `linDyn_kernel_rev`: the cyclic rule (`πg = i ↦ i - 1`, group `i` copies
  group `i - 1`) and the reversible rule (`πg = id`) have kernels `2^{-|Rs|} · kCyc q` and
  `2^{-|Rs|} · kRev q` of the three groups, with `q = groupNoise`, and
  `groupNoise_eq_subspaceNoise`: `q` is the cyclic part's noise (11) for `W = im A₁`.
* `pathLaw_frameShift`, `multiset_pathLaw_eq`: reading frame `t` through `τ^{-t}` maps the path
  masses of the cyclic rule onto those of the reversible rule (item 4 of Theorem 2).
* `layout_theorem`: all items of Theorem 2 for the three systems (fresh noise, reversible,
  cyclic) on a layout with `k`-wise uniform `q`, `4 dim W ≤ m` and `m ≥ c₀ n`.
-/

noncomputable section

open scoped Matrix

namespace Irrev
namespace Network

open Finset

section Groups

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
variable {G : SimpleGraph V} {R : ℕ}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}

omit [Fintype V] [DecidableEq V] [Fintype Rs] in
theorem groupPart_sub_sitePerm (πg : Equiv.Perm (Fin 3)) (x y : Observer.Cfg V) (i : Fin 3) :
    groupPart e (y - Observer.sitePerm (sitePermOf e πg) x) i =
      groupPart e y i - groupPart e x (πg i) := by
  funext t
  simp [groupPart, sitePermOf_inl]

/-- The kernel of a layout rule, group by group. -/
theorem linDyn_kernel_groups {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    (x y : Config V) :
    (linDyn e B A₁ G R πg hτ hsrc).kernel x y = (1 / 2 : ℝ) ^ Fintype.card Rs *
      ∏ i : Fin 3, groupNoise B A₁ (groupPart e (cz y) i - groupPart e (cz x) (πg i)) := by
  rw [linDyn_kernel, noiseLawN_closed]
  simp_rw [groupPart_sub_sitePerm]

/-- The group permutation of the cyclic rule: group `i` copies group `i - 1`. -/
abbrev cycPerm : Equiv.Perm (Fin 3) := Equiv.subRight 1

/-- **The cyclic rule on the network** is the cyclic part's `kCyc q` on the three groups, times
a fair bit on every reset site. -/
theorem linDyn_kernel_cyc {hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)} (x y : Config V) :
    (linDyn e B A₁ G R cycPerm hτ hsrc).kernel x y =
      (1 / 2 : ℝ) ^ Fintype.card Rs * Cyclic.kCyc (groupNoise B A₁) (triOf e x) (triOf e y) := by
  have h0 : cycPerm 0 = 2 := by decide
  have h1 : cycPerm 1 = 0 := by decide
  have h2 : cycPerm 2 = 1 := by decide
  rw [linDyn_kernel_groups, Fin.prod_univ_three, h0, h1, h2]
  simp only [Cyclic.kCyc, Cyclic.noise3_apply, Cyclic.rot_apply, triOf, Prod.fst_sub,
    Prod.snd_sub]
  ring

/-- **The reversible rule on the network** is the cyclic part's `kRev q` on the three groups,
times a fair bit on every reset site. -/
theorem linDyn_kernel_rev {hτ : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)}
    (x y : Config V) :
    (linDyn e B A₁ G R (Equiv.refl _) hτ hsrc).kernel x y =
      (1 / 2 : ℝ) ^ Fintype.card Rs * Cyclic.kRev (groupNoise B A₁) (triOf e x) (triOf e y) := by
  rw [linDyn_kernel_groups, Fin.prod_univ_three]
  simp only [Cyclic.kRev, Cyclic.noise3_apply, triOf, Prod.fst_sub, Prod.snd_sub,
    Equiv.refl_apply]
  ring

omit [Fintype V] [DecidableEq V] [Fintype Rs] in
/-- The reversible rule moves no site, so it is local for every radius. -/
theorem inBall_sitePermOf_refl (v : V) : InBall G R v (sitePermOf e (Equiv.refl _) v) := by
  rw [sitePermOf_refl]
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

end Groups

section Subspace

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (B : Finset V)
  (A₁ : Matrix (Fin m) B (ZMod 2))

omit [Fintype V] in
/-- **The group noise is the noise (11) of the cyclic part** for the subspace `W = im A₁`:
`A₁ U` with `U` uniform is uniform on `W`. -/
theorem groupNoise_eq_subspaceNoise [DecidablePred (· ∈ LinearMap.range A₁.mulVecLin)] :
    groupNoise B A₁ = Cyclic.subspaceNoise (LinearMap.range A₁.mulVecLin) := by
  funext z
  have hb : ∀ w, Matrix.bernProd (1 / 32 : ℝ) w = Cyclic.flipLaw m (1 / 32) w := by
    intro w
    unfold Matrix.bernProd Cyclic.flipLaw Cyclic.prodLaw
    exact prod_congr rfl fun i _ => (bern_eq_ite _ _).symm
  unfold groupNoise Matrix.noiseLaw Cyclic.subspaceNoise Cyclic.codeNoise
  simp_rw [hb]
  let f := A₁.mulVecLin.rangeRestrict
  have hfU : ∀ U, A₁ *ᵥ U = ((f U : LinearMap.range A₁.mulVecLin) : Cyclic.Word m) :=
    fun U => rfl
  simp_rw [hfU]
  rw [← sum_fiberwise univ f]
  refine sum_congr (by convert rfl) fun w _ => ?_
  have hin : ∀ U ∈ univ.filter (fun U => f U = w),
      ((2 : ℝ) ^ Fintype.card B)⁻¹ *
          Cyclic.flipLaw m (1 / 32) (z - ((f U : LinearMap.range A₁.mulVecLin) : Cyclic.Word m)) =
        ((2 : ℝ) ^ Fintype.card B)⁻¹ * Cyclic.flipLaw m (1 / 32) (z - (w : Cyclic.Word m)) := by
    intro U hU
    rw [(mem_filter.1 hU).2]
  rw [sum_congr rfl hin, sum_const, nsmul_eq_mul]
  have hcard := Matrix.card_mulVec_eq_mul A₁ w.2
  have hfil : (univ.filter fun U => f U = w) =
      univ.filter fun U => A₁ *ᵥ U = (w : Cyclic.Word m) := by
    ext U
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => by rw [hfU, h], fun h => Subtype.ext (by rw [← hfU]; exact h)⟩
  have hcard' : ((#(univ.filter fun U => A₁ *ᵥ U = (w : Cyclic.Word m)) : ℕ) : ℝ) *
      2 ^ Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) = 2 ^ Fintype.card B := by
    exact_mod_cast hcard
  have hW : ∀ inst : Fintype (LinearMap.range A₁.mulVecLin),
      (@Fintype.card _ inst : ℝ) = 2 ^ Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) := by
    intro inst
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range A₁.mulVecLin), ZMod.card]
    push_cast
    rfl
  rw [hfil, hW, ← mul_assoc]
  congr 1
  have h2 : (0 : ℝ) < 2 ^ Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) := by
    positivity
  field_simp
  linarith

end Subspace

section Shift

theorem perm_inv_apply_self {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
variable {G : SimpleGraph V} {R : ℕ}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}

/-- The noise law is invariant under moving the groups by `πg`. -/
theorem noiseLawN_comp_sitePerm (πg : Equiv.Perm (Fin 3)) (z : Observer.Cfg V) :
    noiseLawN e B A₁ (fun v => z (sitePermOf e πg v)) = noiseLawN e B A₁ z := by
  rw [noiseLawN_closed, noiseLawN_closed]
  congr 1
  have h : ∀ i, groupPart e (fun v => z (sitePermOf e πg v)) i = groupPart e z (πg i) := by
    intro i; funext t; simp [groupPart, sitePermOf_inl]
  simp_rw [h]
  exact Equiv.prod_comp πg (fun i => groupNoise B A₁ (groupPart e z i))

theorem noiseLawN_comp_pow (πg : Equiv.Perm (Fin 3)) (t : ℕ) (z : Observer.Cfg V) :
    noiseLawN e B A₁ (fun v => z ((sitePermOf e πg ^ t) v)) = noiseLawN e B A₁ z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ]
    simp only [Equiv.Perm.mul_apply]
    exact (noiseLawN_comp_sitePerm e B A₁ πg (fun v => z ((sitePermOf e πg ^ t) v))).trans (ih z)

theorem noiseLawN_comp_pow_inv (πg : Equiv.Perm (Fin 3)) (t : ℕ) (z : Observer.Cfg V) :
    noiseLawN e B A₁ (fun v => z ((sitePermOf e πg ^ t)⁻¹ v)) = noiseLawN e B A₁ z := by
  have h := noiseLawN_comp_pow e B A₁ πg t (fun v => z ((sitePermOf e πg ^ t)⁻¹ v))
  simp only [perm_inv_apply_self] at h
  exact h.symm

/-- One step of the frame shift: reading `x` through `τ^{-t}` and `y` through `τ^{-(t+1)}`
turns the rule `πg` into the reversible rule. -/
theorem kernel_shift {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    {hτ' : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)} (t : ℕ) (x y : Config V) :
    (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel
        (fun v => x ((sitePermOf e πg ^ t)⁻¹ v)) (fun v => y ((sitePermOf e πg ^ (t + 1))⁻¹ v)) =
      (linDyn e B A₁ G R πg hτ hsrc).kernel x y := by
  rw [linDyn_kernel, linDyn_kernel,
    ← noiseLawN_comp_pow_inv e B A₁ πg (t + 1) (cz y - Observer.sitePerm (sitePermOf e πg) (cz x))]
  congr 1
  funext v
  simp only [Pi.sub_apply, Observer.sitePerm_apply, sitePermOf_refl, cz_apply]
  rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, perm_apply_inv_self]

/-- The frame shift of paths: frame `t` is read through `τ^{-t}`. -/
def frameShift (τ : Equiv.Perm V) (T : ℕ) : Path V T ≃ Path V T where
  toFun ω t v := ω t ((τ ^ (t : ℕ))⁻¹ v)
  invFun ω t v := ω t ((τ ^ (t : ℕ)) v)
  left_inv ω := by funext t v; simp
  right_inv ω := by funext t v; simp

/-- **Equal path masses.** The frame shift maps the path law of the rule `πg` onto the path law
of the reversible rule, for every length. -/
theorem pathLaw_frameShift {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    {hτ' : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)} (T : ℕ) (ω : Path V T) :
    pathLaw (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel uniformLaw T
        (frameShift (sitePermOf e πg) T ω) =
      pathLaw (linDyn e B A₁ G R πg hτ hsrc).kernel uniformLaw T ω := by
  unfold pathLaw
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have h := kernel_shift e B A₁ (hsrc := hsrc) (hτ := hτ) (hτ' := hτ') (i : ℕ) (ω i.castSucc)
    (ω i.succ)
  simpa [frameShift, Fin.val_castSucc, Fin.val_succ] using h

/-- **Item 4 of Theorem 2.** The rule `πg` and the reversible rule have the same multiset of
path masses, for every length. -/
theorem multiset_pathLaw_eq {πg : Equiv.Perm (Fin 3)} {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
    {hτ' : ∀ v, InBall G R v (sitePermOf e (Equiv.refl _) v)} (T : ℕ) :
    Multiset.map (pathLaw (linDyn e B A₁ G R πg hτ hsrc).kernel uniformLaw T) univ.val =
      Multiset.map (pathLaw (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel uniformLaw T)
        univ.val := by
  have h : pathLaw (linDyn e B A₁ G R πg hτ hsrc).kernel uniformLaw T =
      pathLaw (linDyn e B A₁ G R (Equiv.refl _) hτ' hsrc).kernel uniformLaw T ∘
        frameShift (sitePermOf e πg) T :=
    funext fun ω => (pathLaw_frameShift e B A₁ T ω).symm
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Shift

section Fresh

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fresh noise is reversible: `σ = 0`. -/
theorem timeAsymmetry_fresh :
    timeAsymmetry (fun _ _ : Config V => ((2 : ℝ) ^ Fintype.card V)⁻¹) uniformLaw = 0 := by
  simp [timeAsymmetry, jointLaw, uniformLaw]

/-- Fresh noise has entropy rate `1`. -/
theorem entropyRate_fresh [Nonempty V] :
    entropyRate (fun _ _ : Config V => ((2 : ℝ) ^ Fintype.card V)⁻¹) uniformLaw = 1 := by
  unfold entropyRate condEntropy jointLaw uniformLaw
  simp only [Cyclic.logb_two_inv_pow, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

end Fresh

section Layout

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))
variable {G : SimpleGraph V} {R : ℕ}
  (hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c)

omit [Fintype V] in
/-- The group noise is a strictly positive law. -/
theorem groupNoise_isLaw_pos : Cyclic.IsLaw (groupNoise B A₁) ∧ ∀ z, 0 < groupNoise B A₁ z := by
  classical
  rw [groupNoise_eq_subspaceNoise]
  exact Cyclic.subspaceNoise_isLaw_pos _

/-- **The reversible system has `σ = 0`.** -/
theorem timeAsymmetry_rev :
    timeAsymmetry (linDyn e B A₁ G R (Equiv.refl _) (inBall_sitePermOf_refl e) hsrc).kernel
      uniformLaw = 0 := by
  rw [timeAsymmetry_of_tri e (Cyclic.kRev (groupNoise B A₁)) _
    (fun x y => linDyn_kernel_rev e B A₁ x y), Cyclic.asym_kRev Cyclic.word_neg, zero_div]

/-- **The reversible and the cyclic systems have the same entropy rate.** -/
theorem entropyRate_rev_eq_cyc (hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)) :
    entropyRate (linDyn e B A₁ G R (Equiv.refl _) (inBall_sitePermOf_refl e) hsrc).kernel
        uniformLaw =
      entropyRate (linDyn e B A₁ G R cycPerm hτ hsrc).kernel uniformLaw := by
  obtain ⟨hq, hpos⟩ := groupNoise_isLaw_pos B A₁
  unfold entropyRate
  rw [condEntropy_of_tri e (Cyclic.kRev _) _ (fun x y => linDyn_kernel_rev e B A₁ x y)
      (fun a b => Cyclic.noise3_pos hpos _) (Cyclic.kRev_row_sum hq),
    condEntropy_of_tri e (Cyclic.kCyc _) _ (fun x y => linDyn_kernel_cyc e B A₁ x y)
      (fun a b => Cyclic.noise3_pos hpos _) (Cyclic.kCyc_row_sum hq),
    Cyclic.condEnt_kCyc_eq_kRev hq]

/-- **The cyclic system**: `σ ≥ (81/50) m/n`, `h ≤ 1 - (81/50) m/n`, and the order of two full
frames is decided with error at most `2^{-m/512}` (the cyclic part's `one_full_transition`). -/
theorem cyc_bounds (hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v))
    (hW : 4 * Module.finrank (ZMod 2) (LinearMap.range A₁.mulVecLin) ≤ m)
    (hn : 0 < Fintype.card V) :
    81 / 50 * ((m : ℝ) / Fintype.card V) ≤
        timeAsymmetry (linDyn e B A₁ G R cycPerm hτ hsrc).kernel uniformLaw ∧
      entropyRate (linDyn e B A₁ G R cycPerm hτ hsrc).kernel uniformLaw ≤
        1 - 81 / 50 * ((m : ℝ) / Fintype.card V) ∧
      ∃ (Dr : Config V × Config V → Prop) (_ : DecidablePred Dr),
        Cyclic.orderError (fun p : Config V × Config V =>
          jointLaw (linDyn e B A₁ G R cycPerm hτ hsrc).kernel uniformLaw p.1 p.2) Dr ≤
          (2 : ℝ) ^ (-((m : ℝ) / 512)) := by
  classical
  obtain ⟨hq, hpos⟩ := groupNoise_isLaw_pos B A₁
  have hsub := groupNoise_eq_subspaceNoise B A₁
  obtain ⟨-, -, -, hord, hasym, hent⟩ :=
    Cyclic.one_full_transition (LinearMap.range A₁.mulVecLin) hW
  rw [← hsub] at hord hasym hent
  have hP := fun x y => linDyn_kernel_cyc e B A₁ (hsrc := hsrc) (hτ := hτ) x y
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hlay : (Fintype.card V : ℝ) = 3 * m + Fintype.card Rs := by
    exact_mod_cast card_eq_layout e
  have hord' := (orderError_of_tri e _ _ hP
    (Cyclic.PassTest fun w : LinearMap.range A₁.mulVecLin => (w : Cyclic.Word m))).trans_le
      (by convert hord using 2)
  refine ⟨?_, ?_, ⟨_, _, hord'⟩⟩
  · rw [timeAsymmetry_of_tri e _ _ hP, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hasym hn'.le
  · unfold entropyRate
    rw [condEntropy_of_tri e _ _ hP (fun a b => Cyclic.noise3_pos hpos _) (Cyclic.kCyc_row_sum hq),
      div_le_iff₀ hn']
    have h1 : (1 - 81 / 50 * ((m : ℝ) / Fintype.card V)) * Fintype.card V =
        Fintype.card V - 81 / 50 * m := by
      field_simp
    rw [h1]
    linarith

end Layout

end Network
end Irrev
