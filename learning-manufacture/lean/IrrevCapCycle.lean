import IrrevNetworkSystems
import IrrevCapUpperPredict
import IrrevCapPredRisk
import IrrevCapSatMain

/-!
# The rules (12) as systems of model (1) on a layout

Assembly of the formalization of Theorem 1 of `capacity.tex` (section "One matrix, two dynamics
and a code"). On a *layout* of the sites, `e : V ≃ (Fin 3 × Fin m) ⊕ Rs` (site
`e.symm (inl (i, t))` is member `i` of the triple `t`, the sites of `Rs` are reset), with sources
`B` and a matrix `A₁ : 𝔽₂^{m × B}`, the ideal update `cycIdeal` is

* at an active site `v = (i, t)`: `Z_v = X_{(πg i, t)} + ∑_{c ∈ B} A₁ t c · S_c(i)`, where every
  site carries three fair source bits `S_v`;
* at a reset site: `Z_v = X_v + U_v`, a fresh fair bit `U_v` ("other sites reset to independent
  fair bits, generated before the final flips").

The systems of model (1) are `flipDyn (cycIdeal …) p` (final flips of rate `p` at every site).
With `πg = i ↦ i - 1` this is the rule Cycle of (12), and on every group the noise word is
`Z_i = A₁ U_i ⊕ E_i` with law `q = noiseLaw A₁ (bernProd p)`.

## Main results
* `flipKernel_closed`: `P(y | x) = 2^{-|Rs|} ∏_{i<3} q((y - σ x)_i)`;
* `flipKernel_cyc`: for Cycle, `P = 2^{-|Rs|} · kCyc q` on the three groups (the cyclic part's
  kernel);
* `zK_flipKernel`, `kWiseFresh_flipKernel`: on `𝔽₂`-configurations the rule is the additive rule
  `Y = σ X + N` of the observer part, and if `q` is `k`-wise uniform the kernel and its time
  reversal are `k`-wise fresh;
* `isFlipSystem_maskKernel`: masks preserve the systems of model (1) with uniform stationary law
  ("Take Cycle and add any fixed mask `z` to every output. This may be done immediately before
  the final flips");
* `CoinRecords`: coin records at budget `k` ("every experiment reading at most `k` sites per frame
  of the stationary movie agrees with independent fair bits"), stated for every fixed schedule
  of sites; `CoinRecords.adaptive`: then every adaptive experiment with private coins agrees with
  fresh noise; `CoinRecords.localData_eq`: the panels are those of fair coins.
-/

noncomputable section

open scoped Matrix

namespace Irrev
namespace Cap

open Finset Irrev.Network

/-! ## The ideal update and its kernel with final flips -/

section Ideal

variable {V : Type*} {m : ℕ} {Rs : Type*}
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs)

/-- The fair bit used at a reset site: `r` at a reset site, `0` at an active site. -/
def resetPart (v : V) (r : ZMod 2) : ZMod 2 := Sum.elim (fun _ => 0) (fun _ => r) (e v)

/-- The law of the total noise of a site: a flip of rate `p` at an active site, a fair bit at a
reset site (fair bit followed by a flip). -/
def siteRate (p : ℝ) (v : V) : ℝ := Sum.elim (fun _ => p) (fun _ => 1 / 2) (e v)

variable [Fintype V] [DecidableEq V] (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))

/-- **The ideal update of the rules (12) on the network.** `πg = Equiv.refl _` gives Copy and
`πg = cycPerm` gives Cycle. The rule at `v` reads `X` at `sitePermOf e πg v`, the source bits of
the sources used by its row and its own fair bit; `hτ` and `hsrc` say these sites are in
`B_R(v)`. -/
def cycIdeal (G : SimpleGraph V) (R : ℕ) (πg : Equiv.Perm (Fin 3))
    (hτ : ∀ v, InBall G R v (sitePermOf e πg v))
    (hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c) :
    LocalDynamics G R where
  W := Seed
  μ _ _ := 1 / 16
  μ_nonneg _ _ := by norm_num
  μ_sum _ := by
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  f v x u := bz.symm (cz x (sitePermOf e πg v) + mixPart e B A₁ (fun w => (u w).1) v +
    resetPart e v (u v).2)
  isLocal v := by
    intro x x' u u' hx hu
    have h1 : x (sitePermOf e πg v) = x' (sitePermOf e πg v) := hx _ (mem_ball.2 (hτ v))
    have h2 : mixPart e B A₁ (fun w => (u w).1) v = mixPart e B A₁ (fun w => (u' w).1) v := by
      simp only [mixPart]
      rcases hv : e v with p | r
      · simp only [Sum.elim_inl]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : A₁ p.2 c = 0
        · simp [hc]
        · have hv' : v = e.symm (.inl p) := by rw [← hv, Equiv.symm_apply_apply]
          rw [hu c (mem_ball.2 (hv' ▸ hsrc p c hc))]
      · rfl
    have h3 : (u v).2 = (u' v).2 := by rw [hu v (mem_ball_self G R v)]
    simp only [cz_apply]
    rw [h1, h2, h3]

omit [Fintype V] [DecidableEq V] in
/-- A final flip read in `𝔽₂`. -/
theorem bz_xor (a : ZMod 2) (b : Bool) : bz (xor (bz.symm a) b) = a + bz b := by
  rcases Observer.zmod_two_cases a with rfl | rfl <;> cases b <;> decide

omit [Fintype V] [DecidableEq V] in
/-- One site: the fair bit of a reset site and the final flip add up to a flip of rate
`siteRate e p v`. -/
theorem site_sum (p : ℝ) (v : V) (a : ZMod 2) :
    ∑ c : ZMod 2 × Bool, (if resetPart e v c.1 + bz c.2 = a then
      1 / 16 * Upper.flipProb p c.2 else 0) = 1 / 8 * Cyclic.bern (siteRate e p v) a := by
  rw [Fintype.sum_prod_type]
  simp only [Observer.sum_zmod_two, Fintype.sum_bool]
  unfold resetPart siteRate
  rcases e v with q | r
  · simp only [Sum.elim_inl]
    rcases Observer.zmod_two_cases a with rfl | rfl <;>
      simp [bz, Upper.flipProb, Cyclic.bern] <;> ring_nf
  · simp only [Sum.elim_inr]
    rcases Observer.zmod_two_cases a with rfl | rfl <;>
      simp +decide [Upper.flipProb, Cyclic.bern] <;> ring_nf

/-- The law of the total noise `Z ⊕ E - σ X` of the rule with final flips of rate `p`: a mixture
over the source bits of independent flips (rate `p` at active sites, `1/2` at reset sites). -/
def noiseP (p : ℝ) (z : Observer.Cfg V) : ℝ :=
  ∑ s : V → Fin 3 → ZMod 2, (1 / 8 : ℝ) ^ Fintype.card V *
    ∏ v, Cyclic.bern (siteRate e p v) (z v - mixPart e B A₁ s v)

omit [Fintype V] [DecidableEq V] in
/-- Splitting the fresh variables of model (1) into source bits and the rest. -/
def seedSplit : (V → Fin 3 → ZMod 2) × (V → ZMod 2 × Bool) ≃ (V → Seed × Bool) where
  toFun st v := ((st.1 v, (st.2 v).1), (st.2 v).2)
  invFun u := (fun v => (u v).1.1, fun v => ((u v).1.2, (u v).2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {G : SimpleGraph V} {R : ℕ} {πg : Equiv.Perm (Fin 3)}
  {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- **The kernel of the rule with final flips**: `P(y | x) = N_p(y - σ x)`. -/
theorem cycKernel_eq (x y : Config V) :
    (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel x y =
      noiseP e B A₁ p (cz y - Observer.sitePerm (sitePermOf e πg) (cz x)) := by
  set w := cz y - Observer.sitePerm (sitePermOf e πg) (cz x) with hw
  unfold LocalDynamics.kernel noiseP
  change (∑ u : V → Seed × Bool, _) = _
  rw [← (seedSplit (V := V)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have hout : ∀ t : V → ZMod 2 × Bool,
      (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).out x (seedSplit (s, t)) = y ↔
        ∀ v, resetPart e v (t v).1 + bz (t v).2 = w v - mixPart e B A₁ s v := by
    intro t
    simp only [funext_iff]
    refine forall_congr' fun v => ?_
    rw [← bz.apply_eq_iff_eq]
    change bz (xor (bz.symm (cz x (sitePermOf e πg v) + mixPart e B A₁ s v +
      resetPart e v (t v).1)) (t v).2) = bz (y v) ↔ _
    rw [bz_xor]
    simp only [hw, Pi.sub_apply, Observer.sitePerm_apply, cz_apply]
    constructor <;> intro h <;> linear_combination h
  have hwt : ∀ t : V → ZMod 2 × Bool,
      (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).weight (seedSplit (s, t)) =
        ∏ v, (1 / 16 * Upper.flipProb p (t v).2) := fun t => rfl
  simp only [if_congr (hout _) rfl rfl, hwt]
  have hprod : ∀ t : V → ZMod 2 × Bool,
      (if ∀ v, resetPart e v (t v).1 + bz (t v).2 = w v - mixPart e B A₁ s v then
        ∏ v, 1 / 16 * Upper.flipProb p (t v).2 else 0) =
      ∏ v, (if resetPart e v (t v).1 + bz (t v).2 = w v - mixPart e B A₁ s v then
        1 / 16 * Upper.flipProb p (t v).2 else 0) := fun t => by
    rw [Fintype.prod_ite_zero]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun v (c : ZMod 2 × Bool) =>
    if resetPart e v c.1 + bz c.2 = w v - mixPart e B A₁ s v then
      1 / 16 * Upper.flipProb p c.2 else 0)]
  simp only [site_sum, prod_mul_distrib, prod_const, card_univ]

end Ideal

/-! ## Closed form, the Cycle kernel, stationarity and freshness -/

section Closed

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {Rs : Type*} [Fintype Rs]
  [DecidableEq Rs]
variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))

omit [DecidableEq Rs] in
/-- **Closed form of the noise law**: independent groups with the noise word
`q = noiseLaw A₁ (bernProd p)` and fair bits on the reset sites. -/
theorem noiseP_closed (p : ℝ) (z : Observer.Cfg V) :
    noiseP e B A₁ p z = (1 / 2 : ℝ) ^ Fintype.card Rs *
      ∏ i : Fin 3, Matrix.noiseLaw A₁ (Matrix.bernProd p) (groupPart e z i) := by
  unfold noiseP
  have hprod : ∀ s : V → Fin 3 → ZMod 2,
      ∏ v, Cyclic.bern (siteRate e p v) (z v - mixPart e B A₁ s v) =
        (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3,
          Matrix.bernProd p (groupPart e z i - A₁ *ᵥ (fun c : B => s c i)) := by
    intro s
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, mul_comm]
    congr 1
    · simp only [siteRate, mixPart, Equiv.apply_symm_apply, Sum.elim_inr, sub_zero, bern_half,
        prod_const, card_univ]
    · rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => ?_
      unfold Matrix.bernProd
      refine prod_congr rfl fun t _ => ?_
      simp only [siteRate, mixPart, groupPart, bern_eq_ite, Matrix.mulVec, dotProduct,
        Equiv.apply_symm_apply, Sum.elim_inl, Pi.sub_apply]
  simp_rw [hprod]
  have h8 : ∀ s : V → Fin 3 → ZMod 2, (1 / 8 : ℝ) ^ Fintype.card V *
      ((1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3,
        Matrix.bernProd p (groupPart e z i - A₁ *ᵥ (fun c : B => s c i))) =
      (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3, (((2 : ℝ) ^ Fintype.card V)⁻¹ *
        Matrix.bernProd p (groupPart e z i - A₁ *ᵥ (fun c : B => s c i))) := by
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
    Matrix.bernProd p (groupPart e z i - A₁ *ᵥ (fun c : B => S c)))]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_restrict_avg B (fun U => Matrix.bernProd p (groupPart e z i - A₁ *ᵥ U))]
  unfold Matrix.noiseLaw
  rw [Fintype.card_coe]

omit [DecidableEq Rs] in
/-- The closed form written with the observer part's product laws, relabelled by `e`. -/
theorem noiseP_eq_sumLaw (p : ℝ) (z : Observer.Cfg V) :
    noiseP e B A₁ p z = Observer.sumLaw
      (Observer.blockLaw fun _ : Fin 3 => Matrix.noiseLaw A₁ (Matrix.bernProd p))
      (Observer.uniformLaw Rs) (fun w => z (e.symm w)) := by
  rw [noiseP_closed, mul_comm]
  rfl

/-- **`k`-wise uniformity on the network.** If every set of at most `k` rows of `A₁` is
independent, the noise law of the network is `k`-wise uniform. -/
theorem kWiseUniform_noiseP {k : ℕ} (hA : Matrix.RowsIndependent k A₁) (p : ℝ) :
    Observer.KWiseUniform k (noiseP e B A₁ p) := by
  have h := kWiseUniform_relabel e (Observer.kWiseUniform_sumLaw
    (Observer.kWiseUniform_blockLaw (fun _ : Fin 3 => Saturate.kWiseUniform_matrixNoise hA p))
    (Observer.kWiseUniform_uniformLaw (V := Rs) k))
  have hfun : noiseP e B A₁ p = fun z => Observer.sumLaw
      (Observer.blockLaw fun _ : Fin 3 => Matrix.noiseLaw A₁ (Matrix.bernProd p))
      (Observer.uniformLaw Rs) (fun w => z (e.symm w)) := funext (noiseP_eq_sumLaw e B A₁ p)
  rw [hfun]
  exact h

variable {G : SimpleGraph V} {R : ℕ} {πg : Equiv.Perm (Fin 3)}
  {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [DecidableEq Rs] in
/-- The kernel of a layout rule with final flips, group by group. -/
theorem cycKernel_groups (x y : Config V) :
    (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel x y =
      (1 / 2 : ℝ) ^ Fintype.card Rs * ∏ i : Fin 3, Matrix.noiseLaw A₁ (Matrix.bernProd p)
        (groupPart e (cz y) i - groupPart e (cz x) (πg i)) := by
  rw [cycKernel_eq, noiseP_closed]
  simp_rw [groupPart_sub_sitePerm]

omit [DecidableEq Rs] in
/-- **The rule Cycle of (12) with final flips** is the cyclic part's `kCyc q` on the three
groups, `q = noiseLaw A₁ (bernProd p)`, times a fair bit on every reset site. -/
theorem cycKernel_cyc {hτ : ∀ v, InBall G R v (sitePermOf e cycPerm v)} (x y : Config V) :
    (Upper.flipDyn (cycIdeal e B A₁ G R cycPerm hτ hsrc) p hp0 hp1).kernel x y =
      (1 / 2 : ℝ) ^ Fintype.card Rs *
        Cyclic.kCyc (Matrix.noiseLaw A₁ (Matrix.bernProd p)) (triOf e x) (triOf e y) := by
  have h0 : cycPerm 0 = 2 := by decide
  have h1 : cycPerm 1 = 0 := by decide
  have h2 : cycPerm 2 = 1 := by decide
  rw [cycKernel_groups, Fin.prod_univ_three, h0, h1, h2]
  simp only [Cyclic.kCyc, Cyclic.noise3_apply, Cyclic.rot_apply, triOf, Prod.fst_sub,
    Prod.snd_sub]
  ring

omit [Fintype Rs] [DecidableEq Rs] in
/-- On `𝔽₂` configurations the rule is the observer part's additive rule `Y = σ X + N`. -/
theorem zK_cycKernel :
    zK (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel =
      Observer.addKernel ⇑(Observer.sitePerm (sitePermOf e πg)) (noiseP e B A₁ p) := by
  funext x y
  simp [zK, cycKernel_eq, Observer.addKernel]

/-- The kernel and its time reversal are `k`-wise fresh when small row sets of `A₁` are
independent. -/
theorem kWiseFresh_cycKernel {k : ℕ} (hA : Matrix.RowsIndependent k A₁) :
    Observer.KWiseFresh k
        (zK (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel) ∧
      Observer.KWiseFresh k (Observer.revKernel
        (zK (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel)) := by
  rw [zK_cycKernel]
  exact Observer.theorem2_item2_additive _ (kWiseUniform_noiseP e B A₁ hA p)

omit [Fintype Rs] [DecidableEq Rs] in
/-- The uniform law is stationary for every layout rule with final flips. -/
theorem isStationary_cycKernel :
    IsStationary (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel
      uniformLaw := by
  set T := Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1
  have hN : ∑ z, noiseP e B A₁ p z = 1 := by
    have h := T.sum_kernel (fun _ => false)
    simp only [T, cycKernel_eq] at h
    rw [← h]
    exact (Fintype.sum_equiv (cz.trans (Equiv.subRight
      (Observer.sitePerm (sitePermOf e πg) (cz fun _ => false)))) _ _ fun y => rfl).symm
  refine ⟨⟨fun _ => by unfold uniformLaw; positivity, Positive.sum_uniformLaw⟩, fun y => ?_⟩
  simp only [uniformLaw, ← mul_sum, T, cycKernel_eq]
  rw [sum_comp_kernel_arg (noiseP e B A₁ p) (cz y), hN, mul_one]

omit [Fintype Rs] [DecidableEq Rs] in
/-- The layout rules with final flips are systems of model (1) with the uniform stationary
law. -/
theorem isFlipSystem_cycKernel :
    Upper.IsFlipSystem G R p (Upper.flipDyn (cycIdeal e B A₁ G R πg hτ hsrc) p hp0 hp1).kernel
      uniformLaw :=
  ⟨_, hp0, hp1, rfl, isStationary_cycKernel e B A₁ hp0 hp1⟩

end Closed

/-! ## Masks -/

section Masks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

omit [DecidableEq V] in
theorem flipLaw_xorCfg (p : ℝ) (z w y : Config V) :
    Upper.flipLaw p (xorCfg z w) (xorCfg z y) = Upper.flipLaw p w y := by
  unfold Upper.flipLaw xorCfg
  refine prod_congr rfl fun v _ => ?_
  cases w v <;> cases y v <;> cases z v <;> rfl

/-- A mask added immediately before the final flips is a mask of the outputs. -/
theorem kernel_flipDyn_maskDyn (S : LocalDynamics G R) (z : Config V) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (Upper.flipDyn (maskDyn S z) p hp0 hp1).kernel =
      maskKernel z (Upper.flipDyn S p hp0 hp1).kernel := by
  funext x y
  rw [maskKernel, Upper.flipDyn_kernel, Upper.flipDyn_kernel, kernel_maskDyn]
  unfold maskKernel
  refine Fintype.sum_equiv (Function.Involutive.toPerm (xorCfg z) (xorCfg_xorCfg z)) _ _ fun w => ?_
  show _ = S.kernel x (xorCfg z w) * Upper.flipLaw p (xorCfg z w) (xorCfg z y)
  rw [flipLaw_xorCfg]

/-- **Masks keep the systems of model (1).** "Take Cycle and add any fixed mask `z` to every
output. This may be done immediately before the final flips." -/
theorem isFlipSystem_maskKernel {p : ℝ} {P : Config V → Config V → ℝ}
    (h : Upper.IsFlipSystem G R p P uniformLaw) (z : Config V) :
    Upper.IsFlipSystem G R p (maskKernel z P) uniformLaw := by
  obtain ⟨S, hp0, hp1, rfl, hπ⟩ := h
  exact ⟨maskDyn S z, hp0, hp1, kernel_flipDyn_maskDyn S z hp0 hp1,
    isStationary_maskKernel_uniform hπ z⟩

end Masks

/-! ## Coin records -/

section Records

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The stationary movie of `t + 1` frames of a kernel `P` with initial law `π`, on `𝔽₂`
configurations (the observer part's chain law). -/
def movieLaw (P : Config V → Config V → ℝ) (π : Config V → ℝ) (t : ℕ) :
    (Fin (t + 1) → Observer.Cfg V) → ℝ :=
  Observer.chainLaw (fun x => π (cz.symm x)) (zK P) t

/-- **Coin records at budget `k`**: for every number of frames, every reading of at most `k`
distinct sites per frame of the stationary movie has the law of independent fair bits at all
sites and times (`CoinRecords.adaptive`: then the same holds for every adaptive experiment with
private coins). -/
def CoinRecords (k : ℕ) (P : Config V → Config V → ℝ) (π : Config V → ℝ) : Prop :=
  ∀ t : ℕ, Observer.UniformRecords k (movieLaw P π t)

/-- Coin records: every adaptive experiment with private coins reading at most `k` distinct sites
per frame (choices adapting to earlier answers, also within a frame) has the output law it has
on independent fair bits. -/
theorem CoinRecords.adaptive {k : ℕ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : CoinRecords k P π) (t : ℕ) {C O : Type*} [Fintype C] [DecidableEq O]
    (Rob : Observer.RandObserver C (Fin (t + 1) × V) O)
    (hR : ∀ c, Observer.Budget k (Rob.tree c)) (o : O) :
    Rob.law Observer.movieAns (movieLaw P π t) o =
      Rob.law Observer.movieAns (Observer.freshLaw t) o :=
  Observer.movieRandLaw_eq_of_uniformRecords (h t) (Observer.uniformRecords_freshLaw k t) Rob hR o

/-- A `k`-wise fresh kernel with uniform stationary law has coin records at budget `k`. -/
theorem coinRecords_of_kWiseFresh {k : ℕ} {P : Config V → Config V → ℝ}
    (hP : Observer.KWiseFresh k (zK P)) : CoinRecords k P uniformLaw := by
  intro t
  have hμ : (fun x => uniformLaw (cz.symm x)) = Observer.uniformLaw V := by
    funext x
    simp [uniformLaw, Observer.uniformLaw]
  unfold movieLaw
  rw [hμ]
  exact Observer.uniformRecords_chainLaw (Observer.kWiseUniform_uniformLaw k) hP t

/-- Fair coins have coin records at every budget. -/
theorem coinRecords_coin (k : ℕ) : CoinRecords k (Upper.coinKernel (V := V)) uniformLaw := by
  refine coinRecords_of_kWiseFresh ?_
  have : zK (Upper.coinKernel (V := V)) = Observer.freshKernel := zK_fresh
  rw [this]
  exact Observer.kWiseFresh_freshKernel k

/-- A panel is a record of the two-frame movie. -/
theorem panel_eq_recordMass (P : Config V → Config V → ℝ) (π : Config V → ℝ) (B : Finset V)
    (x y : Config V) :
    panel (jointLaw P π) B x y =
      Observer.recordMass (movieLaw P π 1) (fun _ => B) ![cz x, cz y] := by
  unfold panel Observer.recordMass
  rw [sum_filter, ← (piFinTwoEquiv fun _ => Observer.Cfg V).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_equiv cz _ _ fun x' => Fintype.sum_equiv cz _ _ fun y' => ?_
  have hc : (Agree B x' x ∧ Agree B y' y) ↔ ∀ i : Fin 2, ∀ v ∈ B,
      (piFinTwoEquiv fun _ => Observer.Cfg V).symm (cz x', cz y') i v = ![cz x, cz y] i v := by
    simp [Fin.forall_fin_two, Agree]
  rw [if_congr hc rfl rfl]
  simp [movieLaw, Observer.chainLaw, jointLaw, zK]

/-- Coin records imply that all panels at budget `k` are those of independent fair bits. -/
theorem CoinRecords.localData_eq {k : ℕ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (h : CoinRecords k P π) : localData k P π = localData k Upper.coinKernel uniformLaw := by
  funext B x y
  rw [Upper.localData_coin]
  unfold localData
  split_ifs with hB
  · rw [panel_eq_recordMass, h 1 (fun _ => B) (fun _ => hB)]
    rw [prod_const, card_univ, Fintype.card_fin, one_div, inv_pow]
  · rfl

/-- Coin records imply `Δ_k = 0`. -/
theorem CoinRecords.obsError_eq_zero {k : ℕ} {P : Config V → Config V → ℝ}
    {π : Config V → ℝ} (h : CoinRecords k P π) : Upper.obsError k P π = 0 := by
  refine Upper.obsError_eq_zero fun B hB x y => ?_
  have h1 := congrFun (congrFun (congrFun h.localData_eq B) x) y
  have h2 := congrFun (congrFun (congrFun h.localData_eq B) y) x
  simp only [localData, hB, ite_true] at h1 h2
  rw [h1, h2]
  exact Upper.panel_coin_symm hB x y

end Records

end Cap
end Irrev
