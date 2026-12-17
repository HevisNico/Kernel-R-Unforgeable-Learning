import IrrevPositiveExamples
import IrrevObserverMain
import IrrevCyclicMixing
import IrrevMatrixGraph

/-! # The reversible and cyclic rules (9) as local dynamics on a network

Assembly of the formalization of "Can every local observer miss the arrow of time?"
(`arrow.tex`, section "Putting the systems on the network"). This file turns the abstract
rules (9) into local dynamics (1) on the sites of a graph and proves that they satisfy the
paper's model: range `R`, noise bound (2) with `η = 1/32`, positive kernel, uniform stationary
law (`linDyn_admissibleUniform`).

## Layout
The sites `V` are split by an equivalence `e : V ≃ (Fin 3 × Fin m) ⊕ Rs`: the site
`e.symm (inl (i, t))` is member `i` of the triple `t` (group `i` of the rules (9)), the sites
`e.symm (inr r)` are reset sites. The random sources are a set `B` of sites and `A₁` is a binary
matrix with rows the triples and columns the sources (Lemma 5).

## The implemented dynamics (what is formalized exactly)
Every site `v` carries a fresh variable `U_v = (S_v, E_v) ∈ 𝔽₂³ × 𝔽₂`, independent across sites
and steps: `S_v` is three fair bits (used only when `v` is a source), and `E_v` is a final flip,
equal to `1` with probability `1/32` at active sites and `1/2` at reset sites
(`seedLaw`). The update is
* at an active site `v = (i, t)`: `Y_v = X_{(πg i, t)} + ∑_{c ∈ B} A₁ t c · S_c(i) + E_v`;
* at a reset site: `Y_v = X_v + E_v` with a fair `E_v`, i.e. a fresh fair bit.
With `πg = id` this is the reversible rule `Y = X + Z` and with `πg = (· - 1)` the cyclic rule
`Y = T X + Z` of (9), where on every group `Z = A₁ U + E` with `U` uniform on `𝔽₂^B` and
independent `Bernoulli(1/32)` flips. The paper realizes the `Bernoulli(1/32)` flip by five fair
bits and the reset by one more fair bit; the model (1) allows any finite law for `U_v`, so the
flip is drawn directly. The rule reads `X` at the other member of the triple and `S` at the
sources used by its row: both are within the range `R` by the hypotheses `hτ` and `hsrc` of
`linDyn`.

## Main results
* `linDyn_kernel`: the kernel is `P(y | x) = N(y - σ x)` with `σ` the site permutation of the
  rule and `N = noiseLawN` the law of the noise vector.
* `noiseLawN_eq`: `N` is a mixture of products of independent flips (the form used for (2)).
* `linDyn_admissibleUniform`: the dynamics satisfies (1)–(2) with `η = 1/32` and has the
  uniform stationary law.
-/

noncomputable section

namespace Irrev
namespace Network

open Finset

/-! ## Bits as elements of `ZMod 2` -/

/-- The bit `b` as an element of `𝔽₂ = ZMod 2`. -/
def bz : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> decide
  right_inv a := by fin_cases a <;> rfl

theorem bz_not (b : Bool) : bz (!b) = bz b + 1 := by cases b <;> decide

section Cfg

variable {V : Type*}

/-- `Bool` configurations as `ZMod 2` configurations (the observer part's states). -/
def cz : Config V ≃ Observer.Cfg V := Equiv.piCongrRight fun _ => bz

@[simp] theorem cz_apply (x : Config V) (v : V) : cz x v = bz (x v) := rfl

theorem cz_comp (x : Config V) (ρ : V → V) : cz (x ∘ ρ) = cz x ∘ ρ := rfl

theorem cz_flipAt [DecidableEq V] (y : Config V) (v : V) :
    cz (flipAt y v) = cz y + Pi.single v 1 := by
  funext w
  by_cases h : w = v
  · subst h
    simp [flipAt, bz_not]
  · simp [flipAt, h]

/-- A kernel on `Bool` configurations read on `ZMod 2` configurations. -/
def zK (P : Config V → Config V → ℝ) : Observer.Cfg V → Observer.Cfg V → ℝ :=
  fun x y => P (cz.symm x) (cz.symm y)

end Cfg

/-! ## Flip noise and the noise bound (2) -/

theorem bern_add_one (p : ℝ) (a : ZMod 2) :
    Cyclic.bern p a + Cyclic.bern p (a + 1) = 1 := by
  obtain rfl | rfl := Observer.zmod_two_cases a
  · rw [show ((0 : ZMod 2) + 1) = 1 by decide, Cyclic.bern_zero, Cyclic.bern_one]; ring
  · rw [show ((1 : ZMod 2) + 1) = 0 by decide, Cyclic.bern_zero, Cyclic.bern_one]; ring

theorem le_bern {p η : ℝ} (h1 : η ≤ p) (h2 : η ≤ 1 - p) (a : ZMod 2) : η ≤ Cyclic.bern p a := by
  unfold Cyclic.bern; split_ifs <;> assumption

theorem bern_eq_ite (p : ℝ) (a : ZMod 2) :
    Cyclic.bern p a = if a = 1 then p else 1 - p := by
  obtain rfl | rfl := Observer.zmod_two_cases a
  · rw [Cyclic.bern_zero]; simp
  · rw [Cyclic.bern_one]; simp

theorem bern_half (a : ZMod 2) : Cyclic.bern (1 / 2) a = 1 / 2 := by
  obtain rfl | rfl := Observer.zmod_two_cases a
  · rw [Cyclic.bern_zero]; norm_num
  · rw [Cyclic.bern_one]

/-- One flip-product term: flipping coordinate `v` loses at most the factor `η`. -/
theorem flip_prod_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hp : ∀ i, η ≤ p i ∧ η ≤ 1 - p i) (a a' : ι → ZMod 2) (v : ι)
    (h1 : a' v = a v + 1) (h2 : ∀ i, i ≠ v → a' i = a i) :
    η * (∏ i, Cyclic.bern (p i) (a i) + ∏ i, Cyclic.bern (p i) (a' i)) ≤
      ∏ i, Cyclic.bern (p i) (a i) := by
  have hnn : ∀ i b, 0 ≤ Cyclic.bern (p i) b := fun i b =>
    hη.trans (le_bern (hp i).1 (hp i).2 b)
  set Q := ∏ i ∈ univ.erase v, Cyclic.bern (p i) (a i)
  have hQ : 0 ≤ Q := prod_nonneg fun i _ => hnn i _
  have e1 : ∏ i, Cyclic.bern (p i) (a i) = Cyclic.bern (p v) (a v) * Q :=
    (mul_prod_erase univ (fun i => Cyclic.bern (p i) (a i)) (mem_univ v)).symm
  have e2 : ∏ i, Cyclic.bern (p i) (a' i) = Cyclic.bern (p v) (a v + 1) * Q := by
    rw [← mul_prod_erase univ (fun i => Cyclic.bern (p i) (a' i)) (mem_univ v), h1]
    congr 1
    exact prod_congr rfl fun i hi => by rw [h2 i (ne_of_mem_erase hi)]
  rw [e1, e2, ← add_mul, bern_add_one, one_mul]
  exact mul_le_mul_of_nonneg_right (le_bern (hp v).1 (hp v).2 _) hQ

/-- Mixtures of flip products satisfy the noise bound (2) coordinatewise. -/
theorem flip_mix_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (lam : Ω → ℝ)
    (hlam : ∀ s, 0 ≤ lam s) (M : Ω → ι → ZMod 2) (p : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hp : ∀ i, η ≤ p i ∧ η ≤ 1 - p i) (z : ι → ZMod 2) (v : ι) :
    η * (∑ s, lam s * ∏ i, Cyclic.bern (p i) (z i - M s i) +
        ∑ s, lam s * ∏ i, Cyclic.bern (p i) ((z + Pi.single v 1 : ι → ZMod 2) i - M s i)) ≤
      ∑ s, lam s * ∏ i, Cyclic.bern (p i) (z i - M s i) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have h := flip_prod_bound p hη hp (fun i => z i - M s i)
    (fun i => (z + Pi.single v 1 : ι → ZMod 2) i - M s i) v
    (by simp only [Pi.add_apply, Pi.single_eq_same]; abel)
    (fun i hi => by simp [hi])
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (hlam s)

/-! ## The layout of the three groups and the reset sites -/

section Layout

variable {V : Type*} {m : ℕ} {Rs : Type*}

/-- The site permutation of a rule (9): `πg` on the group index of the active sites, identity
on the reset sites. The rule reads `X` at `sitePermOf e πg v` to produce `Y_v`. -/
def sitePermOf (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (πg : Equiv.Perm (Fin 3)) : Equiv.Perm V :=
  (e.trans ((πg.prodCongr (Equiv.refl (Fin m))).sumCongr (Equiv.refl Rs))).trans e.symm

theorem sitePermOf_inl (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (πg : Equiv.Perm (Fin 3))
    (p : Fin 3 × Fin m) : sitePermOf e πg (e.symm (.inl p)) = e.symm (.inl (πg p.1, p.2)) := by
  simp [sitePermOf]
  rfl

theorem sitePermOf_inr (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (πg : Equiv.Perm (Fin 3)) (r : Rs) :
    sitePermOf e πg (e.symm (.inr r)) = e.symm (.inr r) := by
  simp [sitePermOf]

theorem sitePermOf_refl (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (v : V) :
    sitePermOf e (Equiv.refl _) v = v := by
  simp only [sitePermOf, Equiv.trans_apply]
  rcases h : e v with p | r
  · simp [← h]
  · simp [← h]

/-- Flip rate of site `v`: `1/32` at active sites, `1/2` (a fresh fair bit) at reset sites. -/
def rate (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (v : V) : ℝ :=
  Sum.elim (fun _ => 1 / 32) (fun _ => 1 / 2) (e v)

theorem rate_bounds (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (v : V) :
    1 / 32 ≤ rate e v ∧ 1 / 32 ≤ 1 - rate e v := by
  unfold rate
  rcases e v with p | r <;> norm_num

theorem rate_pos (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (v : V) : 0 < rate e v ∧ rate e v < 1 := by
  have := rate_bounds e v
  constructor <;> linarith

/-- The fresh variable of a site: three source bits and a final flip. -/
abbrev Seed := (Fin 3 → ZMod 2) × ZMod 2

variable [Fintype V] [DecidableEq V]

variable (e : V ≃ (Fin 3 × Fin m) ⊕ Rs) (B : Finset V) (A₁ : Matrix (Fin m) B (ZMod 2))

/-- Law of the fresh variable of site `v`: three fair source bits and a flip of rate
`rate e v`. -/
def seedLaw (v : V) (w : Seed) : ℝ := (1 / 8) * Cyclic.bern (rate e v) w.2

/-- The product law of all fresh variables. -/
def seedWeight (u : V → Seed) : ℝ := ∏ v, seedLaw e v (u v)

/-- The source part of the noise: `(A₁ S(i))_t` at the active site `(i, t)`, `0` at reset
sites. -/
def mixPart (s : V → Fin 3 → ZMod 2) : Observer.Cfg V := fun v =>
  Sum.elim (fun p : Fin 3 × Fin m => ∑ c : B, A₁ p.2 c * s c p.1) (fun _ => 0) (e v)

/-- The noise vector `Z = A₁ S + E` (blockwise) built from the fresh variables. -/
def noiseMap (u : V → Seed) : Observer.Cfg V :=
  mixPart e B A₁ (fun v => (u v).1) + fun v => (u v).2

/-- The law `N` of the noise vector. -/
def noiseLawN (z : Observer.Cfg V) : ℝ :=
  ∑ u : V → Seed, if noiseMap e B A₁ u = z then seedWeight e u else 0

omit [Fintype V] [DecidableEq V] in
theorem seedLaw_nonneg (v : V) (w : Seed) : 0 ≤ seedLaw e v w :=
  mul_nonneg (by norm_num) (Cyclic.bern_pos (rate_pos e v).1 (rate_pos e v).2 _).le

omit [Fintype V] [DecidableEq V] in
theorem seedLaw_sum (v : V) : ∑ w, seedLaw e v w = 1 := by
  unfold seedLaw
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, Cyclic.sum_zmod_two, Cyclic.bern_zero, Cyclic.bern_one, sub_add_cancel,
    mul_one, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **The rules (9) as a local dynamics (1).** `πg = Equiv.refl _` gives the reversible rule,
`πg = Equiv.subRight 1` the cyclic rule. The rule at `v` reads `X` at `sitePermOf e πg v`, the
source bits of the sources used by its row and its own flip; `hτ` and `hsrc` say these sites
are in `B_R(v)`. -/
def linDyn (G : SimpleGraph V) (R : ℕ) (πg : Equiv.Perm (Fin 3))
    (hτ : ∀ v, InBall G R v (sitePermOf e πg v))
    (hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c) :
    LocalDynamics G R where
  W := Seed
  μ := seedLaw e
  μ_nonneg := seedLaw_nonneg e
  μ_sum := seedLaw_sum e
  f v x u := bz.symm (cz x (sitePermOf e πg v) + noiseMap e B A₁ u v)
  isLocal v := by
    intro x x' u u' hx hu
    have h1 : x (sitePermOf e πg v) = x' (sitePermOf e πg v) := hx _ (mem_ball.2 (hτ v))
    have h2 : noiseMap e B A₁ u v = noiseMap e B A₁ u' v := by
      simp only [noiseMap, mixPart, Pi.add_apply]
      rw [hu v (mem_ball_self G R v)]
      congr 1
      rcases hv : e v with p | r
      · simp only [Sum.elim_inl]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : A₁ p.2 c = 0
        · simp [hc]
        · have hv' : v = e.symm (.inl p) := by rw [← hv, Equiv.symm_apply_apply]
          rw [hu c (mem_ball.2 (hv' ▸ hsrc p c hc))]
      · rfl
    simp only [cz_apply]
    rw [h1, h2]

variable {G : SimpleGraph V} {R : ℕ} {πg : Equiv.Perm (Fin 3)}
  {hτ : ∀ v, InBall G R v (sitePermOf e πg v)}
  {hsrc : ∀ (p : Fin 3 × Fin m) (c : B), A₁ p.2 c ≠ 0 → InBall G R (e.symm (.inl p)) c}

/-- The kernel of the rule: `P(y | x) = N(y - σ x)` with `σ x = x ∘ sitePermOf e πg`. -/
theorem linDyn_kernel (x y : Config V) :
    (linDyn e B A₁ G R πg hτ hsrc).kernel x y =
      noiseLawN e B A₁ (cz y - Observer.sitePerm (sitePermOf e πg) (cz x)) := by
  unfold LocalDynamics.kernel noiseLawN
  refine sum_congr rfl fun u _ => ?_
  have key : (linDyn e B A₁ G R πg hτ hsrc).out x u = y ↔
      noiseMap e B A₁ u = cz y - Observer.sitePerm (sitePermOf e πg) (cz x) := by
    simp only [funext_iff, LocalDynamics.out, linDyn, Pi.sub_apply, cz_apply,
      Observer.sitePerm_apply, Equiv.symm_apply_eq]
    refine forall_congr' fun v => ?_
    rw [eq_sub_iff_add_eq, add_comm]
  rw [if_congr key rfl rfl]
  rfl

/-- The noise law as a mixture of products of independent flips. -/
theorem noiseLawN_eq (z : Observer.Cfg V) :
    noiseLawN e B A₁ z = ∑ s : V → Fin 3 → ZMod 2, (1 / 8 : ℝ) ^ Fintype.card V *
      ∏ v, Cyclic.bern (rate e v) (z v - mixPart e B A₁ s v) := by
  unfold noiseLawN
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => Fin 3 → ZMod 2)
    (fun _ => ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have key : ∀ b : V → ZMod 2,
      (noiseMap e B A₁ ((Equiv.arrowProdEquivProdArrow V (fun _ => Fin 3 → ZMod 2)
        (fun _ => ZMod 2)).symm (s, b)) = z ↔ b = z - mixPart e B A₁ s) := by
    intro b
    simp only [noiseMap, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    constructor
    · intro h; rw [← h]; abel
    · intro h
      subst h
      change mixPart e B A₁ s + (z - mixPart e B A₁ s) = z
      abel
  simp only [if_congr (key _) rfl rfl, sum_ite_eq', mem_univ, ite_true]
  simp only [seedWeight, seedLaw, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
    prod_mul_distrib, prod_const, card_univ, Pi.sub_apply]

theorem noiseLawN_pos (z : Observer.Cfg V) : 0 < noiseLawN e B A₁ z := by
  rw [noiseLawN_eq]
  refine sum_pos (fun s _ => mul_pos (by positivity) (prod_pos fun v _ => ?_)) univ_nonempty
  exact Cyclic.bern_pos (rate_pos e v).1 (rate_pos e v).2 _

theorem noiseLawN_bound (z : Observer.Cfg V) (v : V) :
    1 / 32 * (noiseLawN e B A₁ z + noiseLawN e B A₁ (z + Pi.single v 1)) ≤
      noiseLawN e B A₁ z := by
  simp only [noiseLawN_eq]
  exact flip_mix_bound (fun _ => (1 / 8 : ℝ) ^ Fintype.card V) (fun _ => by positivity)
    (mixPart e B A₁) (rate e) (by norm_num) (rate_bounds e) z v

theorem noiseLawN_sum : ∑ z, noiseLawN e B A₁ z = 1 := by
  unfold noiseLawN
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  unfold seedWeight
  rw [← Fintype.prod_sum (fun v w => seedLaw e v w)]
  exact prod_eq_one fun v _ => seedLaw_sum e v

theorem sum_comp_kernel_arg (F : Observer.Cfg V → ℝ) (c : Observer.Cfg V) (σ : Observer.Cfg V ≃+
    Observer.Cfg V) : ∑ x : Config V, F (c - σ (cz x)) = ∑ z, F z := by
  exact (Equiv.sum_comp (cz.trans σ.toEquiv) (fun w => F (c - w))).trans
    (Equiv.sum_comp (Equiv.subLeft c) F)

/-- **The rules (9) on the network satisfy the model.** Local dynamics of range `R`, positive
kernel, noise bound (2) with `η = 1/32`, uniform stationary law. -/
theorem linDyn_admissibleUniform :
    AdmissibleUniform G R (1 / 32) (linDyn e B A₁ G R πg hτ hsrc).kernel uniformLaw where
  isLocal := ⟨_, rfl⟩
  pos x y := by rw [linDyn_kernel]; exact noiseLawN_pos e B A₁ _
  noise x y v := by
    rw [linDyn_kernel, linDyn_kernel, cz_flipAt]
    have : cz y + Pi.single v 1 - Observer.sitePerm (sitePermOf e πg) (cz x) =
        (cz y - Observer.sitePerm (sitePermOf e πg) (cz x)) + Pi.single v 1 := by abel
    rw [this]
    exact noiseLawN_bound e B A₁ _ v
  stationary := by
    refine ⟨⟨fun _ => by unfold uniformLaw; positivity, Positive.sum_uniformLaw⟩, fun y => ?_⟩
    simp only [uniformLaw, ← mul_sum, linDyn_kernel]
    rw [sum_comp_kernel_arg (noiseLawN e B A₁) (cz y), noiseLawN_sum, mul_one]
  uniform := rfl

end Layout

end Network
end Irrev
