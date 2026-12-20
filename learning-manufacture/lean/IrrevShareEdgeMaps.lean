import IrrevShareModel
import IrrevShareEdgeSite

/-!
# Shared systems on an edgeless graph are mixtures of site maps

"When does shared randomness change what a graph can hide?", section "Why isolated sites
differ":

> Given all draws except the final flips, a site on an edgeless graph either resets to a constant
> or applies a permutation of its input bit. [...] These two bounds hold for the same process,
> even with arbitrary dependence among its maps.

On the edgeless graph `⊥` every ball is a single site, so given the signal and the seeds, site
`v` applies a map `Bool → Bool` to its own bit. Pushing the law of the signal and the seeds
forward gives a law `ρ` on fields of maps `g : V → Bool → Bool`, with arbitrary dependence
between sites, and the kernel is `P(y | x) = ∑_g ρ(g) ∏_v flipProb p (g_v(x_v) ⊕ y_v)`.

## Definitions
* `mapKernel p g`: the kernel with the fixed field of maps `g` (`K^g` of the paper).
* `mixKernel ρ p`: the kernel of the law `ρ` on fields of maps.
* `siteMapLaw ρ i`, `siteLaw π i`: the laws of the map and of the bit at site `i`.
* `resetProb ρ i = r_i`: the probability that site `i` resets; `meanReset ρ = r̄`.

## Main results
* `ball_bot`: balls of the edgeless graph are single sites.
* `isSharedSystem_bot_mix`: every shared system on `⊥` (any range, any budget) has the kernel
  `mixKernel ρ p` of some law `ρ` on fields of maps.
* `sum_flipLaw_site`, `sum_mixKernel_site`: one output site of a flip law and of a mixture.
* `siteStat`: the site marginals of a stationary mixture satisfy the hypotheses of the one-site
  calculation (`SiteStat`); `resetProb_eq`: `r_i` is the reset mass of the site law.
* `siteMapDyn`, `flipDyn_siteMapDyn_kernel`: independent site maps (on any graph) are a local
  dynamics whose kernel is the mixture of the product law `prodMapLaw`;
  `mixKernel_prodMapLaw`, `siteMapLaw_prodMapLaw`: its kernel is a product, its site laws are the
  given ones.
-/

noncomputable section

namespace Irrev.Share.Edge

open Finset Irrev Irrev.Cap Irrev.Cap.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Balls of the edgeless graph -/

omit [DecidableEq V] in
theorem mem_ball_bot {R : ℕ} {v w : V} : w ∈ ball (⊥ : SimpleGraph V) R v ↔ w = v := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact mem_ball_self _ R v⟩
  obtain ⟨q, -⟩ := mem_ball.1 h
  cases q with
  | nil => rfl
  | cons h _ => exact absurd h (by simp)

omit [DecidableEq V] in
theorem ball_bot (R : ℕ) (v : V) : ball (⊥ : SimpleGraph V) R v = {v} := by
  ext w; rw [mem_ball_bot, mem_singleton]

/-! ## Laws on fields of maps -/

/-- `K^g(y | x) = ∏_v flipProb p (g_v(x_v) ⊕ y_v)`: the kernel with the fixed field of maps
`g`. -/
def mapKernel (p : ℝ) (g : V → Bool → Bool) (x y : Config V) : ℝ :=
  flipLaw p (fun v => g v (x v)) y

/-- The kernel of a law `ρ` on fields of maps: `P(y | x) = ∑_g ρ(g) K^g(y | x)`. -/
def mixKernel (ρ : (V → Bool → Bool) → ℝ) (p : ℝ) (x y : Config V) : ℝ :=
  ∑ g, ρ g * mapKernel p g x y

/-- The law of the map at site `i`. -/
def siteMapLaw (ρ : (V → Bool → Bool) → ℝ) (i : V) (h : Bool → Bool) : ℝ :=
  ∑ g, if g i = h then ρ g else 0

/-- The law of the bit at site `i`. -/
def siteLaw (π : Config V → ℝ) (i : V) (a : Bool) : ℝ :=
  ∑ x, if x i = a then π x else 0

/-- `r_i`: the probability that site `i` resets to a constant. -/
def resetProb (ρ : (V → Bool → Bool) → ℝ) (i : V) : ℝ :=
  ∑ g, if g i true = g i false then ρ g else 0

/-- `r̄ = n⁻¹ ∑_i r_i`, the average reset probability. -/
def meanReset (ρ : (V → Bool → Bool) → ℝ) : ℝ :=
  (∑ i, resetProb ρ i) / Fintype.card V

/-- Expectations of a function of one coordinate are computed from the marginal. -/
theorem sum_mul_comp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (μ : α → ℝ)
    (f : α → β) (ψ : β → ℝ) :
    ∑ a, μ a * ψ (f a) = ∑ b, (∑ a, if f a = b then μ a else 0) * ψ b := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [ite_mul]

variable {p : ℝ}

omit [DecidableEq V] in
theorem mapKernel_pos (hp0 : 0 < p) (hp1 : p < 1) (g : V → Bool → Bool) (x y : Config V) :
    0 < mapKernel p g x y :=
  flipLaw_pos hp0 hp1 _ _

omit [DecidableEq V] in
theorem mapKernel_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : V → Bool → Bool) (x y : Config V) :
    0 ≤ mapKernel p g x y :=
  flipLaw_nonneg hp0 hp1 _ _

theorem sum_mapKernel (g : V → Bool → Bool) (x : Config V) : ∑ y, mapKernel p g x y = 1 :=
  sum_flipLaw p _

variable {ρ : (V → Bool → Bool) → ℝ}

theorem mixKernel_nonneg (hρ : IsLaw ρ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Config V) :
    0 ≤ mixKernel ρ p x y :=
  sum_nonneg fun g _ => mul_nonneg (hρ.nonneg g) (mapKernel_nonneg hp0 hp1 g x y)

theorem sum_mixKernel (hρ : IsLaw ρ) (x : Config V) : ∑ y, mixKernel ρ p x y = 1 := by
  unfold mixKernel
  rw [sum_comm]
  simp only [← mul_sum, sum_mapKernel, mul_one]
  exact hρ.sum_eq_one

theorem exists_pos_of_isLaw {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsLaw μ) :
    ∃ a, 0 < μ a := by
  by_contra h
  push Not at h
  have : ∑ a, μ a ≤ 0 := sum_nonpos fun a _ => h a
  linarith [hμ.sum_eq_one]

theorem mixKernel_pos (hρ : IsLaw ρ) (hp0 : 0 < p) (hp1 : p < 1) (x y : Config V) :
    0 < mixKernel ρ p x y := by
  obtain ⟨g, hg⟩ := exists_pos_of_isLaw hρ
  exact sum_pos' (fun g' _ => mul_nonneg (hρ.nonneg g') (mapKernel_nonneg hp0.le hp1.le g' x y))
    ⟨g, mem_univ g, mul_pos hg (mapKernel_pos hp0 hp1 g x y)⟩

/-! ## One output site -/

/-- The flip law seen at one output site. -/
theorem sum_flipLaw_site (p : ℝ) (z : Config V) (i : V) (φ : Bool → ℝ) :
    ∑ y, flipLaw p z y * φ (y i) = ∑ c, flipProb p (xor (z i) c) * φ c := by
  set G : V → Bool → ℝ := fun v b => flipProb p (xor (z v) b) * (if v = i then φ b else 1)
  have h1 : ∀ y : Config V, flipLaw p z y * φ (y i) = ∏ v, G v (y v) := by
    intro y
    simp only [G, prod_mul_distrib, flipLaw]
    congr 1
    rw [prod_ite_eq']
    simp
  rw [sum_congr rfl fun y _ => h1 y, sum_prod_sites]
  have h2 : ∀ v, G v true + G v false =
      if v = i then ∑ c, flipProb p (xor (z i) c) * φ c else 1 := by
    intro v
    by_cases hv : v = i
    · subst hv
      simp [G]
    · simp only [G, hv, ite_false, mul_one]
      exact flipProb_add p (z v)
  rw [prod_congr rfl fun v _ => h2 v, prod_ite_eq']
  simp

/-- A mixture seen at one output site: the site kernel of the site law of the maps. -/
theorem sum_mixKernel_site (ρ : (V → Bool → Bool) → ℝ) (p : ℝ) (x : Config V) (i : V)
    (φ : Bool → ℝ) :
    ∑ y, mixKernel ρ p x y * φ (y i) = ∑ c, siteKernel (siteMapLaw ρ i) p (x i) c * φ c := by
  have h1 : ∑ y, mixKernel ρ p x y * φ (y i) =
      ∑ g, ρ g * ∑ c, flipProb p (xor (g i (x i)) c) * φ c := by
    unfold mixKernel
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    exact sum_flipLaw_site p (fun v => g v (x v)) i φ
  have h2 := sum_mul_comp ρ (fun g : V → Bool → Bool => g i)
    (fun h : Bool → Bool => ∑ c, flipProb p (xor (h (x i)) c) * φ c)
  beta_reduce at h2
  rw [h1, h2]
  unfold siteKernel siteMapLaw
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun h _ => sum_congr rfl fun g _ => ?_
  ring

/-! ## The site marginals of a stationary mixture -/

variable {π : Config V → ℝ}

theorem siteMapLaw_nonneg (hρ : IsLaw ρ) (i : V) (h : Bool → Bool) : 0 ≤ siteMapLaw ρ i h :=
  sum_nonneg fun g _ => by split_ifs <;> simp [hρ.nonneg g]

theorem sum_siteMapLaw (hρ : IsLaw ρ) (i : V) : ∑ h, siteMapLaw ρ i h = 1 := by
  unfold siteMapLaw
  rw [sum_comm]
  simp [hρ.sum_eq_one]

theorem siteLaw_nonneg (hπ : IsLaw π) (i : V) (a : Bool) : 0 ≤ siteLaw π i a :=
  sum_nonneg fun x _ => by split_ifs <;> simp [hπ.nonneg x]

theorem sum_siteLaw (hπ : IsLaw π) (i : V) : ∑ a, siteLaw π i a = 1 := by
  unfold siteLaw
  rw [sum_comm]
  simp [hπ.sum_eq_one]

/-- Stationarity at one site. -/
theorem siteLaw_stationary (hπ : IsStationary (mixKernel ρ p) π) (i : V) (c : Bool) :
    ∑ a, siteLaw π i a * siteKernel (siteMapLaw ρ i) p a c = siteLaw π i c := by
  have h1 : siteLaw π i c = ∑ x, π x * ∑ y, mixKernel ρ p x y * (if y i = c then 1 else 0) := by
    unfold siteLaw
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hπ.invariant y]
    split_ifs <;> simp
  rw [h1]
  have h2 : ∀ x : Config V, ∑ y, mixKernel ρ p x y * (if y i = c then (1 : ℝ) else 0) =
      siteKernel (siteMapLaw ρ i) p (x i) c := by
    intro x
    rw [sum_mixKernel_site ρ p x i (fun c' => if c' = c then (1 : ℝ) else 0)]
    simp
  simp only [h2]
  have h3 := sum_mul_comp π (fun x : Config V => x i)
    (fun a => siteKernel (siteMapLaw ρ i) p a c)
  beta_reduce at h3
  rw [h3]
  rfl

/-- The site marginals satisfy the hypotheses of the one-site calculation. -/
theorem siteStat (hρ : IsLaw ρ) (hπ : IsStationary (mixKernel ρ p) π) (i : V) :
    SiteStat (siteMapLaw ρ i) (siteLaw π i) p where
  map_nonneg := siteMapLaw_nonneg hρ i
  map_sum := sum_siteMapLaw hρ i
  bit_nonneg := siteLaw_nonneg hπ.isLaw i
  bit_sum := sum_siteLaw hπ.isLaw i
  stationary := siteLaw_stationary hπ i

/-- `r_i` is the reset mass of the law of the map at site `i`. -/
theorem resetProb_eq (ρ : (V → Bool → Bool) → ℝ) (i : V) :
    resetProb ρ i = resetMass (siteMapLaw ρ i) := by
  have h1 : resetProb ρ i = ∑ g, ρ g * (if g i true = g i false then (1 : ℝ) else 0) := by
    unfold resetProb
    refine sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  have h2 := sum_mul_comp ρ (fun g : V → Bool → Bool => g i)
    (fun h : Bool → Bool => if h true = h false then (1 : ℝ) else 0)
  beta_reduce at h2
  rw [h1, h2, sum_boolMap]
  simp [resetMass, siteMapLaw]

theorem resetProb_nonneg (hρ : IsLaw ρ) (i : V) : 0 ≤ resetProb ρ i :=
  sum_nonneg fun g _ => by split_ifs <;> simp [hρ.nonneg g]

theorem resetProb_le_one (hρ : IsLaw ρ) (i : V) : resetProb ρ i ≤ 1 := by
  rw [← hρ.sum_eq_one]
  exact sum_le_sum fun g _ => by split_ifs <;> simp [hρ.nonneg g]

/-! ## Every shared system on the edgeless graph is a mixture of site maps -/

/-- The kernel of a local dynamics followed by flips, as an average over the fresh variables. -/
theorem flipDyn_kernel_eq_sum {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x y : Config V) :
    (flipDyn S p hp0 hp1).kernel x y = ∑ u, S.weight u * flipLaw p (S.out x u) y := by
  rw [flipDyn_kernel]
  unfold LocalDynamics.kernel
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp [ite_mul]

omit [DecidableEq V] in
/-- On the edgeless graph the next ideal state is a field of maps applied to the current one. -/
theorem out_bot {R : ℕ} (S : LocalDynamics (⊥ : SimpleGraph V) R) (x : Config V)
    (u : V → S.W) : S.out x u = fun v => S.f v (fun _ => x v) u := by
  funext v
  refine S.isLocal v x (fun _ => x v) u u (fun w hw => ?_) (Agree.refl _ _)
  rw [mem_ball_bot.1 hw]

/-- **Shared systems on an edgeless graph.** For every range `R` and budget `B`, the kernel of a
shared system on `⊥` is `mixKernel ρ p` for a law `ρ` on fields of maps (the image of the law of
the signal and the seeds). -/
theorem isSharedSystem_bot_mix {R : ℕ} {B : SignalBudget} {P : Config V → Config V → ℝ}
    (h : IsSharedSystem (⊥ : SimpleGraph V) R p B P π) :
    (0 ≤ p ∧ p ≤ 1) ∧ ∃ ρ : (V → Bool → Bool) → ℝ, IsLaw ρ ∧ P = mixKernel ρ p := by
  obtain ⟨N, w, Pc, hw, -, hc, hP, -⟩ := h
  choose S hp0 hp1 hS using hc
  obtain ⟨s₀, -⟩ := exists_pos_of_isLaw hw
  refine ⟨⟨hp0 s₀, hp1 s₀⟩, ?_⟩
  let mapOf : (s : Fin N) → (V → (S s).W) → V → Bool → Bool :=
    fun s u v b => (S s).f v (fun _ => b) u
  let ρ : (V → Bool → Bool) → ℝ :=
    fun g => ∑ s, w s * ∑ u, if mapOf s u = g then (S s).weight u else 0
  refine ⟨ρ, ⟨fun g => ?_, ?_⟩, ?_⟩
  · exact sum_nonneg fun s _ => mul_nonneg (hw.nonneg s)
      (sum_nonneg fun u _ => by split_ifs <;> simp [(S s).weight_nonneg u])
  · simp only [ρ]
    rw [sum_comm]
    refine (sum_congr rfl fun s _ => ?_).trans hw.sum_eq_one
    rw [← mul_sum, sum_comm]
    simp [(S s).sum_weight]
  · funext x y
    rw [hP]
    unfold mixKernel mapKernel
    calc ∑ s, w s * Pc s x y = ∑ s, ∑ u, w s * (S s).weight u *
          flipLaw p (fun v => mapOf s u v (x v)) y := by
          refine sum_congr rfl fun s _ => ?_
          rw [← hS s, flipDyn_kernel_eq_sum, mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [out_bot, mul_assoc]
      _ = ∑ g, ρ g * flipLaw p (fun v => g v (x v)) y := by
          simp only [ρ, sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun s _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          simp only [mul_ite, ite_mul, mul_zero, zero_mul]
          rw [sum_ite_eq]
          simp

/-! ## Independent site maps -/

/-- Independent site maps on any graph: the seed of site `v` is its map, of law `ρ₁ v`, and the
ideal bit is `u_v(x_v)`. -/
def siteMapDyn (G : SimpleGraph V) (R : ℕ) (ρ₁ : V → (Bool → Bool) → ℝ)
    (hρ₁ : ∀ v, IsLaw (ρ₁ v)) : LocalDynamics G R where
  W := Bool → Bool
  μ := ρ₁
  μ_nonneg v := (hρ₁ v).nonneg
  μ_sum v := (hρ₁ v).sum_eq_one
  f v x u := u v (x v)
  isLocal v := fun _ _ _ _ hx hu => by
    simp only [hx v (mem_ball_self G R v), hu v (mem_ball_self G R v)]

/-- The product law of independent site maps. -/
def prodMapLaw (ρ₁ : V → (Bool → Bool) → ℝ) (g : V → Bool → Bool) : ℝ := ∏ v, ρ₁ v (g v)

theorem isLaw_prodMapLaw {ρ₁ : V → (Bool → Bool) → ℝ} (hρ₁ : ∀ v, IsLaw (ρ₁ v)) :
    IsLaw (prodMapLaw ρ₁) where
  nonneg g := prod_nonneg fun v _ => (hρ₁ v).nonneg (g v)
  sum_eq_one := by
    unfold prodMapLaw
    rw [← Fintype.prod_sum (fun v h => ρ₁ v h)]
    exact prod_eq_one fun v _ => (hρ₁ v).sum_eq_one

theorem flipDyn_siteMapDyn_kernel {G : SimpleGraph V} {R : ℕ} {ρ₁ : V → (Bool → Bool) → ℝ}
    (hρ₁ : ∀ v, IsLaw (ρ₁ v)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (flipDyn (siteMapDyn G R ρ₁ hρ₁) p hp0 hp1).kernel = mixKernel (prodMapLaw ρ₁) p := by
  funext x y
  rw [flipDyn_kernel_eq_sum]
  rfl

/-- Independent site maps give a product kernel. -/
theorem mixKernel_prodMapLaw (ρ₁ : V → (Bool → Bool) → ℝ) (x y : Config V) :
    mixKernel (prodMapLaw ρ₁) p x y = ∏ v, siteKernel (ρ₁ v) p (x v) (y v) := by
  unfold mixKernel mapKernel prodMapLaw siteKernel flipLaw
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

/-- The site law of the maps of independent site maps. -/
theorem siteMapLaw_prodMapLaw {ρ₁ : V → (Bool → Bool) → ℝ} (hρ₁ : ∀ v, IsLaw (ρ₁ v)) (i : V) :
    siteMapLaw (prodMapLaw ρ₁) i = ρ₁ i := by
  funext h
  set F : V → (Bool → Bool) → ℝ := fun v h' =>
    if v = i then (if h' = h then ρ₁ v h' else 0) else ρ₁ v h'
  have e : ∀ g : V → Bool → Bool, (if g i = h then prodMapLaw ρ₁ g else 0) = ∏ v, F v (g v) := by
    intro g
    by_cases hg : g i = h
    · rw [ite_eq_left hg]
      refine prod_congr rfl fun v _ => ?_
      by_cases hv : v = i
      · subst hv; simp [F, hg]
      · simp [F, hv]
    · rw [ite_eq_right hg]
      exact (prod_eq_zero (mem_univ i) (by simp [F, hg])).symm
  unfold siteMapLaw
  rw [sum_congr rfl fun g _ => e g, ← Fintype.prod_sum F]
  have e2 : ∀ v, ∑ h', F v h' = if v = i then ρ₁ i h else 1 := by
    intro v
    by_cases hv : v = i
    · subst hv; simp [F]
    · simp only [F, hv, ite_false]; exact (hρ₁ v).sum_eq_one
  rw [prod_congr rfl fun v _ => e2 v, prod_ite_eq']
  simp

end Irrev.Share.Edge
