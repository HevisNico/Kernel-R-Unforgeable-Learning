import IrrevShareMomentPredict
import IrrevCapTheorem

/-!
# Proposition 13 in the limit

"When does shared randomness change what a graph can hide?", Proposition 13 and the last paragraph
of its proof:

> **Proposition 13.** Suppose the sole constraint on `S` is `|supp S| ≤ m(k)`, with
> `m(k) = o(k)`. With exact panels, `P_α = θ C_α` for every `0 < α ≤ ∞`.
>
> [...] Since `K → ∞`, the limits in (limits) give `θ C_α` as an upper bound. Ignoring `S`
> gives equality.

Convention (limits) of the paper is `F = sup_{R < ∞} limsup_{k → ∞} sup_{G ∈ 𝒢} F_{R,k}(G)`
("Budgets may oscillate"). For a family `G i` of graphs of maximum degree at most `D` and budgets
`1 ≤ m(k) = o(k)`, the cutoff `K(k) = ⌊k / (2m(k) - 1)⌋` tends to infinity
(`tendsto_cutoff`), so the finite bound `predSh_le_support` gives the upper bound; the systems of
model (1) are shared systems with one signal value (`predRK_le_predSh`), so Theorem 1 of the base
paper (`Cap.theorem7_prediction`) gives the lower bound. The value is the same with `liminf` in
place of `limsup`.

## Main results
* `predRisk_shared_le_one`, `predSh_nonneg`, `predSh_le_one`: `0 ≤ P_{α,R,k}(G) ≤ 1` under every
  signal budget.
* `predRK_le_predSh`: ignoring the signal, `P_{α,R,k}(G)` of model (1) is at most the risk under the
  budget `|supp S| ≤ m` for `m ≥ 1`.
* `tendsto_cutoff`: `m(k) = o(k)` and `m ≥ 1` give `⌊k / (2m(k) - 1)⌋ → ∞`.
* `proposition13`: **Proposition 13**: `sup_R limsup_k sup_G P_{α,R,k}(G) = C_α θ(𝒢)` (as least
  upper bounds), and the same with `liminf`, for every order `0 < α ≤ ∞`.
-/

noncomputable section

namespace Irrev.Share.Moment

open Finset Filter Topology Irrev Irrev.Cap
open scoped ENNReal

/-! ## Bounds on one graph -/

section OneGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ} {p : ℝ}

/-- The risk under any signal budget is at most `1` (the uniform predictor). -/
theorem predRisk_shared_le_one [Nonempty V] {B : SignalBudget} {α : ℝ≥0∞} (hα : α ≠ 0)
    (k : ℕ) : predRisk α (IsSharedSystem G R p B) k ≤ 1 := by
  have h := predRisk_le_unif hα (C := IsSharedSystem G R p B) (k := k) (h₀ := 0)
    fun P π hP x => by
      obtain ⟨hnn, hsum⟩ := hP.row
      exact ⟨⟨hnn x, hsum x⟩, renyiEnt_nonneg ⟨hnn x, hsum x⟩ hα⟩
  rw [sub_zero, ENNReal.ofReal_natCast] at h
  refine h.trans (le_of_eq ?_)
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem predSh_nonneg {B : SignalBudget} {k : ℕ} {α : ℝ≥0∞} :
    0 ≤ predSh G p B R k α :=
  ENNReal.toReal_nonneg

theorem predSh_le_one [Nonempty V] {B : SignalBudget} {k : ℕ} {α : ℝ≥0∞} (hα : α ≠ 0) :
    predSh G p B R k α ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact predRisk_shared_le_one hα k)

/-- **Ignoring the signal.** Systems of model (1) are shared systems with a constant signal, so for
`m ≥ 1` the risk under the budget `|supp S| ≤ m` is at least the risk `P_{α,R,k}(G)` of
model (1). -/
theorem predRK_le_predSh [Nonempty V] {m k : ℕ} (hm : 1 ≤ m) {α : ℝ≥0∞} (hα : α ≠ 0) :
    predRK G p R k α ≤ predSh G p (supportBudget m) R k α := by
  unfold predRK predSh
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (predRisk_shared_le_one hα k)) ?_
  unfold predRisk
  exact minimaxRisk_mono fun s hs => isSharedSystem_of_isFlipSystem hs (supportBudget_one hm)

end OneGraph

/-! ## The limit -/

/-- `m(k) = o(k)` with `m ≥ 1` makes the cutoff `K(k) = ⌊k / (2m(k) - 1)⌋` tend to infinity. -/
theorem tendsto_cutoff {m : ℕ → ℕ} (hm1 : ∀ k, 1 ≤ m k)
    (hmo : (fun k => (m k : ℝ)) =o[atTop] fun k => (k : ℝ)) :
    Tendsto (fun k => k / (2 * m k - 1)) atTop atTop := by
  rw [tendsto_atTop]
  intro K₀
  have hc : (0 : ℝ) < 1 / (2 * K₀ + 2) := by positivity
  filter_upwards [hmo.def hc] with k hk
  simp only [Real.norm_natCast] at hk
  have hm := hm1 k
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : (K₀ : ℝ) * (2 * m k) ≤ k := by
    have h2 : (m k : ℝ) * (2 * K₀ + 2) ≤ k := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hk
      exact hk
    have h3 : (0 : ℝ) ≤ m k := Nat.cast_nonneg _
    nlinarith
  have h4 : K₀ * (2 * m k) ≤ k := by exact_mod_cast h1
  have h5 : K₀ * (2 * m k - 1) ≤ K₀ * (2 * m k) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj] {D : ℕ} {p : ℝ}

/-- **Proposition 13.** For a family of graphs of maximum degree at most `D`, a flip rate
`0 < p < 1/2`, an order `0 < α ≤ ∞` and budgets `1 ≤ m(k) = o(k)` on the support of the signal,
`sup_R limsup_{k → ∞} sup_G P_{α,R,k}(G) = C_α θ(𝒢)`, as the least upper bound of the inner
`limsup`s over all ranges `R`; the same holds with `liminf`. -/
theorem proposition13 [∀ i, Nonempty (V i)] (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {α : ℝ≥0∞} (hα : α ≠ 0) {m : ℕ → ℕ} (hm1 : ∀ k, 1 ≤ m k)
    (hmo : (fun k => (m k : ℝ)) =o[atTop] fun k => (k : ℝ)) :
    IsLUB (Set.range fun R => limsup (fun k => familySup fun i =>
        predSh (G i) p (supportBudget (m k)) R k α) atTop) (capAlpha α p * theta G) ∧
      IsLUB (Set.range fun R => liminf (fun k => familySup fun i =>
        predSh (G i) p (supportBudget (m k)) R k α) atTop) (capAlpha α p * theta G) := by
  set g : ℕ → ℕ → ℝ := fun R k => familySup fun i =>
    predSh (G i) p (supportBudget (m k)) R k α with hg
  set f : ℕ → ℕ → ℝ := fun R k => familySup fun i => predRK (G i) p R k α with hf
  set cα := capAlpha α p
  have hcα : 0 ≤ cα := capAlpha_nonneg hp0.le (by linarith) hα
  have hg0 : ∀ R k, 0 ≤ g R k := fun R k => familySup_nonneg fun i => predSh_nonneg
  have hg1 : ∀ R k, g R k ≤ 1 := fun R k => familySup_le zero_le_one fun i => predSh_le_one hα
  obtain ⟨⟨l, hl, hlub⟩, -⟩ := Cap.theorem7_prediction hD hp0 hp hα
  -- lower bound: `l R ≤ f R k ≤ g R k`
  have hfanti : ∀ R, Antitone (f R) := fun R k k' hk =>
    familySup_le (familySup_nonneg fun i => predRK_nonneg) fun i =>
      (predRK_anti hα hk).trans (le_familySup (fun i => predRK_le_one hα) i)
  have hlg : ∀ R k, l R ≤ g R k := fun R k =>
    ((hfanti R).le_of_tendsto (hl R) k).trans (familySup_le (hg0 R k) fun i =>
      (predRK_le_predSh (hm1 k) hα).trans (le_familySup (fun i => predSh_le_one hα) i))
  have hbdd : ∀ R, IsBoundedUnder (· ≤ ·) atTop (g R) := fun R => isBoundedUnder_of ⟨1, hg1 R⟩
  have hbdd' : ∀ R, IsBoundedUnder (· ≥ ·) atTop (g R) := fun R => isBoundedUnder_of ⟨0, hg0 R⟩
  have hlow : ∀ R, l R ≤ liminf (g R) atTop := fun R =>
    le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (hg1 R)) (Eventually.of_forall (hlg R))
  have hinf_sup : ∀ R, liminf (g R) atTop ≤ limsup (g R) atTop := fun R =>
    liminf_le_limsup (hbdd R) (hbdd' R)
  -- upper bound, for fixed `a > 0` and slack `δ > 0`
  have key : ∀ R, ∀ a : ℝ, 0 < a → ∀ δ : ℝ, 0 < δ →
      limsup (g R) atTop ≤ cα * (theta G + δ + 2 * ((D : ℝ) + 1) ^ R * a) := by
    intro R a ha δ hδ
    obtain ⟨K₀, hK₀⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (thetaInner G a) hδ)
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hg0 R)) ?_
    filter_upwards [(tendsto_cutoff hm1 hmo).eventually_ge_atTop (max K₀ 1)] with k hk
    have hk1 : 2 * m k - 1 ≤ k := by
      have h1 : 1 ≤ k / (2 * m k - 1) := (le_max_right _ _).trans hk
      have := hm1 k
      exact (Nat.one_le_div_iff (by omega)).1 h1
    refine familySup_le (by positivity [supSAK_nonneg (G := G) a K₀, theta_nonneg (G := G)])
      fun i => (predSh_le_support (hD i) (hm1 k) hk1 ha.le hα hp0 hp).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hcα
    have h1 := sAK_anti_K (G := G i) a ((le_max_left _ _).trans hk)
    have h2 := le_supSAK (G := G) a K₀ i
    have h3 := thetaInner_le_theta (G := G) ha
    linarith
  have hup : ∀ R, limsup (g R) atTop ≤ cα * theta G := by
    intro R
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set B : ℝ := 2 * ((D : ℝ) + 1) ^ R
    have hB : 0 ≤ B := by positivity
    have h := key R (ε / (2 * (cα * B + 1))) (by positivity) (ε / (2 * (cα + 1)))
      (by positivity)
    have e1 : cα * (ε / (2 * (cα + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e2 : cα * (B * (ε / (2 * (cα * B + 1)))) ≤ ε / 2 := by
      rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hcα hB]
    nlinarith
  refine ⟨⟨?_, fun b hb => ?_⟩, ⟨?_, fun b hb => ?_⟩⟩
  · rintro _ ⟨R, rfl⟩
    exact hup R
  · refine hlub.2 ?_
    rintro _ ⟨R, rfl⟩
    exact ((hlow R).trans (hinf_sup R)).trans (hb ⟨R, rfl⟩)
  · rintro _ ⟨R, rfl⟩
    exact (hinf_sup R).trans (hup R)
  · refine hlub.2 ?_
    rintro _ ⟨R, rfl⟩
    exact (hlow R).trans (hb ⟨R, rfl⟩)

end Irrev.Share.Moment
