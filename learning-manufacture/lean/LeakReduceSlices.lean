import LeakReduceCorrect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Testing a long prefix one slice at a time (consensus.tex, §18)

A random table `W ω : K × K^{k'} → K` (written `K → K^{k'} → K`; in the paper `k' = k - 1`, the
first coordinate indexes the blocks) is tested against the slices `P_t` already chosen at the
first coordinates `j_t`, each at an independent uniform point `Z_t`. The survival probability is
`μ = Pr[∀ t, W(j_t, Z_t) = P_t(Z_t)]`.

Main results
* `mass_eq`: `μ = 𝔼_ω ∏_t Pr_z[W ω (j_t, z) = P_t(z)]` (the test points are independent).
* `mass_snoc`, `mass_snoc_le`: adding a block multiplies the weight by the agreement of the new
  slice; in particular `μ` decreases.
* `recover_le_mass`: full recovery of a completion implies that every test passes.
* `firstPass_value`: the rejection sampler with `J` trials keeps the first passing trial; its
  value is `(1 - (1 - p)^J)/p · 𝔼[pass · F]`, i.e. on success the trial has the conditional law.
* `one_sub_pow_le_exp`: `(1 - p)^J ≤ e^{-4}` when `p ≥ δ` and `J ≥ 4/δ`.
* `cheap_extension`: if `μ ≥ δ`, `J ≥ 4/δ`, and the candidate block `y` (with slice
  interpolation `P_y`) keeps `μ_{new} ≥ 0.99 μ`, then the sampled word `U` equals `y` with
  probability greater than `0.80`; the bound is `(1 - e^{-4}) · 0.84 · 0.99`.
* `mass_drop`: if every answer is a word of probability at most `0.80` (the interface to §19)
  then `μ_{a+1} < 0.99 μ_a` whenever `μ_a ≥ δ`, and `μ_B < δ` once `0.99^B < δ`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

/-! ### Products of indicators and the survival mass -/

theorem ind_forall {ι : Type*} [Fintype ι] (p : ι → Prop) : ind (∀ i, p i) = ∏ i, ind (p i) := by
  classical
  by_cases h : ∀ i, p i
  · rw [ind_pos h]; exact (Finset.prod_eq_one fun i _ => ind_pos (h i)).symm
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ind_neg (fun h => hi (h i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_neg hi)).symm

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k' : ℕ}

/-- Agreement of the slice of `W` at the first coordinate `j` with `Q`. -/
def agreeFrac (W : K → (Fin k' → K) → K) (j : K) (Q : (Fin k' → K) → K) : ℝ :=
  pr fun z => W j z = Q z

/-- All prefix tests pass. -/
def passAll {a : ℕ} (W : K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) (Z : Fin a → Fin k' → K) : Prop :=
  ∀ t, W (js t) (Z t) = Ps t (Z t)

/-- The survival mass `μ`. -/
def mass {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) : ℝ :=
  pr fun p : Ω × (Fin a → Fin k' → K) => passAll (W p.1) js Ps p.2

/-- The conditional weight `Pr_Z[all tests pass | ω]`. -/
def weight {a : ℕ} (W : K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) : ℝ :=
  ∏ t, agreeFrac W (js t) (Ps t)

omit [Field K] [DecidableEq K] in
theorem weight_nonneg {a : ℕ} (W : K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) : 0 ≤ weight W js Ps :=
  Finset.prod_nonneg fun _ _ => pr_nonneg _

omit [DecidableEq K] in
theorem pass_weight {a : ℕ} (W : K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) :
    𝔼 Z : Fin a → Fin k' → K, ind (passAll W js Ps Z) = weight W js Ps := by
  unfold passAll weight agreeFrac pr
  simp_rw [ind_forall]
  exact expect_pi_prod (fun t z => ind (W (js t) z = Ps t z))

omit [DecidableEq K] in
/-- The test points are independent: `μ = 𝔼_ω ∏_t agree_t(ω)`. -/
theorem mass_eq {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K)
    (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K) :
    mass W js Ps = 𝔼 ω, weight (W ω) js Ps := by
  unfold mass pr
  rw [expect_prod]
  simp_rw [pass_weight]

omit [Field K] [DecidableEq K] in
theorem weight_snoc {a : ℕ} (W : K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) (j : K) (Q : (Fin k' → K) → K) :
    weight W (Fin.snoc js j) (Fin.snoc Ps Q) = weight W js Ps * agreeFrac W j Q := by
  unfold weight
  rw [Fin.prod_univ_castSucc]
  simp

omit [DecidableEq K] in
theorem mass_snoc {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K)
    (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K) (j : K) (Q : (Fin k' → K) → K) :
    mass W (Fin.snoc js j) (Fin.snoc Ps Q) = 𝔼 ω, weight (W ω) js Ps * agreeFrac (W ω) j Q := by
  rw [mass_eq]
  simp_rw [weight_snoc]

omit [DecidableEq K] in
/-- **Monotonicity.** Adding a block can only lower the mass. -/
theorem mass_snoc_le {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K)
    (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K) (j : K) (Q : (Fin k' → K) → K) :
    mass W (Fin.snoc js j) (Fin.snoc Ps Q) ≤ mass W js Ps := by
  rw [mass_snoc, mass_eq]
  refine Finset.expect_le_expect fun ω _ => ?_
  exact mul_le_of_le_one_right (weight_nonneg _ _ _) (pr_le_one _)

omit [DecidableEq K] in
theorem mass_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω] (W : Ω → K → (Fin k' → K) → K)
    (js : Fin 0 → K) (Ps : Fin 0 → (Fin k' → K) → K) : mass W js Ps = 1 := by
  rw [mass_eq]
  simp [weight]

omit [DecidableEq K] in
/-- **Full recovery implies that every test passes.** If the slices are those of `Pf`, the
probability that `W` equals `Pf` everywhere is at most the mass. -/
theorem recover_le_mass {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K)
    (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K) (Pf : K → (Fin k' → K) → K)
    (hPs : ∀ t z, Ps t z = Pf (js t) z) : pr (fun ω => W ω = Pf) ≤ mass W js Ps := by
  unfold mass pr
  rw [expect_prod]
  refine Finset.expect_le_expect fun ω _ => ?_
  by_cases h : W ω = Pf
  · rw [ind_pos h]
    have : ∀ Z, ind (passAll (W ω) js Ps Z) = 1 := fun Z => ind_pos fun t => by
      rw [h, hPs]
    simp_rw [this]
    rw [Fintype.expect_const]
  · rw [ind_neg h]; exact Finset.expect_nonneg fun _ _ => ind_nonneg _

/-! ### The rejection sampler -/

open Classical in
/-- The first passing trial, if any. -/
def firstPass {X : Type*} (pass : X → Prop) : {J : ℕ} → (Fin J → X) → Option X
  | 0, _ => none
  | _ + 1, xs => if pass (xs 0) then some (xs 0) else firstPass pass (Fin.tail xs)

/-- **Rejection sampling.** With `p = Pr[pass]`, the value of the first passing trial satisfies
`𝔼[F(first)] · p = 𝔼[pass · F] · (1 - (1 - p)^J)`: on success the kept trial has the conditional
law given `pass`. -/
theorem firstPass_value {X : Type*} [Fintype X] [Nonempty X] (pass : X → Prop)
    (F : X → ℝ) (J : ℕ) :
    (𝔼 xs : Fin J → X, (firstPass pass xs).elim 0 F) * pr pass =
      (𝔼 x, ind (pass x) * F x) * (1 - (1 - pr pass) ^ J) := by
  induction J with
  | zero => simp [firstPass]
  | succ J ih =>
    have hsplit : 𝔼 xs : Fin (J + 1) → X, (firstPass pass xs).elim 0 F =
        𝔼 x : X, (ind (pass x) * F x + (1 - ind (pass x)) *
          𝔼 xs : Fin J → X, (firstPass pass xs).elim 0 F) := by
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => X)
        (fun p => (firstPass pass (Fin.cons p.1 p.2 : Fin (J + 1) → X)).elim 0 F) _
        (fun _ => rfl)]
      rw [expect_prod]
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases h : pass x
      · rw [ind_pos h]; simp [firstPass, h]
      · rw [ind_neg h]; simp [firstPass, h, Fin.tail_cons]
    rw [hsplit, Finset.expect_add_distrib, ← Finset.expect_mul, Finset.expect_sub_distrib,
      Fintype.expect_const]
    change ((𝔼 x, ind (pass x) * F x) + (1 - pr pass) *
      𝔼 xs : Fin J → X, (firstPass pass xs).elim 0 F) * pr pass = _
    rw [add_mul, mul_assoc, ih, pow_succ]
    ring

/-- `(1 - p)^J ≤ e^{-4}` when `δ ≤ p ≤ 1` and `4 ≤ δ J`. -/
theorem one_sub_pow_le_exp {p δ : ℝ} {J : ℕ} (hp : δ ≤ p) (hp1 : p ≤ 1)
    (hJ : 4 ≤ δ * J) : (1 - p) ^ J ≤ Real.exp (-4) := by
  have h0 : 0 ≤ 1 - p := by linarith
  calc (1 - p) ^ J ≤ (Real.exp (-p)) ^ J := by
        gcongr
        linarith [Real.add_one_le_exp (-p)]
    _ = Real.exp (-(p * J)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-4) := by
        gcongr
        have : δ * J ≤ p * J := by gcongr
        linarith

/-- `(1 - e^{-4}) · 0.84 · 0.99 > 0.80`. -/
theorem sampler_numeric : (0.80 : ℝ) < (1 - Real.exp (-4)) * 0.84 * 0.99 := by
  have he : Real.exp (-4) < 1 / 50 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc ((1 : ℝ) / 50)⁻¹ = 50 := by norm_num
      _ < 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
  nlinarith

/-! ### A cheap extension is easy to predict -/

/-- The sampled word on the grid: the corrected next slice of the first passing trial, with
field values other than `1` read as `0`; all zero if no trial passes. -/
def sampleWord {Ω : Type*} {a J n : ℕ} (W : Ω → K → (Fin k' → K) → K) (js : Fin a → K)
    (Ps : Fin a → (Fin k' → K) → K) (jn : K) (d e : ℕ)
    (trials : Fin J → Ω × (Fin a → Fin k' → K)) (dirs : Fin n → Fin k' → K)
    (g : Fin k' → K) : Bool :=
  match firstPass (fun x : Ω × (Fin a → Fin k' → K) => passAll (W x.1) js Ps x.2) trials with
  | some x => decide (corrTable d e (W x.1 jn) dirs g = 1)
  | none => false

/-- The field value of a bit. -/
def bitK (b : Bool) : K := if b then 1 else 0

/-- **A cheap extension is easy to predict** (§18). Suppose the mass is at least `δ`, the sampler
uses `J ≥ 4/δ` trials and `n = 16 m` correction directions with `16 N ≤ 2^m` for the `N` grid
points, the correction parameters satisfy `d + 2e + 1 < q` and `q - 1 ≤ 4(e + 1)`, and the
candidate block `y` has a slice interpolation `P_y` of degree at most `d` on every line, equal
to the bits of `y` on the grid. If `y` keeps `μ_{new} ≥ 0.99 μ`, then the sampled word equals
`y` on the grid with probability greater than `0.80`. -/
theorem cheap_extension {Ω : Type*} [Fintype Ω] [Nonempty Ω] {a J n m d e : ℕ}
    (W : Ω → K → (Fin k' → K) → K) (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K)
    (jn : K) (Py : (Fin k' → K) → K) (grid : Finset (Fin k' → K)) (y : (Fin k' → K) → Bool)
    (hgrid : 1 ≤ grid.card) (hy : ∀ g ∈ grid, Py g = bitK (y g)) (hPy : LineDeg Py d)
    (hq : d + 2 * e + 1 < Fintype.card K) (he : Fintype.card K - 1 ≤ 4 * (e + 1))
    (hn : n = 16 * m) (hm : 16 * grid.card ≤ 2 ^ m) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 4 ≤ δ * J) (hμ : δ ≤ mass W js Ps)
    (hext : 0.99 * mass W js Ps ≤ mass W (Fin.snoc js jn) (Fin.snoc Ps Py)) :
    (0.80 : ℝ) < pr (fun t : (Fin J → Ω × (Fin a → Fin k' → K)) × (Fin n → Fin k' → K) =>
      ∀ g ∈ grid, sampleWord W js Ps jn d e t.1 t.2 g = y g) := by
  classical
  set μ := mass W js Ps with hμdef
  let G : Ω → ℝ := fun ω => weight (W ω) js Ps
  let err : Ω → ℝ := fun ω => pr fun z => W ω jn z ≠ Py z
  let F : Ω → ℝ := fun ω => pr fun dirs : Fin n → Fin k' → K =>
    ∀ g ∈ grid, decide (corrTable d e (W ω jn) dirs g = 1) = y g
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => weight_nonneg _ _ _
  have hμG : μ = 𝔼 ω, G ω := mass_eq W js Ps
  have hμpos : 0 < μ := lt_of_lt_of_le hδ hμ
  have hμ1 : μ ≤ 1 := pr_le_one _
  -- the conditional expected error of the new slice is at most `0.01`
  have herrE : 𝔼 ω, G ω * err ω ≤ 0.01 * μ := by
    have hsn := mass_snoc W js Ps jn Py
    have hagree : ∀ ω, agreeFrac (W ω) jn Py = 1 - err ω := fun ω => by
      have := pr_not (fun z => W ω jn z = Py z)
      simp only [err, ne_eq]
      unfold agreeFrac
      linarith
    simp_rw [hagree, mul_sub, mul_one] at hsn
    rw [Finset.expect_sub_distrib] at hsn
    change _ = (𝔼 ω, G ω) - 𝔼 ω, G ω * err ω at hsn
    rw [← hμG] at hsn
    linarith
  -- Markov under the conditional law: at least `84%` of the slices have error at most `1/16`
  have hgoodE : 0.84 * μ ≤ 𝔼 ω, G ω * ind (err ω ≤ 1 / 16) := by
    have hpt : ∀ ω, G ω - 16 * (G ω * err ω) ≤ G ω * ind (err ω ≤ 1 / 16) := by
      intro ω
      have he0 : 0 ≤ err ω := pr_nonneg _
      by_cases h : err ω ≤ 1 / 16
      · rw [ind_pos h]; nlinarith [hG0 ω]
      · rw [ind_neg h]; push Not at h; nlinarith [hG0 ω]
    have := Finset.expect_le_expect (s := (univ : Finset Ω)) fun ω _ => hpt ω
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, ← hμG] at this
    linarith
  -- correction succeeds with probability at least `0.99` on a good slice
  have hF : ∀ ω, err ω ≤ 1 / 16 → 0.99 ≤ F ω := by
    intro ω hω
    have hfail := pr_corr_fail (n := n) hq he hPy hω grid
    have hnum := (maj_numeric hgrid hm).2
    rw [← hn] at hnum
    have hN : (1 : ℝ) ≤ grid.card := by exact_mod_cast hgrid
    have h256 : 1 / (256 * (grid.card : ℝ)) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsub : pr (fun dirs : Fin n → Fin k' → K =>
        ¬ ∃ g ∈ grid, corrTable d e (W ω jn) dirs g ≠ Py g) ≤ F ω := by
      refine pr_mono fun dirs h g hg => ?_
      push Not at h
      rw [h g hg, hy g hg]
      cases y g <;> simp [bitK]
    rw [pr_not] at hsub
    linarith
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => pr_nonneg _
  -- the sampler
  let pass : Ω × (Fin a → Fin k' → K) → Prop := fun x => passAll (W x.1) js Ps x.2
  have hpass : pr pass = μ := rfl
  have hval := firstPass_value pass (fun x => F x.1) J
  have hpassF : 𝔼 x : Ω × (Fin a → Fin k' → K), ind (pass x) * F x.1 = 𝔼 ω, G ω * F ω := by
    rw [expect_prod]
    refine Finset.expect_congr rfl fun ω _ => ?_
    have : ∀ b : Fin a → Fin k' → K,
        ind (pass (ω, b)) * F (ω, b).1 = ind (passAll (W ω) js Ps b) * F ω := fun b => rfl
    rw [Finset.expect_congr rfl (fun b _ => this b), ← Finset.expect_mul, pass_weight]
  rw [hpassF, hpass] at hval
  have hlowF : 0.99 * (0.84 * μ) ≤ 𝔼 ω, G ω * F ω := by
    calc 0.99 * (0.84 * μ) ≤ 0.99 * 𝔼 ω, G ω * ind (err ω ≤ 1 / 16) := by gcongr
      _ = 𝔼 ω, 0.99 * (G ω * ind (err ω ≤ 1 / 16)) := Finset.mul_expect _ _ _
      _ ≤ 𝔼 ω, G ω * F ω := Finset.expect_le_expect fun ω _ => by
          by_cases h : err ω ≤ 1 / 16
          · rw [ind_pos h]; nlinarith [hF ω h, hG0 ω]
          · rw [ind_neg h]; nlinarith [hF0 ω, hG0 ω]
  have hexp := one_sub_pow_le_exp hμ hμ1 hJ
  have hnum := sampler_numeric
  have hV : (0.80 : ℝ) < 𝔼 xs : Fin J → Ω × (Fin a → Fin k' → K),
      (firstPass pass xs).elim 0 (fun x => F x.1) := by
    have h1 : (1 - Real.exp (-4)) * 0.84 * 0.99 * μ ≤
        (𝔼 xs : Fin J → Ω × (Fin a → Fin k' → K), (firstPass pass xs).elim 0 (fun x => F x.1)) *
          μ := by
      rw [hval]
      have hfac : 0 ≤ 1 - (1 - μ) ^ J := by
        have : (1 - μ) ^ J ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
      calc (1 - Real.exp (-4)) * 0.84 * 0.99 * μ = (0.99 * (0.84 * μ)) * (1 - Real.exp (-4)) := by
            ring
        _ ≤ (𝔼 ω, G ω * F ω) * (1 - (1 - μ) ^ J) := by
            gcongr
            · nlinarith
            · linarith
    have := le_of_mul_le_mul_right h1 hμpos
    linarith
  refine lt_of_lt_of_le hV ?_
  unfold pr
  rw [expect_prod]
  refine Finset.expect_le_expect fun xs _ => ?_
  unfold sampleWord
  cases hfp : firstPass pass xs with
  | none =>
      simp only [Option.elim]
      exact Finset.expect_nonneg fun _ _ => ind_nonneg _
  | some x =>
      have hfp' : firstPass (fun x : Ω × (Fin a → Fin k' → K) => passAll (W x.1) js Ps x.2) xs =
          some x := hfp
      simp only [Option.elim, F, hfp']
      exact le_rfl

/-- **The mass drops below `δ`.** If at every step the mass is at least `δ` only when the chosen
block cuts it below `0.99` of its value (the contrapositive of `cheap_extension` together with
the amplification of §19), then after `B` steps with `0.99^B < δ` the mass is below `δ`. -/
theorem mass_drop {μ : ℕ → ℝ} {δ : ℝ} {B : ℕ} (h0 : μ 0 = 1) (hmono : ∀ a, μ (a + 1) ≤ μ a)
    (hdrop : ∀ a, δ ≤ μ a → μ (a + 1) < 0.99 * μ a) (hB : (0.99 : ℝ) ^ B < δ) : μ B < δ := by
  by_contra hc
  push Not at hc
  have hanti : ∀ a b, a ≤ b → μ b ≤ μ a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hmono b).trans ih
  have hpow : ∀ a ≤ B, μ a ≤ 0.99 ^ a := by
    intro a ha
    induction a with
    | zero => simp [h0]
    | succ a ih =>
      have hδa : δ ≤ μ a := hc.trans (hanti a B (by omega))
      have h1 := hdrop a hδa
      have ih' := ih (by omega)
      rw [pow_succ]
      nlinarith
  have := hpow B le_rfl
  linarith

omit [DecidableEq K] in
/-- **No dangerous completion survives.** Once the mass is below `δ`, every completion `Pf` of the
chosen slices is recovered with probability below `δ`; by `one_bit_recovery` it is not
dangerous. -/
theorem recover_lt {Ω : Type*} [Fintype Ω] {a : ℕ} (W : Ω → K → (Fin k' → K) → K)
    (js : Fin a → K) (Ps : Fin a → (Fin k' → K) → K) (Pf : K → (Fin k' → K) → K)
    (hPs : ∀ t z, Ps t z = Pf (js t) z) {δ : ℝ} (hμ : mass W js Ps < δ) :
    pr (fun ω => W ω = Pf) < δ :=
  lt_of_le_of_lt (recover_le_mass W js Ps Pf hPs) hμ

end

end Leak.Reduce
