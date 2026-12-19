import IrrevReplConcScores

/-! # A non-trivial system with `P² = Π`

The finite example of the replacement note ("A finite example", page 15 of the 19-page version):
independent blocks `(a, b) ↦ (U, a ⊕ E)` with a fresh fair bit `U`. Here every site of the block
is in addition flipped with rate `p` (model (1), `flipDyn`), so the new `a` is still a fair bit
and the new `b` is the old `a` seen through a flip of rate `p`.

* Sites `V = Fin m × Bool`: `(i, false)` is `a_i`, `(i, true)` is `b_i`. `pairGraph m` is the
  perfect matching `a_i — b_i`; it has degree one (`maxDegreeLE_pairGraph`), and the update has
  range `R = 1`.
* `pairIdeal m : LocalDynamics (pairGraph m) 1`: the ideal update `a_i' = U_i`, `b_i' = a_i`.
* `flipDyn_pairIdeal_kernel`: its kernel of model (1) is
  `pairKernel p x y = ∏_i (1/2) flipProb p (x_{a_i} ⊕ y_{b_i})`.
* `pair_isFlipSystem`: a system of model (1) with the uniform stationary law;
  `pairKernel_sq`: `P² = Π` exactly.
* Non-triviality for `m ≥ 1` and `0 < p < 1/2`: `uniformLaw_lt_pairKernel`
  (`P(0 | 0) = ((1-p)/2)^m > 4^{-m} = π(0)`, so `P ≠ Π`), `infoDensity_pair_pos`
  (`i(0, 0) > 0`) and `jointLaw_pair_lt` (`J(y, x) < J(x, y)` for `x = 0` and `y = (1, 0)` on
  every block, so `J ≠ J^rev` and `s(x, y) > 0`).
* `pair_hypotheses` collects these facts and `pair_scores_absDev` applies `scores_absDev`.
-/

noncomputable section

namespace Irrev.Repl.Conc

open Finset Irrev Irrev.Cap.Upper
open Real (logb)

variable {m : ℕ}

/-! ## The graph and the ideal update -/

/-- The perfect matching between `a_i = (i, false)` and `b_i = (i, true)`. -/
def pairGraph (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj v w := v.1 = w.1 ∧ v.2 ≠ w.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (m : ℕ) : DecidableRel (pairGraph m).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 = w.1 ∧ v.2 ≠ w.2))

theorem pairGraph_neighborFinset (v : Fin m × Bool) :
    (pairGraph m).neighborFinset v = {(v.1, !v.2)} := by
  ext w
  obtain ⟨i, s⟩ := v
  obtain ⟨j, t⟩ := w
  simp only [SimpleGraph.mem_neighborFinset, mem_singleton, Prod.mk.injEq]
  change i = j ∧ s ≠ t ↔ j = i ∧ t = !s
  cases s <;> cases t <;> simp [eq_comm]

/-- The matching has degree one. -/
theorem maxDegreeLE_pairGraph {D : ℕ} (hD : 1 ≤ D) : MaxDegreeLE (pairGraph m) D := fun v => by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pairGraph_neighborFinset, card_singleton]
  exact hD

/-- The ideal update of the blocks: `a_i' = U_i` (a fresh fair bit) and `b_i' = a_i`. -/
def pairIdeal (m : ℕ) : LocalDynamics (pairGraph m) 1 where
  W := Bool
  μ _ _ := 1 / 2
  μ_nonneg _ _ := by norm_num
  μ_sum _ := by rw [Fintype.sum_bool]; norm_num
  f v x u := if v.2 then x (v.1, false) else u v
  isLocal v := fun x x' u u' hx hu => by
    beta_reduce
    by_cases h : v.2 = true
    · rw [ite_eq_left h, ite_eq_left h]
      exact hx _ (mem_ball_of_adj le_rfl (show v.1 = v.1 ∧ v.2 ≠ false by simp [h]))
    · rw [ite_eq_right h, ite_eq_right h]
      exact hu v (mem_ball_self _ _ v)

/-! ## The kernel of model (1) -/

/-- One factor of the kernel: `flipProb p (x_{a_i} ⊕ y_{b_i})` at `b_i` and `1/2` at `a_i`. -/
def pairFactor (p : ℝ) (x y : Config (Fin m × Bool)) (v : Fin m × Bool) : ℝ :=
  if v.2 then flipProb p (xor (x (v.1, false)) (y v)) else 1 / 2

/-- The kernel of the blocks followed by flips of rate `p`. -/
def pairKernel (p : ℝ) (x y : Config (Fin m × Bool)) : ℝ := ∏ v, pairFactor p x y v

theorem flipDyn_pairIdeal_kernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (flipDyn (pairIdeal m) p hp0 hp1).kernel = pairKernel p := by
  funext x y
  rw [flipDyn_kernel_eq_sum]
  calc ∑ u, (pairIdeal m).weight u * flipLaw p ((pairIdeal m).out x u) y
      = ∑ u : Config (Fin m × Bool), ∏ v,
          (1 / 2 * flipProb p (xor (if v.2 then x (v.1, false) else u v) (y v))) := by
        refine sum_congr rfl fun u _ => ?_
        unfold LocalDynamics.weight flipLaw
        rw [← prod_mul_distrib]
        rfl
    _ = ∏ v, (1 / 2 * flipProb p (xor (if v.2 then x (v.1, false) else true) (y v)) +
          1 / 2 * flipProb p (xor (if v.2 then x (v.1, false) else false) (y v))) :=
        sum_prod_sites fun v b => 1 / 2 * flipProb p (xor (if v.2 then x (v.1, false) else b) (y v))
    _ = pairKernel p x y := by
        refine prod_congr rfl fun v _ => ?_
        unfold pairFactor
        by_cases h : v.2 = true
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
          ring
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ← mul_add]
          cases y v <;> simp [flipProb]

/-- The column form of the kernel: the factor of `a_i` reads `x_{a_i}` and `y_{b_i}`. -/
def colFactor (p : ℝ) (y : Config (Fin m × Bool)) (v : Fin m × Bool) (b : Bool) : ℝ :=
  if v.2 then 1 / 2 else flipProb p (xor b (y (v.1, true)))

theorem pairKernel_eq_col (p : ℝ) (x y : Config (Fin m × Bool)) :
    pairKernel p x y = ∏ v, colFactor p y v (x v) := by
  unfold pairKernel
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp [pairFactor, colFactor, mul_comm]

/-- `∏_v (if v is some b_i then c else d) = (c d)^m`. -/
theorem prod_ite_snd (c d : ℝ) :
    ∏ v : Fin m × Bool, (if v.2 then c else d) = (c * d) ^ m := by
  rw [Fintype.prod_prod_type]
  simp

theorem uniformLaw_pair (y : Config (Fin m × Bool)) :
    uniformLaw y = ∏ _v : Fin m × Bool, (1 / 2 : ℝ) := by
  unfold uniformLaw
  rw [prod_const, card_univ, one_div_pow, one_div]

/-- The columns of the kernel sum to one. -/
theorem sum_pairKernel (p : ℝ) (y : Config (Fin m × Bool)) : ∑ x, pairKernel p x y = 1 := by
  simp only [pairKernel_eq_col]
  rw [sum_prod_sites]
  refine prod_eq_one fun v _ => ?_
  unfold colFactor
  by_cases h : v.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    cases y (v.1, true) <;> simp [flipProb]

/-- The uniform law is stationary. -/
theorem isStationary_pair (p : ℝ) : IsStationary (pairKernel (m := m) p) uniformLaw := by
  refine ⟨isStationary_coin.isLaw, fun y => ?_⟩
  have : ∀ x : Config (Fin m × Bool), uniformLaw x = uniformLaw y := fun _ => rfl
  simp only [this]
  rw [← mul_sum, sum_pairKernel, mul_one]

/-- The blocks followed by flips form a system of model (1) with the uniform stationary law. -/
theorem pair_isFlipSystem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsFlipSystem (pairGraph m) 1 p (pairKernel p) uniformLaw :=
  ⟨pairIdeal m, hp0, hp1, flipDyn_pairIdeal_kernel hp0 hp1, isStationary_pair p⟩

/-- `P² = Π`: two steps forget the start. -/
theorem pairKernel_sq (p : ℝ) (x₀ y : Config (Fin m × Bool)) :
    ∑ z, pairKernel p x₀ z * pairKernel p z y = uniformLaw y := by
  have hpt : ∀ z, pairKernel p x₀ z * pairKernel p z y =
      ∏ v, ((if v.2 then flipProb p (xor (x₀ (v.1, false)) (z v)) else 1 / 2) *
        colFactor p y v (z v)) := by
    intro z
    rw [pairKernel_eq_col p z y, pairKernel, ← prod_mul_distrib]
    rfl
  simp only [hpt]
  refine (sum_prod_sites fun v b => (if v.2 then flipProb p (xor (x₀ (v.1, false)) b) else 1 / 2) *
    colFactor p y v b).trans ?_
  rw [uniformLaw_pair]
  refine prod_congr rfl fun v _ => ?_
  unfold colFactor
  by_cases h : v.2 = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ← add_mul]
    cases x₀ (v.1, false) <;> simp [flipProb]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ← mul_add]
    cases y (v.1, true) <;> simp [flipProb]

/-! ## The system is not trivial -/

/-- The configuration with every bit `false`. -/
def pairZero (m : ℕ) : Config (Fin m × Bool) := fun _ => false

/-- The configuration with `a_i = true` and `b_i = false` on every block. -/
def pairOne (m : ℕ) : Config (Fin m × Bool) := fun v => !v.2

theorem pairKernel_zero (p : ℝ) :
    pairKernel p (pairZero m) (pairZero m) = ((1 - p) * (1 / 2)) ^ m := by
  refine (prod_congr rfl fun v _ => ?_).trans (prod_ite_snd (m := m) (1 - p) (1 / 2))
  unfold pairFactor pairZero
  by_cases h : v.2 = true <;> simp [h, flipProb]

theorem pairKernel_zero_one (p : ℝ) :
    pairKernel p (pairZero m) (pairOne m) = ((1 - p) * (1 / 2)) ^ m := by
  refine (prod_congr rfl fun v _ => ?_).trans (prod_ite_snd (m := m) (1 - p) (1 / 2))
  unfold pairFactor pairZero pairOne
  by_cases h : v.2 = true <;> simp [h, flipProb]

theorem pairKernel_one_zero (p : ℝ) :
    pairKernel p (pairOne m) (pairZero m) = (p * (1 / 2)) ^ m := by
  refine (prod_congr rfl fun v _ => ?_).trans (prod_ite_snd (m := m) p (1 / 2))
  unfold pairFactor pairZero pairOne
  by_cases h : v.2 = true <;> simp [h, flipProb]

theorem uniformLaw_pair_eq (y : Config (Fin m × Bool)) :
    uniformLaw y = (1 / 2 * (1 / 2) : ℝ) ^ m := by
  rw [uniformLaw_pair, ← prod_ite_snd]
  simp

/-- `P ≠ Π`: `π(0) = 4^{-m} < ((1-p)/2)^m = P(0 | 0)` for `m ≥ 1` and `p < 1/2`. -/
theorem uniformLaw_lt_pairKernel (hm : 0 < m) {p : ℝ} (hp : p < 1 / 2) :
    uniformLaw (pairZero m) < pairKernel p (pairZero m) (pairZero m) := by
  rw [pairKernel_zero, uniformLaw_pair_eq]
  exact pow_lt_pow_left₀ (by linarith) (by norm_num) hm.ne'

/-- The information density is positive at `(0, 0)`. -/
theorem infoDensity_pair_pos (hm : 0 < m) {p : ℝ} (hp : p < 1 / 2) :
    0 < infoDensity (pairKernel p) uniformLaw (pairZero m) (pairZero m) := by
  unfold infoDensity
  have hu : 0 < uniformLaw (pairZero m) := by unfold uniformLaw; positivity
  exact Real.logb_pos one_lt_two ((one_lt_div hu).2 (uniformLaw_lt_pairKernel hm hp))

/-- The pair is not reversible: `J(1, 0) < J(0, 1)`, where `1 = pairOne m` has `a_i = 1` and
`b_i = 0` on every block. -/
theorem jointLaw_pair_lt (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    jointLaw (pairKernel p) uniformLaw (pairOne m) (pairZero m) <
      jointLaw (pairKernel p) uniformLaw (pairZero m) (pairOne m) := by
  unfold jointLaw
  have hu : uniformLaw (pairOne m) = uniformLaw (pairZero m) := rfl
  have hu0 : 0 < uniformLaw (pairZero m) := by unfold uniformLaw; positivity
  rw [hu, pairKernel_zero_one, pairKernel_one_zero]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by linarith) (by positivity) hm.ne') hu0

/-- The asymmetry score is positive at `(0, 1)`. -/
theorem asymScore_pair_pos (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < asymScore (pairKernel p) uniformLaw (pairZero m) (pairOne m) := by
  unfold asymScore
  have h := jointLaw_pair_lt hm hp0.le hp
  unfold jointLaw at h
  have hpos : 0 < uniformLaw (pairOne m) * pairKernel p (pairOne m) (pairZero m) := by
    rw [pairKernel_one_zero]
    unfold uniformLaw
    positivity
  exact Real.logb_pos one_lt_two ((one_lt_div hpos).2 h)

/-! ## The hypotheses of Lemma 2 and of the score bounds hold -/

/-- For `m ≥ 1` and `0 < p < 1/2`, the blocks form a flip system on a graph of degree one with
`P² = Π`, while `P ≠ Π` and the pair is not reversible. -/
theorem pair_hypotheses (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    IsFlipSystem (pairGraph m) 1 p (pairKernel p) uniformLaw ∧
      MaxDegreeLE (pairGraph m) 1 ∧
      (∀ x₀ y : Config (Fin m × Bool), ∑ z, pairKernel p x₀ z * pairKernel p z y =
        uniformLaw y) ∧
      pairKernel p (pairZero m) (pairZero m) ≠ uniformLaw (pairZero m) ∧
      jointLaw (pairKernel p) uniformLaw (pairZero m) (pairOne m) ≠
        jointLaw (pairKernel p) uniformLaw (pairOne m) (pairZero m) :=
  ⟨pair_isFlipSystem hp0.le (by linarith), maxDegreeLE_pairGraph le_rfl, pairKernel_sq p,
    (uniformLaw_lt_pairKernel hm hp).ne', (jointLaw_pair_lt hm hp0.le hp).ne'⟩

/-- `scores_absDev` for the blocks: both scores have mean absolute deviation at most `e(n) n`
with `n = 2m` and `e(n) → 0`. -/
theorem pair_scores_absDev {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    expectJ (pairKernel (m := m) p) uniformLaw
        (fun x y => |asymScore (pairKernel p) uniformLaw x y -
          expectJ (pairKernel (m := m) p) uniformLaw (asymScore (pairKernel p) uniformLaw)|) ≤
        devRate (scoreLip 1 1 p * (((1 : ℕ) + 1 : ℝ) ^ (2 * 1) + ((1 : ℕ) + 1 : ℝ) ^ (3 * 1)))
          (scoreLip 1 1 p) (Fintype.card (Fin m × Bool)) * Fintype.card (Fin m × Bool) ∧
      expectJ (pairKernel (m := m) p) uniformLaw
        (fun x y => |infoDensity (pairKernel p) uniformLaw x y -
          expectJ (pairKernel (m := m) p) uniformLaw (infoDensity (pairKernel p) uniformLaw)|) ≤
        devRate (scoreLip 1 1 p * (((1 : ℕ) + 1 : ℝ) ^ (2 * 1) + ((1 : ℕ) + 1 : ℝ) ^ (3 * 1)))
          (scoreLip 1 1 p) (Fintype.card (Fin m × Bool)) * Fintype.card (Fin m × Bool) :=
  scores_absDev hp0 hp (maxDegreeLE_pairGraph le_rfl)
    (pair_isFlipSystem hp0.le (by linarith)) (pairKernel_sq p)

end Irrev.Repl.Conc
