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
* Exact values: `timeAsymmetry_pair`: `σ = Γ / 2` with `Γ = (1/2 - p) log₂((1-p)/p)`
  (`relEnt_rev_pair`: `D(J ‖ J^rev) = m Γ`; forward, `b' ⊕ a` is a flip of rate `p`, backward,
  `a' ⊕ b` is a fair bit), and `mutualInfo_pair`: `I(X; Y) = m C_1`, `C_1 = 1 - H_b(p)`. Hence
  `σ > 0` and `I(X; Y) > 0` for `m ≥ 1`, `0 < p < 1/2` (`timeAsymmetry_pair_pos`,
  `mutualInfo_pair_pos`).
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

/-! ## Exact time asymmetry and memory: `σ = Γ / 2` and `I(X; Y) = m C_1` -/

/-- Summing a product of site factors against a function of one site `v₀`, when the factors of
the other sites sum to one. -/
theorem sum_prod_mul_site {W : Type*} [Fintype W] [DecidableEq W] (r : W → Bool → ℝ) (v₀ : W)
    (hr : ∀ v, v ≠ v₀ → r v true + r v false = 1) (g : Bool → ℝ) :
    ∑ y : Config W, (∏ v, r v (y v)) * g (y v₀) = r v₀ true * g true + r v₀ false * g false := by
  have hpt : ∀ y : Config W, (∏ v, r v (y v)) * g (y v₀) =
      ∏ v, (if v = v₀ then r v (y v) * g (y v) else r v (y v)) := by
    intro y
    rw [← mul_prod_erase univ (fun v => if v = v₀ then r v (y v) * g (y v) else r v (y v))
      (mem_univ v₀), ← mul_prod_erase univ (fun v => r v (y v)) (mem_univ v₀),
      ite_eq_left (rfl : v₀ = v₀)]
    have : ∏ v ∈ univ.erase v₀, (if v = v₀ then r v (y v) * g (y v) else r v (y v)) =
        ∏ v ∈ univ.erase v₀, r v (y v) :=
      prod_congr rfl fun v hv => ite_eq_right (ne_of_mem_erase hv)
    rw [this]
    ring
  simp only [hpt]
  refine (sum_prod_sites fun v b => if v = v₀ then r v b * g b else r v b).trans ?_
  rw [← mul_prod_erase univ _ (mem_univ v₀), ite_eq_left (rfl : v₀ = v₀),
    ite_eq_left (rfl : v₀ = v₀)]
  rw [prod_eq_one fun v hv => by
    rw [ite_eq_right (ne_of_mem_erase hv), ite_eq_right (ne_of_mem_erase hv)]
    exact hr v (ne_of_mem_erase hv), mul_one]

/-- The kernel in row form: the factor of site `v` reads `y v` only. -/
def rowFactor (p : ℝ) (x : Config (Fin m × Bool)) (v : Fin m × Bool) (b : Bool) : ℝ :=
  if v.2 then flipProb p (xor (x (v.1, false)) b) else 1 / 2

theorem rowFactor_add (p : ℝ) (x : Config (Fin m × Bool)) (v : Fin m × Bool) :
    rowFactor p x v true + rowFactor p x v false = 1 := by
  unfold rowFactor
  by_cases h : v.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
    cases x (v.1, false) <;> simp [flipProb]
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- `E_J g(X, Y_{v₀})` for the blocks: only the factor of `v₀` matters. -/
theorem expectJ_pair_site (p : ℝ) (v₀ : Fin m × Bool) (g : Config (Fin m × Bool) → Bool → ℝ) :
    expectJ (pairKernel p) uniformLaw (fun x y => g x (y v₀)) =
      ∑ x, uniformLaw x *
        (rowFactor p x v₀ true * g x true + rowFactor p x v₀ false * g x false) := by
  unfold expectJ jointLaw
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_prod_mul_site (rowFactor p x) v₀ (fun v _ => rowFactor_add p x v) (g x), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc]
  rfl

theorem expectJ_sum {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} (s : Finset ι)
    (P : Config V → Config V → ℝ) (π : Config V → ℝ) (F : ι → Config V → Config V → ℝ) :
    expectJ P π (fun x y => ∑ i ∈ s, F i x y) = ∑ i ∈ s, expectJ P π (F i) := by
  unfold expectJ
  simp only [mul_sum]
  calc _ = ∑ x, ∑ i ∈ s, ∑ y, jointLaw P π x y * F i x y :=
        sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_comm

theorem expectJ_sub {V : Type*} [Fintype V] [DecidableEq V] (P : Config V → Config V → ℝ)
    (π : Config V → ℝ) (F F' : Config V → Config V → ℝ) :
    expectJ P π (fun x y => F x y - F' x y) = expectJ P π F - expectJ P π F' := by
  unfold expectJ
  simp only [mul_sub, sum_sub_distrib]

theorem sum_uniformLaw_pair : ∑ x : Config (Fin m × Bool), uniformLaw x = 1 :=
  isStationary_coin.isLaw.sum_eq_one

/-- The forward flip term: `E_J log₂ flipProb p (X_{a_i} ⊕ Y_{b_i}) = -H_b(p)` (shifted by `c`). -/
theorem expectJ_pair_forward (p c : ℝ) (i : Fin m) :
    expectJ (pairKernel p) uniformLaw
        (fun x y => c + logb 2 (flipProb p (xor (x (i, false)) (y (i, true))))) =
      c - binEntBits p := by
  refine (expectJ_pair_site p (i, true)
    (fun x b => c + logb 2 (flipProb p (xor (x (i, false)) b)))).trans ?_
  have hpt : ∀ x : Config (Fin m × Bool), rowFactor p x (i, true) true *
      (c + logb 2 (flipProb p (xor (x (i, false)) true))) + rowFactor p x (i, true) false *
      (c + logb 2 (flipProb p (xor (x (i, false)) false))) = c - binEntBits p := by
    intro x
    rw [binEntBits_eq]
    unfold rowFactor
    cases x (i, false) <;> simp [flipProb] <;> ring
  simp only [hpt]
  rw [← sum_mul, sum_uniformLaw_pair, one_mul]

theorem expectJ_pair_forward₀ (p : ℝ) (i : Fin m) :
    expectJ (pairKernel p) uniformLaw
        (fun x y => logb 2 (flipProb p (xor (x (i, false)) (y (i, true))))) = -binEntBits p := by
  simpa using expectJ_pair_forward p 0 i

/-- The backward flip term: `E_J log₂ flipProb p (Y_{a_i} ⊕ X_{b_i}) = (log₂ p + log₂(1-p)) / 2`:
the new `a_i` is a fresh fair bit. -/
theorem expectJ_pair_backward (p : ℝ) (i : Fin m) :
    expectJ (pairKernel p) uniformLaw
        (fun x y => logb 2 (flipProb p (xor (y (i, false)) (x (i, true))))) =
      (logb 2 p + logb 2 (1 - p)) / 2 := by
  refine (expectJ_pair_site p (i, false)
    (fun x b => logb 2 (flipProb p (xor b (x (i, true)))))).trans ?_
  have hpt : ∀ x : Config (Fin m × Bool), rowFactor p x (i, false) true *
      logb 2 (flipProb p (xor true (x (i, true)))) + rowFactor p x (i, false) false *
      logb 2 (flipProb p (xor false (x (i, true)))) = (logb 2 p + logb 2 (1 - p)) / 2 := by
    intro x
    unfold rowFactor
    cases x (i, true) <;> simp [flipProb] <;> ring
  simp only [hpt]
  rw [← sum_mul, sum_uniformLaw_pair, one_mul]

/-- The kernel as a product over the blocks. -/
theorem pairKernel_eq_blocks (p : ℝ) (x y : Config (Fin m × Bool)) :
    pairKernel p x y = ∏ i, (flipProb p (xor (x (i, false)) (y (i, true))) * (1 / 2)) := by
  unfold pairKernel
  rw [Fintype.prod_prod_type]
  simp [pairFactor]

theorem pairBlock_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < flipProb p b * (1 / 2) :=
  mul_pos (flipProb_pos hp0 hp1 b) (by norm_num)

/-- The log-likelihood ratio of the forward and the reversed pair, block by block. -/
theorem logb_jointLaw_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Config (Fin m × Bool)) :
    logb 2 (jointLaw (pairKernel p) uniformLaw x y / jointLaw (pairKernel p) uniformLaw y x) =
      ∑ i, (logb 2 (flipProb p (xor (x (i, false)) (y (i, true)))) -
        logb 2 (flipProb p (xor (y (i, false)) (x (i, true))))) := by
  unfold jointLaw
  have hu : uniformLaw y = uniformLaw x := rfl
  have hu0 : uniformLaw x ≠ 0 := by unfold uniformLaw; positivity
  rw [hu, mul_div_mul_left _ _ hu0, pairKernel_eq_blocks, pairKernel_eq_blocks,
    Real.logb_div (prod_pos fun i _ => pairBlock_pos hp0 hp1 _).ne'
      (prod_pos fun i _ => pairBlock_pos hp0 hp1 _).ne',
    Real.logb_prod _ _ fun i _ => (pairBlock_pos hp0 hp1 _).ne',
    Real.logb_prod _ _ fun i _ => (pairBlock_pos hp0 hp1 _).ne', ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.logb_mul (flipProb_pos hp0 hp1 _).ne' (by norm_num),
    Real.logb_mul (flipProb_pos hp0 hp1 _).ne' (by norm_num)]
  ring

/-- `D(J ‖ J^rev) = m Γ` with `Γ = (1/2 - p) log₂((1-p)/p)`. -/
theorem relEnt_rev_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ x, ∑ y, jointLaw (pairKernel (m := m) p) uniformLaw x y *
        logb 2 (jointLaw (pairKernel p) uniformLaw x y / jointLaw (pairKernel p) uniformLaw y x) =
      m * asymConst p := by
  have h := expectJ_sum univ (pairKernel (m := m) p) uniformLaw fun i x y =>
    logb 2 (flipProb p (xor (x (i, false)) (y (i, true)))) -
      logb 2 (flipProb p (xor (y (i, false)) (x (i, true))))
  simp only [expectJ_sub, expectJ_pair_forward₀, expectJ_pair_backward] at h
  unfold expectJ at h
  beta_reduce at h
  simp only [logb_jointLaw_pair hp0 hp1]
  rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, asymConst, logOdds_eq hp0 hp1,
    binEntBits_eq]
  ring

/-- **The time asymmetry of the blocks is exactly `σ = Γ / 2`** (`n = 2m` sites). -/
theorem timeAsymmetry_pair (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    timeAsymmetry (pairKernel (m := m) p) uniformLaw = asymConst p / 2 := by
  unfold timeAsymmetry
  rw [relEnt_rev_pair hp0 hp1, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem asymConst_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < asymConst p := by
  unfold asymConst logOdds
  refine mul_pos (by linarith) (Real.logb_pos one_lt_two ?_)
  rw [one_lt_div hp0]
  linarith

/-- The blocks are not reversible: `σ > 0` for `m ≥ 1` and `0 < p < 1/2`. -/
theorem timeAsymmetry_pair_pos (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < timeAsymmetry (pairKernel (m := m) p) uniformLaw := by
  rw [timeAsymmetry_pair hm hp0 (by linarith)]
  linarith [asymConst_pos hp0 hp]

/-- The information density of the blocks, block by block. -/
theorem infoDensity_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Config (Fin m × Bool)) :
    infoDensity (pairKernel p) uniformLaw x y =
      ∑ i, (1 + logb 2 (flipProb p (xor (x (i, false)) (y (i, true))))) := by
  unfold infoDensity
  rw [uniformLaw_pair, pairKernel_eq_blocks, Fintype.prod_prod_type,
    Real.logb_div (prod_pos fun i _ => pairBlock_pos hp0 hp1 _).ne' (by positivity),
    Real.logb_prod _ _ fun i _ => (pairBlock_pos hp0 hp1 _).ne',
    Real.logb_prod _ _ fun i _ => by positivity, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hf := flipProb_pos hp0 hp1 (xor (x (i, false)) (y (i, true)))
  rw [Fintype.prod_bool, ← Real.logb_div (pairBlock_pos hp0 hp1 _).ne' (by norm_num),
    show flipProb p (xor (x (i, false)) (y (i, true))) * (1 / 2) / (1 / 2 * (1 / 2)) =
      2 * flipProb p (xor (x (i, false)) (y (i, true))) by ring,
    Real.logb_mul two_ne_zero hf.ne', Real.logb_self_eq_one one_lt_two]

/-- **The mutual information of the blocks is exactly `I(X; Y) = m C_1`**, `C_1 = 1 - H_b(p)`. -/
theorem mutualInfo_pair {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    mutualInfo (pairKernel (m := m) p) uniformLaw = m * capOne p := by
  rw [← expectJ_infoDensity (isStationary_pair p)]
  have h := expectJ_sum univ (pairKernel (m := m) p) uniformLaw fun i x y =>
    1 + logb 2 (flipProb p (xor (x (i, false)) (y (i, true))))
  simp only [expectJ_pair_forward] at h
  unfold expectJ at h ⊢
  beta_reduce at h
  simp only [infoDensity_pair hp0 hp1]
  rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, capOne]

theorem capOne_pos {p : ℝ} (hp : p ≠ 1 / 2) : 0 < capOne p := by
  unfold capOne binEntBits
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.binEntropy_lt_log_two.2 (show p ≠ 2⁻¹ by rwa [← one_div])
  have : Real.binEntropy p / Real.log 2 < 1 := (div_lt_one hl).2 h
  linarith

/-- The blocks carry memory: `I(X; Y) > 0` for `m ≥ 1` and `0 < p < 1/2`. -/
theorem mutualInfo_pair_pos (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    0 < mutualInfo (pairKernel (m := m) p) uniformLaw := by
  rw [mutualInfo_pair hp0 (by linarith)]
  exact mul_pos (by exact_mod_cast hm) (capOne_pos (by linarith))

/-! ## The hypotheses of Lemma 2 and of the score bounds hold -/

/-- For `m ≥ 1` and `0 < p < 1/2`, the blocks form a flip system on a graph of degree one with
`P² = Π`, while `P ≠ Π`, the pair is not reversible, `σ > 0` and `I(X; Y) > 0`. -/
theorem pair_hypotheses (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    IsFlipSystem (pairGraph m) 1 p (pairKernel p) uniformLaw ∧
      MaxDegreeLE (pairGraph m) 1 ∧
      (∀ x₀ y : Config (Fin m × Bool), ∑ z, pairKernel p x₀ z * pairKernel p z y =
        uniformLaw y) ∧
      pairKernel p (pairZero m) (pairZero m) ≠ uniformLaw (pairZero m) ∧
      jointLaw (pairKernel p) uniformLaw (pairZero m) (pairOne m) ≠
        jointLaw (pairKernel p) uniformLaw (pairOne m) (pairZero m) ∧
      0 < timeAsymmetry (pairKernel (m := m) p) uniformLaw ∧
      0 < mutualInfo (pairKernel (m := m) p) uniformLaw :=
  ⟨pair_isFlipSystem hp0.le (by linarith), maxDegreeLE_pairGraph le_rfl, pairKernel_sq p,
    (uniformLaw_lt_pairKernel hm hp).ne', (jointLaw_pair_lt hm hp0.le hp).ne',
    timeAsymmetry_pair_pos hm hp0 hp, mutualInfo_pair_pos hm hp0 hp⟩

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
