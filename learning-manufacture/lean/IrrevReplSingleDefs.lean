import IrrevReplSinglePath
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # One changed transition: the setting of Theorem 7

Paper "What does the graph decide?", page 15 ("A single change"). `P` is a positive Markov kernel
on a finite set `Ω`, `π` a stationary law of `P`, and `K` a second stochastic kernel preserving
`π` (it need not be positive). A path has `T` steps, `ω : Fin (T + 1) → Ω`.

* `lawF`: the unchanged path law `π (ω 0) ∏ P`. `lawQ j`: the same law with step `j` (0-based)
  replaced by `K`. `lawMix`: the mixture `∑ j, w j * lawQ j` under a prior `w` on positions.
* `lr j ω = K / P` at step `j`: the likelihood ratio of `lawQ j` to `lawF` (`lawQ_eq`).
* `detV = tvDist lawF lawMix`: total variation in the event normalisation `(1/2) ∑ |F - Q|`,
  which is `sup_A |F A - Q A|` (`abs_sub_le_tvDist`, `exists_sub_eq_tvDist`).
* `locSucc J = ∑ j, w j * lawQ j {J = j}`: success of an estimator `J` of the changed position;
  `locA` is its supremum over estimators.
* `zScore x y = log₂ (K x y / P x y)` and `uTail c = ∑ j, w j * Pr{Z > -log₂ w j + c}` with
  `(X, Y) ∼ π x K x y`; `u± = uTail (± γ)`. `uTail_eq` is the multiplicative form
  `Pr{w j K / P > 2 ^ c}`.
-/

namespace Irrev.Repl.Single

open Finset

section TV

variable {α : Type*} [Fintype α]

/-- Total variation distance in the event normalisation. -/
noncomputable def tvDist (μ ν : α → ℝ) : ℝ := (1 / 2) * ∑ a, |μ a - ν a|

theorem tvDist_comm (μ ν : α → ℝ) : tvDist μ ν = tvDist ν μ := by
  simp only [tvDist, abs_sub_comm]

theorem tvDist_eq_sum_max (μ ν : α → ℝ) (h : ∑ a, μ a = ∑ a, ν a) :
    tvDist μ ν = ∑ a, max (ν a - μ a) 0 := by
  have key : ∀ a, |μ a - ν a| = 2 * max (ν a - μ a) 0 - (ν a - μ a) := by
    intro a
    rcases le_total (ν a - μ a) 0 with h1 | h1
    · rw [max_eq_right h1, abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_left h1, abs_of_nonpos (by linarith)]
      ring
  have hs : ∑ a, (ν a - μ a) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  unfold tvDist
  simp only [key, Finset.sum_sub_distrib, hs, ← Finset.mul_sum]
  ring

/-- Every event has probability difference at most the total variation. -/
theorem abs_sub_le_tvDist (μ ν : α → ℝ) (h : ∑ a, μ a = ∑ a, ν a) (S : Finset α) :
    |∑ a ∈ S, ν a - ∑ a ∈ S, μ a| ≤ tvDist μ ν := by
  have up : ∀ (f g : α → ℝ), ∑ a ∈ S, f a - ∑ a ∈ S, g a ≤ ∑ a, max (f a - g a) 0 := by
    intro f g
    rw [← Finset.sum_sub_distrib]
    calc ∑ a ∈ S, (f a - g a) ≤ ∑ a ∈ S, max (f a - g a) 0 :=
          Finset.sum_le_sum (fun a _ => le_max_left _ _)
      _ ≤ ∑ a, max (f a - g a) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun a _ _ => le_max_right _ _)
  rw [abs_sub_le_iff]
  constructor
  · rw [tvDist_eq_sum_max μ ν h]
    exact up ν μ
  · rw [tvDist_comm, tvDist_eq_sum_max ν μ h.symm]
    exact up μ ν

/-- The total variation is attained by the event `{μ < ν}`. -/
theorem exists_sub_eq_tvDist (μ ν : α → ℝ) (h : ∑ a, μ a = ∑ a, ν a) :
    ∃ S : Finset α, ∑ a ∈ S, ν a - ∑ a ∈ S, μ a = tvDist μ ν := by
  classical
  refine ⟨Finset.univ.filter (fun a => μ a < ν a), ?_⟩
  rw [tvDist_eq_sum_max μ ν h, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with ha
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

end TV

variable {Ω : Type*} [Fintype Ω]

/-- Hypotheses of Theorem 7: `P > 0` stochastic, `π` a law with `π P = π`, `K` stochastic with
`π K = π`. -/
structure Setting (π : Ω → ℝ) (P K : Ω → Ω → ℝ) : Prop where
  pi_nonneg : ∀ x, 0 ≤ π x
  pi_sum : ∑ x, π x = 1
  P_pos : ∀ x y, 0 < P x y
  P_sum : ∀ x, ∑ y, P x y = 1
  K_nonneg : ∀ x y, 0 ≤ K x y
  K_sum : ∀ x, ∑ y, K x y = 1
  pi_P : ∀ y, ∑ x, π x * P x y = π y
  pi_K : ∀ y, ∑ x, π x * K x y = π y

/-- A prior on the `T` positions (zero weights are allowed). -/
structure IsPrior {T : ℕ} (w : Fin T → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  sum_one : ∑ j, w j = 1

variable (π : Ω → ℝ) (P K : Ω → Ω → ℝ) (T : ℕ) (w : Fin T → ℝ)

/-- The kernel family with step `j` replaced by `K`. -/
def stepK (j : ℕ) : ℕ → Ω → Ω → ℝ := fun t => if t = j then K else P

/-- The unchanged path law `F`. -/
def lawF (ω : Fin (T + 1) → Ω) : ℝ := pathW π (fun _ => P) T ω

/-- The path law `Q j` with step `j` replaced by `K`. -/
def lawQ (j : Fin T) (ω : Fin (T + 1) → Ω) : ℝ := pathW π (stepK P K j) T ω

/-- The mixture `∑ j, w j * Q j`. -/
def lawMix (ω : Fin (T + 1) → Ω) : ℝ := ∑ j, w j * lawQ π P K T j ω

/-- The likelihood ratio `K / P` at step `j`. -/
noncomputable def lr (j : Fin T) (ω : Fin (T + 1) → Ω) : ℝ :=
  K (ω j.castSucc) (ω j.succ) / P (ω j.castSucc) (ω j.succ)

/-- Detection: `V = TV(F, ∑ j, w j * Q j)`. -/
noncomputable def detV : ℝ := tvDist (lawF π P T) (lawMix π P K T w)

/-- Success probability `∑ j, w j * Q j {J = j}` of an estimator `J` of the changed step. -/
def locSucc (J : (Fin (T + 1) → Ω) → Fin T) : ℝ :=
  ∑ j, w j * ∑ ω with J ω = j, lawQ π P K T j ω

/-- Localization: the best success probability over all estimators. -/
noncomputable def locA : ℝ := ⨆ J : (Fin (T + 1) → Ω) → Fin T, locSucc π P K T w J

/-- The log-likelihood ratio `Z = log₂ (K / P)` of one step. -/
noncomputable def zScore (x y : Ω) : ℝ := Real.logb 2 (K x y / P x y)

/-- `uTail c = Pr{Z > H_w + c}`: `J₀ ∼ w` independent of `(X, Y) ∼ π x K x y`,
`H_w = -log₂ w J₀`. -/
noncomputable def uTail (c : ℝ) : ℝ :=
  ∑ j, w j * ∑ x, ∑ y,
    if -Real.logb 2 (w j) + c < zScore P K x y then π x * K x y else 0

variable {π P K T w}

theorem stepK_stoch (hS : Setting π P K) (j : ℕ) : ∀ t x, ∑ y, stepK P K j t x y = 1 := by
  intro t x
  unfold stepK
  split_ifs
  exacts [hS.K_sum x, hS.P_sum x]

theorem stepK_pres (hS : Setting π P K) (j : ℕ) :
    ∀ t y, ∑ x, π x * stepK P K j t x y = π y := by
  intro t y
  unfold stepK
  split_ifs
  exacts [hS.pi_K y, hS.pi_P y]

theorem sum_lawF_edge (hS : Setting π P K) (e : Fin T) (h : Ω → Ω → ℝ) :
    ∑ ω, lawF π P T ω * h (ω e.castSucc) (ω e.succ) = ∑ x, ∑ y, π x * P x y * h x y :=
  sum_pathW_edge π (fun _ => P) e h (fun _ x => hS.P_sum x) (fun _ _ y => hS.pi_P y)

theorem sum_lawQ_edge (hS : Setting π P K) (j e : Fin T) (h : Ω → Ω → ℝ) :
    ∑ ω, lawQ π P K T j ω * h (ω e.castSucc) (ω e.succ) =
      ∑ x, ∑ y, π x * (if e = j then K x y else P x y) * h x y := by
  simp only [lawQ]
  rw [sum_pathW_edge π (stepK P K j) e h (stepK_stoch hS j)
    (fun t _ => stepK_pres hS j t)]
  by_cases hej : e = j
  · simp [stepK, hej]
  · have : (e : ℕ) ≠ j := fun h' => hej (Fin.ext h')
    simp [stepK, hej, this]

theorem sum_lawF (hS : Setting π P K) : ∑ ω, lawF π P T ω = 1 := by
  simp only [lawF]
  rw [sum_pathW, sum_fwd_of_stoch π _ (Nat.zero_le T) (fun _ _ _ x => hS.P_sum x)]
  exact hS.pi_sum

theorem sum_lawQ (hS : Setting π P K) (j : Fin T) : ∑ ω, lawQ π P K T j ω = 1 := by
  simp only [lawQ]
  rw [sum_pathW, sum_fwd_of_stoch π _ (Nat.zero_le T) (fun t _ _ x => stepK_stoch hS j t x)]
  exact hS.pi_sum

theorem sum_lawMix (hS : Setting π P K) (hw : IsPrior w) : ∑ ω, lawMix π P K T w ω = 1 := by
  simp only [lawMix]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_lawQ hS, mul_one]
  exact hw.sum_one

omit [Fintype Ω] in
theorem pathW_nonneg {π : Ω → ℝ} {A : ℕ → Ω → Ω → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hA : ∀ t x y, 0 ≤ A t x y) (n : ℕ) (ω : Fin (n + 1) → Ω) : 0 ≤ pathW π A n ω :=
  mul_nonneg (hπ _) (Finset.prod_nonneg (fun _ _ => hA _ _ _))

theorem lawF_nonneg (hS : Setting π P K) (ω : Fin (T + 1) → Ω) : 0 ≤ lawF π P T ω :=
  pathW_nonneg hS.pi_nonneg (fun _ x y => (hS.P_pos x y).le) T ω

theorem lawQ_nonneg (hS : Setting π P K) (j : Fin T) (ω : Fin (T + 1) → Ω) :
    0 ≤ lawQ π P K T j ω := by
  refine pathW_nonneg hS.pi_nonneg (fun t x y => ?_) T ω
  unfold stepK
  split_ifs
  exacts [hS.K_nonneg x y, (hS.P_pos x y).le]

theorem lr_nonneg (hS : Setting π P K) (j : Fin T) (ω : Fin (T + 1) → Ω) :
    0 ≤ lr P K T j ω :=
  div_nonneg (hS.K_nonneg _ _) (hS.P_pos _ _).le

/-- `Q j = F * L j`: the likelihood ratio of a single changed step. -/
theorem lawQ_eq (hS : Setting π P K) (j : Fin T) (ω : Fin (T + 1) → Ω) :
    lawQ π P K T j ω = lawF π P T ω * lr P K T j ω := by
  have key : stepK P K j = twist (fun _ => P) j (fun x y => K x y / P x y) := by
    funext t x y
    simp only [stepK, twist]
    split_ifs
    · field_simp [(hS.P_pos x y).ne']
    · rfl
  unfold lawQ lawF lr
  rw [key, pathW_twist]

theorem lawMix_eq (hS : Setting π P K) (ω : Fin (T + 1) → Ω) :
    lawMix π P K T w ω = lawF π P T ω * ∑ j, w j * lr P K T j ω := by
  simp only [lawMix, lawQ_eq hS, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem sum_pi_K (hS : Setting π P K) : ∑ x, ∑ y, π x * K x y = 1 := by
  simp only [← Finset.mul_sum, hS.K_sum, mul_one]
  exact hS.pi_sum

/-- The multiplicative form of `uTail`. -/
theorem uTail_eq (hS : Setting π P K) (hw : IsPrior w) (c : ℝ) :
    uTail π P K T w c = ∑ j, w j * ∑ x, ∑ y,
      if (2 : ℝ) ^ c < w j * (K x y / P x y) then π x * K x y else 0 := by
  unfold uTail
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases (hw.nonneg j).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rcases (hS.K_nonneg x y).eq_or_lt with hK | hK
    · simp [← hK]
    · have hr : 0 < K x y / P x y := div_pos hK (hS.P_pos x y)
      have key : -Real.logb 2 (w j) + c < zScore P K x y ↔
          (2 : ℝ) ^ c < w j * (K x y / P x y) := by
        rw [← Real.lt_logb_iff_rpow_lt (by norm_num) (mul_pos h0 hr),
          Real.logb_mul h0.ne' hr.ne', zScore]
        constructor <;> intro h <;> linarith
      simp only [key]

/-- The success of an estimator, summed path by path. -/
theorem locSucc_eq (J : (Fin (T + 1) → Ω) → Fin T) :
    locSucc π P K T w J = ∑ ω, w (J ω) * lawQ π P K T (J ω) ω := by
  unfold locSucc
  simp only [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ J (fun ω => w (J ω) * lawQ π P K T (J ω) ω)]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun ω hω => ?_))
  rw [(Finset.mem_filter.1 hω).2]

/-- Markov's inequality for one step under the forward pair `π x * P x y`. -/
theorem sum_pair_markov (hS : Setting π P K) {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    ∑ x, ∑ y, (if a < v * (K x y / P x y) then π x * P x y else 0) ≤ v / a := by
  calc ∑ x, ∑ y, (if a < v * (K x y / P x y) then π x * P x y else 0)
      ≤ ∑ x, ∑ y, v / a * (π x * K x y) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        have hP := hS.P_pos x y
        have hπ := hS.pi_nonneg x
        split_ifs with h
        · have e : v / a * (π x * K x y) = π x * P x y * (v * (K x y / P x y)) / a := by
            field_simp
          rw [e, le_div_iff₀ ha]
          exact mul_le_mul_of_nonneg_left h.le (mul_nonneg hπ hP.le)
        · exact mul_nonneg (div_nonneg hv ha.le) (mul_nonneg hπ (hS.K_nonneg x y))
    _ = v / a := by
        simp only [← Finset.mul_sum, hS.K_sum, mul_one, hS.pi_sum]

end Irrev.Repl.Single
