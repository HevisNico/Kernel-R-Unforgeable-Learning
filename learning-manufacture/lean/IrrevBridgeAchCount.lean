import IrrevBridgeAchEstimates

/-! # Hamming spheres and balls of words, and the entropy facts of the packing step

Counting facts on the words `Word κ = κ → ZMod 2` of the bridge attainability, in the terms of
`IrrevBridgeAchDefs`, for the coding argument of "The cost of hidden memory on graphs"
(Sections "Coding for several readout times" and "Packing with a common mask in both tests").

* The weight: `wt_zero`, `wt_eq_zero_iff`, `wt_le_card`, `wt_sub_eq_hammingDist`
  (`wt (x - y)` is the Hamming distance), `wt_sub_comm`, `wt_add_le`.
* Spheres and balls: `card_sphere` (`#{x | wt x = l} = C(|κ|, l)`), `card_ball`
  (`#{x | wt x ≤ r} = ∑_{j ≤ r} C(|κ|, j)`), and their translates `card_sphere_sub`,
  `card_ball_sub` around any centre `y`.
* With the estimates of `IrrevBridgeAchEstimates`: `two_rpow_le_card_sphere`
  (`2^{N h(l/N)} ≤ (N + 1) #sphere`), and for a real radius `λ N` with `0 ≤ λ ≤ 1/2`,
  `sum_choose_floor_le` and `card_ball_sub_le` (`#ball ≤ 2^{N h(λ)}`).
* The binary entropy in bits: `binEntBits_le_of_le` (monotone on `[0, 1/2]`),
  `exists_binEntBits_add_lt` (continuity at a point in `ε`-`η` form) and
  `exists_abs_binEntBits_sub_lt` (uniform continuity on `[0, 1]`).
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset

/-! ## The weight -/

section Weight

variable {κ : Type*} [Fintype κ]

theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

@[simp] theorem wt_zero : wt (0 : Word κ) = 0 := by
  simp [wt]

theorem wt_eq_zero_iff {x : Word κ} : wt x = 0 ↔ x = 0 := by
  simp [wt, filter_eq_empty_iff, funext_iff]

theorem wt_le_card (x : Word κ) : wt x ≤ Fintype.card κ :=
  card_filter_le _ _

/-- `wt (x - y)` is the Hamming distance of `x` and `y`. -/
theorem wt_sub_eq_hammingDist [DecidableEq κ] (x y : Word κ) : wt (x - y) = hammingDist x y := by
  unfold wt hammingDist
  congr 1
  ext i
  simp [sub_eq_zero]

theorem wt_sub_comm [DecidableEq κ] (x y : Word κ) : wt (x - y) = wt (y - x) := by
  rw [wt_sub_eq_hammingDist, wt_sub_eq_hammingDist, hammingDist_comm]

theorem wt_add_le (x y : Word κ) : wt (x + y) ≤ wt x + wt y := by
  unfold wt
  classical
  calc #{i | (x + y) i ≠ 0} ≤ #(({i | x i ≠ 0} : Finset κ) ∪ ({i | y i ≠ 0} : Finset κ)) := by
        refine card_le_card fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
        by_contra! h
        exact hi (by rw [h.1, h.2, add_zero])
    _ ≤ #{i | x i ≠ 0} + #{i | y i ≠ 0} := card_union_le _ _

end Weight

/-! ## Spheres and balls -/

section Count

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Size of a sphere**: there are `C(|κ|, l)` words of weight `l`. -/
theorem card_sphere (l : ℕ) : #{x : Word κ | wt x = l} = (Fintype.card κ).choose l := by
  rw [← card_univ, ← card_powersetCard]
  refine card_nbij' (fun x => ({i | x i ≠ 0} : Finset κ)) (fun s i => if i ∈ s then 1 else 0)
    ?_ ?_ ?_ ?_
  · intro x hx
    simpa [mem_powersetCard, wt] using hx
  · intro s hs
    have hs' : #s = l := (mem_powersetCard.mp (mem_coe.mp hs)).2
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    unfold wt
    rw [← hs']
    congr 1
    ext i
    by_cases h : i ∈ s <;> simp [h]
  · intro x _
    funext i
    rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h]
  · intro s _
    ext i
    by_cases h : i ∈ s <;> simp [h]

/-- **Size of a ball**: there are `∑_{j ≤ r} C(|κ|, j)` words of weight at most `r`. -/
theorem card_ball (r : ℕ) :
    #{x : Word κ | wt x ≤ r} = ∑ j ∈ range (r + 1), (Fintype.card κ).choose j := by
  rw [card_eq_sum_card_fiberwise (f := wt) (t := range (r + 1))
    (fun x hx => by simp at hx ⊢; omega)]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_sphere j, filter_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by omega, h⟩

/-- The sphere of radius `l` around `y` has `C(|κ|, l)` words. -/
theorem card_sphere_sub (y : Word κ) (l : ℕ) :
    #{x : Word κ | wt (x - y) = l} = (Fintype.card κ).choose l := by
  rw [← card_sphere l]
  refine card_nbij' (fun x => x - y) (fun z => z + y) ?_ ?_ ?_ ?_ <;> intro _ _ <;> simp_all

/-- The ball of radius `r` around `y` has `∑_{j ≤ r} C(|κ|, j)` words. -/
theorem card_ball_sub (y : Word κ) (r : ℕ) :
    #{x : Word κ | wt (x - y) ≤ r} = ∑ j ∈ range (r + 1), (Fintype.card κ).choose j := by
  rw [← card_ball r]
  refine card_nbij' (fun x => x - y) (fun z => z + y) ?_ ?_ ?_ ?_ <;> intro _ _ <;> simp_all

end Count

/-! ## The binary entropy in bits -/

section Entropy

open Irrev.Cap.Upper

/-- `h` is monotone on `[0, 1/2]`. -/
theorem binEntBits_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntBits x ≤ binEntBits y :=
  binEntBits_strictMonoOn.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy

/-- Continuity of `δ ↦ h(a + δ)` at `0`, in `ε`-`η` form. -/
theorem exists_binEntBits_add_lt (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ δ : ℝ, |δ| < η → binEntBits (a + δ) < binEntBits a + ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.mp binEntBits_continuous a ε hε
  refine ⟨η, hη, fun δ hδ => ?_⟩
  have h' := h (a + δ) (by rwa [Real.dist_eq, add_sub_cancel_left])
  rw [Real.dist_eq] at h'
  linarith [le_abs_self (binEntBits (a + δ) - binEntBits a)]

/-- **Uniform continuity** of `h` on `[0, 1]`. -/
theorem exists_abs_binEntBits_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| < η → |binEntBits x - binEntBits y| < ε := by
  have hu : UniformContinuousOn binEntBits (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous binEntBits_continuous.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η, hη, fun x hx y hy hxy => ?_⟩
  have h' := h x hx y hy (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at h'

/-! ## Spheres and balls against the entropy -/

/-- The sphere estimate for the words of weight `l`. -/
theorem two_rpow_le_card_sphere {κ : Type*} [Fintype κ] [DecidableEq κ] (l : ℕ)
    (hl : l ≤ Fintype.card κ) :
    (2 : ℝ) ^ ((Fintype.card κ : ℝ) * binEntBits ((l : ℝ) / Fintype.card κ)) ≤
      (Fintype.card κ + 1) * #{x : Word κ | wt x = l} := by
  rw [card_sphere]
  exact sphereLB _ _ hl

/-- The ball estimate at the real radius `λ N`, `0 ≤ λ ≤ 1/2`:
`∑_{j ≤ ⌊λ N⌋} C(N, j) ≤ 2^{N h(λ)}`. -/
theorem sum_choose_floor_le (N : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    (∑ j ∈ range (⌊lam * N⌋₊ + 1), (N.choose j : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntBits lam) := by
  set r := ⌊lam * N⌋₊ with hr
  have hrle : (r : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
  have h2r : 2 * r ≤ N := by
    have : (2 * r : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  refine (ballUB N r h2r).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  refine binEntBits_le_of_le (by positivity) ?_ h1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN, h0]
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    exact hrle

/-- The ball of radius `⌊λ N⌋` around `y` has at most `2^{N h(λ)}` words, `0 ≤ λ ≤ 1/2`. -/
theorem card_ball_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] (y : Word κ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    (#{x : Word κ | wt (x - y) ≤ ⌊lam * Fintype.card κ⌋₊} : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card κ : ℝ) * binEntBits lam) := by
  rw [card_ball_sub]
  push_cast
  exact sum_choose_floor_le _ h0 h1

end Entropy

end Irrev.Bridge.Ach
