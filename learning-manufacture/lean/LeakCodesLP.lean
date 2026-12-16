module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # An elementary binary code bound

The linear programming argument of the section "Nearly binary words" of the paper on one-bit
leakage from shifted tables (following Linial and Loyfer). Words of a binary code of length
`b = |ι|` are subsets of `ι`, the Walsh character is `χ_u(z) = (-1)^{|u ∩ z|}`, and
`X = K_1 = b - 2|z|`, `λ = √(l/b)`, `R = ∑_{j ≤ l} λ^j K_j`. The function `F = (X - a) R²` has
nonnegative Walsh coefficients and constant coefficient at least `bλ - a`; summing `F` over
ordered pairs of codewords gives `(√(lb) - a)|B| ≤ (b - a) R(0)²` (`lp_bound`), hence
`|B| ≤ (l+1)² l^l b^l √b / δ` when `b - 2Δ ≤ (1-δ)√(lb)` (`lp_card_le`). -/

@[expose] public section
noncomputable section

open Finset
open scoped symmDiff

namespace Leak.Codes

variable {ι : Type*} [DecidableEq ι]

/-- The Walsh character `χ_u(z) = (-1)^{|u ∩ z|}` on the binary cube, written with sets. -/
def walsh (u z : Finset ι) : ℝ := (-1) ^ (u ∩ z).card

theorem card_symmDiff_add (A B : Finset ι) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  have hd : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [Finset.inter_comm B A] at h2
  omega

theorem neg_one_pow_symmDiff (A B : Finset ι) :
    ((-1 : ℝ) ^ (A ∆ B).card) = (-1) ^ A.card * (-1) ^ B.card := by
  have h := card_symmDiff_add A B
  have : ((-1 : ℝ) ^ ((A ∆ B).card + 2 * (A ∩ B).card)) = (-1) ^ (A ∆ B).card := by
    rw [pow_add, pow_mul]; simp
  rw [← this, h, pow_add]

theorem walsh_symmDiff (u x y : Finset ι) : walsh u (x ∆ y) = walsh u x * walsh u y := by
  unfold walsh
  have : u ∩ x ∆ y = (u ∩ x) ∆ (u ∩ y) := inf_symmDiff_distrib_left u x y
  rw [this, neg_one_pow_symmDiff]

theorem walsh_comm (u z : Finset ι) : walsh u z = walsh z u := by
  unfold walsh; rw [Finset.inter_comm]

theorem walsh_mul (u v z : Finset ι) : walsh u z * walsh v z = walsh (u ∆ v) z := by
  rw [walsh_comm u, walsh_comm v, walsh_comm (u ∆ v), walsh_symmDiff]

theorem walsh_empty (u : Finset ι) : walsh u ∅ = 1 := by simp [walsh]

theorem walsh_singleton (i : ι) (z : Finset ι) : walsh {i} z = if i ∈ z then -1 else 1 := by
  unfold walsh
  by_cases h : i ∈ z
  · rw [Finset.singleton_inter_of_mem h]; simp [h]
  · rw [Finset.singleton_inter_of_notMem h]; simp [h]

theorem sum_pair_walsh (B : Finset (Finset ι)) (w : Finset ι) :
    ∑ x ∈ B, ∑ y ∈ B, walsh w (x ∆ y) = (∑ x ∈ B, walsh w x) ^ 2 := by
  simp_rw [walsh_symmDiff, sq, Finset.sum_mul_sum]

variable [Fintype ι]

/-- A function on the cube depending on the Walsh weight only: `∑_u F(|u|) χ_u`. -/
def rad (F : ℕ → ℝ) (z : Finset ι) : ℝ := ∑ u : Finset ι, F u.card * walsh u z

/-- The first Krawtchouk polynomial `X(z) = b - 2|z|`. -/
def kraw (z : Finset ι) : ℝ := (Fintype.card ι : ℝ) - 2 * z.card

theorem kraw_eq (z : Finset ι) : kraw z = ∑ i, walsh {i} z := by
  simp_rw [walsh_singleton]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter (fun i => i ∈ z)) = z := by ext; simp
  have h2 : (Finset.univ.filter (fun i => ¬ i ∈ z)).card = Fintype.card ι - z.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1,
      Finset.card_univ]
  rw [h1, h2, kraw]
  have : z.card ≤ Fintype.card ι := Finset.card_le_univ z
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  rw [Nat.cast_sub this]; ring

/-- Multiplying a radial function by `X` shifts the weights. -/
def shiftW (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * F (k - 1) + ((Fintype.card ι : ℝ) - k) * F (k + 1)

theorem sum_singleton_symmDiff (F : ℕ → ℝ) (u : Finset ι) :
    ∑ i, F ({i} ∆ u).card = (u.card : ℝ) * F (u.card - 1)
      + ((Fintype.card ι : ℝ) - u.card) * F (u.card + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ u)]
  have h1 : (Finset.univ.filter (fun i => i ∈ u)) = u := by ext; simp
  have e1 : ∀ i ∈ Finset.univ.filter (fun i => i ∈ u), F ({i} ∆ u).card = F (u.card - 1) := by
    intro i hi
    rw [h1] at hi
    congr 1
    have : {i} ∆ u = u.erase i := by
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
    rw [this, Finset.card_erase_of_mem hi]
  have e2 : ∀ i ∈ Finset.univ.filter (fun i => ¬ i ∈ u), F ({i} ∆ u).card = F (u.card + 1) := by
    intro i hi
    have hi' : i ∉ u := (Finset.mem_filter.mp hi).2
    congr 1
    have : {i} ∆ u = insert i u := by
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi']
    rw [this, Finset.card_insert_of_notMem hi']
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const, h1]
  have h2 : (Finset.univ.filter (fun i => ¬ i ∈ u)).card = Fintype.card ι - u.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1,
      Finset.card_univ]
  rw [h2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_univ u)]

theorem kraw_mul_rad (F : ℕ → ℝ) (z : Finset ι) :
    kraw z * rad F z = rad (shiftW (ι := ι) F) z := by
  rw [kraw_eq, rad, Finset.sum_mul_sum]
  have step : ∀ i : ι, ∑ u : Finset ι, walsh {i} z * (F u.card * walsh u z)
      = ∑ u : Finset ι, F ({i} ∆ u).card * walsh u z := by
    intro i
    have : ∀ u : Finset ι, walsh {i} z * (F u.card * walsh u z)
        = F u.card * walsh ({i} ∆ u) z := by
      intro u; rw [← walsh_mul]; ring
    simp_rw [this]
    exact Fintype.sum_equiv (Function.Involutive.toPerm (fun u => {i} ∆ u)
      (fun u => symmDiff_symmDiff_cancel_left _ _)) _ _ (fun u => by
        change _ = F ({i} ∆ ({i} ∆ u)).card * walsh ({i} ∆ u) z
        rw [symmDiff_symmDiff_cancel_left])
  rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_comm]
  unfold rad
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_mul, sum_singleton_symmDiff, shiftW]

theorem rad_sub (G F : ℕ → ℝ) (a : ℝ) (z : Finset ι) :
    rad (fun k => G k - a * F k) z = rad G z - a * rad F z := by
  simp only [rad, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem rad_mul_rad (G F : ℕ → ℝ) (z : Finset ι) :
    rad G z * rad F z = ∑ u : Finset ι, ∑ v : Finset ι, G u.card * F v.card * walsh (u ∆ v) z := by
  rw [rad, rad, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [← walsh_mul]; ring

theorem rad_empty (F : ℕ → ℝ) :
    rad F (∅ : Finset ι) = ∑ j ∈ Finset.range (Fintype.card ι + 1),
      ((Fintype.card ι).choose j : ℝ) * F j := by
  simp only [rad, walsh_empty, mul_one]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ]
  simp [nsmul_eq_mul]

/-- The weights `λ^k` for `k ≤ l` of the polynomial `R = ∑_{j ≤ l} λ^j K_j`. -/
def lpW (lam : ℝ) (l : ℕ) (k : ℕ) : ℝ := if k ≤ l then lam ^ k else 0

theorem lpW_nonneg {lam : ℝ} (h : 0 ≤ lam) (l k : ℕ) : 0 ≤ lpW lam l k := by
  unfold lpW; split_ifs <;> positivity

omit [DecidableEq ι] in
/-- The Walsh coefficients of `(X - a) R` are nonnegative. -/
theorem coeff_nonneg {b l : ℕ} {lam a : ℝ} (hb : (Fintype.card ι) = b) (hl : 1 ≤ l) (hlb : l ≤ b)
    (hlam : 0 < lam) (hlam2 : lam ^ 2 * b = l) (ha : a * lam ≤ l) (ha0 : a ≤ b * lam)
    (k : ℕ) (hk : k ≤ b) :
    0 ≤ shiftW (ι := ι) (lpW lam l) k - a * lpW lam l k := by
  unfold shiftW lpW
  rw [hb]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.zero_le, ite_true, pow_zero, mul_one,
      sub_zero]
    rw [ite_eq_left (by omega), pow_one]; linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hbj : ((j + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hk
  by_cases h1 : j + 1 + 1 ≤ l
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega)]
    have hp : 0 ≤ lam ^ j := by positivity
    have key : 0 ≤ ((j + 1 : ℕ) : ℝ) + ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ 2 - a * lam := by
      have hb0 : (0 : ℝ) < b := by
        have : (0:ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
        linarith
      have hl' : (l : ℝ) ≤ b := by exact_mod_cast hlb
      have e : ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ 2 * b = ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * l := by
        rw [mul_assoc, hlam2]
      have : 0 ≤ (((j + 1 : ℕ) : ℝ) + ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ 2 - a * lam) * b := by
        have : (((j + 1 : ℕ) : ℝ) + ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ 2 - a * lam) * b
            = ((j + 1 : ℕ) : ℝ) * (b - l) + (l - a * lam) * b := by
          rw [add_sub_assoc, add_mul, sub_mul, e]; ring
        rw [this]
        have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      exact nonneg_of_mul_nonneg_left this hb0 |> fun h => by
        by_contra hc; push Not at hc; nlinarith
    have : ((j + 1 : ℕ) : ℝ) * lam ^ j + ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ (j + 1 + 1)
        - a * lam ^ (j + 1)
        = lam ^ j * (((j + 1 : ℕ) : ℝ) + ((b : ℝ) - ((j + 1 : ℕ) : ℝ)) * lam ^ 2 - a * lam) := by
      ring
    rw [this]; exact mul_nonneg hp key
  · rw [ite_eq_right h1, mul_zero, add_zero]
    by_cases h2 : j + 1 ≤ l
    · rw [ite_eq_left (by omega), ite_eq_left h2]
      have hjl : j + 1 = l := by omega
      have : ((j + 1 : ℕ) : ℝ) * lam ^ j - a * lam ^ (j + 1)
          = lam ^ j * (((j + 1 : ℕ) : ℝ) - a * lam) := by ring
      rw [this, hjl]; exact mul_nonneg (by positivity) (by linarith)
    · rw [ite_eq_right h2, mul_zero, sub_zero]
      split_ifs
      · positivity
      · simp

omit [Fintype ι] in
theorem walsh_empty_left (z : Finset ι) : walsh ∅ z = 1 := by simp [walsh]

omit [DecidableEq ι] in
theorem sum_four_comm (B : Finset (Finset ι)) (A : Finset ι → Finset ι → Finset ι → Finset ι → ℝ) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ u : Finset ι, ∑ v : Finset ι, A x y u v
      = ∑ u : Finset ι, ∑ v : Finset ι, ∑ x ∈ B, ∑ y ∈ B, A x y u v := by
  calc ∑ x ∈ B, ∑ y ∈ B, ∑ u : Finset ι, ∑ v : Finset ι, A x y u v
      = ∑ x ∈ B, ∑ u : Finset ι, ∑ y ∈ B, ∑ v : Finset ι, A x y u v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ u : Finset ι, ∑ x ∈ B, ∑ y ∈ B, ∑ v : Finset ι, A x y u v := Finset.sum_comm
    _ = ∑ u : Finset ι, ∑ x ∈ B, ∑ v : Finset ι, ∑ y ∈ B, A x y u v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ u : Finset ι, ∑ v : Finset ι, ∑ x ∈ B, ∑ y ∈ B, A x y u v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- **Binary linear programming bound** (the elementary argument of Linial and Loyfer as used in
the paper). Let `B` be a binary code of length `b = |ι|` (words are subsets of `ι`) with pairwise
distances at least `Δ`. If `b - 2Δ ≤ a ≤ √(l b)` with `1 ≤ l ≤ b`, then
`(√(l b) - a) |B| ≤ (b - a) R(0)^2`, where `R(0) = ∑_{j ≤ l} C(b,j) (l/b)^{j/2}`. -/
theorem lp_bound (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ Fintype.card ι) (B : Finset (Finset ι))
    (Δ a : ℝ) (hdist : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Δ ≤ ((x ∆ y).card : ℝ))
    (ha : (Fintype.card ι : ℝ) - 2 * Δ ≤ a) (ha' : a ≤ Real.sqrt (l * Fintype.card ι)) :
    (Real.sqrt (l * Fintype.card ι) - a) * B.card ≤
      ((Fintype.card ι : ℝ) - a) * (∑ j ∈ Finset.range (l + 1),
        ((Fintype.card ι).choose j : ℝ) * Real.sqrt (l / Fintype.card ι) ^ j) ^ 2 := by
  set b := Fintype.card ι with hb
  set lam := Real.sqrt (l / b) with hlamdef
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hl0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlb' : (l:ℝ) ≤ b := by exact_mod_cast hlb
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam2 : lam ^ 2 * b = l := by
    rw [hlamdef, Real.sq_sqrt (by positivity)]; field_simp
  have hbl : (b:ℝ) * lam = Real.sqrt (l * b) := by
    rw [show (l:ℝ) * b = (b:ℝ) ^ 2 * (l / b) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hb0.le]
  have ha0 : a ≤ b * lam := hbl ▸ ha'
  have hal : a * lam ≤ l := by
    have := mul_le_mul_of_nonneg_right ha0 hlam.le
    nlinarith [hlam2]
  have hlam1 : lam ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : 1 < lam ^ 2 := by nlinarith
    have h2 : (b:ℝ) < lam ^ 2 * b := by nlinarith
    linarith
  have hba : 0 ≤ (b:ℝ) - a := by nlinarith
  set F := lpW lam l with hF
  set c := fun k => shiftW (ι := ι) F k - a * F k with hc
  have hcnn : ∀ u : Finset ι, 0 ≤ c u.card := fun u =>
    coeff_nonneg rfl hl hlb hlam hlam2 hal ha0 u.card (Finset.card_le_univ u)
  have hFnn : ∀ k, 0 ≤ F k := lpW_nonneg hlam.le l
  have hG : ∀ z : Finset ι, (kraw z - a) * rad F z ^ 2 = rad c z * rad F z := by
    intro z
    rw [hc, rad_sub, ← kraw_mul_rad]; ring
  -- lower bound by the constant coefficient
  have hlow : (b * lam - a) * (B.card : ℝ) ^ 2 ≤
      ∑ x ∈ B, ∑ y ∈ B, rad c (x ∆ y) * rad F (x ∆ y) := by
    have e : ∑ x ∈ B, ∑ y ∈ B, rad c (x ∆ y) * rad F (x ∆ y)
        = ∑ u : Finset ι, ∑ v : Finset ι, c u.card * F v.card * (∑ x ∈ B, walsh (u ∆ v) x) ^ 2 := by
      simp_rw [rad_mul_rad, sum_four_comm, ← sum_pair_walsh, Finset.mul_sum]
    rw [e]
    have h1 : ∀ u : Finset ι, 0 ≤ ∑ v : Finset ι, c u.card * F v.card * (∑ x ∈ B, walsh (u ∆ v) x) ^ 2 :=
      fun u => Finset.sum_nonneg (fun v _ => mul_nonneg (mul_nonneg (hcnn u) (hFnn _)) (sq_nonneg _))
    refine le_trans ?_ (Finset.single_le_sum (fun u _ => h1 u) (Finset.mem_univ ∅))
    refine le_trans ?_ (Finset.single_le_sum
      (fun v _ => mul_nonneg (mul_nonneg (hcnn ∅) (hFnn _)) (sq_nonneg _)) (Finset.mem_univ ∅))
    simp only [symmDiff_self, Finset.bot_eq_empty, walsh_empty_left, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_empty]
    have hF0 : F 0 = 1 := by simp [hF, lpW]
    have hF1 : F 1 = lam := by simp only [hF, lpW]; rw [ite_eq_left hl, pow_one]
    have hc0 : c 0 = b * lam - a := by
      show ((0:ℕ):ℝ) * F (0 - 1) + ((Fintype.card ι : ℝ) - ((0:ℕ):ℝ)) * F (0 + 1) - a * F 0 = _
      rw [hF0, zero_add, hF1, ← hb]; simp
    rw [hc0, hF0, mul_one]
  -- upper bound: off-diagonal terms are nonpositive
  have hR0 : rad F (∅ : Finset ι) = ∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * lam ^ j := by
    rw [rad_empty, ← Finset.sum_range_add_sum_Ico _ (show l + 1 ≤ b + 1 by omega)]
    have z : ∑ j ∈ Finset.Ico (l + 1) (b + 1), (b.choose j : ℝ) * F j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have : ¬ j ≤ l := by rw [Finset.mem_Ico] at hj; omega
      simp [hF, lpW, this]
    rw [z, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have : j ≤ l := by rw [Finset.mem_range] at hj; omega
    simp [hF, lpW, this, ← hb]
  have hup : ∑ x ∈ B, ∑ y ∈ B, rad c (x ∆ y) * rad F (x ∆ y) ≤
      (B.card : ℝ) * (((b : ℝ) - a) * (∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * lam ^ j) ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← Finset.add_sum_erase _ _ hx]
    have hoff : ∑ y ∈ B.erase x, rad c (x ∆ y) * rad F (x ∆ y) ≤ 0 := by
      refine Finset.sum_nonpos (fun y hy => ?_)
      obtain ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
      rw [← hG]
      have hd := hdist x hx y hyB (Ne.symm hyx)
      have : kraw (x ∆ y) - a ≤ 0 := by
        unfold kraw; rw [← hb]; linarith
      nlinarith [sq_nonneg (rad F (x ∆ y))]
    have hdiag : rad c (x ∆ x) * rad F (x ∆ x)
        = ((b : ℝ) - a) * (∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * lam ^ j) ^ 2 := by
      rw [← hG, symmDiff_self, Finset.bot_eq_empty, hR0]
      simp [kraw, hb]
    linarith
  have key := hlow.trans hup
  rw [← hbl]
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; positivity
  · have hp : (0:ℝ) < B.card := by exact_mod_cast hpos
    have : ((b : ℝ) * lam - a) * B.card * B.card ≤
        (((b : ℝ) - a) * (∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * lam ^ j) ^ 2) * B.card := by
      nlinarith
    exact le_of_mul_le_mul_right this hp

/-- The sum `R(0)` is at most `(l+1) (l b)^{l/2}`. -/
theorem R0_le (l b : ℕ) (hl : 1 ≤ l) (hb : 1 ≤ b) :
    ∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * Real.sqrt (l / b) ^ j
      ≤ (l + 1) * Real.sqrt (l * b) ^ l := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hs1 : 1 ≤ Real.sqrt (l * b) := by
    rw [Real.one_le_sqrt]
    have : (1:ℝ) ≤ l := by exact_mod_cast hl
    have : (1:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hbl : (b:ℝ) * Real.sqrt (l / b) = Real.sqrt (l * b) := by
    rw [show (l:ℝ) * b = (b:ℝ) ^ 2 * (l / b) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hb0.le]
  have hterm : ∀ j ∈ Finset.range (l + 1),
      (b.choose j : ℝ) * Real.sqrt (l / b) ^ j ≤ Real.sqrt (l * b) ^ l := by
    intro j hj
    have hjl : j ≤ l := by rw [Finset.mem_range] at hj; omega
    calc (b.choose j : ℝ) * Real.sqrt (l / b) ^ j ≤ (b:ℝ) ^ j * Real.sqrt (l / b) ^ j := by
          gcongr; exact_mod_cast Nat.choose_le_pow b j
      _ = Real.sqrt (l * b) ^ j := by rw [← mul_pow, hbl]
      _ ≤ Real.sqrt (l * b) ^ l := pow_le_pow_right₀ hs1 hjl
  calc ∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * Real.sqrt (l / b) ^ j
      ≤ ∑ j ∈ Finset.range (l + 1), Real.sqrt (l * b) ^ l := Finset.sum_le_sum hterm
    _ = (l + 1) * Real.sqrt (l * b) ^ l := by simp

/-- **Elementary binary code bound** (paper, section "Nearly binary words"): for fixed `l ≥ 1`
and `0 < δ ≤ 1`, a binary code of length `b ≥ l` with minimum distance `Δ` and
`b - 2Δ ≤ (1-δ)√(l b)` has at most `(l+1)^2 l^l / δ · b^l √b = O_{l,δ}(b^{l+1/2})` words. -/
theorem lp_card_le (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ Fintype.card ι) (B : Finset (Finset ι))
    (Δ δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdist : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Δ ≤ ((x ∆ y).card : ℝ))
    (ha : (Fintype.card ι : ℝ) - 2 * Δ ≤ (1 - δ) * Real.sqrt (l * Fintype.card ι)) :
    (B.card : ℝ) ≤ (l + 1) ^ 2 * (l : ℝ) ^ l / δ * (Fintype.card ι : ℝ) ^ l
      * Real.sqrt (Fintype.card ι) := by
  set b := Fintype.card ι with hb
  have hb1 : 1 ≤ b := le_trans hl hlb
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hl0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  set s := Real.sqrt (l * b) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s ^ 2 = l * b := Real.sq_sqrt (by positivity)
  have hmain := lp_bound l hl hlb B Δ ((1 - δ) * s) hdist ha
    (by nlinarith)
  have hR := R0_le l b hl hb1
  have hR0 : 0 ≤ ∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * Real.sqrt (l / b) ^ j :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have hR2 : (∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * Real.sqrt (l / b) ^ j) ^ 2
      ≤ ((l + 1) * s ^ l) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  have hba : (b:ℝ) - (1 - δ) * s ≤ b := by nlinarith
  have h1 : δ * s * B.card ≤ b * ((l + 1) * s ^ l) ^ 2 := by
    have e : (s - (1 - δ) * s) = δ * s := by ring
    rw [e] at hmain
    calc δ * s * B.card ≤ ((b:ℝ) - (1 - δ) * s) *
          (∑ j ∈ Finset.range (l + 1), (b.choose j : ℝ) * Real.sqrt (l / b) ^ j) ^ 2 := hmain
      _ ≤ b * ((l + 1) * s ^ l) ^ 2 := by
          apply mul_le_mul hba hR2 (by positivity) hb0.le
  have hsb : s * Real.sqrt b = Real.sqrt l * b := by
    rw [hs, Real.sqrt_mul hl0.le, mul_assoc, Real.mul_self_sqrt hb0.le]
  have hsl : 1 ≤ Real.sqrt l := by
    rw [Real.one_le_sqrt]; exact_mod_cast hl
  have hpow : (s ^ l) ^ 2 = (l:ℝ) ^ l * (b:ℝ) ^ l := by
    rw [← pow_mul, mul_comm l 2, pow_mul, hss, mul_pow]
  have hK : (b:ℝ) * ((l + 1) * s ^ l) ^ 2 ≤
      δ * s * ((l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b) := by
    rw [mul_pow, hpow]
    have e : δ * s * ((l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b)
        = (l + 1) ^ 2 * (l : ℝ) ^ l * (b : ℝ) ^ l * (s * Real.sqrt b) := by
      field_simp
    rw [e, hsb]
    have hpos : 0 ≤ ((l:ℝ) + 1) ^ 2 * (l : ℝ) ^ l * (b : ℝ) ^ l * b := by positivity
    nlinarith
  exact le_of_mul_le_mul_left (h1.trans hK) (by positivity)

end Leak.Codes
