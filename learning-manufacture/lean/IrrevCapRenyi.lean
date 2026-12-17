import IrrevPositivePanels
import Mathlib.Analysis.MeanInequalities

/-! # Rényi entropies and divergences on finite spaces

Shared definitions for the prediction part of "How much irreversibility can local observations
miss?" (`capacity.tex`, eq. (3), Theorem 1 and the sections "Upper bounds from one missing region"
and "Prediction and the order of the limits").

## Conventions
* Laws are real weights on a finite type `Ω` (`Irrev.IsLaw`: nonnegative, sum one).
* Logarithms are in bits (`Real.logb 2`), as in the paper.
* A Rényi order `0 < α ≤ ∞` is an element `α : ℝ≥0∞` with `α ≠ 0`: `α = ⊤` is the order `∞`,
  `α = 1` the Shannon/Kullback–Leibler case, and otherwise `a = α.toReal ∈ (0,1) ∪ (1,∞)`.

## Definitions
* `entSum a μ = ∑ μ(y)^a` and `powSum a μ ν = ∑ μ(y)^a ν(y)^(1-a)` (real powers; `0^t = 0` for
  `t ≠ 0`).
* `renyiEnt α μ`, the Rényi entropy `H_α(μ)` in bits:
  `(1-a)⁻¹ log ∑ μ^a` for `a ≠ 1`, Shannon entropy at `1`, `-log max μ` at `∞`.
* `renyiDivReal α μ ν`, the usual formula for `D_α(μ ‖ ν)` in bits:
  `(a-1)⁻¹ log ∑ μ^a ν^(1-a)`, `∑ μ log (μ/ν)` at `1`, `log max (μ/ν)` at `∞`.
* `renyiDiv α μ ν : ℝ≥0∞`, the divergence with its infinite values: it is `⊤` when `α ≥ 1` and
  `ν` vanishes at some atom of `μ` (`SuppFails`), or when `α < 1` and the power sum vanishes
  (disjoint supports); otherwise it is `ENNReal.ofReal (renyiDivReal α μ ν)`. For laws the real
  value is nonnegative (`renyiDivReal_nonneg`), so `ofReal` loses nothing.
* `bitLaw p` is a rate-`p` bit on `ZMod 2` (`1` has probability `p`), `capAlpha α p = C_α =
  1 - H_α(p)` (Theorem 1).

## Main facts
* `renyiDivReal_nonneg`, `renyiEnt_le_logb_card`: `D_α ≥ 0` and `H_α(μ) ≤ log |Ω|`.
* `renyiDivReal_unif`: `D_α(μ ‖ uniform) = log |Ω| - H_α(μ)`.
* `renyiEnt_comp_equiv`: invariance under relabelling (in particular translations).
* `renyiEnt_prod`, `renyiEnt_pi`: additivity on independent products.
* `renyiEnt_push_le`: merging atoms (a deterministic image) does not increase `H_α`.
* `renyiEnt_unifLaw`, `capAlpha_top : C_∞ = log (2 (1 - p))`, `capAlpha_one`.
-/

noncomputable section

namespace Irrev.Cap

open Finset Real
open scoped ENNReal

variable {Ω : Type*} [Fintype Ω]

/-! ## Definitions -/

/-- The power sum `∑ μ(y)^a`. -/
def entSum (a : ℝ) (μ : Ω → ℝ) : ℝ := ∑ y, μ y ^ a

/-- The Rényi power sum `∑ μ(y)^a ν(y)^(1-a)`. -/
def powSum (a : ℝ) (μ ν : Ω → ℝ) : ℝ := ∑ y, μ y ^ a * ν y ^ (1 - a)

/-- Shannon entropy in bits. -/
def shannon (μ : Ω → ℝ) : ℝ := -∑ y, μ y * logb 2 (μ y)

/-- The largest atom `max_y μ(y)`. -/
def maxAtom (μ : Ω → ℝ) : ℝ := ⨆ y, μ y

/-- The Rényi entropy `H_α(μ)` in bits, for an order `0 < α ≤ ∞`. -/
def renyiEnt (α : ℝ≥0∞) (μ : Ω → ℝ) : ℝ :=
  if α = ⊤ then -logb 2 (maxAtom μ)
  else if α = 1 then shannon μ
  else (1 - α.toReal)⁻¹ * logb 2 (entSum α.toReal μ)

/-- `ν` vanishes (or is negative) at some atom of `μ`. -/
def SuppFails (μ ν : Ω → ℝ) : Prop := ∃ y, 0 < μ y ∧ ν y ≤ 0

/-- The real formula for the Rényi divergence `D_α(μ ‖ ν)` in bits. -/
def renyiDivReal (α : ℝ≥0∞) (μ ν : Ω → ℝ) : ℝ :=
  if α = ⊤ then logb 2 (⨆ y, μ y / ν y)
  else if α = 1 then ∑ y, μ y * logb 2 (μ y / ν y)
  else (α.toReal - 1)⁻¹ * logb 2 (powSum α.toReal μ ν)

open Classical in
/-- The Rényi divergence `D_α(μ ‖ ν)` in bits, with value `⊤` when it is infinite: for `α ≥ 1`
when `ν` vanishes at an atom of `μ`, for `α < 1` when the supports are disjoint. -/
def renyiDiv (α : ℝ≥0∞) (μ ν : Ω → ℝ) : ℝ≥0∞ :=
  if (1 ≤ α ∧ SuppFails μ ν) ∨ (α < 1 ∧ powSum α.toReal μ ν ≤ 0) then ⊤
  else ENNReal.ofReal (renyiDivReal α μ ν)

/-- The uniform law on a finite type. -/
def unifLaw (Ω : Type*) [Fintype Ω] : Ω → ℝ := fun _ => (Fintype.card Ω : ℝ)⁻¹

/-- A rate-`p` bit on `ZMod 2`: the value `1` has probability `p` (as in `Irrev.Matrix.bernProd`). -/
def bitLaw (p : ℝ) : ZMod 2 → ℝ := fun b => if b = 1 then p else 1 - p

/-- `C_α = 1 - H_α(p)` of Theorem 1. -/
def capAlpha (α : ℝ≥0∞) (p : ℝ) : ℝ := 1 - renyiEnt α (bitLaw p)

/-! ## The four regimes of the order -/

/-- Every order `0 < α ≤ ∞` is `∞`, `1`, or a real `a ∈ (0,1) ∪ (1,∞)`. -/
theorem order_cases {α : ℝ≥0∞} (hα : α ≠ 0) :
    α = ⊤ ∨ α = 1 ∨ (∃ a : ℝ, 0 < a ∧ a < 1 ∧ α = ENNReal.ofReal a) ∨
      (∃ a : ℝ, 1 < a ∧ α = ENNReal.ofReal a) := by
  rcases eq_or_ne α ⊤ with h | h
  · exact Or.inl h
  rcases eq_or_ne α 1 with h1 | h1
  · exact Or.inr (Or.inl h1)
  right; right
  have hpos : 0 < α.toReal := ENNReal.toReal_pos hα h
  have hne : α.toReal ≠ 1 := by
    intro h'
    apply h1
    rw [← ENNReal.ofReal_toReal h, h', ENNReal.ofReal_one]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨α.toReal, hpos, hlt, (ENNReal.ofReal_toReal h).symm⟩
  · exact Or.inr ⟨α.toReal, hgt, (ENNReal.ofReal_toReal h).symm⟩

theorem ofReal_ne_top' (a : ℝ) : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem ofReal_ne_one {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) : ENNReal.ofReal a ≠ 1 := by
  intro h
  apply h1
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal ha.le, ENNReal.toReal_one] at this

theorem renyiEnt_top (μ : Ω → ℝ) : renyiEnt ⊤ μ = -logb 2 (maxAtom μ) := by
  simp [renyiEnt]

theorem renyiEnt_one (μ : Ω → ℝ) : renyiEnt 1 μ = shannon μ := by
  simp [renyiEnt]

theorem renyiEnt_ofReal {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) (μ : Ω → ℝ) :
    renyiEnt (ENNReal.ofReal a) μ = (1 - a)⁻¹ * logb 2 (entSum a μ) := by
  simp [renyiEnt, ofReal_ne_one ha h1, ENNReal.toReal_ofReal ha.le]

theorem renyiDivReal_top (μ ν : Ω → ℝ) : renyiDivReal ⊤ μ ν = logb 2 (⨆ y, μ y / ν y) := by
  simp [renyiDivReal]

theorem renyiDivReal_one (μ ν : Ω → ℝ) :
    renyiDivReal 1 μ ν = ∑ y, μ y * logb 2 (μ y / ν y) := by
  simp [renyiDivReal]

theorem renyiDivReal_ofReal {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) (μ ν : Ω → ℝ) :
    renyiDivReal (ENNReal.ofReal a) μ ν = (a - 1)⁻¹ * logb 2 (powSum a μ ν) := by
  simp [renyiDivReal, ofReal_ne_one ha h1, ENNReal.toReal_ofReal ha.le]

theorem renyiDiv_top (μ ν : Ω → ℝ) [Decidable (SuppFails μ ν)] :
    renyiDiv ⊤ μ ν = if SuppFails μ ν then ⊤ else ENNReal.ofReal (renyiDivReal ⊤ μ ν) := by
  unfold renyiDiv
  by_cases h : SuppFails μ ν <;> simp [h]

theorem renyiDiv_one (μ ν : Ω → ℝ) [Decidable (SuppFails μ ν)] :
    renyiDiv 1 μ ν = if SuppFails μ ν then ⊤ else ENNReal.ofReal (renyiDivReal 1 μ ν) := by
  unfold renyiDiv
  by_cases h : SuppFails μ ν <;> simp [h]

theorem renyiDiv_of_lt_one {a : ℝ} (ha : 0 < a) (h1 : a < 1) (μ ν : Ω → ℝ) :
    renyiDiv (ENNReal.ofReal a) μ ν =
      if powSum a μ ν ≤ 0 then ⊤ else ENNReal.ofReal (renyiDivReal (ENNReal.ofReal a) μ ν) := by
  have hlt : ENNReal.ofReal a < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h1
  have hnle : ¬ (1 ≤ ENNReal.ofReal a) := not_le.2 hlt
  unfold renyiDiv
  rw [ENNReal.toReal_ofReal ha.le]
  by_cases h : powSum a μ ν ≤ 0 <;> simp [h, hlt, hnle]

theorem renyiDiv_of_one_lt {a : ℝ} (h1 : 1 < a) (μ ν : Ω → ℝ) [Decidable (SuppFails μ ν)] :
    renyiDiv (ENNReal.ofReal a) μ ν =
      if SuppFails μ ν then ⊤ else ENNReal.ofReal (renyiDivReal (ENNReal.ofReal a) μ ν) := by
  have hle : 1 ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1.le
  have hnlt : ¬ (ENNReal.ofReal a < 1) := not_lt.2 hle
  unfold renyiDiv
  by_cases h : SuppFails μ ν <;> simp [h, hle, hnlt]

/-! ## Laws, maxima and positivity -/

namespace Predict

theorem law_nonempty {μ : Ω → ℝ} (hμ : IsLaw μ) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hμ.sum_eq_one
  simp at this

theorem law_exists_pos {μ : Ω → ℝ} (hμ : IsLaw μ) : ∃ y, 0 < μ y := by
  by_contra h
  push Not at h
  have : ∑ y, μ y ≤ 0 := sum_nonpos fun y _ => h y
  rw [hμ.sum_eq_one] at this
  norm_num at this

theorem law_le_one {μ : Ω → ℝ} (hμ : IsLaw μ) (y : Ω) : μ y ≤ 1 := by
  rw [← hμ.sum_eq_one]
  exact single_le_sum (fun z _ => hμ.nonneg z) (mem_univ y)

/-- A finite supremum is attained. -/
theorem exists_iSup_eq [Nonempty Ω] (f : Ω → ℝ) : ∃ y, ⨆ z, f z = f y := by
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image univ f univ_nonempty
  exact ⟨y, le_antisymm (ciSup_le fun z => hy z (mem_univ z))
    (le_ciSup (Finite.bddAbove_range f) y)⟩

theorem le_iSup_fin (f : Ω → ℝ) (y : Ω) : f y ≤ ⨆ z, f z :=
  le_ciSup (Finite.bddAbove_range f) y

theorem iSup_eq_of_forall_le {f : Ω → ℝ} {y : Ω} (h : ∀ z, f z ≤ f y) : ⨆ z, f z = f y :=
  have : Nonempty Ω := ⟨y⟩
  le_antisymm (ciSup_le h) (le_iSup_fin f y)

end Predict

open Predict

theorem le_maxAtom (μ : Ω → ℝ) (y : Ω) : μ y ≤ maxAtom μ := le_iSup_fin μ y

theorem maxAtom_pos {μ : Ω → ℝ} (hμ : IsLaw μ) : 0 < maxAtom μ := by
  obtain ⟨y, hy⟩ := law_exists_pos hμ
  exact hy.trans_le (le_maxAtom μ y)

theorem entSum_pos {μ : Ω → ℝ} (hμ : IsLaw μ) (a : ℝ) : 0 < entSum a μ := by
  obtain ⟨y, hy⟩ := law_exists_pos hμ
  exact sum_pos' (fun z _ => rpow_nonneg (hμ.nonneg z) a) ⟨y, mem_univ y, rpow_pos_of_pos hy a⟩

theorem entSum_nonneg {μ : Ω → ℝ} (hμ : ∀ y, 0 ≤ μ y) (a : ℝ) : 0 ≤ entSum a μ :=
  sum_nonneg fun y _ => rpow_nonneg (hμ y) a

/-- `μ^a` written as `μ * μ^(a-1)` (both sides vanish at `μ = 0` when `a ≠ 0`). -/
theorem Predict.rpow_eq_mul_rpow_sub_one {x a : ℝ} (hx : 0 ≤ x) (ha : a ≠ 0) :
    x ^ a = x * x ^ (a - 1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_rpow ha, zero_mul]
  · conv_lhs => rw [show a = 1 + (a - 1) by ring, rpow_add h, rpow_one]

/-! ## The uniform law -/

theorem unifLaw_isLaw [Nonempty Ω] : IsLaw (unifLaw Ω) where
  nonneg _ := inv_nonneg.2 (Nat.cast_nonneg _)
  sum_eq_one := by
    simp only [unifLaw, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem unifLaw_pos [Nonempty Ω] (y : Ω) : 0 < unifLaw Ω y :=
  inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

theorem Predict.card_pos_real [Nonempty Ω] : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos

theorem renyiEnt_unifLaw [Nonempty Ω] {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (unifLaw Ω) = logb 2 (Fintype.card Ω) := by
  have hN := card_pos_real (Ω := Ω)
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiEnt_top, maxAtom]
    simp only [unifLaw, ciSup_const, logb_inv, neg_neg]
  · rw [renyiEnt_one, shannon]
    simp only [unifLaw, sum_const, card_univ, nsmul_eq_mul, logb_inv]
    field_simp
  all_goals
    rw [renyiEnt_ofReal (by linarith) (by linarith), entSum]
    simp only [unifLaw, sum_const, card_univ, nsmul_eq_mul]
    rw [inv_rpow hN.le, logb_mul hN.ne' (inv_pos.2 (rpow_pos_of_pos hN a)).ne', logb_inv,
      logb_rpow_eq_mul_logb_of_pos hN]
    have : (1 - a) ≠ 0 := by linarith
    field_simp
    ring

/-- `D_α(μ ‖ uniform) = log |Ω| - H_α(μ)`. -/
theorem renyiDivReal_unif {μ : Ω → ℝ} (hμ : IsLaw μ) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDivReal α μ (unifLaw Ω) = logb 2 (Fintype.card Ω) - renyiEnt α μ := by
  have := law_nonempty hμ
  have hN := card_pos_real (Ω := Ω)
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiDivReal_top, renyiEnt_top]
    obtain ⟨y, hy⟩ := exists_iSup_eq μ
    have hsup : ⨆ z, μ z / unifLaw Ω z = μ y / unifLaw Ω y := by
      apply iSup_eq_of_forall_le
      intro z
      have : μ z ≤ μ y := hy ▸ le_iSup_fin μ z
      exact div_le_div_of_nonneg_right this (unifLaw_pos y).le
    have hy0 : 0 < μ y := hy ▸ maxAtom_pos hμ
    rw [hsup, maxAtom, hy]
    simp only [unifLaw]
    rw [div_inv_eq_mul, logb_mul hy0.ne' hN.ne']
    ring
  · rw [renyiDivReal_one, renyiEnt_one, shannon, sub_neg_eq_add]
    have : ∀ y, μ y * logb 2 (μ y / unifLaw Ω y) =
        μ y * logb 2 (Fintype.card Ω) + μ y * logb 2 (μ y) := by
      intro y
      rcases (hμ.nonneg y).eq_or_lt with h | h
      · rw [← h]; simp
      · simp only [unifLaw]; rw [div_inv_eq_mul, logb_mul h.ne' hN.ne']; ring
    simp only [this, sum_add_distrib, ← sum_mul, hμ.sum_eq_one, one_mul]
  all_goals
    rw [renyiDivReal_ofReal (by linarith) (by linarith), renyiEnt_ofReal (by linarith)
      (by linarith), powSum]
    have hS := entSum_pos hμ a
    have e : ∑ y, μ y ^ a * unifLaw Ω y ^ (1 - a) =
        (Fintype.card Ω : ℝ) ^ (a - 1) * entSum a μ := by
      rw [entSum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [unifLaw]
      rw [inv_rpow hN.le, ← rpow_neg hN.le, neg_sub, mul_comm]
    rw [e, logb_mul (rpow_pos_of_pos hN _).ne' hS.ne', logb_rpow_eq_mul_logb_of_pos hN]
    have : (a - 1) ≠ 0 := by linarith
    have : (1 - a) ≠ 0 := by linarith
    field_simp
    ring

/-! ## Invariance under relabelling -/

section Relabel

variable {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (μ : Ω → ℝ)

theorem entSum_comp_equiv (a : ℝ) : entSum a (μ ∘ e) = entSum a μ :=
  e.sum_comp fun y => μ y ^ a

theorem shannon_comp_equiv : shannon (μ ∘ e) = shannon μ := by
  unfold shannon
  rw [show ∑ y, (μ ∘ e) y * logb 2 ((μ ∘ e) y) = ∑ y, μ y * logb 2 (μ y) from
    e.sum_comp fun y => μ y * logb 2 (μ y)]

omit [Fintype Ω] [Fintype Ω'] in
theorem maxAtom_comp_equiv : maxAtom (μ ∘ e) = maxAtom μ :=
  e.surjective.iSup_comp μ

/-- Rényi entropy does not depend on the labels of the atoms; in particular it is invariant under
translations. -/
theorem renyiEnt_comp_equiv (α : ℝ≥0∞) : renyiEnt α (μ ∘ e) = renyiEnt α μ := by
  unfold renyiEnt
  rw [entSum_comp_equiv, shannon_comp_equiv, maxAtom_comp_equiv]

end Relabel

/-! ## Independent products -/

section Products

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

/-- The law of an independent pair. -/
def pairLaw (μ : Ω₁ → ℝ) (ν : Ω₂ → ℝ) : Ω₁ × Ω₂ → ℝ := fun z => μ z.1 * ν z.2

theorem pairLaw_isLaw {μ : Ω₁ → ℝ} {ν : Ω₂ → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) :
    IsLaw (pairLaw μ ν) where
  nonneg z := mul_nonneg (hμ.nonneg _) (hν.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [pairLaw, ← mul_sum, hν.sum_eq_one, mul_one, hμ.sum_eq_one]

theorem entSum_pairLaw {μ : Ω₁ → ℝ} {ν : Ω₂ → ℝ} (hμ : ∀ y, 0 ≤ μ y) (hν : ∀ y, 0 ≤ ν y)
    (a : ℝ) : entSum a (pairLaw μ ν) = entSum a μ * entSum a ν := by
  rw [entSum, entSum, entSum, Fintype.sum_prod_type, sum_mul_sum]
  simp only [pairLaw, mul_rpow (hμ _) (hν _)]

theorem shannon_pairLaw {μ : Ω₁ → ℝ} {ν : Ω₂ → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) :
    shannon (pairLaw μ ν) = shannon μ + shannon ν := by
  have key : ∀ a b, pairLaw μ ν (a, b) * logb 2 (pairLaw μ ν (a, b)) =
      ν b * (μ a * logb 2 (μ a)) + μ a * (ν b * logb 2 (ν b)) := by
    intro a b
    simp only [pairLaw]
    rcases (hμ.nonneg a).eq_or_lt with h | h
    · rw [← h]; simp
    rcases (hν.nonneg b).eq_or_lt with h' | h'
    · rw [← h']; simp
    rw [logb_mul h.ne' h'.ne']; ring
  simp only [shannon, Fintype.sum_prod_type, key, sum_add_distrib, ← mul_sum, ← sum_mul,
    hμ.sum_eq_one, hν.sum_eq_one, one_mul]
  ring

theorem maxAtom_pairLaw {μ : Ω₁ → ℝ} {ν : Ω₂ → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) :
    maxAtom (pairLaw μ ν) = maxAtom μ * maxAtom ν := by
  have := law_nonempty hμ
  have := law_nonempty hν
  obtain ⟨y₁, h₁⟩ := exists_iSup_eq μ
  obtain ⟨y₂, h₂⟩ := exists_iSup_eq ν
  rw [maxAtom, maxAtom, maxAtom, h₁, h₂]
  apply iSup_eq_of_forall_le (y := (y₁, y₂))
  intro z
  exact mul_le_mul (h₁ ▸ le_iSup_fin μ z.1) (h₂ ▸ le_iSup_fin ν z.2) (hν.nonneg _)
    (hμ.nonneg _)

/-- Additivity of Rényi entropy on independent pairs. -/
theorem renyiEnt_pairLaw {μ : Ω₁ → ℝ} {ν : Ω₂ → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (pairLaw μ ν) = renyiEnt α μ + renyiEnt α ν := by
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiEnt_top, renyiEnt_top, renyiEnt_top, maxAtom_pairLaw hμ hν,
      logb_mul (maxAtom_pos hμ).ne' (maxAtom_pos hν).ne']
    ring
  · rw [renyiEnt_one, renyiEnt_one, renyiEnt_one, shannon_pairLaw hμ hν]
  all_goals
    rw [renyiEnt_ofReal (by linarith) (by linarith), renyiEnt_ofReal (by linarith) (by linarith),
      renyiEnt_ofReal (by linarith) (by linarith), entSum_pairLaw hμ.nonneg hν.nonneg,
      logb_mul (entSum_pos hμ a).ne' (entSum_pos hν a).ne']
    ring

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- The law of independent coordinates `z i ~ ν i`. -/
def piLaw (ν : ι → β → ℝ) : (ι → β) → ℝ := fun z => ∏ i, ν i (z i)

omit [DecidableEq ι] in
theorem piLaw_nonneg {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) (z : ι → β) : 0 ≤ piLaw ν z :=
  prod_nonneg fun i _ => (h i).nonneg _

/-- The marginal of one coordinate of an independent family. -/
theorem sum_piLaw_mul {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) (i : ι) (g : β → ℝ) :
    ∑ z : ι → β, piLaw ν z * g (z i) = ∑ b, ν i b * g b := by
  have e : ∀ z : ι → β, piLaw ν z * g (z i) =
      ∏ j, ν j (z j) * (if j = i then g (z j) else 1) := by
    intro z
    rw [prod_mul_distrib, piLaw, prod_ite_eq' univ i (fun j => g (z j))]
    simp
  simp only [e]
  rw [← Fintype.prod_sum (fun j b => ν j b * (if j = i then g b else 1))]
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, (h j).sum_eq_one]
  · simp

theorem piLaw_isLaw {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) : IsLaw (piLaw ν) where
  nonneg := piLaw_nonneg h
  sum_eq_one := by
    rw [show (∑ z, piLaw ν z) = ∏ i, ∑ b, ν i b from (Fintype.prod_sum _).symm]
    simp [(h _).sum_eq_one]

theorem entSum_piLaw {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) (a : ℝ) :
    entSum a (piLaw ν) = ∏ i, entSum a (ν i) := by
  rw [entSum]
  simp only [entSum]
  rw [Fintype.prod_sum (fun i b => ν i b ^ a)]
  refine sum_congr rfl fun z _ => ?_
  rw [piLaw, finsetProd_rpow _ _ (fun i _ => (h i).nonneg _)]

theorem shannon_piLaw {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) :
    shannon (piLaw ν) = ∑ i, shannon (ν i) := by
  have key : ∀ z : ι → β, piLaw ν z * logb 2 (piLaw ν z) =
      ∑ i, piLaw ν z * logb 2 (ν i (z i)) := by
    intro z
    rcases (piLaw_nonneg h z).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rw [← mul_sum]
    congr 1
    rw [piLaw, logb_prod]
    intro i _ hi
    rw [piLaw] at h0
    exact h0.ne' (prod_eq_zero (mem_univ i) hi)
  simp only [shannon, key]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_piLaw_mul h i (fun b => logb 2 (ν i b))]

theorem maxAtom_piLaw {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) :
    maxAtom (piLaw ν) = ∏ i, maxAtom (ν i) := by
  have hne : ∀ i, Nonempty β := fun i => law_nonempty (h i)
  have y : ∀ i, ∃ b, ⨆ c, ν i c = ν i b := fun i => by
    have := hne i
    exact exists_iSup_eq (ν i)
  choose y hy using y
  simp only [maxAtom, hy]
  apply iSup_eq_of_forall_le (y := y)
  intro z
  exact prod_le_prod₀ (fun i _ => (h i).nonneg _) fun i _ => hy i ▸ le_iSup_fin (ν i) (z i)

/-- Additivity of Rényi entropy on independent families. -/
theorem renyiEnt_piLaw {ν : ι → β → ℝ} (h : ∀ i, IsLaw (ν i)) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (piLaw ν) = ∑ i, renyiEnt α (ν i) := by
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · simp only [renyiEnt_top]
    rw [maxAtom_piLaw h, logb_prod _ _ fun i _ => (maxAtom_pos (h i)).ne', sum_neg_distrib]
  · simp only [renyiEnt_one]
    exact shannon_piLaw h
  all_goals
    simp only [renyiEnt_ofReal (show 0 < a by linarith) (show a ≠ 1 by linarith)]
    rw [entSum_piLaw h, logb_prod _ _ fun i _ => (entSum_pos (h i) a).ne', mul_sum]

end Products

/-! ## Merging atoms -/

section Push

variable {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']

/-- The image law of `μ` under `f`: the atoms of `μ` are merged along the fibres of `f`. -/
def pushLaw (f : Ω → Ω') (μ : Ω → ℝ) : Ω' → ℝ := fun y => ∑ s with f s = y, μ s

theorem sum_pushLaw_mul (f : Ω → Ω') (μ : Ω → ℝ) (g : Ω' → ℝ) :
    ∑ y, pushLaw f μ y * g y = ∑ s, μ s * g (f s) := by
  simp only [pushLaw, sum_mul]
  rw [← sum_fiberwise univ f (fun s => μ s * g (f s))]
  refine sum_congr rfl fun y _ => sum_congr rfl fun s hs => ?_
  rw [(mem_filter.1 hs).2]

omit [Fintype Ω'] in
theorem pushLaw_nonneg {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : Ω → Ω') (y : Ω') :
    0 ≤ pushLaw f μ y :=
  sum_nonneg fun s _ => hμ s

theorem pushLaw_isLaw {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → Ω') : IsLaw (pushLaw f μ) where
  nonneg := pushLaw_nonneg hμ.nonneg f
  sum_eq_one := by
    have := sum_pushLaw_mul f μ (fun _ => 1)
    simpa [hμ.sum_eq_one] using this

omit [Fintype Ω'] in
theorem le_pushLaw {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : Ω → Ω') (s : Ω) :
    μ s ≤ pushLaw f μ (f s) :=
  single_le_sum (f := μ) (fun t _ => hμ t) (mem_filter.2 ⟨mem_univ s, rfl⟩)

theorem entSum_pushLaw {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : Ω → Ω') {a : ℝ} (ha : a ≠ 0) :
    entSum a (pushLaw f μ) = ∑ s, μ s * pushLaw f μ (f s) ^ (a - 1) := by
  rw [entSum, ← sum_pushLaw_mul f μ (fun y => pushLaw f μ y ^ (a - 1))]
  exact sum_congr rfl fun y _ => rpow_eq_mul_rpow_sub_one (pushLaw_nonneg hμ f y) ha

theorem entSum_le_entSum_pushLaw {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : Ω → Ω') {a : ℝ}
    (ha : 1 ≤ a) : entSum a μ ≤ entSum a (pushLaw f μ) := by
  rw [entSum_pushLaw hμ f (by linarith), entSum]
  refine sum_le_sum fun s _ => ?_
  rw [rpow_eq_mul_rpow_sub_one (hμ s) (by linarith)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hμ s) (le_pushLaw hμ f s) (by linarith)) (hμ s)

theorem entSum_pushLaw_le {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : Ω → Ω') {a : ℝ}
    (ha0 : 0 < a) (ha : a ≤ 1) : entSum a (pushLaw f μ) ≤ entSum a μ := by
  rw [entSum_pushLaw hμ f ha0.ne', entSum]
  refine sum_le_sum fun s _ => ?_
  rw [rpow_eq_mul_rpow_sub_one (hμ s) ha0.ne']
  rcases (hμ s).eq_or_lt with h | h
  · rw [← h]; simp
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos h (le_pushLaw hμ f s) (by linarith))
    (hμ s)

/-- Merging atoms (taking a deterministic image) does not increase any Rényi entropy. -/
theorem renyiEnt_pushLaw_le {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → Ω') {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α (pushLaw f μ) ≤ renyiEnt α μ := by
  have hpush := pushLaw_isLaw hμ f
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiEnt_top, renyiEnt_top, neg_le_neg_iff]
    have := law_nonempty hμ
    exact logb_le_logb_of_le (by norm_num) (maxAtom_pos hμ)
      (ciSup_le fun s => (le_pushLaw hμ.nonneg f s).trans (le_maxAtom _ _))
  · rw [renyiEnt_one, renyiEnt_one, shannon, shannon, neg_le_neg_iff,
      sum_pushLaw_mul f μ (fun y => logb 2 (pushLaw f μ y))]
    refine sum_le_sum fun s _ => ?_
    rcases (hμ.nonneg s).eq_or_lt with h | h
    · rw [← h]; simp
    exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le (by norm_num) h (le_pushLaw hμ.nonneg f s)) h.le
  · rw [renyiEnt_ofReal ha0 ha1.ne, renyiEnt_ofReal ha0 ha1.ne]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
    exact logb_le_logb_of_le (by norm_num) (entSum_pos hpush a) (entSum_pushLaw_le hμ.nonneg f ha0 ha1.le)
  · rw [renyiEnt_ofReal (by linarith) ha1.ne', renyiEnt_ofReal (by linarith) ha1.ne']
    refine mul_le_mul_of_nonpos_left ?_ (inv_nonpos.2 (by linarith))
    exact logb_le_logb_of_le (by norm_num) (entSum_pos hμ a) (entSum_le_entSum_pushLaw hμ.nonneg f ha1.le)

end Push

/-! ## Nonnegativity of the divergence -/

/-- Bernoulli's inequality in the form `y + a (x - y) ≤ x^a y^(1-a)` for `a ≥ 1`. -/
theorem Predict.add_mul_sub_le_rpow_mul_rpow {a x y : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 < y) :
    y + a * (x - y) ≤ x ^ a * y ^ (1 - a) := by
  have e : x ^ a * y ^ (1 - a) = y * (1 + (x / y - 1)) ^ a := by
    rw [add_sub_cancel, div_rpow hx hy.le, rpow_sub hy, rpow_one]
    have : 0 < y ^ a := rpow_pos_of_pos hy a
    field_simp
  rw [e]
  have hb := one_add_mul_self_le_rpow_one_add (s := x / y - 1)
    (by have := div_nonneg hx hy.le; linarith) ha
  have : y + a * (x - y) = y * (1 + a * (x / y - 1)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hb hy.le

/-- Bernoulli's inequality in the form `x^a y^(1-a) ≤ y + a (x - y)` for `0 < a < 1`. -/
theorem Predict.rpow_mul_rpow_le_add_mul_sub {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : x ^ a * y ^ (1 - a) ≤ y + a * (x - y) := by
  rcases hy.eq_or_lt with h | hy
  · rw [← h, zero_rpow (by linarith), mul_zero]
    nlinarith
  have e : x ^ a * y ^ (1 - a) = y * (1 + (x / y - 1)) ^ a := by
    rw [add_sub_cancel, div_rpow hx hy.le, rpow_sub hy, rpow_one]
    have : 0 < y ^ a := rpow_pos_of_pos hy a
    field_simp
  rw [e]
  have hb := rpow_one_add_le_one_add_mul_self (s := x / y - 1)
    (by have := div_nonneg hx hy.le; linarith) ha0.le ha1.le
  have : y + a * (x - y) = y * (1 + a * (x / y - 1)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hb hy.le

/-- Below order one the power sum of two laws is at most one. -/
theorem powSum_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {μ ν : Ω → ℝ} (hμ : IsLaw μ)
    (hν : IsLaw ν) : powSum a μ ν ≤ 1 := by
  calc powSum a μ ν ≤ ∑ y, (ν y + a * (μ y - ν y)) :=
        sum_le_sum fun y _ =>
          Predict.rpow_mul_rpow_le_add_mul_sub ha0 ha1 (hμ.nonneg y) (hν.nonneg y)
    _ = 1 := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one]; ring

/-- Above order one the power sum of two laws is at least one, if `ν > 0` on the atoms of
`μ`. -/
theorem one_le_powSum {a : ℝ} (ha : 1 < a) {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) : 1 ≤ powSum a μ ν := by
  calc (1 : ℝ) = ∑ y, (ν y + a * (μ y - ν y)) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one]; ring
    _ ≤ powSum a μ ν := by
        refine sum_le_sum fun y _ => ?_
        rcases (hν.nonneg y).eq_or_lt with h | h
        · have hμy : μ y = 0 := by
            by_contra hne
            exact (hsupp y ((hμ.nonneg y).lt_of_ne' hne)).ne' h.symm
          rw [hμy, ← h, zero_rpow (by linarith)]
          simp
        · exact Predict.add_mul_sub_le_rpow_mul_rpow ha.le (hμ.nonneg y) h

/-- Gibbs' inequality, with `ν` allowed to vanish off the support of `μ`. -/
theorem kl_nonneg {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) : 0 ≤ ∑ y, μ y * logb 2 (μ y / ν y) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ y, (μ y - ν y) / Real.log 2 ≤ μ y * logb 2 (μ y / ν y) := by
    intro y
    rcases (hμ.nonneg y).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_sub, neg_div]
      exact neg_nonpos.2 (div_nonneg (hν.nonneg y) hl.le)
    have hνy := hsupp y h
    rw [logb, mul_div_assoc', div_le_div_iff_of_pos_right hl]
    have := one_sub_inv_le_log_of_pos (div_pos h hνy)
    rw [inv_div] at this
    have e : μ y - ν y = μ y * (1 - ν y / μ y) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this h.le
  have := sum_le_sum fun y (_ : y ∈ univ) => key y
  rw [← sum_div, sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self, zero_div] at this
  exact this

/-- Some atom of `μ` has `μ ≥ ν`. -/
theorem Predict.exists_ge {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) :
    ∃ y, 0 < μ y ∧ ν y ≤ μ y := by
  by_contra h
  push Not at h
  obtain ⟨y₀, hy₀⟩ := law_exists_pos hμ
  have hlt : ∑ y, μ y < ∑ y, ν y := by
    refine sum_lt_sum (fun y _ => ?_) ⟨y₀, mem_univ _, h y₀ hy₀⟩
    rcases (hμ.nonneg y).eq_or_lt with h' | h'
    · rw [← h']; exact hν.nonneg y
    · exact (h y h').le
  rw [hμ.sum_eq_one, hν.sum_eq_one] at hlt
  exact lt_irrefl _ hlt

/-- Nonnegativity of the Rényi divergence of two laws, at every order `0 < α ≤ ∞`. -/
theorem renyiDivReal_nonneg {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) {α : ℝ≥0∞} (hα : α ≠ 0) : 0 ≤ renyiDivReal α μ ν := by
  rcases order_cases hα with rfl | rfl | ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha1, rfl⟩
  · rw [renyiDivReal_top]
    obtain ⟨y, hy, hle⟩ := Predict.exists_ge hμ hν
    apply logb_nonneg (by norm_num)
    exact ((one_le_div (hsupp y hy)).2 hle).trans (le_iSup_fin (fun z => μ z / ν z) y)
  · rw [renyiDivReal_one]; exact kl_nonneg hμ hν hsupp
  · rw [renyiDivReal_ofReal ha0 ha1.ne]
    refine mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (by linarith)) ?_
    exact logb_nonpos (by norm_num) (sum_nonneg fun y _ =>
      mul_nonneg (rpow_nonneg (hμ.nonneg y) a) (rpow_nonneg (hν.nonneg y) _))
      (powSum_le_one ha0 ha1 hμ hν)
  · rw [renyiDivReal_ofReal (by linarith) ha1.ne']
    exact mul_nonneg (inv_nonneg.2 (by linarith))
      (logb_nonneg (by norm_num) (one_le_powSum ha1 hμ hν hsupp))

theorem powSum_pos {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : ∀ y, 0 ≤ ν y)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) (a : ℝ) : 0 < powSum a μ ν := by
  obtain ⟨y, hy⟩ := law_exists_pos hμ
  exact sum_pos' (fun z _ => mul_nonneg (rpow_nonneg (hμ.nonneg z) a) (rpow_nonneg (hν z) _))
    ⟨y, mem_univ y, mul_pos (rpow_pos_of_pos hy a) (rpow_pos_of_pos (hsupp y hy) _)⟩

/-- When `ν > 0` on the atoms of `μ` the divergence is finite and given by the real formula. -/
theorem renyiDiv_eq_ofReal {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : ∀ y, 0 ≤ ν y)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) (α : ℝ≥0∞) :
    renyiDiv α μ ν = ENNReal.ofReal (renyiDivReal α μ ν) := by
  unfold renyiDiv
  split_ifs with h
  · exfalso
    rcases h with ⟨-, y, hy, hν0⟩ | ⟨-, h⟩
    · exact (hsupp y hy).not_ge hν0
    · exact (powSum_pos hμ hν hsupp _).not_ge h
  · rfl

theorem toReal_renyiDiv {μ ν : Ω → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (hsupp : ∀ y, 0 < μ y → 0 < ν y) {α : ℝ≥0∞} (hα : α ≠ 0) :
    (renyiDiv α μ ν).toReal = renyiDivReal α μ ν := by
  rw [renyiDiv_eq_ofReal hμ hν.nonneg hsupp, ENNReal.toReal_ofReal
    (renyiDivReal_nonneg hμ hν hsupp hα)]

/-- `H_α(μ) ≤ log |Ω|`. -/
theorem renyiEnt_le_logb_card {μ : Ω → ℝ} (hμ : IsLaw μ) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiEnt α μ ≤ logb 2 (Fintype.card Ω) := by
  have := law_nonempty hμ
  have h := renyiDivReal_nonneg hμ unifLaw_isLaw (fun y _ => unifLaw_pos y) hα
  rw [renyiDivReal_unif hμ hα] at h
  linarith

/-- The divergence from the uniform law: `D_α(μ ‖ uniform) = log |Ω| - H_α(μ)`. -/
theorem renyiDiv_unifLaw {μ : Ω → ℝ} (hμ : IsLaw μ) {α : ℝ≥0∞} (hα : α ≠ 0) :
    renyiDiv α μ (unifLaw Ω) = ENNReal.ofReal (logb 2 (Fintype.card Ω) - renyiEnt α μ) := by
  have := law_nonempty hμ
  rw [renyiDiv_eq_ofReal hμ unifLaw_isLaw.nonneg (fun y _ => unifLaw_pos y),
    renyiDivReal_unif hμ hα]

/-! ## A rate-`p` bit and `C_α` -/

theorem Predict.sum_zmod_two (g : ZMod 2 → ℝ) : ∑ b, g b = g 0 + g 1 := Fin.sum_univ_two g

theorem bitLaw_isLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsLaw (bitLaw p) where
  nonneg b := by unfold bitLaw; split_ifs <;> linarith
  sum_eq_one := by rw [Predict.sum_zmod_two]; simp [bitLaw]

theorem maxAtom_bitLaw {p : ℝ} (hp : p ≤ 1 / 2) : maxAtom (bitLaw p) = 1 - p := by
  have h0 : bitLaw p 0 = 1 - p := by simp [bitLaw]
  rw [maxAtom, iSup_eq_of_forall_le (y := 0), h0]
  intro b
  rw [h0]
  simp only [bitLaw]
  split_ifs <;> linarith

/-- `H_∞(p) = -log (1 - p)` for `p ≤ 1/2`. -/
theorem renyiEnt_top_bitLaw {p : ℝ} (hp : p ≤ 1 / 2) :
    renyiEnt ⊤ (bitLaw p) = -logb 2 (1 - p) := by
  rw [renyiEnt_top, maxAtom_bitLaw hp]

/-- `C_∞ = log (2 (1 - p))` (Theorem 1). -/
theorem capAlpha_top {p : ℝ} (hp : p ≤ 1 / 2) : capAlpha ⊤ p = logb 2 (2 * (1 - p)) := by
  rw [capAlpha, renyiEnt_top_bitLaw hp, logb_mul (by norm_num) (by linarith),
    logb_self_eq_one (by norm_num)]
  ring

/-- `H_1(p)` is the binary entropy. -/
theorem renyiEnt_one_bitLaw (p : ℝ) :
    renyiEnt 1 (bitLaw p) = -(p * logb 2 p) - (1 - p) * logb 2 (1 - p) := by
  rw [renyiEnt_one, shannon, Predict.sum_zmod_two]
  simp [bitLaw]
  ring

/-- `C_1 = 1 - H(p)` with the binary entropy. -/
theorem capAlpha_one (p : ℝ) :
    capAlpha 1 p = 1 + p * logb 2 p + (1 - p) * logb 2 (1 - p) := by
  rw [capAlpha, renyiEnt_one_bitLaw]; ring

/-- `H_a(p) = (1-a)⁻¹ log (p^a + (1-p)^a)` for `a ≠ 1`. -/
theorem renyiEnt_ofReal_bitLaw {a : ℝ} (ha : 0 < a) (h1 : a ≠ 1) (p : ℝ) :
    renyiEnt (ENNReal.ofReal a) (bitLaw p) = (1 - a)⁻¹ * logb 2 ((1 - p) ^ a + p ^ a) := by
  rw [renyiEnt_ofReal ha h1, entSum, Predict.sum_zmod_two]
  simp [bitLaw]

theorem capAlpha_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : ℝ≥0∞} (hα : α ≠ 0) :
    0 ≤ capAlpha α p := by
  have h := renyiEnt_le_logb_card (bitLaw_isLaw hp0 hp1) hα
  rw [ZMod.card, Nat.cast_ofNat, logb_self_eq_one (by norm_num)] at h
  rw [capAlpha]; linarith

end Irrev.Cap
