import IrrevCapUpperModel
import IrrevBridgeLocalEntropy

/-! # The cost of a small departure from stationarity: eq. (7)

Section "The cost of a small departure from stationarity" of "What does the graph decide? A
replacement theorem for hidden communication on graphs", on finite types. Laws `μ` (the actual
input law) and `π` (the stationary law, `π > 0`; written `ρ` below since `π` is reserved by
`Real`) on `X`, a stochastic kernel `P` from `X` to `Y`, the joint laws `ν = μ P` and `J = π P`
(`jointOf`), relative entropy `klDiv` in bits.

## Main results
* `klDiv_jointOf`: `D(ν ‖ J) = D(μ ‖ π)` (the same kernel acts on both inputs).
* `binary_le`: the binary bound `d(a ‖ b) ≥ a log (1/b) - log 2` (natural logarithms).
* `jointOf_event_le`: **eq. (7)**: for every event `A` with `0 < J(A) < 1`,
  `ν(A) ≤ (D(μ ‖ π) + 1) / log₂ (1 / J(A))` (binary data processing through the log-sum
  inequality, then the binary bound).
* `jointOf_event_le_of_le_rpow`: if `J(A) ≤ 2^{-s}`, `s > 0`, then `ν(A) ≤ (D(μ ‖ π) + 1) / s`.
* `tendsto_jointOf_event`: **the corollary**: along a sequence with `n → ∞`, `D(μ ‖ π) = o(n)` and
  `J(A) ≤ 2^{-c n}` for a fixed `c > 0`, `ν(A) → 0`.
-/

noncomputable section

namespace Irrev.Repl.Trans

open Finset Real Filter Topology Irrev

section Departure

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The joint law of one transition `(X, Y)` from the input law `μ`: `(x, y) ↦ μ x P x y`. -/
def jointOf (μ : X → ℝ) (P : X → Y → ℝ) (z : X × Y) : ℝ := μ z.1 * P z.1 z.2

/-- **`D(μ P ‖ π P) = D(μ ‖ π)`**: both joint laws use the same kernel. -/
theorem klDiv_jointOf (μ ρ : X → ℝ) (P : X → Y → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    klDiv (jointOf μ P) (jointOf ρ P) = klDiv μ ρ := by
  unfold klDiv jointOf
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ y, μ x * P x y * logb 2 (μ x * P x y / (ρ x * P x y)) =
      μ x * logb 2 (μ x / ρ x) * P x y := by
    intro y
    rcases eq_or_ne (P x y) 0 with h | h
    · simp [h]
    · rw [mul_div_mul_right _ _ h]
      ring
  simp only [h]
  rw [← mul_sum, hP1, mul_one]

/-- **The binary bound**: `a log (1/b) - log 2 ≤ d(a ‖ b)` for `0 ≤ a ≤ 1` and `0 < b < 1`, where
`d(a ‖ b) = -a log (b/a) - (1-a) log ((1-b)/(1-a))` (natural logarithms, Lean's conventions at
`a ∈ {0, 1}`). -/
theorem binary_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    a * log (1 / b) - log 2 ≤ -(a * log (b / a)) - (1 - a) * log ((1 - b) / (1 - a)) := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hlb : log (1 - b) < 0 := log_neg (by linarith) (by linarith)
  rcases ha0.eq_or_lt with rfl | ha0'
  · simp only [zero_mul, zero_sub, neg_zero, sub_zero, div_one, one_mul]
    linarith
  rcases ha1.eq_or_lt with rfl | ha1'
  · simp only [one_mul, div_one, sub_self, zero_mul, sub_zero, one_div, log_inv]
    linarith
  have h1a : 0 < 1 - a := by linarith
  rw [log_div hb0.ne' ha0'.ne', log_div (by linarith : (1 : ℝ) - b ≠ 0) h1a.ne', one_div,
    log_inv]
  have hH := binEntropy_le_log_two (p := a)
  rw [binEntropy, log_inv, log_inv] at hH
  have h3 : (1 - a) * log (1 - b) < 0 := mul_neg_of_pos_of_neg h1a hlb
  nlinarith

variable {μ ρ : X → ℝ} {P : X → Y → ℝ}

omit [Fintype X] [Fintype Y] in
theorem jointOf_nonneg (hμ0 : ∀ x, 0 ≤ μ x) (hP0 : ∀ x y, 0 ≤ P x y) (z : X × Y) :
    0 ≤ jointOf μ P z := mul_nonneg (hμ0 _) (hP0 _ _)

theorem sum_jointOf (hμ1 : ∑ x, μ x = 1) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∑ z, jointOf μ P z = 1 := by
  unfold jointOf
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, hP1, mul_one, hμ1]

omit [Fintype X] [Fintype Y] in
theorem jointOf_pos_of_pos (hρ : ∀ x, 0 < ρ x) (hP0 : ∀ x y, 0 ≤ P x y)
    {z : X × Y} (h : 0 < jointOf μ P z) : 0 < jointOf ρ P z := by
  unfold jointOf at h ⊢
  refine mul_pos (hρ _) (lt_of_le_of_ne (hP0 _ _) fun h0 => ?_)
  rw [← h0, mul_zero] at h
  exact lt_irrefl _ h

/-- `D(ν ‖ J)` in natural units: `log 2 · D(ν ‖ J) = -∑ ν log (J / ν)`. -/
theorem log_two_mul_klDiv (ν J : X × Y → ℝ) :
    log 2 * klDiv ν J = -∑ z, ν z * log (J z / ν z) := by
  unfold klDiv
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [show log (J z / ν z) = -log (ν z / J z) by rw [← log_inv, inv_div], logb]
  field_simp

/-- **Binary data processing** (log-sum inequality on `A` and on its complement):
`∑ ν log (J/ν) ≤ ν(A) log (J(A)/ν(A)) + (1 - ν(A)) log ((1 - J(A))/(1 - ν(A)))`. -/
theorem sum_mul_log_le_binary (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hρ : ∀ x, 0 < ρ x)
    (hρ1 : ∑ x, ρ x = 1) (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A : Finset (X × Y)) :
    ∑ z, jointOf μ P z * log (jointOf ρ P z / jointOf μ P z) ≤
      (∑ z ∈ A, jointOf μ P z) * log ((∑ z ∈ A, jointOf ρ P z) / ∑ z ∈ A, jointOf μ P z) +
        (1 - ∑ z ∈ A, jointOf μ P z) *
          log ((1 - ∑ z ∈ A, jointOf ρ P z) / (1 - ∑ z ∈ A, jointOf μ P z)) := by
  classical
  set ν := jointOf μ P
  set J := jointOf ρ P
  have hν0 : ∀ z, 0 ≤ ν z := jointOf_nonneg hμ0 hP0
  have hJ0 : ∀ z, 0 ≤ J z := jointOf_nonneg (fun x => (hρ x).le) hP0
  have habs : ∀ z, 0 < ν z → 0 < J z := fun z h => jointOf_pos_of_pos hρ hP0 h
  -- the event and its complement
  have hin := Bridge.Local.sum_mul_log_le (fun z => if z ∈ A then ν z else 0)
    (fun z => if z ∈ A then J z else 0) (fun z => by split_ifs <;> simp [hν0 z])
    (fun z => by split_ifs <;> simp [hJ0 z])
    (fun z h => by split_ifs at h ⊢ with hz <;> simp_all)
  have hout := Bridge.Local.sum_mul_log_le (fun z => if z ∈ A then 0 else ν z)
    (fun z => if z ∈ A then 0 else J z) (fun z => by split_ifs <;> simp [hν0 z])
    (fun z => by split_ifs <;> simp [hJ0 z])
    (fun z h => by split_ifs at h ⊢ with hz <;> simp_all)
  have hsplit : ∀ f : X × Y → ℝ, ∑ z, f z =
      ∑ z, (if z ∈ A then f z else 0) + ∑ z, (if z ∈ A then 0 else f z) := by
    intro f
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  have hA : ∀ f : X × Y → ℝ, ∑ z, (if z ∈ A then f z else 0) = ∑ z ∈ A, f z := fun f => by
    rw [sum_ite_mem, univ_inter]
  have hC : ∀ f : X × Y → ℝ, ∑ z, f z = 1 →
      ∑ z, (if z ∈ A then 0 else f z) = 1 - ∑ z ∈ A, f z := by
    intro f hf
    have := hsplit f
    rw [hf, hA] at this
    linarith
  rw [hA, hA] at hin
  rw [hC ν (sum_jointOf hμ1 hP1), hC J (sum_jointOf hρ1 hP1)] at hout
  rw [hsplit fun z => ν z * log (J z / ν z)]
  have e1 : ∑ z, (if z ∈ A then ν z * log (J z / ν z) else 0) =
      ∑ z, (if z ∈ A then ν z else 0) * log ((if z ∈ A then J z else 0) /
        (if z ∈ A then ν z else 0)) :=
    sum_congr rfl fun z _ => by split_ifs <;> simp
  have e2 : ∑ z, (if z ∈ A then 0 else ν z * log (J z / ν z)) =
      ∑ z, (if z ∈ A then 0 else ν z) * log ((if z ∈ A then 0 else J z) /
        (if z ∈ A then 0 else ν z)) :=
    sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [e1, e2]
  exact add_le_add hin hout

/-- **Gibbs' inequality** for the input laws: `D(μ ‖ π) ≥ 0`. -/
theorem klDiv_nonneg_of_pos (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hρ : ∀ x, 0 < ρ x)
    (hρ1 : ∑ x, ρ x = 1) : 0 ≤ klDiv μ ρ := by
  have h := Bridge.Local.sum_mul_log_le μ ρ hμ0 (fun x => (hρ x).le) (fun x _ => hρ x)
  rw [hμ1, hρ1, div_one, log_one, mul_zero] at h
  have e : log 2 * klDiv μ ρ = -∑ x, μ x * log (ρ x / μ x) := by
    unfold klDiv
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [show log (ρ x / μ x) = -log (μ x / ρ x) by rw [← log_inv, inv_div], logb]
    field_simp
  have hl2 : 0 < log 2 := log_pos one_lt_two
  nlinarith

/-- **Eq. (7)**: for every event `A` with `0 < J(A) < 1`,
`ν(A) ≤ (D(μ ‖ π) + 1) / log₂ (1 / J(A))`, where `ν = μ P` and `J = π P`. -/
theorem jointOf_event_le (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hρ : ∀ x, 0 < ρ x)
    (hρ1 : ∑ x, ρ x = 1) (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (A : Finset (X × Y)) (hA0 : 0 < ∑ z ∈ A, jointOf ρ P z) (hA1 : ∑ z ∈ A, jointOf ρ P z < 1) :
    ∑ z ∈ A, jointOf μ P z ≤ (klDiv μ ρ + 1) / logb 2 (1 / ∑ z ∈ A, jointOf ρ P z) := by
  set a := ∑ z ∈ A, jointOf μ P z
  set b := ∑ z ∈ A, jointOf ρ P z
  have ha0 : 0 ≤ a := sum_nonneg fun z _ => jointOf_nonneg hμ0 hP0 z
  have ha1 : a ≤ 1 := by
    rw [← sum_jointOf hμ1 hP1 (P := P)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun z _ _ => jointOf_nonneg hμ0 hP0 z
  have hbdp := sum_mul_log_le_binary hμ0 hμ1 hρ hρ1 hP0 hP1 A
  have hbin := binary_le ha0 ha1 hA0 hA1
  have hD := log_two_mul_klDiv (jointOf μ P) (jointOf ρ P)
  rw [klDiv_jointOf μ ρ P hP1] at hD
  have hl2 : 0 < log 2 := log_pos one_lt_two
  -- `a log₂ (1/b) - 1 ≤ D(μ ‖ π)`
  have hkey : a * logb 2 (1 / b) ≤ klDiv μ ρ + 1 := by
    have h1 : a * log (1 / b) ≤ log 2 * (klDiv μ ρ + 1) := by linarith
    rw [logb, ← mul_div_assoc, div_le_iff₀ hl2]
    linarith
  have hL : 0 < logb 2 (1 / b) := logb_pos one_lt_two (by rw [lt_div_iff₀ hA0]; linarith)
  rw [le_div_iff₀ hL]
  exact hkey

/-- **Eq. (7) at an exponentially small event**: if `J(A) ≤ 2^{-s}` with `s > 0`, then
`ν(A) ≤ (D(μ ‖ π) + 1) / s`. -/
theorem jointOf_event_le_of_le_rpow (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hρ : ∀ x, 0 < ρ x) (hρ1 : ∑ x, ρ x = 1) (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (A : Finset (X × Y)) {s : ℝ} (hs : 0 < s)
    (hA : ∑ z ∈ A, jointOf ρ P z ≤ (2 : ℝ) ^ (-s)) :
    ∑ z ∈ A, jointOf μ P z ≤ (klDiv μ ρ + 1) / s := by
  have hD0 := klDiv_nonneg_of_pos hμ0 hμ1 hρ hρ1
  have hb0 : 0 ≤ ∑ z ∈ A, jointOf ρ P z :=
    sum_nonneg fun z _ => jointOf_nonneg (fun x => (hρ x).le) hP0 z
  rcases hb0.eq_or_lt with h0 | h0
  · -- `J(A) = 0` forces `ν(A) = 0`
    have hz : ∀ z ∈ A, jointOf μ P z = 0 := by
      intro z hz
      by_contra hne
      have hpos := jointOf_pos_of_pos hρ hP0
        (lt_of_le_of_ne (jointOf_nonneg hμ0 hP0 z) (Ne.symm hne))
      have : jointOf ρ P z ≤ ∑ z ∈ A, jointOf ρ P z :=
        single_le_sum (fun z _ => jointOf_nonneg (fun x => (hρ x).le) hP0 z) hz
      linarith
    rw [sum_eq_zero hz]
    positivity
  have h2s : (2 : ℝ) ^ (-s) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 := jointOf_event_le hμ0 hμ1 hρ hρ1 hP0 hP1 A h0 (hA.trans_lt h2s)
  refine h1.trans (div_le_div_of_nonneg_left (by linarith) hs ?_)
  rw [le_logb_iff_rpow_le one_lt_two (by positivity), le_div_iff₀ h0]
  calc (2 : ℝ) ^ s * ∑ z ∈ A, jointOf ρ P z ≤ 2 ^ s * 2 ^ (-s) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 1 := by rw [← rpow_add two_pos, add_neg_cancel, rpow_zero]

end Departure

/-! ## The corollary: sublinear divergence -/

section Sequence

variable {X Y : ℕ → Type*} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]

/-- **Corollary of eq. (7)**: along a sequence of sizes `n → ∞`, if `D(μ ‖ π) = o(n)` and
`J(A) ≤ 2^{-c n}` for a fixed `c > 0`, then `ν(A) → 0`. -/
theorem tendsto_jointOf_event (μ ρ : ∀ j, X j → ℝ) (P : ∀ j, X j → Y j → ℝ)
    (A : ∀ j, Finset (X j × Y j)) (n : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) (hρ : ∀ j x, 0 < ρ j x)
    (hρ1 : ∀ j, ∑ x, ρ j x = 1) (hP0 : ∀ j x y, 0 ≤ P j x y) (hP1 : ∀ j x, ∑ y, P j x y = 1)
    (hn : Tendsto n atTop atTop) (hD : Tendsto (fun j => klDiv (μ j) (ρ j) / n j) atTop (𝓝 0))
    (hA : ∀ j, ∑ z ∈ A j, jointOf (ρ j) (P j) z ≤ (2 : ℝ) ^ (-(c * n j))) :
    Tendsto (fun j => ∑ z ∈ A j, jointOf (μ j) (P j) z) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j => (klDiv (μ j) (ρ j) / n j + (n j)⁻¹) / c) atTop (𝓝 0) := by
    have := (hD.add (tendsto_inv_atTop_zero.comp hn)).div_const c
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun j =>
    sum_nonneg fun z _ => jointOf_nonneg (hμ0 j) (hP0 j) z) ?_ hlim
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  have h := jointOf_event_le_of_le_rpow (hμ0 j) (hμ1 j) (hρ j) (hρ1 j) (hP0 j) (hP1 j) (A j)
    (mul_pos hc hj) (hA j)
  refine h.trans (le_of_eq ?_)
  field_simp

end Sequence

end Irrev.Repl.Trans
