import IrrevCapSatNoise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The reverse residual and the distance to the source subspace

Paper `capacity.tex`, section "Approaching both limits with one process", paragraph "The reverse
residual is uniform", the estimate between (14) and (15):

> For a uniform word `V₀` let `D_W` be its Hamming distance to `W`. Every term of the mixture
> `q(V₀)` is bounded by `(1-p)^m 2^{-ℓ D_W}`. Moreover `E D_W ≥ m/2 - √(m d ln 2 / 2)`.
> Indeed for fixed `w`, Hoeffding's exponential moment bound gives
> `E exp(t(m/2 - d_H(V₀, w))) ≤ exp(m t²/8)` for `t > 0`. Bound the maximum exponential by the
> sum over `2^d` choices and minimize `d ln 2 / t + m t / 8`, using a limit for `d = 0`.

* `distW W v` is the Hamming distance of `v` to `W`, `expDistW W = E_λ D_W`.
* `sum_unif_exp_dist`: `E exp(t(m/2 - d_H(V₀, w))) = cosh(t/2)^m ≤ exp(m t²/8)` (every real `t`).
* `mul_sub_expDistW_le`: `t (m/2 - E D_W) ≤ d ln 2 + m t² / 8` for every real `t`
  (Jensen for `exp`, the maximum bounded by the sum over the `2^d` words of `W`).
* `expDistW_ge`: `E D_W ≥ m/2 - √(m d ln 2 / 2)`; the optimization is done directly
  (`t = 4 (m/2 - E D_W)/m`), which covers `d = 0` without a limit.
* `logb_wNoise_le`: `log₂ q(v) ≤ m log₂(1-p) - ℓ D_W(v)` (`0 < p ≤ 1/2`).
* `kl_unif_wNoise_ge`: `D(λ ‖ q) ≥ m D(u ‖ b_p) - ℓ √(m d ln 2 / 2)`.

Here `ln = Real.log` and `ℓ = ell p = log₂((1-p)/p)`.
-/

namespace Irrev
namespace Cap
namespace Saturate

open Finset Real Irrev.Cyclic

variable {m : ℕ}

/-! ### Hoeffding's exponential moment for one target word -/

lemma hammingNorm_eq_sum (u : Word m) :
    (hammingNorm u : ℝ) = ∑ i, (if u i = 0 then (0 : ℝ) else 1) := by
  have : ∀ i, (if u i = 0 then (0 : ℝ) else 1) = if u i ≠ 0 then 1 else 0 := by
    intro i; by_cases h : u i = 0 <;> simp [h]
  simp only [this, Finset.sum_boole, hammingNorm]

/-- `E exp(t(m/2 - |V₀|)) = cosh(t/2)^m` for a uniform word `V₀`. -/
lemma sum_unif_exp_hammingNorm (t : ℝ) :
    ∑ u : Word m, unif (Word m) u * exp (t * (m / 2 - hammingNorm u)) = cosh (t / 2) ^ m := by
  have hprod : ∀ u : Word m, exp (t * (m / 2 - hammingNorm u)) =
      ∏ i, exp (t * (1 / 2 - if u i = 0 then 0 else 1)) := by
    intro u
    rw [← exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hammingNorm_eq_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hprod]
  have h := sum_prodLaw_mul_prod (ι := Fin m) (unif (ZMod 2))
    (fun a => exp (t * (1 / 2 - if a = 0 then 0 else 1)))
  rw [unif_word_eq_prodLaw, h, Fintype.card_fin, sum_zmod_two]
  simp only [unif_zmod_two, ite_true, show (1 : ZMod 2) ≠ 0 from by decide,
    ite_false]
  congr 1
  rw [cosh_eq]
  ring_nf

/-- **Hoeffding's exponential moment bound** for one target word `w`:
`E exp(t(m/2 - d_H(V₀, w))) = cosh(t/2)^m`. -/
lemma sum_unif_exp_dist (w : Word m) (t : ℝ) :
    ∑ v : Word m, unif (Word m) v * exp (t * (m / 2 - hammingDist v w)) = cosh (t / 2) ^ m := by
  rw [← sum_unif_exp_hammingNorm t]
  rw [← Equiv.sum_comp (Equiv.addRight w)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addRight, hammingDist_eq_norm_sub, add_sub_cancel_right]
  simp [unif]

/-- `cosh(t/2)^m ≤ exp(m t²/8)`. -/
lemma cosh_half_pow_le (t : ℝ) : cosh (t / 2) ^ m ≤ exp (m * t ^ 2 / 8) := by
  calc cosh (t / 2) ^ m ≤ exp ((t / 2) ^ 2 / 2) ^ m :=
        pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq (t / 2)) m
    _ = exp (m * t ^ 2 / 8) := by
        rw [← exp_nat_mul]
        ring_nf

/-! ### Distance to the subspace -/

section Dist
variable (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]

/-- The Hamming distance `D_W(v)` of `v` to the subspace `W`. -/
noncomputable def distW (v : Word m) : ℕ :=
  (univ : Finset W).inf' univ_nonempty (fun w => hammingDist v (w : Word m))

/-- `E_λ D_W`, the expected distance of a uniform word to `W`. -/
noncomputable def expDistW : ℝ := ∑ v : Word m, unif (Word m) v * distW W v

lemma distW_le (v : Word m) (w : W) : distW W v ≤ hammingDist v (w : Word m) :=
  Finset.inf'_le _ (mem_univ w)

lemma exists_distW_eq (v : Word m) : ∃ w : W, distW W v = hammingDist v (w : Word m) := by
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := W))
    (fun w : W => hammingDist v (w : Word m))
  exact ⟨w, hw⟩

lemma expDistW_nonneg : 0 ≤ expDistW W :=
  Finset.sum_nonneg fun v _ => mul_nonneg (unif_pos v).le (Nat.cast_nonneg _)

/-- The maximum exponential is at most the sum over the words of `W`. -/
lemma exp_distW_le_sum (v : Word m) (t : ℝ) :
    exp (t * (m / 2 - distW W v)) ≤ ∑ w : W, exp (t * (m / 2 - hammingDist v (w : Word m))) := by
  obtain ⟨w, hw⟩ := exists_distW_eq W v
  rw [hw]
  exact Finset.single_le_sum (f := fun w : W => exp (t * (m / 2 - hammingDist v (w : Word m))))
    (fun _ _ => (exp_pos _).le) (mem_univ w)

lemma sum_unif_exp_distW_le (t : ℝ) :
    ∑ v : Word m, unif (Word m) v * exp (t * (m / 2 - distW W v)) ≤
      Fintype.card W * exp (m * t ^ 2 / 8) := by
  calc ∑ v : Word m, unif (Word m) v * exp (t * (m / 2 - distW W v))
      ≤ ∑ v : Word m, unif (Word m) v *
          ∑ w : W, exp (t * (m / 2 - hammingDist v (w : Word m))) :=
        Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (exp_distW_le_sum W v t) (unif_pos v).le
    _ = ∑ w : W, ∑ v : Word m, unif (Word m) v * exp (t * (m / 2 - hammingDist v (w : Word m))) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ _w : W, cosh (t / 2) ^ m := by
        simp only [sum_unif_exp_dist]
    _ ≤ ∑ _w : W, exp (m * t ^ 2 / 8) :=
        Finset.sum_le_sum fun _ _ => cosh_half_pow_le t
    _ = Fintype.card W * exp (m * t ^ 2 / 8) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For every real `t`: `t (m/2 - E D_W) ≤ d ln 2 + m t²/8`, `d = dim W`. -/
lemma mul_sub_expDistW_le (t : ℝ) :
    t * (m / 2 - expDistW W) ≤ Module.finrank (ZMod 2) W * log 2 + m * t ^ 2 / 8 := by
  have hjensen := convexOn_exp.map_sum_le (t := (univ : Finset (Word m)))
    (w := unif (Word m)) (p := fun v => t * (m / 2 - distW W v))
    (fun v _ => (unif_pos v).le) isLaw_unif.2 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hmean : ∑ v : Word m, unif (Word m) v * (t * (m / 2 - distW W v)) =
      t * (m / 2 - expDistW W) := by
    simp only [expDistW, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, isLaw_unif.2]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun v _ => ?_
      ring
  rw [hmean] at hjensen
  have hcard : (Fintype.card W : ℝ) = exp (Module.finrank (ZMod 2) W * log 2) := by
    rw [card_subspace_eq, ← log_pow, exp_log (by positivity)]
  have h := hjensen.trans (sum_unif_exp_distW_le W t)
  rw [hcard, ← exp_add] at h
  exact exp_le_exp.1 h

/-- **Expected distance to the source subspace** (between (14) and (15)):
`E D_W ≥ m/2 - √(m d ln 2 / 2)` with `d = dim W`. -/
theorem expDistW_ge :
    (m : ℝ) / 2 - √(m * Module.finrank (ZMod 2) W * log 2 / 2) ≤ expDistW W := by
  set X : ℝ := m / 2 - expDistW W with hX
  set d : ℝ := (Module.finrank (ZMod 2) W : ℝ)
  suffices X ≤ √(m * d * log 2 / 2) by linarith
  by_cases hX0 : X ≤ 0
  · exact hX0.trans (sqrt_nonneg _)
  push Not at hX0
  have hm : (0 : ℝ) < m := by linarith [expDistW_nonneg W]
  have h := mul_sub_expDistW_le W (4 * X / m)
  rw [← hX] at h
  have e1 : 4 * X / m * X = 4 * X ^ 2 / m := by ring
  have e2 : (m : ℝ) * (4 * X / m) ^ 2 / 8 = 2 * X ^ 2 / m := by field_simp; ring
  rw [e1, e2] at h
  have h2 : 2 * X ^ 2 / m ≤ d * log 2 := by
    have : 4 * X ^ 2 / m - 2 * X ^ 2 / m = 2 * X ^ 2 / m := by ring
    linarith
  rw [div_le_iff₀ hm] at h2
  have hd : 0 ≤ d := Nat.cast_nonneg _
  exact le_sqrt_of_sq_le (by nlinarith [log_pos one_lt_two])

end Dist

/-! ### The reverse cross term -/

section Cross
variable (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]

/-- `log₂ Pr[e] = m log₂(1-p) - ℓ |e|` for the flips. -/
lemma logb_flipLaw_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (e : Word m) :
    logb 2 (flipLaw m p e) = m * logb 2 (1 - p) - ell p * hammingNorm e := by
  rw [logb_flipLaw h0 h1, ell_eq h0 h1]
  ring

/-- **Every term of the mixture is bounded by `(1-p)^m 2^{-ℓ D_W}`**, hence
`log₂ q(v) ≤ m log₂(1-p) - ℓ D_W(v)` (`0 < p ≤ 1/2`). -/
lemma logb_wNoise_le {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) (v : Word m) :
    logb 2 (wNoise W p v) ≤ m * logb 2 (1 - p) - ell p * distW W v := by
  have h1 : p < 1 := by linarith
  set L : ℝ := m * logb 2 (1 - p) - ell p * distW W v
  have hterm : ∀ w : W, flipLaw m p (v - w) ≤ (2 : ℝ) ^ L := by
    intro w
    have hlog : logb 2 (flipLaw m p (v - w)) ≤ L := by
      rw [logb_flipLaw_eq h0 h1, ← hammingDist_eq_norm_sub]
      have := distW_le W v w
      have : (distW W v : ℝ) ≤ hammingDist v (w : Word m) := by exact_mod_cast this
      nlinarith [ell_nonneg h0 hp]
    calc flipLaw m p (v - w) = (2 : ℝ) ^ logb 2 (flipLaw m p (v - w)) :=
          (rpow_logb two_pos (by norm_num) (flipLaw_pos h0 h1 _)).symm
      _ ≤ (2 : ℝ) ^ L := rpow_le_rpow_of_exponent_le one_le_two hlog
  have hq : wNoise W p v ≤ (2 : ℝ) ^ L := by
    rw [wNoise_apply]
    have hN : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    calc ∑ w : W, (Fintype.card W : ℝ)⁻¹ * flipLaw m p (v - w)
        ≤ ∑ _w : W, (Fintype.card W : ℝ)⁻¹ * (2 : ℝ) ^ L :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hterm w) (by positivity)
      _ = (2 : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hN.ne', one_mul]
  calc logb 2 (wNoise W p v) ≤ logb 2 ((2 : ℝ) ^ L) :=
        logb_le_logb_of_le one_lt_two (wNoise_pos W h0 h1 v) hq
    _ = L := logb_rpow two_pos (by norm_num)

/-- **The reverse cross term** (the estimate behind (15)):
`D(λ ‖ q) ≥ m D(u ‖ b_p) - ℓ √(m d ln 2 / 2)` for `0 < p ≤ 1/2`, `d = dim W`. -/
theorem kl_unif_wNoise_ge {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) :
    m * kl (unif (ZMod 2)) (bern p) - ell p * √(m * Module.finrank (ZMod 2) W * log 2 / 2) ≤
      kl (unif (Word m)) (wNoise W p) := by
  have h1 : p < 1 := by linarith
  have hkl : kl (unif (Word m)) (wNoise W p) =
      -m - ∑ v, unif (Word m) v * logb 2 (wNoise W p v) := by
    rw [kl]
    have : ∀ v, unif (Word m) v * logb 2 (unif (Word m) v / wNoise W p v) =
        unif (Word m) v * (-m) - unif (Word m) v * logb 2 (wNoise W p v) := by
      intro v
      rw [logb_div (unif_pos v).ne' (wNoise_pos W h0 h1 v).ne', logb_unif_word]
      ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, isLaw_unif.2]
    ring
  have hcross : ∑ v, unif (Word m) v * logb 2 (wNoise W p v) ≤
      m * logb 2 (1 - p) - ell p * expDistW W := by
    calc ∑ v, unif (Word m) v * logb 2 (wNoise W p v)
        ≤ ∑ v, unif (Word m) v * (m * logb 2 (1 - p) - ell p * distW W v) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (logb_wNoise_le W h0 hp v) (unif_pos v).le
      _ = m * logb 2 (1 - p) - ell p * expDistW W := by
          simp only [mul_sub, Finset.sum_sub_distrib, expDistW, Finset.mul_sum]
          rw [← Finset.sum_mul, isLaw_unif.2]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun v _ => ?_
            ring
  have hD := expDistW_ge W
  have hl := ell_nonneg h0 hp
  have hb : m * kl (unif (ZMod 2)) (bern p) = -m - m * logb 2 (1 - p) + m * ell p / 2 := by
    rw [kl_unif_bern h0 h1, ell_eq h0 h1]
    ring
  rw [hkl, hb]
  nlinarith

end Cross

end Saturate
end Cap
end Irrev
