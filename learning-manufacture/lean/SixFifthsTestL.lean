module

public import SixFifthsRatios
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Arithmetic of test L (ratios.tex): the bound (19) for one valuation
group from the weighted sum of `f(i/j)`, and the final summation over the
valuations, under hypothesis (7). -/
@[expose] public section
namespace SixFifths
open Finset

/-- Hypothesis (7) of test L in Proposition pr:tests (targets.tex): for
`p ≤ z ≤ n`, with `A,B` the counts of `U ∩ [0,z)` and `V ∩ [z,n)`, and
`U ⊆ [u,n)`,
`z + B ≥ 2p`, `A + B ≥ p + G/1000`, `A + 2B + u ≥ 2p`.
The middle inequality is multiplied by `1000`. -/
def TestL (n p z u A B G : ℕ) : Prop :=
  p ≤ z ∧ z ≤ n ∧ 2 * p ≤ z + B ∧ 1000 * p + G ≤ 1000 * (A + B) ∧ 2 * p ≤ A + 2 * B + u

/-- The third condition of (7) with `u` replaced by `min u z`, and the
middle one divided by `1000`. If `u > z` the first condition already gives
`2p ≤ A + 2B + z`, so no appeal to `A = 0` is needed. -/
theorem testL_min {n p z u A B G : ℕ} (h : TestL n p z u A B G) :
    2 * p ≤ z + B ∧ p + G / 1000 ≤ A + B ∧ 2 * p ≤ A + 2 * B + min u z := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  refine ⟨h1, by omega, ?_⟩
  rcases le_total u z with hu | hu
  · rw [min_eq_left hu]
    omega
  · rw [min_eq_right hu]
    omega

/-- (7) for nominal counts `A₀,B₀` exceeding the actual counts `A,B` by at
most `d` gives the three conditions with a slack `s = 3d`, as used in the
proof ("losing `O(1)` in the hypotheses"). -/
theorem testL_slack {n p z u A B G A0 B0 d : ℕ} (h : TestL n p z u A0 B0 G)
    (hA : A0 ≤ A + d) (hB : B0 ≤ B + d) :
    2 * p ≤ z + B + 3 * d ∧ p + G / 1000 ≤ A + B + 3 * d ∧
      2 * p ≤ A + 2 * B + min u z + 3 * d := by
  obtain ⟨k1, k2, k3⟩ := testL_min h
  exact ⟨by omega, by omega, by omega⟩

end SixFifths

namespace SixFifths.Lattice
open Finset

/-- `2^x` for real `x`. -/
noncomputable def t2 (x : ℝ) : ℝ := (2:ℝ)^x

theorem t2_add (x y : ℝ) : t2 (x + y) = t2 x * t2 y := Real.rpow_add two_pos x y
theorem t2_sub (x y : ℝ) : t2 (x - y) = t2 x / t2 y := Real.rpow_sub two_pos x y
theorem t2_nat (k : ℕ) : (2:ℝ)^k = t2 k := (Real.rpow_natCast 2 k).symm
theorem t2_pos (x : ℝ) : 0 < t2 x := Real.rpow_pos_of_pos two_pos x
theorem t2_le {x y : ℝ} (h : x ≤ y) : t2 x ≤ t2 y :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h
theorem t2_neg (x : ℝ) : t2 (-x) = (t2 x)⁻¹ := Real.rpow_neg zero_le_two x
theorem t2_one : t2 1 = 2 := Real.rpow_one 2
theorem t2_zero : t2 0 = 1 := Real.rpow_zero 2

theorem t2_two : t2 2 = 4 := by
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← t2_nat]
  norm_num

/-- **Bound (19) for one valuation group, and its three estimates.** With
`H_v = 2^(p-C-v)`, `m = z - v`, mass `F = 2^(A'+1)`, support modulus `2^e`
and threshold `τ = 2^⌊(A'+e+1)/2⌋`, the weighted sum bound times
`2^(-A'-B)` is at most `150 · 2^s · 2^(-C) · (2^(-v/2) + 2^(-g))`.
The hypotheses are (7) for the actual counts with slack `s` and gain `g`,
`A' + v ≥ A`, and `A' + u' ≥ A + min(u,z) - v` with `u' ≤ e + 1`. -/
theorem group_le {p C v z A B A' u e s g : ℕ}
    (h1 : 2 * p ≤ z + B + s) (h2 : p + g ≤ A + B + s) (hA' : A ≤ A' + v)
    (h3 : A + min u z ≤ A' + e + 1 + v) (h4 : 2 * p ≤ A + 2 * B + min u z + s) :
    t2 (-((A':ℝ) + B)) * (18 * t2 ((p:ℝ) - C - v) ^ 2 * t2 ((A':ℝ) + 1) / t2 ((z:ℝ) - v)
      + 3 * t2 ((p:ℝ) - C - v)
      + 3 * t2 ((p:ℝ) - C - v) * (t2 ((A':ℝ) + 1) / t2 (((A' + e + 1) / 2 : ℕ) : ℝ)
        + 16 * t2 (((A' + e + 1) / 2 : ℕ) : ℝ) / t2 e))
    ≤ 150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ))) := by
  set T : ℕ := (A' + e + 1) / 2 with hT
  have hT1 : 2 * T ≤ A' + e + 1 := by omega
  have hT2 : A' + e ≤ 2 * T := by omega
  have hmin : min u z ≤ z := min_le_right _ _
  -- real versions of the hypotheses
  have r1 : 2 * (p:ℝ) ≤ z + B + s := by exact_mod_cast h1
  have r2 : (p:ℝ) + g ≤ A + B + s := by exact_mod_cast h2
  have rA : (A:ℝ) ≤ A' + v := by exact_mod_cast hA'
  have r3 : (A:ℝ) + (min u z : ℕ) ≤ A' + e + 1 + v := by exact_mod_cast h3
  have r4 : 2 * (p:ℝ) ≤ A + 2 * B + (min u z : ℕ) + s := by exact_mod_cast h4
  have rT1 : 2 * (T:ℝ) ≤ A' + e + 1 := by exact_mod_cast hT1
  have rT2 : (A':ℝ) + e ≤ 2 * T := by exact_mod_cast hT2
  have rC : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have rv : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have rs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  set P : ℝ := (p:ℝ) - C - v with hP
  set W : ℝ := t2 s * t2 (-(C:ℝ)) with hW
  -- the four terms as single powers of two
  have e1 : t2 (-((A':ℝ) + B)) * (18 * t2 P ^ 2 * t2 ((A':ℝ) + 1) / t2 ((z:ℝ) - v)) =
      18 * t2 (-((A':ℝ) + B) + (P + P) + ((A':ℝ) + 1) - ((z:ℝ) - v)) := by
    rw [t2_sub (-((A':ℝ) + B) + (P + P) + ((A':ℝ) + 1)) ((z:ℝ) - v),
      t2_add (-((A':ℝ) + B) + (P + P)) ((A':ℝ) + 1), t2_add (-((A':ℝ) + B)) (P + P), t2_add P P]
    ring
  have e2 : t2 (-((A':ℝ) + B)) * (3 * t2 P) = 3 * t2 (-((A':ℝ) + B) + P) := by
    rw [t2_add (-((A':ℝ) + B)) P]; ring
  have e3 : t2 (-((A':ℝ) + B)) * (3 * t2 P * (t2 ((A':ℝ) + 1) / t2 (T:ℝ))) =
      3 * t2 (-((A':ℝ) + B) + P + ((A':ℝ) + 1) - T) := by
    rw [t2_sub (-((A':ℝ) + B) + P + ((A':ℝ) + 1)) (T:ℝ),
      t2_add (-((A':ℝ) + B) + P) ((A':ℝ) + 1), t2_add (-((A':ℝ) + B)) P]; ring
  have e4 : t2 (-((A':ℝ) + B)) * (3 * t2 P * (16 * t2 (T:ℝ) / t2 e)) =
      48 * t2 (-((A':ℝ) + B) + P + T - e) := by
    rw [t2_sub (-((A':ℝ) + B) + P + T) (e:ℝ), t2_add (-((A':ℝ) + B) + P) (T:ℝ),
      t2_add (-((A':ℝ) + B)) P]; ring
  have hsplit : t2 (-((A':ℝ) + B)) * (18 * t2 P ^ 2 * t2 ((A':ℝ) + 1) / t2 ((z:ℝ) - v)
      + 3 * t2 P + 3 * t2 P * (t2 ((A':ℝ) + 1) / t2 (T:ℝ) + 16 * t2 (T:ℝ) / t2 e)) =
      t2 (-((A':ℝ) + B)) * (18 * t2 P ^ 2 * t2 ((A':ℝ) + 1) / t2 ((z:ℝ) - v))
      + t2 (-((A':ℝ) + B)) * (3 * t2 P)
      + t2 (-((A':ℝ) + B)) * (3 * t2 P * (t2 ((A':ℝ) + 1) / t2 (T:ℝ)))
      + t2 (-((A':ℝ) + B)) * (3 * t2 P * (16 * t2 (T:ℝ) / t2 e)) := by ring
  rw [hsplit, e1, e2, e3, e4]
  -- the reference shapes
  have hv2 : ∀ c : ℝ, t2 ((s:ℝ) - C - v / 2 + c) = t2 c * W * t2 (-(v:ℝ) / 2) := by
    intro c
    rw [hW, show (s:ℝ) - C - v / 2 + c = c + (s + -(C:ℝ)) + (-(v:ℝ) / 2) by ring,
      t2_add, t2_add, t2_add]
  have hg : t2 ((s:ℝ) - C - g) = W * t2 (-(g:ℝ)) := by
    rw [hW, show (s:ℝ) - C - g = s + -(C:ℝ) + -(g:ℝ) by ring, t2_add, t2_add]
  have b1 : t2 (-((A':ℝ) + B) + (P + P) + ((A':ℝ) + 1) - ((z:ℝ) - v)) ≤
      t2 ((s:ℝ) - C - v / 2 + 1) := by
    apply t2_le; rw [hP]; linarith
  have b2 : t2 (-((A':ℝ) + B) + P) ≤ t2 ((s:ℝ) - C - g) := by
    apply t2_le; rw [hP]; linarith
  have b3 : t2 (-((A':ℝ) + B) + P + ((A':ℝ) + 1) - T) ≤ t2 ((s:ℝ) - C - v / 2 + 2) := by
    apply t2_le; rw [hP]; linarith
  have b4 : t2 (-((A':ℝ) + B) + P + T - e) ≤ t2 ((s:ℝ) - C - v / 2 + 1) := by
    apply t2_le; rw [hP]; linarith
  rw [hv2] at b1 b3 b4
  rw [hg] at b2
  rw [t2_one] at b1 b4
  rw [t2_two] at b3
  have hWpos : 0 < W := mul_pos (t2_pos _) (t2_pos _)
  have hvpos := t2_pos (-(v:ℝ) / 2)
  have hgpos := t2_pos (-(g:ℝ))
  nlinarith

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h := Real.sqrt_le_sqrt (show a + b ≤ (Real.sqrt a + Real.sqrt b)^2 by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b])
  rwa [Real.sqrt_sq (by positivity)] at h

/-- `∑_{v<V} 2^(-v/4) ≤ 7`. -/
theorem sum_quarter_le (V : ℕ) : ∑ v ∈ range V, t2 (-(v:ℝ) / 4) ≤ 7 := by
  set r : ℝ := t2 (-1/4) with hr
  have hr0 : 0 ≤ r := (t2_pos _).le
  have hpow : ∀ v : ℕ, t2 (-(v:ℝ) / 4) = r ^ v := by
    intro v
    rw [hr, t2, t2, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hr4 : r ^ 4 = 1 / 2 := by
    rw [← hpow]
    rw [show -((4:ℕ):ℝ) / 4 = -1 by norm_num, t2_neg, t2_one, one_div]
  have hr1 : r ≤ 6 / 7 := by
    by_contra h
    push Not at h
    have : (6/7 : ℝ)^4 < r^4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hr4] at this
    norm_num at this
  simp_rw [hpow]
  have hlt : r < 1 := by linarith
  calc ∑ v ∈ range V, r ^ v ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq (by linarith) V, div_eq_mul_inv, show r - 1 = -(1 - r) by ring, inv_neg]
        have : 0 ≤ r ^ V := pow_nonneg hr0 V
        have : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
        nlinarith
    _ ≤ 7 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- **Final summation.** If the squared norms of the valuation groups
`v < V` are bounded by `150 · 2^s · 2^(-C) · (2^(-v/2) + 2^(-g))`, then
`(∑_v √(bound))^2 ≤ 300 · 2^s · 2^(-C) · (49 + V^2 2^(-g))`. -/
theorem sum_sqrt_groups (s C g V : ℕ) :
    (∑ v ∈ range V, Real.sqrt (150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ)))))^2
      ≤ 300 * t2 s * t2 (-(C:ℝ)) * (49 + (V:ℝ)^2 * t2 (-(g:ℝ))) := by
  set K : ℝ := 150 * t2 s * t2 (-(C:ℝ)) with hK
  have hK0 : 0 ≤ K := by have := t2_pos s; have := t2_pos (-(C:ℝ)); positivity
  have hsq : ∀ x : ℝ, Real.sqrt (t2 x) = t2 (x / 2) := by
    intro x
    rw [Real.sqrt_eq_iff_mul_self_eq (t2_pos _).le (t2_pos _).le, ← t2_add]
    congr 1
    ring
  have hterm : ∀ v : ℕ, Real.sqrt (K * (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ)))) ≤
      Real.sqrt K * (t2 (-(v:ℝ) / 4) + t2 (-(g:ℝ) / 2)) := by
    intro v
    rw [Real.sqrt_mul hK0]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc Real.sqrt (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ)))
        ≤ Real.sqrt (t2 (-(v:ℝ) / 2)) + Real.sqrt (t2 (-(g:ℝ))) :=
          sqrt_add_le (t2_pos _).le (t2_pos _).le
      _ = t2 (-(v:ℝ) / 4) + t2 (-(g:ℝ) / 2) := by
          rw [hsq, hsq]
          congr 2
          ring
  have hsum : ∑ v ∈ range V, Real.sqrt (K * (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ)))) ≤
      Real.sqrt K * (7 + V * t2 (-(g:ℝ) / 2)) := by
    calc _ ≤ ∑ v ∈ range V, Real.sqrt K * (t2 (-(v:ℝ) / 4) + t2 (-(g:ℝ) / 2)) :=
          sum_le_sum fun v _ => hterm v
      _ = Real.sqrt K * (∑ v ∈ range V, t2 (-(v:ℝ) / 4) + V * t2 (-(g:ℝ) / 2)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ Real.sqrt K * (7 + V * t2 (-(g:ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          linarith [sum_quarter_le V]
  have h0 : 0 ≤ ∑ v ∈ range V, Real.sqrt (K * (t2 (-(v:ℝ) / 2) + t2 (-(g:ℝ)))) :=
    sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hgg : t2 (-(g:ℝ) / 2) ^ 2 = t2 (-(g:ℝ)) := by
    rw [sq, ← t2_add]; congr 1; ring
  calc _ ≤ (Real.sqrt K * (7 + V * t2 (-(g:ℝ) / 2)))^2 := pow_le_pow_left₀ h0 hsum 2
    _ = K * (7 + V * t2 (-(g:ℝ) / 2))^2 := by rw [mul_pow, Real.sq_sqrt hK0]
    _ ≤ K * (2 * (49 + (V:ℝ)^2 * t2 (-(g:ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [← hgg]
        nlinarith [sq_nonneg (7 - V * t2 (-(g:ℝ) / 2))]
    _ = 300 * t2 s * t2 (-(C:ℝ)) * (49 + (V:ℝ)^2 * t2 (-(g:ℝ))) := by rw [hK]; ring

end SixFifths.Lattice
