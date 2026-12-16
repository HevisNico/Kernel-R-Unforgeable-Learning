module

public import LeakCodesSum

/-! # The remaining sum (eq:goal) and the bound (eq:bottom)

The end of the sections "From short supports to weighted codewords" and "Summing the remaining
weights" of the paper on one-bit leakage from shifted tables. The words of a code `𝒞` of block
distance `> t` with `t < wt(w) < b - m`, `m = ⌊t/2048⌋`, are split by their cost
`h_w = -ln P_w / wt(w)` at `(ln t)²/t`, `A/√t` (`A = 16(1+c)`) and `ln t^{1/4}`:

* `class_one`: nearly binary words, counted by the LP bound with `l = d` (the slack comes from
  `c < √(2d)`), contribute `O(t^{d+1/2})`;
* `class_two`: the second LP count (`l = L` fixed, `δ = 1/2`) times `e^{-(ln t)²}`;
* `class_three`: intermediate costs, through `interm_sum`;
* `class_four`: high costs, through `high_sum` and `2t - s ≥ t/4096`.

`goal_det` assembles them under explicit largeness conditions, `goal_conditions` shows that
these hold for all large `t`, and `goal_bound` is (eq:goal). `bottom_det` is the reduction of
(eq:bottom) to (eq:goal) through (eq:proj), and `bottom_bound` is (eq:bottom) with the Fourier
bound `|ĝ| ≤ B_g` entering through `|A_w| ≤ B_g √P_w`. -/

@[expose] public section
noncomputable section

open Finset Filter Real

universe u

namespace Leak.Codes

theorem two_div_log_two_le (X : ℝ) (hX : 0 ≤ X) : 2 * X / Real.log 2 ≤ 4 * X := by
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith [log_two_gt_half]

/-- A sum of nonnegative terms, each zero or in one of four classes, is at most the sum of the
four class sums. -/
theorem sum_le_four {β : Type*} (s : Finset β) (f : β → ℝ) (P₁ P₂ P₃ P₄ : β → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] [DecidablePred P₄]
    (hf : ∀ x ∈ s, 0 ≤ f x) (h : ∀ x ∈ s, f x = 0 ∨ P₁ x ∨ P₂ x ∨ P₃ x ∨ P₄ x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s.filter P₁, f x + ∑ x ∈ s.filter P₂, f x + ∑ x ∈ s.filter P₃, f x
      + ∑ x ∈ s.filter P₄, f x := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have := hf x hx
  split_ifs <;> rcases h x hx with h | h | h | h | h <;> first | linarith | contradiction

section goal

variable {b : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Zero α]

/-- The left side of (eq:goal): `∑_{w ∈ 𝒞, t < wt(w) < b - m} P_w^{t/wt(w)}` (words of weight
zero contribute zero; for the others `P_w^{t/s} = e^{-t h_w}`). -/
def goalSum (C : Finset (Fin b → α)) (p : Fin b → α → ℝ) (t m : ℕ) : ℝ :=
  ∑ w ∈ C.filter (fun w => t < (supp w).card ∧ (supp w).card + m < b),
    wP p w ^ ((t : ℝ) / (supp w).card)

/-- Words of cost at most `H` contribute at most their number, bounded by the LP count. -/
theorem low_sum {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (H : ℝ) (hH : 0 ≤ H)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C) (hF : ∀ w ∈ F, 0 < wP p w ∧ hcost p w ≤ H)
    (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 * (b * H) / Real.log 2 < t + 1)
    (hgap : (b : ℝ) - 2 * (t + 1 - 2 * (b * H) / Real.log 2) ≤ (1 - δ) * Real.sqrt (l * b)) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card)
      ≤ (l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b :=
  calc ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ ∑ _w ∈ F, (1 : ℝ) :=
        Finset.sum_le_sum (fun w _ => Real.rpow_le_one (wP_nonneg hp w) (wP_le_one hp w)
          (by positivity))
    _ = F.card := by simp
    _ ≤ _ := count_low_cost hC hp H hH F hFC hF l hl hlb δ hδ hδ1 hK hgap

/-- Words of cost in `(H₁, H]` contribute at most the LP count times `e^{-t H₁}`. -/
theorem mid_sum {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (H₁ H : ℝ) (hH : 0 ≤ H)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ 0 < (supp w).card ∧ H₁ < hcost p w ∧ hcost p w ≤ H)
    (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 * (b * H) / Real.log 2 < t + 1)
    (hgap : (b : ℝ) - 2 * (t + 1 - 2 * (b * H) / Real.log 2) ≤ (1 - δ) * Real.sqrt (l * b)) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card)
      ≤ (l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b * Real.exp (-(t * H₁)) := by
  calc ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ ∑ _w ∈ F, Real.exp (-(t * H₁)) := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨hpos, hs, h1, _⟩ := hF w hw
        rw [rpow_eq_exp p w hpos hs]
        apply Real.exp_le_exp.mpr
        have : (t : ℝ) * H₁ ≤ t * hcost p w :=
          mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg t)
        linarith
    _ = F.card * Real.exp (-(t * H₁)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (count_low_cost hC hp H hH F hFC (fun w hw => ⟨(hF w hw).1, (hF w hw).2.2.2⟩)
            l hl hlb δ hδ hδ1 hK hgap) (Real.exp_pos _).le

/-- Basic consequences of `1 ≤ t`, `4096 c ≤ √t` and `b ≤ 2t + c√t`. -/
theorem basic_facts (c : ℝ) (t b : ℕ) (ht1 : 1 ≤ t) (e1 : 4096 * c ≤ Real.sqrt t)
    (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t) :
    1 ≤ Real.sqrt t ∧ Real.sqrt t * Real.sqrt t = t ∧ Real.sqrt t ≤ t ∧
      c * Real.sqrt t ≤ t / 4096 ∧ (b : ℝ) ≤ 3 * t := by
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht0
  have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by positivity)
  have hsq_le : Real.sqrt t ≤ t := by nlinarith
  have hcsq : c * Real.sqrt t ≤ t / 4096 := by nlinarith
  exact ⟨hsq1, hsqt, hsq_le, hcsq, by linarith⟩

/-- Nearly binary words (`h_w ≤ (ln t)²/t`), counted with `l = d`. -/
theorem class_one {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t)
    (ht1 : 1 ≤ t) (htb : t < b) (htd : d ≤ t) (e1 : 4096 * c ≤ Real.sqrt t)
    (e2 : 48 * Real.log t ^ 2 ≤ (Real.sqrt (2 * d) - c) * Real.sqrt t)
    (e3 : 48 * Real.log t ^ 2 ≤ Real.sqrt t)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ hcost p w ≤ Real.log t ^ 2 / t) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤
      (d + 1) ^ 2 * (d : ℝ) ^ d / ((Real.sqrt (2 * d) - c) / (2 * Real.sqrt (2 * d)))
        * 3 ^ d * Real.sqrt 3 * ((t : ℝ) ^ d * Real.sqrt t) := by
  obtain ⟨hsq1, hsqt, hsq_le, hcsq, hb3⟩ := basic_facts c t b ht1 e1 hb
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htb.le
  set s2d := Real.sqrt (2 * d) with hs2d
  set δ := (s2d - c) / (2 * s2d) with hδdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2d0 : 0 < s2d := Real.sqrt_pos.mpr (by linarith)
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_iff₀ (by linarith)]; linarith
  have h1δ : (1 - δ) * s2d = (s2d + c) / 2 := by
    rw [hδdef]; field_simp; ring
  have hH1n : 0 ≤ Real.log t ^ 2 / t := div_nonneg (sq_nonneg _) (by linarith)
  have hbH1 : 0 ≤ (b : ℝ) * (Real.log t ^ 2 / t) := mul_nonneg (Nat.cast_nonneg _) hH1n
  have hbH1' : (b : ℝ) * (Real.log t ^ 2 / t) ≤ 3 * Real.log t ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right hb3 (sq_nonneg (Real.log t))
    linarith
  have hX1 := two_div_log_two_le _ hbH1
  refine le_trans (low_sum hC hp _ hH1n F hFC hF d hd (by omega) δ hδ0 (by linarith) ?_ ?_) ?_
  · linarith
  · by_cases h2t : 2 * (t : ℝ) ≤ b
    · have hs : s2d * Real.sqrt t ≤ Real.sqrt (d * b) := by
        rw [hs2d, ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_left h2t (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        linarith
      have h1δ0 : 0 ≤ 1 - δ := by linarith
      have h' := mul_le_mul_of_nonneg_left hs h1δ0
      have e : (1 - δ) * (s2d * Real.sqrt t) = s2d * Real.sqrt t / 2 + c * Real.sqrt t / 2 := by
        rw [← mul_assoc, h1δ]; ring
      linarith
    · have hs : Real.sqrt t ≤ Real.sqrt (d * b) := by
        apply Real.sqrt_le_sqrt
        have : (b : ℝ) ≤ d * b := le_mul_of_one_le_left (Nat.cast_nonneg _) hd1
        linarith
      have h' := mul_le_mul (show 1 / 2 ≤ 1 - δ by linarith) hs (Real.sqrt_nonneg _)
        (by linarith)
      linarith
  · have hbd : (b : ℝ) ^ d ≤ (3 * t) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hb3 d
    have hsb : Real.sqrt b ≤ Real.sqrt (3 * t) := Real.sqrt_le_sqrt hb3
    have h3 : Real.sqrt (3 * t) = Real.sqrt 3 * Real.sqrt t := Real.sqrt_mul (by norm_num) _
    calc (d + 1) ^ 2 * (d : ℝ) ^ d / δ * (b : ℝ) ^ d * Real.sqrt b
        = ((d + 1) ^ 2 * (d : ℝ) ^ d / δ) * ((b : ℝ) ^ d * Real.sqrt b) := by ring
      _ ≤ ((d + 1) ^ 2 * (d : ℝ) ^ d / δ) * ((3 * t) ^ d * Real.sqrt (3 * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hbd hsb (Real.sqrt_nonneg _) (by positivity))
          (div_nonneg (by positivity) hδ0.le)
      _ = _ := by rw [h3, mul_pow]; ring

/-- Words with `(ln t)²/t < h_w ≤ A/√t`, `A = 16(1+c)`, counted with `l = L`, `δ = 1/2`. -/
theorem class_two {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c : ℝ) (hc : 0 ≤ c)
    (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t)
    (L : ℕ) (hL : 2 * (c + 24 * (16 * (1 + c))) ≤ Real.sqrt L)
    (ht1 : 1 ≤ t) (htb : t < b) (htL : L ≤ t) (e1 : 4096 * c ≤ Real.sqrt t)
    (e4 : 12 * (16 * (1 + c)) ≤ Real.sqrt t)
    (e5 : 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * (t : ℝ)) ^ (L + 1)
      * Real.exp (-(Real.log t ^ 2)) ≤ 1)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ 0 < (supp w).card ∧ Real.log t ^ 2 / t < hcost p w ∧
      hcost p w ≤ 16 * (1 + c) / Real.sqrt t) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ 1 := by
  obtain ⟨hsq1, hsqt, hsq_le, hcsq, hb3⟩ := basic_facts c t b ht1 e1 hb
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htb.le
  have hL1 : 1 ≤ L := by
    by_contra h
    have h0 : L = 0 := by omega
    rw [h0, Nat.cast_zero, Real.sqrt_zero] at hL
    linarith
  have hA : 0 ≤ 16 * (1 + c) := by linarith
  have hsqt0 : 0 < Real.sqrt t := by linarith
  have hH2n : 0 ≤ 16 * (1 + c) / Real.sqrt t := div_nonneg hA hsqt0.le
  have hbH2 : 0 ≤ (b : ℝ) * (16 * (1 + c) / Real.sqrt t) := mul_nonneg (Nat.cast_nonneg _) hH2n
  have hbH2' : (b : ℝ) * (16 * (1 + c) / Real.sqrt t) ≤ 3 * (16 * (1 + c)) * Real.sqrt t := by
    rw [mul_div_assoc', div_le_iff₀ hsqt0, mul_assoc (3 * (16 * (1 + c))), hsqt]
    have := mul_le_mul_of_nonneg_right hb3 hA
    linarith
  have hX2 := two_div_log_two_le _ hbH2
  have htH1 : (t : ℝ) * (Real.log t ^ 2 / t) = Real.log t ^ 2 := by
    field_simp
  refine le_trans (mid_sum hC hp _ _ hH2n F hFC hF L hL1 (by omega) (1 / 2) (by norm_num)
    (by norm_num) ?_ ?_) ?_
  · have := mul_le_mul_of_nonneg_right e4 (Real.sqrt_nonneg (t : ℝ))
    linarith
  · have hs : Real.sqrt L * Real.sqrt t ≤ Real.sqrt (L * b) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left htb' (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (t : ℝ))
    linarith
  · have hbL : (b : ℝ) ^ L ≤ (3 * t) ^ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hb3 L
    have hsb : Real.sqrt b ≤ 3 * t := by
      rw [Real.sqrt_le_iff]; constructor
      · positivity
      · have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ 3 * t) (by norm_num : 2 ≠ 0)
        linarith
    calc ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L / (1 / 2) * (b : ℝ) ^ L * Real.sqrt b
          * Real.exp (-(t * (Real.log t ^ 2 / t)))
        = 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * ((b : ℝ) ^ L * Real.sqrt b)
          * Real.exp (-(Real.log t ^ 2)) := by rw [htH1]; ring
      _ ≤ 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * ((3 * t) ^ L * (3 * t))
          * Real.exp (-(Real.log t ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hbL hsb (Real.sqrt_nonneg _) (by positivity)) (by positivity))
          (Real.exp_pos _).le
      _ = 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * (t : ℝ)) ^ (L + 1)
          * Real.exp (-(Real.log t ^ 2)) := by ring
      _ ≤ 1 := e5

theorem log_qrt (t : ℕ) : Real.log (Real.sqrt (Real.sqrt t)) = Real.log t / 4 := by
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)]; ring

/-- Intermediate costs `A/√t < h_w ≤ ln t^{1/4}`. -/
theorem class_three {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c : ℝ) (hc : 0 ≤ c)
    (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t) (ht1 : 1 ≤ t) (e1 : 4096 * c ≤ Real.sqrt t)
    (e6 : (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * Real.sqrt (Real.sqrt t))
    (e7 : 126 * Real.exp 1 * Real.sqrt t ^ 8 * Real.exp (-Real.sqrt t) ≤ 1)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ 0 < (supp w).card ∧ 16 * (1 + c) / Real.sqrt t < hcost p w ∧
      hcost p w ≤ Real.log t / 4) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ 1 := by
  obtain ⟨hsq1, hsqt, hsq_le, hcsq, hb3⟩ := basic_facts c t b ht1 e1 hb
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hr2 : Real.sqrt (Real.sqrt t) ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : (t : ℝ) = Real.sqrt (Real.sqrt t) ^ 4 := by
    rw [show Real.sqrt (Real.sqrt t) ^ 4 = (Real.sqrt (Real.sqrt t) ^ 2) ^ 2 by ring, hr2,
      Real.sq_sqrt (by positivity)]
  have hr1 : 1 ≤ Real.sqrt (Real.sqrt t) := Real.one_le_sqrt.mpr hsq1
  have hrt : Real.sqrt (Real.sqrt t) ≤ t := by
    have : Real.sqrt (Real.sqrt t) ≤ Real.sqrt t := by nlinarith
    linarith
  refine le_trans (interm_sum hC hp c (Real.sqrt (Real.sqrt t)) hc hr1 hr4
    (by rw [hr2]; exact hb) e6 F hFC
    (fun w hw => by rw [hr2, log_qrt]; exact hF w hw)) ?_
  have hlogr : Real.log (Real.sqrt (Real.sqrt t)) ≤ t :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hA' : (t : ℝ) * Real.log (Real.sqrt (Real.sqrt t)) + 2 ≤ 3 * (t : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlogr (by linarith : (0 : ℝ) ≤ t)
    have := mul_le_mul ht0 ht0 zero_le_one (by linarith)
    nlinarith
  have hB : 7 * Real.exp 1 * b * (t + 1) * Real.exp (-Real.sqrt (Real.sqrt t) ^ 2)
      ≤ 7 * Real.exp 1 * (3 * t) * (2 * t) * Real.exp (-Real.sqrt t) := by
    rw [hr2]
    gcongr
    linarith
  have hB0 : 0 ≤ 7 * Real.exp 1 * b * (t + 1) * Real.exp (-Real.sqrt (Real.sqrt t) ^ 2) := by
    positivity
  have h8 : Real.sqrt t ^ 8 = (t : ℝ) ^ 4 := by
    rw [show Real.sqrt t ^ 8 = (Real.sqrt t ^ 2) ^ 4 by ring, Real.sq_sqrt (by positivity)]
  calc ((t : ℝ) * Real.log (Real.sqrt (Real.sqrt t)) + 2)
        * (7 * Real.exp 1 * b * (t + 1) * Real.exp (-Real.sqrt (Real.sqrt t) ^ 2))
      ≤ (3 * (t : ℝ) ^ 2) * (7 * Real.exp 1 * (3 * t) * (2 * t) * Real.exp (-Real.sqrt t)) :=
        mul_le_mul hA' hB hB0 (by positivity)
    _ = 126 * Real.exp 1 * Real.sqrt t ^ 8 * Real.exp (-Real.sqrt t) := by rw [h8]; ring
    _ ≤ 1 := e7

/-- High costs `h_w > ln t^{1/4}` on supports with `t < s < b - m`, `m = ⌊t/2048⌋`. -/
theorem class_four {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c : ℝ)
    (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t) (ht1 : 1 ≤ t) (e1 : 4096 * c ≤ Real.sqrt t)
    (e8 : 49152 * Real.log 2 ≤ Real.log t)
    (F : Finset (Fin b → α)) (hFC : F ⊆ C)
    (hF : ∀ w ∈ F, 0 < wP p w ∧ t < (supp w).card ∧ (supp w).card + t / 2048 < b ∧
      Real.log t / 4 < hcost p w) :
    ∑ w ∈ F, wP p w ^ ((t : ℝ) / (supp w).card) ≤ 1 := by
  obtain ⟨hsq1, hsqt, hsq_le, hcsq, hb3⟩ := basic_facts c t b ht1 e1 hb
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hlog0 : 0 ≤ Real.log t / 4 := div_nonneg (Real.log_nonneg ht0) (by norm_num)
  refine le_trans (high_sum hC hp (Real.log t / 4) hlog0 ((t : ℝ) / 4096)
    (by positivity) F hFC ?_) ?_
  · intro w hw
    obtain ⟨hP, hs, hsm, h4⟩ := hF w hw
    refine ⟨hP, hs, h4, ?_⟩
    have hm : t < 2048 * (t / 2048 + 1) := by omega
    have hm' : (t : ℝ) < 2048 * (((t / 2048 : ℕ) : ℝ) + 1) := by exact_mod_cast hm
    have hsm' : ((supp w).card : ℝ) + ((t / 2048 : ℕ) : ℝ) + 1 ≤ b := by
      exact_mod_cast hsm
    linarith
  · have hb3n : b ≤ 3 * t := by exact_mod_cast hb3
    have h2b : (2 : ℝ) ^ b ≤ 2 ^ (3 * t) := pow_le_pow_right₀ (by norm_num) hb3n
    have h2pow : (2 : ℝ) ^ (3 * t) = Real.exp (((3 * t : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    calc (2 : ℝ) ^ b * Real.exp (-((t : ℝ) / 4096 * (Real.log t / 4)))
        ≤ 2 ^ (3 * t) * Real.exp (-((t : ℝ) / 4096 * (Real.log t / 4))) :=
          mul_le_mul_of_nonneg_right h2b (Real.exp_pos _).le
      _ = Real.exp (((3 * t : ℕ) : ℝ) * Real.log 2 - (t : ℝ) / 4096 * (Real.log t / 4)) := by
          rw [h2pow, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          push_cast
          have := mul_le_mul_of_nonneg_left e8 (by linarith : (0 : ℝ) ≤ t)
          linarith
      _ = 1 := Real.exp_zero

/-- The deterministic form of (eq:goal): under explicit largeness conditions on `t` (each of
them holds for all large `t`, see `goal_conditions`), with `A = 16(1+c)`, a fixed integer `L`
with `√L ≥ 2(c + 24A)`, `δ = (√(2d) - c)/(2√(2d))` and `m = ⌊t/2048⌋`,
`∑_{t < wt(w) < b - m} P_w^{t/wt(w)} ≤ K₁ t^d √t + 3`. -/
theorem goal_det {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t)
    (L : ℕ) (hL : 2 * (c + 24 * (16 * (1 + c))) ≤ Real.sqrt L)
    (ht1 : 1 ≤ t) (htd : d ≤ t) (htL : L ≤ t)
    (e1 : 4096 * c ≤ Real.sqrt t)
    (e2 : 48 * Real.log t ^ 2 ≤ (Real.sqrt (2 * d) - c) * Real.sqrt t)
    (e3 : 48 * Real.log t ^ 2 ≤ Real.sqrt t)
    (e4 : 12 * (16 * (1 + c)) ≤ Real.sqrt t)
    (e5 : 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * (t : ℝ)) ^ (L + 1)
      * Real.exp (-(Real.log t ^ 2)) ≤ 1)
    (e6 : (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * Real.sqrt (Real.sqrt t))
    (e7 : 126 * Real.exp 1 * Real.sqrt t ^ 8 * Real.exp (-Real.sqrt t) ≤ 1)
    (e8 : 49152 * Real.log 2 ≤ Real.log t) :
    goalSum C p t (t / 2048) ≤
      (d + 1) ^ 2 * (d : ℝ) ^ d / ((Real.sqrt (2 * d) - c) / (2 * Real.sqrt (2 * d)))
        * 3 ^ d * Real.sqrt 3 * ((t : ℝ) ^ d * Real.sqrt t) + 3 := by
  classical
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht0
  have htd1 : 1 ≤ (t : ℝ) ^ d * Real.sqrt t :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht0) hsq1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2d0 : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by linarith)
  have hK1 : 0 ≤ (d + 1) ^ 2 * (d : ℝ) ^ d / ((Real.sqrt (2 * d) - c) / (2 * Real.sqrt (2 * d)))
      * 3 ^ d * Real.sqrt 3 :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (div_pos (by linarith) (by linarith)).le) (by positivity)) (by positivity)
  by_cases hbt : b ≤ t
  · have hempty : C.filter (fun w => t < (supp w).card ∧ (supp w).card + t / 2048 < b) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w _ hw
      have := Finset.card_le_univ (supp w)
      rw [Fintype.card_fin] at this
      omega
    rw [goalSum, hempty, Finset.sum_empty]
    have := mul_nonneg hK1 (le_trans zero_le_one htd1)
    linarith
  push Not at hbt
  set G := C.filter (fun w => t < (supp w).card ∧ (supp w).card + t / 2048 < b) with hG
  have hGC : ∀ P : (Fin b → α) → Prop, ∀ [DecidablePred P], G.filter P ⊆ C :=
    fun P _ w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hGmem : ∀ P : (Fin b → α) → Prop, ∀ [DecidablePred P], ∀ w ∈ G.filter P,
      P w ∧ t < (supp w).card ∧ (supp w).card + t / 2048 < b :=
    fun P _ w hw => ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp
      (Finset.mem_filter.mp hw).1).2⟩
  have key := sum_le_four G (fun w => wP p w ^ ((t : ℝ) / (supp w).card))
    (fun w => 0 < wP p w ∧ hcost p w ≤ Real.log t ^ 2 / t)
    (fun w => 0 < wP p w ∧ Real.log t ^ 2 / t < hcost p w ∧
      hcost p w ≤ 16 * (1 + c) / Real.sqrt t)
    (fun w => 0 < wP p w ∧ 16 * (1 + c) / Real.sqrt t < hcost p w ∧
      hcost p w ≤ Real.log t / 4)
    (fun w => 0 < wP p w ∧ Real.log t / 4 < hcost p w)
    (fun w _ => Real.rpow_nonneg (wP_nonneg hp w) _) (by
      intro w hw
      by_cases hP : 0 < wP p w
      · right
        by_cases h1 : hcost p w ≤ Real.log t ^ 2 / t
        · exact Or.inl ⟨hP, h1⟩
        by_cases h2 : hcost p w ≤ 16 * (1 + c) / Real.sqrt t
        · exact Or.inr (Or.inl ⟨hP, lt_of_not_ge h1, h2⟩)
        by_cases h3 : hcost p w ≤ Real.log t / 4
        · exact Or.inr (Or.inr (Or.inl ⟨hP, lt_of_not_ge h2, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hP, lt_of_not_ge h3⟩))
      · left
        have h0 : wP p w = 0 := le_antisymm (not_lt.mp hP) (wP_nonneg hp w)
        have hs : t < (supp w).card := (Finset.mem_filter.mp hw).2.1
        show wP p w ^ _ = 0
        rw [h0]
        apply Real.zero_rpow
        have ht' : (0 : ℝ) < t := by linarith
        have hs' : (0 : ℝ) < (supp w).card := by exact_mod_cast (show 0 < (supp w).card by omega)
        exact (div_pos ht' hs').ne')
  have g1 := class_one hC hp c hc d hd hcd hb ht1 hbt htd e1 e2 e3 _ (hGC _)
    (fun w hw => (hGmem _ w hw).1)
  have g2 := class_two hC hp c hc hb L hL ht1 hbt htL e1 e4 e5
    (G.filter (fun w => 0 < wP p w ∧ Real.log t ^ 2 / t < hcost p w ∧
      hcost p w ≤ 16 * (1 + c) / Real.sqrt t)) (hGC _)
    (fun w hw => ⟨(hGmem _ w hw).1.1, by have := (hGmem _ w hw).2.1; omega,
      (hGmem _ w hw).1.2.1, (hGmem _ w hw).1.2.2⟩)
  have g3 := class_three hC hp c hc hb ht1 e1 e6 e7
    (G.filter (fun w => 0 < wP p w ∧ 16 * (1 + c) / Real.sqrt t < hcost p w ∧
      hcost p w ≤ Real.log t / 4)) (hGC _)
    (fun w hw => ⟨(hGmem _ w hw).1.1, by have := (hGmem _ w hw).2.1; omega,
      (hGmem _ w hw).1.2.1, (hGmem _ w hw).1.2.2⟩)
  have g4 := class_four hC hp c hb ht1 e1 e8
    (G.filter (fun w => 0 < wP p w ∧ Real.log t / 4 < hcost p w)) (hGC _)
    (fun w hw => ⟨(hGmem _ w hw).1.1, (hGmem _ w hw).2.1, (hGmem _ w hw).2.2,
      (hGmem _ w hw).1.2⟩)
  rw [goalSum, ← hG]
  linarith

/-- `(ln x)² ≤ κ √x` for all large `x`. -/
theorem log_sq_le (κ : ℝ) (hκ : 0 < κ) : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ κ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).def
    (Real.sqrt_pos.mpr hκ)
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h4 : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]; norm_num
  rw [sq_abs, mul_pow, Real.sq_sqrt hκ.le, h4] at h2
  exact h2

/-- `√x` and `x^{1/4}` exceed any constant for large `x`. -/
theorem sqrt_ge (K : ℝ) : ∀ᶠ x : ℝ in atTop, K ≤ Real.sqrt x :=
  Real.tendsto_sqrt_atTop.eventually_ge_atTop K

theorem qrt_ge (K : ℝ) : ∀ᶠ x : ℝ in atTop, K ≤ Real.sqrt (Real.sqrt x) :=
  (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).eventually_ge_atTop K

/-- A polynomial times `e^{-(ln x)²}` is eventually at most one. -/
theorem poly_exp_log_sq (K : ℝ) (hK : 0 < K) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ n * Real.exp (-(Real.log x ^ 2)) ≤ 1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (n + |Real.log K| + 1),
    eventually_gt_atTop 0] with x hx hx0
  have hxn : x ^ n = Real.exp (n * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
  rw [hxn, mul_assoc, ← Real.exp_add]
  have habs := le_abs_self (Real.log K)
  have hu1 : 1 ≤ Real.log x := by linarith [abs_nonneg (Real.log K)]
  have : n * Real.log x + -Real.log x ^ 2 ≤ -Real.log K := by
    have h1 : Real.log x * (|Real.log K| + 1) ≤ Real.log x * (Real.log x - n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : |Real.log K| + 1 ≤ Real.log x * (|Real.log K| + 1) := by
      nlinarith [abs_nonneg (Real.log K)]
    nlinarith
  calc K * Real.exp (n * Real.log x + -Real.log x ^ 2) ≤ K * Real.exp (-Real.log K) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) hK.le
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hK]; field_simp

/-- The largeness conditions of `goal_det` hold for all large `t`. -/
theorem goal_conditions (c : ℝ) (d : ℕ) (hcd : c < Real.sqrt (2 * d)) (L : ℕ)
    (hL1 : 1 ≤ L) :
    ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ d ≤ t ∧ L ≤ t ∧
      4096 * c ≤ Real.sqrt t ∧
      48 * Real.log t ^ 2 ≤ (Real.sqrt (2 * d) - c) * Real.sqrt t ∧
      48 * Real.log t ^ 2 ≤ Real.sqrt t ∧
      12 * (16 * (1 + c)) ≤ Real.sqrt t ∧
      2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * (t : ℝ)) ^ (L + 1)
        * Real.exp (-(Real.log t ^ 2)) ≤ 1 ∧
      (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * Real.sqrt (Real.sqrt t) ∧
      126 * Real.exp 1 * Real.sqrt t ^ 8 * Real.exp (-Real.sqrt t) ≤ 1 ∧
      49152 * Real.log 2 ≤ Real.log t := by
  have hl2 : 0 < 1 - Real.log 2 := by
    have := Real.log_two_lt_d9; linarith
  have hγ : 0 < (Real.sqrt (2 * d) - c) / 48 := by linarith
  have e7 : ∀ᶠ x : ℝ in atTop, 126 * Real.exp 1 * Real.sqrt x ^ 8 * Real.exp (-Real.sqrt x) ≤ 1 := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp Real.tendsto_sqrt_atTop).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / (126 * Real.exp 1) by positivity))
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx
    rw [le_div_iff₀ (by positivity)] at hx
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have e5 := poly_exp_log_sq (2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * 3 ^ (L + 1))
    (by positivity) (L + 1)
  have hreal : ∀ᶠ x : ℝ in atTop,
      4096 * c ≤ Real.sqrt x ∧
      48 * Real.log x ^ 2 ≤ (Real.sqrt (2 * d) - c) * Real.sqrt x ∧
      48 * Real.log x ^ 2 ≤ Real.sqrt x ∧
      12 * (16 * (1 + c)) ≤ Real.sqrt x ∧
      2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * x) ^ (L + 1)
        * Real.exp (-(Real.log x ^ 2)) ≤ 1 ∧
      (4 + 2 * c) * Real.exp 1 ≤ (1 - Real.log 2) * Real.sqrt (Real.sqrt x) ∧
      126 * Real.exp 1 * Real.sqrt x ^ 8 * Real.exp (-Real.sqrt x) ≤ 1 ∧
      49152 * Real.log 2 ≤ Real.log x := by
    filter_upwards [sqrt_ge (4096 * c), log_sq_le _ hγ, log_sq_le (1 / 48) (by norm_num),
      sqrt_ge (12 * (16 * (1 + c))), e5, qrt_ge ((4 + 2 * c) * Real.exp 1 / (1 - Real.log 2)),
      e7, Real.tendsto_log_atTop.eventually_ge_atTop (49152 * Real.log 2)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨h1, by linarith, by linarith, h4, ?_, ?_, h7, h8⟩
    · calc 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * (3 * x) ^ (L + 1)
            * Real.exp (-(Real.log x ^ 2))
          = 2 * ((L : ℝ) + 1) ^ 2 * (L : ℝ) ^ L * 3 ^ (L + 1) * x ^ (L + 1)
            * Real.exp (-(Real.log x ^ 2)) := by ring
        _ ≤ 1 := h5
    · rw [div_le_iff₀ hl2] at h6; linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hreal, eventually_ge_atTop 1,
    eventually_ge_atTop d, eventually_ge_atTop L] with t ht h1 hd hL
  exact ⟨h1, hd, hL, ht⟩

/-- **(eq:goal)**: for fixed `d ≥ 1` and `0 ≤ c < √(2d)` there is a constant `K` such that for
all large `t`, every `b ≤ 2t + c√t`, every code of block distance `> t` and all probability laws
on the nonzero letters, `∑_{t < wt(w) < b - ⌊t/2048⌋} P_w^{t/wt(w)} ≤ K t^{d+1/2}`. -/
theorem goal_bound (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d) (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ 2 * t + c * Real.sqrt t →
      ∀ (α : Type u) [DecidableEq α] [Fintype α] [Zero α] (C : Finset (Fin b → α))
        (p : Fin b → α → ℝ), Distance C t → Laws p →
        goalSum C p t (t / 2048) ≤ K * (t : ℝ) ^ ((d : ℝ) + 1 / 2) := by
  set L := ⌈4 * (c + 24 * (16 * (1 + c))) ^ 2⌉₊ with hLdef
  have hpos : 0 < c + 24 * (16 * (1 + c)) := by linarith
  have hL : 2 * (c + 24 * (16 * (1 + c))) ≤ Real.sqrt L := by
    rw [show 2 * (c + 24 * (16 * (1 + c))) = Real.sqrt ((2 * (c + 24 * (16 * (1 + c)))) ^ 2) from
      (Real.sqrt_sq (by linarith)).symm]
    apply Real.sqrt_le_sqrt
    calc (2 * (c + 24 * (16 * (1 + c)))) ^ 2 = 4 * (c + 24 * (16 * (1 + c))) ^ 2 := by ring
      _ ≤ (L : ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ L := by
    rw [hLdef, Nat.one_le_ceil_iff]
    exact mul_pos (by norm_num) (pow_pos hpos 2)
  refine ⟨(d + 1) ^ 2 * (d : ℝ) ^ d / ((Real.sqrt (2 * d) - c) / (2 * Real.sqrt (2 * d)))
    * 3 ^ d * Real.sqrt 3 + 3, ?_⟩
  filter_upwards [goal_conditions c d hcd L hL1]
    with t ⟨ht1, htd, htL, e1, e2, e3, e4, e5, e6, e7, e8⟩
  intro b hb α _ _ _ C p hC hp
  have h := goal_det hC hp c hc d hd hcd hb L hL ht1 htd htL e1 e2 e3 e4 e5 e6 e7 e8
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hpow : (t : ℝ) ^ ((d : ℝ) + 1 / 2) = (t : ℝ) ^ d * Real.sqrt t := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h1 : 1 ≤ (t : ℝ) ^ d * Real.sqrt t :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht0) (Real.one_le_sqrt.mpr ht0)
  rw [hpow, add_mul]
  linarith

/-- The reduction of (eq:bottom) to (eq:goal) in the section "The remaining sum": if
`C_g(S) = ∑_{w ∈ 𝒞(S)} A_w` with `|A_w| ≤ B_g √P_w` (the codeword expansion with `|ĝ| ≤ B_g`),
the empty support contributes at most `B_g²`, supports of size `1, …, t` contribute nothing, and
the others are bounded by (eq:proj). -/
theorem bottom_det {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t) (h0 : (0 : Fin b → α) ∈ C)
    {p : Fin b → α → ℝ} (hp : Laws p) (m : ℕ) (A : (Fin b → α) → ℝ) (Bg : ℝ)
    (hA : ∀ w ∈ C, |A w| ≤ Bg * Real.sqrt (wP p w)) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin b) => S.card + m < b), (∑ w ∈ onS C S, A w) ^ 2
      ≤ Bg ^ 2 * (1 + goalSum C p t m) := by
  classical
  set F := univ.filter (fun S : Finset (Fin b) => S.card + m < b) with hF
  rw [← Finset.sum_filter_add_sum_filter_not F (fun S => t < S.card)]
  have hsupp0 : supp (0 : Fin b → α) = ∅ := by
    simp [supp]
  have hon0 : onS C ∅ = {0} := by
    ext w
    simp only [onS, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hw⟩
      funext j
      have : j ∉ supp w := by rw [hw]; exact Finset.notMem_empty j
      simpa [supp] using this
    · rintro rfl; exact ⟨h0, hsupp0⟩
  have hBg : 0 ≤ Bg := by
    have := hA 0 h0
    have h1 : 0 ≤ Bg * Real.sqrt (wP p 0) := le_trans (abs_nonneg _) this
    rw [wP, hsupp0, Finset.prod_empty, Real.sqrt_one, mul_one] at h1
    exact h1
  -- small supports
  have hsmall : ∑ S ∈ F.filter (fun S => ¬ t < S.card), (∑ w ∈ onS C S, A w) ^ 2 ≤ Bg ^ 2 := by
    have hz : ∀ S ∈ F.filter (fun S => ¬ t < S.card), S ≠ ∅ → (∑ w ∈ onS C S, A w) ^ 2 = 0 := by
      intro S hS hne
      have hSt : S.card ≤ t := not_lt.mp (Finset.mem_filter.mp hS).2
      have : onS C S = ∅ := by
        apply Finset.filter_false_of_mem
        intro w hw hsw
        have hw0 : w ≠ 0 := by
          rintro rfl; exact hne (hsw ▸ hsupp0)
        have := hC w hw 0 h0 hw0
        have hd : bdist w 0 = (supp w).card := by simp [bdist, supp]
        rw [hd, hsw] at this
        omega
      rw [this, Finset.sum_empty]; ring
    by_cases hmem : (∅ : Finset (Fin b)) ∈ F.filter (fun S => ¬ t < S.card)
    · rw [Finset.sum_eq_single_of_mem _ hmem hz, hon0, Finset.sum_singleton]
      have h := hA 0 h0
      rw [wP, hsupp0, Finset.prod_empty, Real.sqrt_one, mul_one] at h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at this
    · rw [Finset.sum_eq_zero (fun S hS => hz S hS (fun h => hmem (h ▸ hS)))]
      positivity
  -- large supports
  have hlarge : ∑ S ∈ F.filter (fun S => t < S.card), (∑ w ∈ onS C S, A w) ^ 2
      ≤ Bg ^ 2 * goalSum C p t m := by
    calc ∑ S ∈ F.filter (fun S => t < S.card), (∑ w ∈ onS C S, A w) ^ 2
        ≤ ∑ S ∈ F.filter (fun S => t < S.card),
            Bg ^ 2 * ∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / S.card) := by
          apply Finset.sum_le_sum
          intro S hS
          exact sq_sum_le hC hp S (Finset.mem_filter.mp hS).2 A Bg
            (fun w hw => hA w (Finset.mem_filter.mp hw).1)
      _ = Bg ^ 2 * goalSum C p t m := by
          rw [← Finset.mul_sum, goalSum]
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := F.filter (fun S => t < S.card))]
          · apply Finset.sum_congr rfl
            intro S hS
            have hS' := Finset.mem_filter.mp hS
            have hSF := Finset.mem_filter.mp hS'.1
            have hset : (C.filter (fun w => t < (supp w).card ∧ (supp w).card + m < b)).filter
                (fun w => supp w = S) = onS C S := by
              ext w
              simp only [onS, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hw, _⟩, hs⟩; exact ⟨hw, hs⟩
              · rintro ⟨hw, hs⟩; exact ⟨⟨hw, by rw [hs]; exact ⟨hS'.2, hSF.2⟩⟩, hs⟩
            rw [hset]
            apply Finset.sum_congr rfl
            intro w hw
            rw [(Finset.mem_filter.mp hw).2]
          · intro w hw
            have hw' := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2⟩, hw'.1⟩
  rw [mul_add, mul_one]
  linarith

/-- **(eq:bottom)**: with `K` from (eq:goal), for all large `t`, every `b ≤ 2t + c√t`, every code
`𝒞 ∋ 0` of block distance `> t`, all laws `p` and every expansion
`C_g(S) = ∑_{w ∈ 𝒞(S)} A_w` with `|A_w| ≤ B_g √P_w`,
`∑_{b - |S| > ⌊t/2048⌋} C_g(S)² ≤ B_g² (1 + K t^{d+1/2})`. With `B_g² ≤ 72/N` this is
`O(t^{d+1/2}/N)`. -/
theorem bottom_bound (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d) (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ 2 * t + c * Real.sqrt t →
      ∀ (α : Type u) [DecidableEq α] [Fintype α] [Zero α] (C : Finset (Fin b → α))
        (p : Fin b → α → ℝ), Distance C t → (0 : Fin b → α) ∈ C → Laws p →
        ∀ (A : (Fin b → α) → ℝ) (Bg : ℝ), (∀ w ∈ C, |A w| ≤ Bg * Real.sqrt (wP p w)) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin b) => S.card + t / 2048 < b),
          (∑ w ∈ onS C S, A w) ^ 2 ≤ Bg ^ 2 * (1 + K * (t : ℝ) ^ ((d : ℝ) + 1 / 2)) := by
  obtain ⟨K, hK⟩ := goal_bound.{u} c hc d hd hcd
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  intro b hb α _ _ _ C p hC h0 hp A Bg hA
  have h1 := bottom_det hC h0 hp (t / 2048) A Bg hA
  have h2 := ht b hb α C p hC hp
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg Bg)
  rw [mul_add] at h1 ⊢
  linarith

end goal

end Leak.Codes
