module

public import LeakInversion

/-! Fourier inversion with the read vector retained, for arbitrary (biased) tables (§vector).
For each nonzero character `s` of `D`, the signed measure `c_s(z) = E (-1)^{Σ_{i ∈ s} D_i}
1[Z = z]` equals `ρ(z) V_s(z)` by (eq:density). Given any split `c_s = w F_s + R_s` against a
probability law `w` (the product law `ρ` in the paper, (eq:spliterr)),
`TV((D,Z),(U_j,Z)) ≤ ½ (Σ_{s≠∅} ‖F_s‖²_{2,w})^{1/2} + ½ Σ_{s≠∅} ‖R_s‖₁` and, for uniform `D`,
`TV(L(Z | D = a), L(Z)) ≤ ½ Σ_{s≠∅} (‖F_s‖_{2,w} + ‖R_s‖₁)`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

/-- Weighted Cauchy–Schwarz: `Σ w h ≤ (Σ w)^{1/2} (Σ w h²)^{1/2}`. -/
theorem weighted_cs {J : Type} [Fintype J] (w h : J → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a, w a * h a ≤ Real.sqrt (∑ a, w a) * Real.sqrt (∑ a, w a * h a ^ 2) := by
  have hc := abs_sum_mul_le (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * h a)
  have h1 : ∀ a, Real.sqrt (w a) * (Real.sqrt (w a) * h a) = w a * h a := fun a => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw a)]
  have h2 : ∀ a, Real.sqrt (w a) ^ 2 = w a := fun a => Real.sq_sqrt (hw a)
  have h3 : ∀ a, (Real.sqrt (w a) * h a) ^ 2 = w a * h a ^ 2 := fun a => by
    rw [mul_pow, h2]
  simp only [h1, h2, h3] at hc
  exact (le_abs_self _).trans hc

section Split
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U) {j : ℕ} (D : X → (Fin j → F))
  (w : (ι → F) → ℝ) (Fs Rs : Finset (Fin j) → (ι → F) → ℝ)

/-- (eq:multi) from a split of the nonzero characters:
`TV((D,Z),(U_j,Z)) ≤ ½ (Σ_{s≠∅} ‖F_s‖²_{2,w})^{1/2} + ½ Σ_{s≠∅} ‖R_s‖₁`. -/
theorem multi_tv_split (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hsplit : ∀ s, s ≠ ∅ → ∀ z, cell S D s z = w z * Fs s z + Rs s z) :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) ≤
      Real.sqrt (∑ s with s ≠ ∅, ∑ z, w z * Fs s z ^ 2) / 2 +
        (∑ s with s ≠ ∅, ∑ z, |Rs s z|) / 2 := by
  set F' : Finset (Fin j) → (ι → F) → ℝ := fun s z => if s = ∅ then 0 else Fs s z
  set R' : Finset (Fin j) → (ι → F) → ℝ := fun s z => if s = ∅ then 0 else Rs s z
  have hc : ∀ s z, cell' S D s z = w z * F' s z + R' s z := fun s z => by
    simp only [cell', F', R']
    split_ifs with hs
    · ring
    · exact hsplit s hs z
  unfold tv
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [Fintype.sum_prod_type, sum_comm]
  have hz : ∀ z : ι → F, ∑ a : Fin j → F, |S.jointLaw D (a, z) - S.law z / 2 ^ j| ≤
      w z * Real.sqrt (∑ s, F' s z ^ 2) + ∑ s, |R' s z| := fun z => by
    simp_rw [joint_sub, hc]
    have hsplit' : ∀ a : Fin j → F, |(∑ s, chi s a * (w z * F' s z + R' s z)) / 2 ^ j| ≤
        w z * |(∑ s, chi s a * F' s z) / 2 ^ j| + (∑ s, |R' s z|) / 2 ^ j := fun a => by
      have he : (∑ s, chi s a * (w z * F' s z + R' s z)) / 2 ^ j =
          w z * ((∑ s, chi s a * F' s z) / 2 ^ j) + (∑ s, chi s a * R' s z) / 2 ^ j := by
        rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
        congr 1; exact sum_congr rfl fun s _ => by ring
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_mul, abs_of_nonneg (hw0 z)]
      · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ j)]
        refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
          (le_of_eq (sum_congr rfl fun s _ => ?_))) (by positivity)
        rw [abs_mul, abs_chi, one_mul]
    refine (sum_le_sum fun a _ => hsplit' a).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_abs_char _) (hw0 z)) (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine (sum_le_sum fun z _ => hz z).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (weighted_cs w _ hw0).trans (le_of_eq ?_)
    rw [hw1, Real.sqrt_one, one_mul]
    congr 1
    simp_rw [Real.sq_sqrt (sum_nonneg fun s _ => sq_nonneg (F' s _)), mul_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [F']
    split_ifs with h1 h2 <;> simp_all
  · rw [sum_comm, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [R']
    split_ifs with h1 h2 <;> simp_all

/-- (eq:fiber) from a split of the nonzero characters: for uniform `D`,
`TV(L(Z | D = a), L(Z)) ≤ ½ Σ_{s≠∅} (‖F_s‖_{2,w} + ‖R_s‖₁)`. -/
theorem fiber_tv_split (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hsplit : ∀ s, s ≠ ∅ → ∀ z, cell S D s z = w z * Fs s z + Rs s z)
    (a : Fin j → F) (hD : prob (fun x (_ : U) => D x = a) = 1 / 2 ^ j) :
    tv (S.condLaw D a) S.law ≤
      (∑ s with s ≠ ∅, (Real.sqrt (∑ z, w z * Fs s z ^ 2) + ∑ z, |Rs s z|)) / 2 := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hc : ∀ z, S.condLaw D a z - S.law z = ∑ s, chi s a * cell' S D s z := fun z => by
    have := joint_sub S D a z
    unfold System.condLaw
    rw [hD]
    field_simp at this ⊢
    linarith
  simp_rw [hc]
  calc ∑ z, |∑ s, chi s a * cell' S D s z|
      ≤ ∑ z, ∑ s, |cell' S D s z| := sum_le_sum fun z _ =>
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun s _ => by
          rw [abs_mul, abs_chi, one_mul]))
    _ = ∑ s, ∑ z, |cell' S D s z| := sum_comm
    _ ≤ ∑ s with s ≠ ∅, (Real.sqrt (∑ z, w z * Fs s z ^ 2) + ∑ z, |Rs s z|) := by
        rw [sum_filter]
        refine sum_le_sum fun s _ => ?_
        by_cases hs : s = ∅
        · simp [cell', hs]
        · rw [ite_eq_left hs]
          have hcs : ∀ z, cell' S D s z = w z * Fs s z + Rs s z := fun z => by
            simp only [cell', ite_eq_right hs]; exact hsplit s hs z
          simp_rw [hcs]
          calc ∑ z, |w z * Fs s z + Rs s z| ≤ ∑ z, (w z * |Fs s z| + |Rs s z|) :=
                sum_le_sum fun z _ => (abs_add_le _ _).trans (by
                  rw [abs_mul, abs_of_nonneg (hw0 z)])
            _ = ∑ z, w z * |Fs s z| + ∑ z, |Rs s z| := sum_add_distrib
            _ ≤ Real.sqrt (∑ z, w z * Fs s z ^ 2) + ∑ z, |Rs s z| := by
                refine add_le_add ((weighted_cs w _ hw0).trans (le_of_eq ?_)) le_rfl
                rw [hw1, Real.sqrt_one, one_mul]
                simp_rw [sq_abs]

/-- The paper's final count: with `‖F_s‖_{2,w} ≤ δ` and `‖R_s‖₁ ≤ κ` for every nonzero
character, (eq:multi) costs `½ 2^{j/2} δ + 2^{j-1} κ` and (eq:fiber) costs `2^{j-1}(δ + κ)`. -/
theorem split_bounds (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (hsplit : ∀ s, s ≠ ∅ → ∀ z, cell S D s z = w z * Fs s z + Rs s z) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hF : ∀ s, s ≠ ∅ → Real.sqrt (∑ z, w z * Fs s z ^ 2) ≤ δ)
    (hR : ∀ s, s ≠ ∅ → ∑ z, |Rs s z| ≤ κ) :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) ≤
        Real.sqrt (2 ^ j) * δ / 2 + 2 ^ j * κ / 2 ∧
      ∀ a, prob (fun x (_ : U) => D x = a) = 1 / 2 ^ j →
        tv (S.condLaw D a) S.law ≤ 2 ^ j * (δ + κ) / 2 := by
  have hcard : ((univ.filter fun s : Finset (Fin j) => s ≠ ∅).card : ℝ) ≤ 2 ^ j := by
    have : (univ.filter fun s : Finset (Fin j) => s ≠ ∅).card ≤ 2 ^ j := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast this
  have hcount : ∀ (G : Finset (Fin j) → ℝ) (c : ℝ), 0 ≤ c → (∀ s, s ≠ ∅ → G s ≤ c) →
      ∑ s with s ≠ ∅, G s ≤ 2 ^ j * c := fun G c hc hG => by
    have h := sum_le_card_nsmul (univ.filter fun s : Finset (Fin j) => s ≠ ∅) G c
      (fun s hs => hG s (mem_filter.1 hs).2)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcard hc)
  constructor
  · refine (multi_tv_split S D w Fs Rs hw0 hw1 hsplit).trans (add_le_add ?_ ?_)
    · have h2 : ∑ s with s ≠ ∅, ∑ z, w z * Fs s z ^ 2 ≤ 2 ^ j * δ ^ 2 :=
        hcount _ _ (sq_nonneg _) fun s hs => (Real.sqrt_le_left hδ).1 (hF s hs)
      have h3 : Real.sqrt (2 ^ j * δ ^ 2) = Real.sqrt (2 ^ j) * δ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
      rw [← h3]
      gcongr
    · gcongr
      exact hcount _ _ hκ hR
  · intro a hD
    refine (fiber_tv_split S D w Fs Rs hw0 hw1 hsplit a hD).trans ?_
    gcongr
    exact hcount _ _ (add_nonneg hδ hκ) fun s hs => add_le_add (hF s hs) (hR s hs)

end Split

end Leak.Vector
