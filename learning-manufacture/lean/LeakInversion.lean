module

public import LeakPullback
public import Mathlib.Algebra.BigOperators.Field

/-! Fourier inversion with the read vector retained (§vector), for balanced reads. For a
function `D` of the index with values in `F^j`,
`Pr[D = a, Z = z] - 2^{-j} Pr[Z = z] = 2^{-j} Σ_{s ≠ ∅} χ_s(a) E[χ_s(D) 1[Z = z]]`.
Cauchy–Schwarz and Parseval bound both distances of Theorem 1 by the coefficients
`W_s(w) = E (-1)^{Σ_{i ∈ s} D_i} χ_w(Z)` of the nonzero characters of `D`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

/-! ### Cauchy–Schwarz shapes -/

theorem sum_abs_le_sqrt {J : Type} [Fintype J] (G : J → ℝ) :
    ∑ a, |G a| ≤ Real.sqrt (Fintype.card J) * Real.sqrt (∑ a, G a ^ 2) := by
  have h := abs_sum_mul_le (fun _ : J => (1:ℝ)) (fun a => |G a|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  exact (le_abs_self _).trans h

theorem sum_sqrt_le {J : Type} [Fintype J] (H : J → ℝ) (hH : ∀ a, 0 ≤ H a) :
    ∑ a, Real.sqrt (H a) ≤ Real.sqrt (Fintype.card J) * Real.sqrt (∑ a, H a) := by
  have h := sum_abs_le_sqrt (fun a => Real.sqrt (H a))
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hH _)] at h
  exact h

/-- The indicator `1[P]`, decided classically as in `prob`. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; split_ifs <;> simp_all

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

/-- `Σ_z 1[y = z] f(z) = f(y)`. -/
theorem sum_ind_mul {α : Type} [Fintype α] (y : α) (f : α → ℝ) :
    ∑ z, ind (y = z) * f z = f y := by
  rw [sum_eq_single y (fun b _ hb => by unfold ind; rw [ite_eq_right (Ne.symm hb), zero_mul])
    (fun h => absurd (mem_univ _) h)]
  unfold ind; rw [ite_eq_left rfl, one_mul]

/-- `1[w = a] = 2^{-j} Σ_s χ_s(w) χ_s(a)`. -/
theorem indicator_eq {j : ℕ} (w a : Fin j → F) :
    ind (w = a) = (∑ s, chi s w * chi s a) / 2 ^ j := by
  unfold ind
  rw [sum_chi_chi, Fintype.card_fin]
  split_ifs <;> simp

/-- `Σ_a |2^{-j} Σ_s χ_s(a) c_s| ≤ (Σ_s c_s²)^{1/2}`. -/
theorem sum_abs_char {j : ℕ} (c : Finset (Fin j) → ℝ) :
    ∑ a : Fin j → F, |(∑ s, chi s a * c s) / 2 ^ j| ≤ Real.sqrt (∑ s, c s ^ 2) := by
  refine (sum_abs_le_sqrt _).trans (le_of_eq ?_)
  have hp : ∑ a : Fin j → F, (∑ s, c s * chi s a) ^ 2 = 2 ^ j * ∑ s, c s ^ 2 := by
    have := parseval_sum (ι := Fin j) c
    rw [Fintype.card_fin] at this
    convert this using 2
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  have hcard : Fintype.card (Fin j → F) = 2 ^ j := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h1 : ∑ a : Fin j → F, ((∑ s, chi s a * c s) / 2 ^ j) ^ 2 =
      (∑ a : Fin j → F, (∑ s, c s * chi s a) ^ 2) / (2 ^ j) ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [div_pow]
    congr 2
    exact sum_congr rfl fun s _ => mul_comm _ _
  rw [h1, hp, hcard, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  field_simp

/-! ### Laws are probability laws -/

/-- Total variation between two probability laws is at most one. -/
theorem tv_le_one {α : Type} [Fintype α] {P Q : α → ℝ} (hP : ∀ a, 0 ≤ P a)
    (hQ : ∀ a, 0 ≤ Q a) (hP1 : ∑ a, P a = 1) (hQ1 : ∑ a, Q a = 1) : tv P Q ≤ 1 := by
  unfold tv
  have : ∑ a, |P a - Q a| ≤ ∑ a, (P a + Q a) :=
    sum_le_sum fun a _ => (abs_sub _ _).trans (by rw [abs_of_nonneg (hP a),
      abs_of_nonneg (hQ a)])
  rw [sum_add_distrib, hP1, hQ1] at this
  linarith

section Laws
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U)

omit [Fintype ι] [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U] in
theorem prob_eq (P : X → U → Prop) : prob P = 𝔼 x, 𝔼 u, ind (P x u) := rfl

omit [Fintype ι] [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U] in
theorem prob_nonneg (P : X → U → Prop) : 0 ≤ prob P := by
  rw [prob_eq]
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nonneg _

omit [Fintype ι] [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U] in
theorem sum_prob [Nonempty X] [Nonempty U] {β : Type} [Fintype β] (G : X → U → β) :
    ∑ p, prob (fun x u => G x u = p) = 1 := by
  have h1 : ∀ x u, ∑ p, ind (G x u = p) = 1 := fun x u => by
    simpa using sum_ind_mul (G x u) (fun _ => 1)
  simp_rw [prob_eq, ← expect_sum_comm, h1]
  simp

omit [Fintype ι] in
theorem law_nonneg (z : ι → F) : 0 ≤ S.law z := prob_nonneg _

theorem sum_law : ∑ z, S.law z = 1 := sum_prob _

theorem sum_jointLaw {Y : Type} [Fintype Y] (D : X → Y) : ∑ p, S.jointLaw D p = 1 := by
  have h := sum_prob (fun x u => (D x, S.read x u))
  refine (sum_congr rfl fun p _ => ?_).trans h
  unfold System.jointLaw
  congr 1; ext x u; rw [Prod.ext_iff]

end Laws

/-! ### Inversion -/

section Inversion
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U) {j : ℕ} (D : X → (Fin j → F))

/-- `c_s(z) = E χ_s(D) 1[Z = z]`. -/
def cell (s : Finset (Fin j)) (z : ι → F) : ℝ :=
  𝔼 x, 𝔼 u, chi s (D x) * ind (S.read x u = z)

/-- The character sum `Σ_{i ∈ s} D_i` of the index bits. -/
def charSign (s : Finset (Fin j)) (x : X) : F := ∑ i ∈ s, D x i

/-- The cell with the trivial character removed. -/
def cell' (s : Finset (Fin j)) (z : ι → F) : ℝ := if s = ∅ then 0 else cell S D s z

omit [Fintype ι] in
theorem cell_empty (z : ι → F) : cell S D ∅ z = S.law z := by
  simp [cell, chi, System.law, prob_eq]

omit [Fintype ι] in
theorem joint_inversion (a : Fin j → F) (z : ι → F) :
    S.jointLaw D (a, z) = (∑ s, chi s a * cell S D s z) / 2 ^ j := by
  have h : ∀ x u, ind (D x = a ∧ S.read x u = z) =
      (∑ s, chi s a * (chi s (D x) * ind (S.read x u = z))) / 2 ^ j := by
    intro x u
    rw [ind_and, indicator_eq, div_mul_eq_mul_div, sum_mul]
    congr 1; exact sum_congr rfl fun s _ => by ring
  simp only [System.jointLaw, prob_eq, cell]
  simp_rw [h, ← expect_div, expect_sum_comm, ← mul_expect]

omit [Fintype ι] in
/-- The inversion formula with the uniform part removed. -/
theorem joint_sub (a : Fin j → F) (z : ι → F) :
    S.jointLaw D (a, z) - S.law z / 2 ^ j = (∑ s, chi s a * cell' S D s z) / 2 ^ j := by
  rw [joint_inversion, ← sub_div]
  congr 1
  have h : ∀ s, chi s a * cell S D s z =
      chi s a * cell' S D s z + if s = ∅ then S.law z else 0 := fun s => by
    unfold cell'
    split_ifs with hs
    · subst hs; simp [chi, cell_empty]
    · ring
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The coefficient of a character is the Walsh transform of its cell. -/
theorem corr_eq_cell (s : Finset (Fin j)) (w : Finset ι) :
    corr S (charSign D s) w = ∑ z, cell S D s z * chi w z := by
  unfold corr cell
  have h : ∀ x u, sign (charSign D s x) * chi w (S.read x u) =
      ∑ z, (chi s (D x) * ind (S.read x u = z)) * chi w z := fun x u => by
    simp_rw [mul_assoc, ← mul_sum, sum_ind_mul]
    rw [charSign, chi_eq_sign s (D x)]
  simp_rw [h, expect_sum_comm, ← expect_mul]

/-- Parseval for a cell: `Σ_z c_s(z)² = 2^{-b} Σ_w W_s(w)²`. -/
theorem sum_cell_sq (s : Finset (Fin j)) :
    ∑ z, cell S D s z ^ 2 = (∑ w, corr S (charSign D s) w ^ 2) / 2 ^ Fintype.card ι := by
  have h := walsh_parseval (cell S D s)
  have hw : ∀ w, walsh (cell S D s) w = corr S (charSign D s) w / 2 ^ Fintype.card ι :=
    fun w => by rw [walsh, corr_eq_cell]
  simp_rw [hw, div_pow, ← sum_div] at h
  have h2 : (2:ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp at h
  rw [eq_div_iff h2]
  linarith

theorem sum_cell'_sq (s : Finset (Fin j)) :
    ∑ z, cell' S D s z ^ 2 =
      if s = ∅ then 0 else (∑ w, corr S (charSign D s) w ^ 2) / 2 ^ Fintype.card ι := by
  unfold cell'
  split_ifs
  · simp
  · exact sum_cell_sq S D s

/-- (eq:multi) for balanced reads, before the field estimates:
`TV((D,Z),(U_j,Z)) ≤ ½ (Σ_{s ≠ ∅} Σ_w W_s(w)²)^{1/2}`. -/
theorem multi_tv :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) ≤
      Real.sqrt (∑ s with s ≠ ∅, ∑ w, corr S (charSign D s) w ^ 2) / 2 := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [Fintype.sum_prod_type, sum_comm]
  have hz : ∀ z : ι → F, ∑ a : Fin j → F, |S.jointLaw D (a, z) - S.law z / 2 ^ j| ≤
      Real.sqrt (∑ s, cell' S D s z ^ 2) := fun z => by
    simp_rw [joint_sub]
    exact sum_abs_char _
  refine (sum_le_sum fun z _ => hz z).trans ?_
  refine (sum_sqrt_le _ fun z => sum_nonneg fun s _ => sq_nonneg _).trans (le_of_eq ?_)
  have hsum : ∑ z, ∑ s, cell' S D s z ^ 2 =
      (∑ s with s ≠ ∅, ∑ w, corr S (charSign D s) w ^ 2) / 2 ^ Fintype.card ι := by
    conv_lhs => rw [sum_comm]
    rw [sum_filter, sum_div]
    exact sum_congr rfl fun s _ => by rw [sum_cell'_sq]; split_ifs <;> simp_all
  rw [hsum, card_cube, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  field_simp

/-- (eq:fiber) for balanced reads, before the field estimates: if `D` is uniform then
`TV(L(Z | D = a), L(Z)) ≤ ½ Σ_{s ≠ ∅} (Σ_w W_s(w)²)^{1/2}`. -/
theorem fiber_tv (a : Fin j → F) (hD : prob (fun x (_ : U) => D x = a) = 1 / 2 ^ j) :
    tv (S.condLaw D a) S.law ≤
      (∑ s with s ≠ ∅, Real.sqrt (∑ w, corr S (charSign D s) w ^ 2)) / 2 := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h2 : (2:ℝ) ^ j ≠ 0 := by positivity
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
    _ ≤ ∑ s, Real.sqrt (2 ^ Fintype.card ι) * Real.sqrt (∑ z, cell' S D s z ^ 2) :=
        sum_le_sum fun s _ => by
          have := sum_abs_le_sqrt (cell' S D s)
          rwa [card_cube, Nat.cast_pow, Nat.cast_ofNat] at this
    _ = ∑ s with s ≠ ∅, Real.sqrt (∑ w, corr S (charSign D s) w ^ 2) := by
        rw [sum_filter]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_cell'_sq]
        by_cases hs : s = ∅
        · simp [hs]
        · rw [ite_eq_right hs, ite_eq_left hs, ← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp

end Inversion

end Leak.Vector
