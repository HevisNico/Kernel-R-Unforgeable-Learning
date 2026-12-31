import MemoryProbeMoments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Hellinger risk for independent movies

*When can one network certify a memory law for all networks?*, Theorem 6, page 22.

One outcome in `Ω` is a whole movie, so the letters inside a movie may be
dependent. The sample law is the product over independent restarts. We derive
the frequency variance from that product, keep zero-probability cells in the
alphabet, and use the square-root distance without the factor `1 / √2`.
-/

noncomputable section

namespace MemoryProbe.Sampling

open Finset Function Real

variable {Ω : Type} [Fintype Ω] {P Q : Ω → ℝ} {N : ℕ}

structure Law (P : Ω → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ P a
  total : ∑ a, P a = 1

/-- Independent movies, each with joint law `P`. -/
def iid (P : Ω → ℝ) (x : Fin N → Ω) : ℝ := ∏ i, P (x i)

theorem Law.iid (h : Law P) (N : ℕ) : Law (iid (N := N) P) :=
  ⟨fun _ => prod_nonneg fun _ _ => h.nonneg _, prod_prior_sum P h.total⟩

open Classical in
def hit (y a : Ω) : ℝ := if a = y then 1 else 0

def empirical (x : Fin N → Ω) (y : Ω) : ℝ := (∑ i, hit y (x i)) / N

omit [Fintype Ω] in
theorem empirical_nonneg (x : Fin N → Ω) (y : Ω) : 0 ≤ empirical x y := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => by unfold hit; split <;> simp

theorem empirical_law (hN : 0 < N) (x : Fin N → Ω) : Law (empirical x) := by
  refine ⟨empirical_nonneg x, ?_⟩
  unfold empirical
  rw [← sum_div, sum_comm]
  classical
  have hs (i : Fin N) : ∑ a, hit a (x i) = 1 := by
    unfold hit
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  simp [hs, hN.ne']

private def centered (P : Ω → ℝ) (y a : Ω) : ℝ := hit y a - P y

private theorem centered_mean (h : Law P) (y : Ω) :
    ∑ a, P a * centered P y a = 0 := by
  classical
  simp [centered, hit, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, h.total]

private theorem centered_variance (h : Law P) (y : Ω) :
    ∑ a, P a * (centered P y a * centered P y a) = P y * (1 - P y) := by
  classical
  have splitTerm (a : Ω) : P a * (centered P y a * centered P y a) =
      (if a = y then P y * (1 - P y) else 0) - P a * centered P y a * P y := by
    by_cases ha : a = y
    · subst a
      simp [centered, hit]
      ring
    simp [centered, hit, ha]
    ring
  simp only [splitTerm, sum_sub_distrib, ← sum_mul, centered_mean h, zero_mul, sub_zero]
  simp

/-- Replacing one coordinate by a fresh draw kills every off-diagonal term. -/
private theorem centered_pair (h : Law P) (y : Ω) (i j : Fin N) :
    ∑ x : Fin N → Ω, iid P x * (centered P y (x i) * centered P y (x j)) =
      if i = j then P y * (1 - P y) else 0 := by
  unfold iid
  rw [resample P h.total i (fun x => centered P y (x i) * centered P y (x j))]
  by_cases hij : i = j
  · subst j
    simp only [update_self, centered_variance h, ← sum_mul, prod_prior_sum P h.total,
      one_mul, ite_true]
  · simp only [update_self, update_of_ne (Ne.symm hij), ← mul_assoc, ← sum_mul,
      centered_mean h, zero_mul, mul_zero, sum_const_zero, ite_eq_right hij]

private theorem sum_centered_sq (h : Law P) (y : Ω) (N : ℕ) :
    ∑ x : Fin N → Ω, iid P x * (∑ i, centered P y (x i)) ^ 2 =
      N * (P y * (1 - P y)) := by
  have expansion (x : Fin N → Ω) :
      iid P x * (∑ i, centered P y (x i)) ^ 2 =
        ∑ i, ∑ j, iid P x * (centered P y (x i) * centered P y (x j)) := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp only [expansion]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  simp [centered_pair h]

/-- The frequency variance, derived for every cell of a finite sample. -/
theorem frequency_variance (h : Law P) (hN : 0 < N) (y : Ω) :
    ∑ x : Fin N → Ω, iid P x * (empirical x y - P y) ^ 2 = P y * (1 - P y) / N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have centered_count (x : Fin N → Ω) :
      empirical x y - P y = (∑ i, centered P y (x i)) / N := by
    rw [eq_div_iff hn.ne']
    simp only [empirical, centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hn.ne']
    rw [mul_comm (P y)]
  simp only [centered_count, div_pow, ← mul_div_assoc, ← sum_div, sum_centered_sq h]
  field_simp

/-- Unscaled Hellinger distance on the movie alphabet. -/
def hellinger (P Q : Ω → ℝ) : ℝ := √(∑ y, (√(P y) - √(Q y)) ^ 2)

theorem hellinger_nonneg (P Q : Ω → ℝ) : 0 ≤ hellinger P Q := sqrt_nonneg _

theorem hellinger_sq (P Q : Ω → ℝ) :
    hellinger P Q ^ 2 = ∑ y, (√(P y) - √(Q y)) ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem hellinger_comm (P Q : Ω → ℝ) : hellinger P Q = hellinger Q P := by
  unfold hellinger
  exact congrArg sqrt (sum_congr rfl fun _ _ => sub_sq_comm _ _)

theorem hellinger_triangle (P Q R : Ω → ℝ) :
    hellinger P R ≤ hellinger P Q + hellinger Q R := by
  let f (y : Ω) := √(P y) - √(Q y)
  let g (y : Ω) := √(Q y) - √(R y)
  have he (y : Ω) : (√(P y) - √(R y))^2 = (f y)^2 + (g y)^2 + 2 * (f y * g y) := by
    unfold f g
    ring
  apply sqrt_le_iff.mpr
  refine ⟨add_nonneg (hellinger_nonneg _ _) (hellinger_nonneg _ _), ?_⟩
  simp only [he, sum_add_distrib, ← mul_sum]
  have h : ∑ y, f y * g y ≤ hellinger P Q * hellinger Q R :=
    Real.sum_mul_le_sqrt_mul_sqrt univ f g
  calc
    _ ≤ (hellinger P Q)^2 + (hellinger Q R)^2 + 2 * (hellinger P Q * hellinger Q R) := by
      rw [hellinger_sq, hellinger_sq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
    _ = _ := by ring

private theorem sqrt_cell {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (√q - √p)^2 ≤ (q - p)^2 / p := by
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (√q - √p)^2 * (√q + √p)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc
        p = √p ^ 2 := (sq_sqrt hp.le).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left (sqrt_nonneg _)) _
    _ = (q - p)^2 := by rw [← mul_pow, mul_comm (√q - √p), ← sq_sub_sq, sq_sqrt hq, sq_sqrt hp.le]

private theorem cell_risk (h : Law P) (hN : 0 < N) (y : Ω) :
    ∑ x : Fin N → Ω, iid P x * (√(empirical x y) - √(P y)) ^ 2 ≤ 1 / N := by
  rcases (h.nonneg y).eq_or_lt with hz | hp
  · have zero := frequency_variance h hN y
    rw [← hz, zero_mul, zero_div] at zero
    have hz' := (sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg ((h.iid N).nonneg x) (sq_nonneg (empirical x y - 0)))).mp zero
    have cell (x : Fin N → Ω) : iid P x * (√(empirical x y) - √(P y)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (hz' x (mem_univ x)) with h0 | h0
      · rw [h0, zero_mul]
      · simp [← hz, sub_eq_zero.mp (sq_eq_zero_iff.mp h0)]
    rw [sum_eq_zero (fun x _ => cell x)]
    positivity
  calc
    _ ≤ ∑ x : Fin N → Ω, iid P x * ((empirical x y - P y)^2 / P y) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sqrt_cell hp (empirical_nonneg x y))
        ((h.iid N).nonneg x)
    _ = (1 - P y) / N := by
      simp only [← mul_div_assoc, ← sum_div, frequency_variance h hN]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ hp.le) (Nat.cast_nonneg _)

/-- Page 22, empirical squared Hellinger bound. For an alphabet of `L` letters
at each of `3m` positions one can take `Ω = Fin (3*m) → Fin L`. -/
theorem empirical_risk (h : Law P) (hN : 0 < N) :
    ∑ x : Fin N → Ω, iid P x * hellinger (empirical x) P ^ 2 ≤ Fintype.card Ω / (N : ℝ) := by
  simp only [hellinger_sq, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Ω, (1 : ℝ) / N := sum_le_sum fun y _ => cell_risk h hN y
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]


/-! ## The empirical distance test, including systematic error -/

/-- The sharp alphabet count for a three-frame movie with `m` edges. -/
theorem movie_risk {m L : ℕ} {p : (Fin (3*m) → Fin L) → ℝ} (h : Law p) (hN : 0 < N) :
    ∑ x : Fin N → (Fin (3*m) → Fin L), iid p x * hellinger (empirical x) p ^ 2 ≤
      (L : ℝ) ^ (3*m) / N := by
  simpa [Fintype.card_fun] using empirical_risk h hN

open Classical in
def risk (P : Ω → ℝ) (bad : (Fin N → Ω) → Prop) : ℝ :=
  ∑ x, if bad x then iid P x else 0

def radius (Ω : Type) [Fintype Ω] (N : ℕ) (α ξ : ℝ) : ℝ :=
  √((Fintype.card Ω : ℝ) / (N * α)) + ξ

/-- Markov bound for any error event impossible within the stated radius of
the intended law `Q`. The actual samples are drawn independently from `P`. -/
theorem risk_le (h : Law P) (hN : 0 < N) {α ξ : ℝ} (ha : 0 < α)
    (bias : hellinger P Q ≤ ξ) (bad : (Fin N → Ω) → Prop)
    (safe : ∀ x, hellinger (empirical x) Q ≤ radius Ω N α ξ → ¬ bad x) :
    risk P bad ≤ α := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨y, _, _⟩ := exists_ne_zero_of_sum_ne_zero (h.total.trans_ne one_ne_zero)
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
  let r := √((Fintype.card Ω : ℝ) / (N * α))
  have hr : r ^ 2 = (Fintype.card Ω : ℝ) / (N * α) :=
    sq_sqrt (div_pos hc (mul_pos hn ha)).le
  have hrpos : 0 < r ^ 2 := hr.symm ▸ div_pos hc (mul_pos hn ha)
  apply le_of_mul_le_mul_right _ hrpos
  calc
    _ ≤ ∑ x : Fin N → Ω, iid P x * hellinger (empirical x) P ^ 2 := by
      rw [risk, sum_mul]
      refine sum_le_sum fun x _ => ?_
      split
      · next hx =>
          have lt : r < hellinger (empirical x) P := by
            by_contra! hle
            exact safe x ((hellinger_triangle _ P _).trans (add_le_add hle bias)) hx
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) lt.le _)
            ((h.iid N).nonneg x)
      · rw [zero_mul]
        exact mul_nonneg ((h.iid N).nonneg x) (sq_nonneg _)
    _ ≤ _ := (empirical_risk h hN).trans_eq (by rw [hr]; field_simp)

/-- Infimum over exact null laws. No minimizing representative is required. -/
def distance (S : Set (Ω → ℝ)) (P : Ω → ℝ) : ℝ := sInf (hellinger P '' S)

theorem distance_le {S : Set (Ω → ℝ)} (h : Q ∈ S) (P : Ω → ℝ) :
    distance S P ≤ hellinger P Q := by
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  exact ⟨0, by rintro _ ⟨R, _, rfl⟩; exact hellinger_nonneg _ _⟩

theorem distance_triangle {S : Set (Ω → ℝ)} (hs : S.Nonempty) (Q R : Ω → ℝ) :
    distance S Q ≤ hellinger Q R + distance S R := by
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_csInf (hs.image _)
  rintro _ ⟨T, ht, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  exact (distance_le ht Q).trans (hellinger_triangle Q R T)

/-- Both errors of the same test. The null is accepted at the threshold.
A separation from the entire null larger than twice the radius suffices. -/
theorem distance_test (h : Law P) (hN : 0 < N) {α ξ : ℝ} (ha : 0 < α)
    (bias : hellinger P Q ≤ ξ) {S : Set (Ω → ℝ)} (hs : S.Nonempty) :
    (Q ∈ S → risk P (fun x : Fin N → Ω => radius Ω N α ξ < distance S (empirical x)) ≤ α) ∧
    (2 * radius Ω N α ξ < distance S Q →
      risk P (fun x : Fin N → Ω => distance S (empirical x) ≤ radius Ω N α ξ) ≤ α) := by
  constructor
  · intro h0
    exact risk_le h hN ha bias _ fun x hx => ((distance_le h0 _).trans hx).not_gt
  · intro h1
    apply risk_le h hN ha bias
    intro x hx accept
    have hu := distance_triangle hs Q (empirical x)
    rw [hellinger_comm Q] at hu
    exact h1.not_ge (hu.trans ((add_le_add hx accept).trans_eq (two_mul _).symm))


/-- The inverse-square sample bound given the paper's linear separation
estimate. This statement isolates that geometric input from sampling. -/
theorem inverse_square_test (h : Law P) (hN : 0 < N) {α C γ : ℝ} (ha : 0 < α)
    (hC : 0 < C) (hg : 0 < γ) {S : Set (Ω → ℝ)} (hs : S.Nonempty)
    (large : 4 * Fintype.card Ω * C ^ 2 / (α * γ ^ 2) < N) :
    (P ∈ S → risk P (fun x : Fin N → Ω => radius Ω N α 0 < distance S (empirical x)) ≤ α) ∧
    (γ ≤ C * distance S P →
      risk P (fun x : Fin N → Ω => distance S (empirical x) ≤ radius Ω N α 0) ≤ α) := by
  have self : hellinger P P ≤ 0 := by simp [hellinger]
  obtain ⟨null, alt⟩ := distance_test h hN ha self hs
  refine ⟨null, fun sep => alt ?_⟩
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrad : radius Ω N α 0 < γ / (2 * C) := by
    rw [radius, add_zero, Real.sqrt_lt' (by positivity)]
    field_simp at large ⊢
    linarith
  apply lt_of_mul_lt_mul_left _ hC.le
  exact (show C * (2 * radius Ω N α 0) < γ by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hrad]).trans_le sep

end MemoryProbe.Sampling
