import IrrevMatrixNoise

/-!
# Deleting short dependencies with an `η`-fraction of rows

Paragraph "Deleting short dependencies" of the proof of Lemma 4 in `capacity.tex` (PR 126), in
the abstract counting setting of `IrrevMatrix` (rows `R`, columns `Col`, allowed pattern, an
auxiliary graph `G` on the rows joining rows that share an allowed column).

The first wave (`Irrev.Matrix.exists_rows_independent`, Lemma 5 of `arrow.tex`) keeps at least
half of the rows. Here the expected number of connected zero sums is compared with `η M` instead
of `M / 2`, so that only an `η`-fraction of the rows is deleted:

* `exists_rows_independent_of_sum_le_eta`: if `∑_{h=1}^k Δ^{2(h-1)} 2^{-uh} ≤ η`, some supported
  matrix keeps a set `T` of at least `(1 - η) M` rows in which every set of at most `k` rows is
  independent over `ZMod 2`.
* `sum_le_of_logb_eta`: the paper's condition `u ≥ 2 log₂ Δ + log₂ (4/η)` (`0 < η ≤ 1`) makes
  the series at most `η / 3`, in particular `< η`.
* `exists_rows_independent_eta`: the combination (the abstract form of the deletion step of
  Lemma 4).
-/

open Finset
open Irrev.Matrix

namespace Irrev
namespace Cap
namespace Pack

section Abstract

variable {R Col : Type*} [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col]
  (allowed : R → Col → Prop) [∀ i c, Decidable (allowed i c)] (G : SimpleGraph R)

/-- **Deletion step, `η`-fraction form.** Suppose two distinct rows sharing an allowed column are
adjacent in `G` (`hsep`), `G` has maximum degree at most `Δ` (`hdeg`), every connected set `S` of
at most `k` rows has at least `u * #S` allowed columns (`hexp`), and
`∑_{l=1}^k Δ^{2(l-1)} 2^{-ul} ≤ η`. Then some matrix supported on the pattern has a set `T` of at
least `(1 - η) M` rows (`M = |R|`) in which no nonempty set of at most `k` rows sums to zero, so
every set of at most `k` rows of `T` is linearly independent over `ZMod 2`. -/
theorem exists_rows_independent_of_sum_le_eta [DecidableRel G.Adj] {Δ k : ℕ} {u η : ℝ}
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S))
    (hsmall : ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l ≤ η) :
    ∃ A : R → Col → ZMod 2, Supported allowed A ∧ ∃ T : Finset R,
      (1 - η) * Fintype.card R ≤ #T ∧ (∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, A i ≠ 0) ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) := by
  set M := Fintype.card R
  set N := Fintype.card (Entry allowed → ZMod 2)
  let bad : (Entry allowed → ZMod 2) → Finset (Finset R) := fun X =>
    {S ∈ smallConn G k | ∑ i ∈ S, fill allowed X i = 0}
  have hdc : ∑ X, #(bad X) = ∑ S ∈ smallConn G k,
      #{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} := by
    simp only [bad, Finset.card_filter]
    exact Finset.sum_comm
  have hbound := sum_card_zeroSum_le allowed G hdeg hexp (k := k)
  have hreal : (∑ X : Entry allowed → ZMod 2, (#(bad X) : ℝ)) ≤
      ∑ _X : Entry allowed → ZMod 2, (M : ℝ) * η := by
    have hcast : (∑ X : Entry allowed → ZMod 2, (#(bad X) : ℝ)) =
        ∑ S ∈ smallConn G k,
          (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) := by
      exact_mod_cast hdc
    rw [hcast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM : (0 : ℝ) ≤ M := by positivity
    have hN : (0 : ℝ) ≤ N := by positivity
    calc _ ≤ (N : ℝ) * (M * ∑ l ∈ Icc 1 k,
          (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l) := hbound
      _ ≤ (N : ℝ) * (M * η) := by gcongr
  obtain ⟨X, -, hX⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hreal
  have hpick : ∀ S ∈ bad X, S.Nonempty := fun S hS => by
    simp only [bad, smallConn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact hS.1.1.1
  let D : Finset R := (bad X).attach.image (fun S => (hpick S.1 S.2).choose)
  have hDcard : #D ≤ #(bad X) := Finset.card_image_le.trans (by simp)
  let T : Finset R := Finset.univ \ D
  have hTcard : (1 - η) * M ≤ #T := by
    have h1 : #T + #D = M := by
      simp only [T, M]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D), Finset.card_univ]
    have h1R : (#T : ℝ) + #D = M := by exact_mod_cast h1
    have h2 : (#D : ℝ) ≤ #(bad X) := by exact_mod_cast hDcard
    nlinarith
  have hnozero : ∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, fill allowed X i ≠ 0 := by
    intro S hST hSne hSk h0
    obtain ⟨P, hPS, hPconn, hP0⟩ :=
      exists_connected_zeroSum allowed G (fill_supported allowed X) hsep hSne h0
    have hPbad : P ∈ bad X := by
      simp only [bad, smallConn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hPconn, (Finset.card_le_card hPS).trans hSk⟩, hP0⟩
    have hmem : (hpick P hPbad).choose ∈ P := (hpick P hPbad).choose_spec
    have hD : (hpick P hPbad).choose ∈ D :=
      Finset.mem_image.2 ⟨⟨P, hPbad⟩, Finset.mem_attach _ _, rfl⟩
    have hT := hST (hPS hmem)
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT
    exact hT hD
  refine ⟨fill allowed X, fill_supported allowed X, T, hTcard, hnozero, ?_⟩
  intro S hST hSk
  exact linearIndependent_of_sum_ne_zero (fill allowed X) S (fun P hPS hPne =>
    hnozero P (hPS.trans hST) hPne ((Finset.card_le_card hPS).trans hSk))

omit [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col] in
/-- The condition `u ≥ 2 log₂ Δ + log₂ (4/η)` of the proof of Lemma 4 (`0 < η ≤ 1`, `Δ ≥ 1`)
makes the series `∑_{l=1}^k Δ^{2(l-1)} 2^{-ul}` at most `η / 3`. -/
theorem sum_le_of_logb_eta {Δ k : ℕ} {u η : ℝ} (hΔ : 1 ≤ Δ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hu : 2 * Real.logb 2 Δ + Real.logb 2 (4 / η) ≤ u) :
    ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l ≤ η / 3 := by
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔpos : (0 : ℝ) < Δ := by linarith
  have h4η : (0 : ℝ) < 4 / η := by positivity
  have hpow : (Δ : ℝ) ^ 2 * (4 / η) ≤ (2 : ℝ) ^ u := by
    have hrw : (2 : ℝ) ^ (2 * Real.logb 2 Δ + Real.logb 2 (4 / η)) = (Δ : ℝ) ^ 2 * (4 / η) := by
      rw [Real.rpow_add (by norm_num), mul_comm 2 (Real.logb 2 Δ),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by norm_num)]
      push_cast
      rw [Real.rpow_logb (by norm_num) (by norm_num) hΔpos,
        Real.rpow_logb (by norm_num) (by norm_num) h4η]
    rw [← hrw]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  set a : ℝ := ((2 : ℝ) ^ u)⁻¹ with ha
  have hpos : (0 : ℝ) < (Δ : ℝ) ^ 2 * (4 / η) := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hale : a ≤ ((Δ : ℝ) ^ 2 * (4 / η))⁻¹ := inv_anti₀ hpos hpow
  have hΔ2 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ hΔR
  have hΔa : (Δ : ℝ) ^ 2 * a ≤ η / 4 := by
    calc (Δ : ℝ) ^ 2 * a ≤ (Δ : ℝ) ^ 2 * ((Δ : ℝ) ^ 2 * (4 / η))⁻¹ := by gcongr
      _ = η / 4 := by field_simp
  have haη : a ≤ η / 4 := by
    calc a ≤ (Δ : ℝ) ^ 2 * a := le_mul_of_one_le_left ha0 hΔ2
      _ ≤ η / 4 := hΔa
  have hterm : ∀ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * a ^ l ≤ η * (1 / 4 : ℝ) ^ l := by
    intro l hl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := (Finset.mem_Icc.1 hl).1; omega⟩
    have hΔa0 : 0 ≤ (Δ : ℝ) ^ 2 * a := by positivity
    calc (Δ : ℝ) ^ (2 * (n + 1 - 1)) * a ^ (n + 1) = ((Δ : ℝ) ^ 2 * a) ^ n * a := by
          rw [show n + 1 - 1 = n by omega, pow_mul, pow_succ, mul_pow]
          ring
      _ ≤ (1 / 4 : ℝ) ^ n * (η / 4) := by
          gcongr
          linarith
      _ = η * (1 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  calc _ ≤ ∑ l ∈ Icc 1 k, η * (1 / 4 : ℝ) ^ l := Finset.sum_le_sum hterm
    _ = η * ∑ l ∈ Ico 1 (k + 1), (1 / 4 : ℝ) ^ l := by
        rw [← Finset.mul_sum, Finset.Ico_add_one_right_eq_Icc]
    _ ≤ η * ((1 / 4 : ℝ) ^ 1 / (1 - 1 / 4)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = η / 3 := by ring

/-- **Deletion of short dependencies (Lemma 4 of `capacity.tex`, abstract form).** Rows `R` (the
`M₀` triples), columns `Col` (the sources), a pattern `allowed`, an auxiliary graph `G` on the
rows joining distinct rows that share an allowed column (`hsep`), of maximum degree at most
`Δ ≥ 1`. If every connected set `S` of at most `k` rows has at least `u * #S` allowed columns
and `u ≥ 2 log₂ Δ + log₂ (4/η)` with `0 < η ≤ 1`, then some binary matrix supported on the
pattern has a set `T` of at least `(1 - η) M₀` rows in which no nonempty set of at most `k` rows
sums to zero, hence every set of at most `k` rows is linearly independent over `ZMod 2`. -/
theorem exists_rows_independent_eta [DecidableRel G.Adj] {Δ k : ℕ} {u η : ℝ}
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ) (hΔ : 1 ≤ Δ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hu : 2 * Real.logb 2 Δ + Real.logb 2 (4 / η) ≤ u)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S)) :
    ∃ A : R → Col → ZMod 2, Supported allowed A ∧ ∃ T : Finset R,
      (1 - η) * Fintype.card R ≤ #T ∧ (∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, A i ≠ 0) ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) :=
  exists_rows_independent_of_sum_le_eta allowed G hsep hdeg hexp
    ((sum_le_of_logb_eta hΔ hη0 hη1 hu).trans (by linarith))

end Abstract

/-- Non-vacuity of `exists_rows_independent_eta`: on the block pattern of `IrrevMatrix` (row `i`
owns five columns, empty auxiliary graph, `Δ = 1`, `u = 5 = log₂ (4/η)` for `η = 1/8`), every
`k` gives a matrix keeping at least `7/8` of the rows with every `k` of them independent. -/
example (n k : ℕ) : ∃ A : Fin n → Fin n × Fin 5 → ZMod 2, Supported (blockAllowed n) A ∧
    ∃ T : Finset (Fin n), (1 - 1 / 8 : ℝ) * n ≤ #T ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) := by
  obtain ⟨h1, h2, -, h4⟩ := blockAllowed_hypotheses n k
  have hu : 2 * Real.logb 2 ((1 : ℕ) : ℝ) + Real.logb 2 (4 / (1 / 8)) ≤ (5 : ℝ) := by
    have h32 : (4 : ℝ) / (1 / 8) = 2 ^ (5 : ℕ) := by norm_num
    rw [h32, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  obtain ⟨A, hA, T, hT, -, hli⟩ :=
    exists_rows_independent_eta (blockAllowed n) ⊥ h1 h2 le_rfl (by norm_num) (by norm_num) hu h4
  exact ⟨A, hA, T, by simpa using hT, hli⟩

end Pack
end Cap
end Irrev
