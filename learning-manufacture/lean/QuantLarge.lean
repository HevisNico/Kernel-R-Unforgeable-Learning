module

public import QuantLargeMinor
public import QuantLargeDetect
public import QuantLargeDense

/-!
# A list for all sufficiently large fields

This file assembles the large-field case of Theorem `sampler` of the note "Quantified
derandomization for polynomials and depth-three circuits" (sections "Moments on a random affine
parametrization" and "A list for all sufficiently large fields").

Fix `C ≥ 1`, `a ≥ 0`, `0 < ε < 1`, put `η = ε/16`, `L = ⌈(C+1)/η⌉`, `D = L(2L - 1 + a)` and
assume `q ≥ 2D/η`. For a polynomial `g` with `deg g ≤ (q-1)d + a` and
`Pr[g(U) ≠ 0] ≤ C q^{-d}`, and a random parametrization `(A, b)`:

* for each fixed `(A, b)` the rank-comparison bit `R_{A,b}(x) = [rk K_1(x) < rk K_0(x)]` is
  constant off the zero sets of two nonzero minors of degree at most `D` (`minor_control`), so
  it is fooled by any list with property `(dense)` and by the uniform distribution;
* for each fixed `x`, `R_{A,b}(x) = [g(x) ≠ 0]` except with probability at most `2η` over
  `(A, b)` (`card_bad_le`);
* averaging gives `|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ 7η < ε` (`sampler_of_dense`).

The explicit list is `denseList` of `QuantLargeDense` with degree `D` and error `η`; it has
length at most `(n+1)^K` for a `K` depending only on `C, a, ε` (`sampler_large`).
-/

@[expose] public section

namespace Quant.Large

open MvPolynomial Finset Matrix

section Averaging

/-- A list, viewed as a uniform distribution over its indices. -/
theorem countP_eq_card {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = #{i : Fin l.length | p (l.get i)} := by
  conv_lhs => rw [← List.ofFn_get l]
  exact countP_ofFn p l.get

/-- Averaging over a random choice `ω` changes an average by at most the pointwise error. -/
theorem avg_close {ι Ω : Type*} [Fintype ι] [Fintype Ω] (hι : 0 < Fintype.card ι)
    (hΩ : 0 < Fintype.card Ω) (G : ι → ℝ) (I : Ω → ι → ℝ) (α : ℝ)
    (h : ∀ i, ∑ ω, |G i - I ω i| ≤ α * Fintype.card Ω) :
    |(∑ i, G i) / Fintype.card ι - (∑ ω, (∑ i, I ω i) / Fintype.card ι) / Fintype.card Ω| ≤
      α := by
  have hι' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have hΩ' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have heq : (∑ i, G i) / Fintype.card ι - (∑ ω, (∑ i, I ω i) / Fintype.card ι) /
      Fintype.card Ω = (∑ i, ∑ ω, (G i - I ω i)) / (Fintype.card ι * Fintype.card Ω) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun i ω => I ω i), ← Finset.sum_div]
    field_simp
    rw [← Finset.mul_sum]
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hι' hΩ'), div_le_iff₀ (mul_pos hι' hΩ')]
  calc |∑ i, ∑ ω, (G i - I ω i)| ≤ ∑ i, |∑ ω, (G i - I ω i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ ω, |G i - I ω i| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, α * Fintype.card Ω := Finset.sum_le_sum fun i _ => h i
    _ = α * (Fintype.card ι * Fintype.card Ω) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **The triangle inequality of the note**: two pointwise errors `α` and a comparison error `β`
for each fixed `ω`. -/
theorem disc_le {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype Ω]
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂) (hΩ : 0 < Fintype.card Ω)
    (G₁ : ι₁ → ℝ) (G₂ : ι₂ → ℝ) (I₁ : Ω → ι₁ → ℝ) (I₂ : Ω → ι₂ → ℝ) (α β : ℝ)
    (hb₁ : ∀ i, ∑ ω, |G₁ i - I₁ ω i| ≤ α * Fintype.card Ω)
    (hb₂ : ∀ i, ∑ ω, |G₂ i - I₂ ω i| ≤ α * Fintype.card Ω)
    (hm : ∀ ω, |(∑ i, I₁ ω i) / Fintype.card ι₁ - (∑ i, I₂ ω i) / Fintype.card ι₂| ≤ β) :
    |(∑ i, G₁ i) / Fintype.card ι₁ - (∑ i, G₂ i) / Fintype.card ι₂| ≤ α + β + α := by
  have hΩ' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  have e₁ := avg_close h₁ hΩ G₁ I₁ α hb₁
  have e₂ := avg_close h₂ hΩ G₂ I₂ α hb₂
  have em : |(∑ ω, (∑ i, I₁ ω i) / Fintype.card ι₁) / Fintype.card Ω -
      (∑ ω, (∑ i, I₂ ω i) / Fintype.card ι₂) / Fintype.card Ω| ≤ β := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hΩ', div_le_iff₀ hΩ']
    calc |∑ ω, ((∑ i, I₁ ω i) / Fintype.card ι₁ - (∑ i, I₂ ω i) / Fintype.card ι₂)|
        ≤ ∑ ω, |(∑ i, I₁ ω i) / Fintype.card ι₁ - (∑ i, I₂ ω i) / Fintype.card ι₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ω : Ω, β := Finset.sum_le_sum fun ω _ => hm ω
      _ = β * Fintype.card Ω := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc |(∑ i, G₁ i) / Fintype.card ι₁ - (∑ i, G₂ i) / Fintype.card ι₂|
      = |((∑ i, G₁ i) / Fintype.card ι₁ -
            (∑ ω, (∑ i, I₁ ω i) / Fintype.card ι₁) / Fintype.card Ω) +
          ((∑ ω, (∑ i, I₁ ω i) / Fintype.card ι₁) / Fintype.card Ω -
            (∑ ω, (∑ i, I₂ ω i) / Fintype.card ι₂) / Fintype.card Ω) +
          ((∑ ω, (∑ i, I₂ ω i) / Fintype.card ι₂) / Fintype.card Ω -
            (∑ i, G₂ i) / Fintype.card ι₂)| := by ring_nf
    _ ≤ α + β + α := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e₁ em)) ?_)
        rw [abs_sub_comm]
        exact e₂

/-- The average of an indicator differs from a constant indicator by at most the fraction of
disagreements. -/
theorem avg_indicator_close {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι) (p : ι → Prop)
    [DecidablePred p] (c : Prop) [Decidable c] :
    |(∑ i, if p i then (1 : ℝ) else 0) / Fintype.card ι - if c then 1 else 0| ≤
      (#{i | ¬ (p i ↔ c)} : ℝ) / Fintype.card ι := by
  have hι' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have heq : (∑ i, if p i then (1 : ℝ) else 0) / Fintype.card ι - (if c then 1 else 0) =
      (∑ i, ((if p i then (1 : ℝ) else 0) - if c then 1 else 0)) / Fintype.card ι := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hι']
  gcongr
  rw [Finset.natCast_card_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hp : p i <;> by_cases hc : c <;> simp [hp, hc]

end Averaging

section Core

variable {F : Type*} [Field F] [Fintype F]

/-- **Why only two minors matter.** For fixed `(A, b)`, the rank-comparison bit is constant off
the zero sets of two nonzero polynomials of total degree at most `D = L(2L - 1 + a)`: a largest
nonzero minor of each of the two moment matrices. -/
theorem minor_control {n d a L : ℕ} (g : (Fin n → F) → F) (P : MvPolynomial (Fin n) F)
    (hP : P.totalDegree ≤ (Fintype.card F - 1) * d + a) (hPg : ∀ x, eval x P = g x)
    (A : Matrix (Fin n) (Fin d) F) (b : Fin d → F) :
    ∃ (Δ₀ Δ₁ : MvPolynomial (Fin n) F) (c : Prop), Δ₀ ≠ 0 ∧ Δ₁ ≠ 0 ∧
      Δ₀.totalDegree ≤ L * (2 * L - 1 + a) ∧ Δ₁.totalDegree ≤ L * (2 * L - 1 + a) ∧
      ∀ x, eval x Δ₀ ≠ 0 → eval x Δ₁ ≠ 0 → (rankBit L g A b x ↔ c) := by
  choose Mp hMp hMpdeg using fun k => moment_full P hP A b k
  let Kpoly : ℕ → Matrix (Fin L) (Fin L) (MvPolynomial (Fin n) F) :=
    fun e => Matrix.of fun i j => Mp ((i : ℕ) + j + e)
  have hmap : ∀ e x, (Kpoly e).map (eval x) = momentMat L e g A b x := by
    intro e x
    ext i j
    simp only [Kpoly, Matrix.map_apply, Matrix.of_apply, hMp, momentMat_apply, hPg]
  have hdeg : ∀ e ≤ 1, ∀ i j, ((Kpoly e) i j).totalDegree ≤ 2 * L - 1 + a := by
    intro e he i j
    refine (hMpdeg _).trans ?_
    have := i.2
    have := j.2
    omega
  obtain ⟨ρ₀, Δ₀, hΔ₀, hdeg₀, hρ₀⟩ := exists_generic_minor (Kpoly 0) _ (hdeg 0 (by norm_num))
  obtain ⟨ρ₁, Δ₁, hΔ₁, hdeg₁, hρ₁⟩ := exists_generic_minor (Kpoly 1) _ (hdeg 1 le_rfl)
  refine ⟨Δ₀, Δ₁, ρ₁ < ρ₀, hΔ₀, hΔ₁, hdeg₀, hdeg₁, fun x h₀ h₁ => ?_⟩
  unfold rankBit
  rw [← hmap 0 x, ← hmap 1 x, (hρ₀ x).2 h₀, (hρ₁ x).2 h₁]

/-- **The large-field step.** Let `S` be a list with property `(dense)` for degree
`D = L(2L - 1 + a)` and error `η`. If `(1 + C)/L ≤ η`, `(L + 1)²/q ≤ η` and `D/q ≤ η/2`, then
`S` fools the nonzero test of every `g` with `deg g ≤ (q - 1)d + a` and
`Pr[g(U) ≠ 0] ≤ C q^{-d}`, to error `7η`. -/
theorem sampler_of_dense [DecidableEq F] {n d a L : ℕ} {C η : ℝ} (g : (Fin n → F) → F)
    (P : MvPolynomial (Fin n) F) (hP : P.totalDegree ≤ (Fintype.card F - 1) * d + a)
    (hPg : ∀ x, eval x P = g x)
    (hg : (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n ≤ C / (Fintype.card F : ℝ) ^ d)
    (hL : 0 < L) (hLη : (1 + C) / L ≤ η) (hq1 : ((L : ℝ) + 1) ^ 2 / Fintype.card F ≤ η)
    (hq2 : ((L * (2 * L - 1 + a) : ℕ) : ℝ) / Fintype.card F ≤ η / 2)
    (S : List (Fin n → F)) (hS : 0 < S.length) (hdense : DenseList (L * (2 * L - 1 + a)) η S) :
    |(S.countP (fun x => g x ≠ 0) : ℝ) / S.length -
      (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n| ≤ 7 * η := by
  set D := L * (2 * L - 1 + a)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 ≤ η := le_trans (by positivity) hq1
  set Ω := Matrix (Fin n) (Fin d) F × (Fin d → F)
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have hcardΩ : (Fintype.card Ω : ℝ) =
      Fintype.card (Matrix (Fin n) (Fin d) F) * q ^ d := by
    simp [Ω, q, Fintype.card_prod]
  have hcardU : (Fintype.card (Fin n → F) : ℝ) = q ^ n := by simp [q]
  have hSc : 0 < Fintype.card (Fin S.length) := by rw [Fintype.card_fin]; exact hS
  -- the two distributions as indexed families
  let pt₁ : Fin S.length → Fin n → F := fun i => S.get i
  let G₁ : Fin S.length → ℝ := fun i => if g (pt₁ i) ≠ 0 then 1 else 0
  let G₂ : (Fin n → F) → ℝ := fun x => if g x ≠ 0 then 1 else 0
  let I₁ : Ω → Fin S.length → ℝ := fun ω i => if rankBit L g ω.1 ω.2 (pt₁ i) then 1 else 0
  let I₂ : Ω → (Fin n → F) → ℝ := fun ω x => if rankBit L g ω.1 ω.2 x then 1 else 0
  -- pointwise recovery
  have hpoint : ∀ x : Fin n → F, ∑ ω : Ω,
      |(if g x ≠ 0 then (1 : ℝ) else 0) - if rankBit L g ω.1 ω.2 x then 1 else 0| ≤
        (2 * η) * Fintype.card Ω := by
    intro x
    have hbad := card_bad_le g x C hg L hL
    have hsum : ∑ ω : Ω,
        |(if g x ≠ 0 then (1 : ℝ) else 0) - if rankBit L g ω.1 ω.2 x then 1 else 0| =
        (#{p : Ω | ¬ (rankBit L g p.1 p.2 x ↔ g x ≠ 0)} : ℝ) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h1 : g x ≠ 0 <;> by_cases h2 : rankBit L g ω.1 ω.2 x <;> simp [h1, h2]
    rw [hsum, hcardΩ]
    refine hbad.trans ?_
    have : (1 + C) / L + ((L : ℝ) + 1) ^ 2 / q ≤ 2 * η := by linarith
    have hpos : (0 : ℝ) ≤ Fintype.card (Matrix (Fin n) (Fin d) F) * q ^ d := by positivity
    nlinarith
  -- comparison for each fixed `(A, b)`
  have hcomp : ∀ ω : Ω, |(∑ i, I₁ ω i) / Fintype.card (Fin S.length) -
      (∑ x, I₂ ω x) / Fintype.card (Fin n → F)| ≤ 3 * η := by
    intro ω
    obtain ⟨Δ₀, Δ₁, c, hΔ₀, hΔ₁, hdeg₀, hdeg₁, hc⟩ := minor_control g P hP hPg (L := L) ω.1 ω.2
    classical
    -- the list
    have hS₁ : (#{i : Fin S.length | ¬ (rankBit L g ω.1 ω.2 (pt₁ i) ↔ c)} : ℝ) ≤
        2 * η * Fintype.card (Fin S.length) := by
      have hsub : ({i : Fin S.length | ¬ (rankBit L g ω.1 ω.2 (pt₁ i) ↔ c)} : Finset _) ⊆
          ({i | eval (pt₁ i) Δ₀ = 0} : Finset (Fin S.length)) ∪
            ({i | eval (pt₁ i) Δ₁ = 0} : Finset (Fin S.length)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        exact hi (hc _ h.1 h.2)
      have hd₀ := hdense Δ₀ hΔ₀ hdeg₀
      have hd₁ := hdense Δ₁ hΔ₁ hdeg₁
      rw [countP_eq_card] at hd₀ hd₁
      simp only [decide_eq_true_eq] at hd₀ hd₁
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h' : (#{i : Fin S.length | ¬ (rankBit L g ω.1 ω.2 (pt₁ i) ↔ c)} : ℝ) ≤
          (#{i : Fin S.length | eval (pt₁ i) Δ₀ = 0} : ℝ) +
            (#{i : Fin S.length | eval (pt₁ i) Δ₁ = 0} : ℝ) := by
        exact_mod_cast this
      rw [Fintype.card_fin]
      linarith
    -- the uniform distribution
    have hU : (#{x : Fin n → F | ¬ (rankBit L g ω.1 ω.2 x ↔ c)} : ℝ) ≤
        η * Fintype.card (Fin n → F) := by
      have hsub : ({x : Fin n → F | ¬ (rankBit L g ω.1 ω.2 x ↔ c)} : Finset _) ⊆
          ({x | eval x Δ₀ = 0} : Finset (Fin n → F)) ∪
            ({x | eval x Δ₁ = 0} : Finset (Fin n → F)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        by_contra h
        push Not at h
        exact hx (hc _ h.1 h.2)
      have this := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h' : (#{x : Fin n → F | ¬ (rankBit L g ω.1 ω.2 x ↔ c)} : ℝ) ≤
          (#{x : Fin n → F | eval x Δ₀ = 0} : ℝ) + (#{x : Fin n → F | eval x Δ₁ = 0} : ℝ) := by
        exact_mod_cast this
      have z₀ := card_zeros_le Δ₀ hΔ₀
      have z₁ := card_zeros_le Δ₁ hΔ₁
      have hD₀ : (Δ₀.totalDegree : ℝ) / q ≤ η / 2 :=
        le_trans (by gcongr) hq2
      have hD₁ : (Δ₁.totalDegree : ℝ) / q ≤ η / 2 :=
        le_trans (by gcongr) hq2
      have hqn : (0 : ℝ) ≤ q ^ n := by positivity
      rw [hcardU]
      have e₀ : (Δ₀.totalDegree : ℝ) / q * q ^ n ≤ η / 2 * q ^ n :=
        mul_le_mul_of_nonneg_right hD₀ hqn
      have e₁ : (Δ₁.totalDegree : ℝ) / q * q ^ n ≤ η / 2 * q ^ n :=
        mul_le_mul_of_nonneg_right hD₁ hqn
      linarith
    have a₁ := avg_indicator_close hSc (fun i => rankBit L g ω.1 ω.2 (pt₁ i)) c
    have a₂ := avg_indicator_close (Fintype.card_pos (α := Fin n → F))
      (fun x => rankBit L g ω.1 ω.2 x) c
    have hSpos : (0 : ℝ) < Fintype.card (Fin S.length) := by
      rw [Fintype.card_fin]; exact_mod_cast hS
    have hUpos : (0 : ℝ) < Fintype.card (Fin n → F) := Nat.cast_pos.mpr Fintype.card_pos
    have b₁ : (#{i : Fin S.length | ¬ (rankBit L g ω.1 ω.2 (pt₁ i) ↔ c)} : ℝ) /
        Fintype.card (Fin S.length) ≤ 2 * η := by
      rw [div_le_iff₀ hSpos]; exact hS₁
    have b₂ : (#{x : Fin n → F | ¬ (rankBit L g ω.1 ω.2 x ↔ c)} : ℝ) /
        Fintype.card (Fin n → F) ≤ η := by
      rw [div_le_iff₀ hUpos]; exact hU
    calc |(∑ i, I₁ ω i) / Fintype.card (Fin S.length) -
          (∑ x, I₂ ω x) / Fintype.card (Fin n → F)|
        = |((∑ i, I₁ ω i) / Fintype.card (Fin S.length) - if c then 1 else 0) -
            ((∑ x, I₂ ω x) / Fintype.card (Fin n → F) - if c then 1 else 0)| := by ring_nf
      _ ≤ |(∑ i, I₁ ω i) / Fintype.card (Fin S.length) - if c then 1 else 0| +
            |(∑ x, I₂ ω x) / Fintype.card (Fin n → F) - if c then 1 else 0| := abs_sub _ _
      _ ≤ 2 * η + η := add_le_add (a₁.trans b₁) (a₂.trans b₂)
      _ = 3 * η := by ring
  -- assemble
  have hmain := disc_le hSc (Fintype.card_pos (α := Fin n → F)) hΩ G₁ G₂ I₁ I₂
    (2 * η) (3 * η) (fun i => hpoint (pt₁ i)) hpoint hcomp
  have hG₁ : (∑ i, G₁ i) / Fintype.card (Fin S.length) =
      (S.countP (fun x => g x ≠ 0) : ℝ) / S.length := by
    rw [countP_eq_card, Fintype.card_fin, Finset.natCast_card_filter]
    simp [G₁, pt₁]
  have hG₂ : (∑ x, G₂ x) / Fintype.card (Fin n → F) =
      (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n := by
    rw [Finset.natCast_card_filter, hcardU]
  rw [hG₁, hG₂] at hmain
  linarith

end Core

section Parameters

/-- `η = ε/16`. -/
noncomputable def eta (ε : ℝ) : ℝ := ε / 16

/-- `L = ⌈(C + 1)/η⌉`, the size of the moment matrices. -/
noncomputable def sizeL (C ε : ℝ) : ℕ := ⌈(C + 1) / eta ε⌉₊

/-- `D = L(2L - 1 + a)`, the degree bound for the minors. -/
noncomputable def degD (C : ℝ) (a : ℕ) (ε : ℝ) : ℕ := sizeL C ε * (2 * sizeL C ε - 1 + a)

/-- The field-size threshold `2D/η` of the large-field case. -/
noncomputable def threshold (C : ℝ) (a : ℕ) (ε : ℝ) : ℝ := 2 * degD C a ε / eta ε

/-- **The explicit list for large fields**: the list of `QuantLargeDense` fooling nonzero
polynomials of degree at most `D` to error `η`. -/
noncomputable def largeList (C : ℝ) (a : ℕ) (ε : ℝ) (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    List (Fin n → F) :=
  denseList F (degD C a ε) (eta ε) n

/-- **Theorem `sampler`, large-field case.** Fix `C ≥ 1`, an integer `a ≥ 0` and `0 < ε < 1`.
There is `K` such that for every `n` and every finite field `F` with `q ≥ 2D/η`, the explicit
list `largeList C a ε n F` is nonempty, has length at most `(n + 1)^K`, and simultaneously for
all `d` and all `g : F^n → F` with `deg g ≤ (q - 1)d + a` and `Pr[g(U) ≠ 0] ≤ C q^{-d}`,
`|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ε`. -/
theorem sampler_large (C : ℝ) (a : ℕ) (ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℕ, ∀ (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F],
      threshold C a ε ≤ (Fintype.card F : ℝ) →
      0 < (largeList C a ε n F).length ∧ (largeList C a ε n F).length ≤ (n + 1) ^ K ∧
      ∀ (d : ℕ) (g : (Fin n → F) → F),
        (∃ P : MvPolynomial (Fin n) F,
            P.totalDegree ≤ (Fintype.card F - 1) * d + a ∧ ∀ x, MvPolynomial.eval x P = g x) →
        ((Finset.univ.filter fun x => g x ≠ 0).card : ℝ) / (Fintype.card F : ℝ) ^ n ≤
            C / (Fintype.card F : ℝ) ^ d →
        |((largeList C a ε n F).countP (fun x => g x ≠ 0) : ℝ) /
              (largeList C a ε n F).length -
          ((Finset.univ.filter fun x => g x ≠ 0).card : ℝ) / (Fintype.card F : ℝ) ^ n| ≤ ε := by
  set η := eta ε with hηdef
  set L := sizeL C ε with hLdef
  set D := degD C a ε with hDdef
  have hη : 0 < η := by rw [hηdef, eta]; positivity
  have hL1 : (C + 1) / η ≤ L := Nat.le_ceil _
  have hL2 : (2 : ℝ) ≤ L := by
    refine le_trans ?_ hL1
    rw [le_div_iff₀ hη, hηdef, eta]
    linarith
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := by linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ := denseN_le D hη
  refine ⟨4 * k, fun n F _ _ _ hq => ?_⟩
  have hq' : 2 * (D : ℝ) / η ≤ Fintype.card F := hq
  obtain ⟨hdense, hpos, hlen⟩ := denseList_spec (F := F) D hη n hq'
  refine ⟨hpos, ?_, fun d g ⟨P, hP, hPg⟩ hg => ?_⟩
  · calc (largeList C a ε n F).length ≤ denseN D η n ^ 4 := hlen
      _ ≤ ((n + 1) ^ k) ^ 4 := Nat.pow_le_pow_left (hk n) 4
      _ = (n + 1) ^ (4 * k) := by rw [← pow_mul, mul_comm]
  · have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    have hLη : (1 + C) / L ≤ η := by
      have hLr : (0 : ℝ) < L := by linarith
      rw [div_le_iff₀ hLr]
      rw [div_le_iff₀ hη] at hL1
      linarith
    have hDq : (D : ℝ) / Fintype.card F ≤ η / 2 := by
      rw [div_le_iff₀ hqpos]
      rw [div_le_iff₀ hη] at hq'
      linarith
    have hD2 : ((L : ℝ) + 1) ^ 2 ≤ 2 * D := by
      have hDeq : (D : ℝ) = L * (2 * L - 1 + a) := by
        rw [hDdef, degD, ← hLdef]
        have : 1 ≤ 2 * L := by omega
        push_cast [Nat.cast_sub this]
        ring
      rw [hDeq]
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      nlinarith
    have hq1 : ((L : ℝ) + 1) ^ 2 / Fintype.card F ≤ η := by
      rw [div_le_iff₀ hqpos]
      rw [div_le_iff₀ hqpos] at hDq
      linarith
    have h7 := sampler_of_dense g P hP hPg hg hLpos hLη hq1 hDq (largeList C a ε n F) hpos hdense
    refine h7.trans ?_
    rw [hηdef, eta]
    linarith

end Parameters

end Quant.Large
