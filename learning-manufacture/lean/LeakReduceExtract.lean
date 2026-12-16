import LeakReduceSudan
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Amplification with linear seed maps (consensus.tex, §19)

The extractor guarantee of §19 is used through one named interface, `ExtractorProperty`
(flat sources of min-entropy `H`, statistical distance `ε` against every test); the paper's
guarantee for all sources of maximum point mass `2^{-H}` implies it. We prove the consequence
the reduction needs and the two quantitative steps of the paper's proof of the guarantee that
are not about descriptions.

Main results
* `few_bad_seeds` ("Why this suffices"): if `Pr[U = y] > 0.80` and the maps extract with error
  `1/12`, fewer than `2^H` seeds have a coordinate with at most `60%` of the `L` votes for `y`.
* `masked_bad_card`: appending `p` mask bits multiplies the number of such seeds by `2^p`.
* `code_corr`, `code_corr_le`: the codewords `(a, b) ↦ (-1)^{⟨b, P_v(a)⟩}` of distinct
  messages of degree below `R` have normalized inner product `Pr_a[P_v(a) = P_{v'}(a)]`, which
  lies in `[0, (R - 1)/Q]` (orthogonality in `b` and root counting in `a`).
* `johnson`: if `A` vectors bounded by one have pairwise absolute inner products at most `γ` and
  absolute correlation at least `ζ` with a vector bounded by one, then `A² ζ² ≤ A + A² γ`; for
  `γ ≤ ζ²/2` this gives `A ≤ 2/ζ²` (Cauchy–Schwarz, after orienting the words).
* `design_numeric`: `e ℓ²/(j D) < 1/3` for `ℓ ≤ 3 log₂ R`, `D ≥ (128/ρ) log₂ R`,
  `j ≥ 0.6 ρ log₂ R`, so the intersection probability `(e ℓ²/(j D))^j` is below `R^{-0.4ρ}`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

/-! ### The interface and its use -/

/-- **Interface (§19, extractor guarantee).** For every set `A` of at least `2^H` seeds (a flat
source with maximum point mass at most `2^{-H}`) and every test `T` on `m'` bits, a uniform seed
of `A` and a uniform index `i` produce `Ext i v` with `T` accepting with probability within `ε`
of a uniform input. -/
def ExtractorProperty {S : Type*} {L m' : ℕ} (Ext : Fin L → S → (Fin m' → Bool)) (H : ℕ)
    (ε : ℝ) : Prop :=
  ∀ A : Finset S, 2 ^ H ≤ A.card → ∀ T : (Fin m' → Bool) → Prop,
    |(𝔼 v ∈ A, 𝔼 i, ind (T (Ext i v))) - pr T| ≤ ε

/-- The fraction of the `L` votes at the coordinate `g` that agree with `y`. -/
def support {S ι : Type*} {L m' : ℕ} (Ext : Fin L → S → (Fin m' → Bool))
    (U : (Fin m' → Bool) → ι → Bool) (y : ι → Bool) (v : S) (g : ι) : ℝ :=
  𝔼 i, ind (U (Ext i v) g = y g)

open Classical in
/-- **Why this suffices** (§19). If the word `y` has probability above `0.80` under the sampler
`U`, fewer than `2^H` seeds have a coordinate with support at most `3/5` for `y`. -/
theorem few_bad_seeds {S ι : Type*} [Fintype S] {L m' H : ℕ}
    (Ext : Fin L → S → (Fin m' → Bool)) (U : (Fin m' → Bool) → ι → Bool) (y : ι → Bool)
    (hExt : ExtractorProperty Ext H (1 / 12)) (hy : 0.80 < pr (fun u => U u = y)) :
    (univ.filter fun v => ∃ g, support Ext U y v g ≤ 3 / 5).card < 2 ^ H := by
  classical
  by_contra hc
  push Not at hc
  set A := univ.filter fun v => ∃ g, support Ext U y v g ≤ 3 / 5
  have hext := hExt A hc (fun u => U u = y)
  have hA : A.Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_lt_of_le (pow_pos (by norm_num) H) hc
  have hle : 𝔼 v ∈ A, 𝔼 i, ind (U (Ext i v) = y) ≤ 3 / 5 := by
    refine (Finset.expect_le_expect (g := fun _ => (3 / 5 : ℝ)) fun v hv => ?_).trans
      (by rw [Finset.expect_const hA])
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hv).2
    refine le_trans (Finset.expect_le_expect fun i _ => ind_mono fun h => ?_) hg
    rw [h]
  have := (abs_le.mp hext).1
  linarith

/-- **Masks.** Appending `p` mask bits to each seed multiplies the number of seeds with a weak
coordinate by `2^p`, when the votes do not depend on the masks. -/
theorem masked_bad_card {S : Type*} [Fintype S] (bad : S → Prop) [DecidablePred bad] (p : ℕ) :
    (univ.filter fun u : S × (Fin p → Bool) => bad u.1).card =
      (univ.filter bad).card * 2 ^ p := by
  rw [show (univ.filter fun u : S × (Fin p → Bool) => bad u.1) =
      (univ.filter bad) ×ˢ (univ : Finset (Fin p → Bool)) by ext u; simp,
    Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### The code of the extractor -/

section Code

variable {F : Type*} [Field F] (ψ : Pairing F)

omit [Field F] in
theorem chi_mul_chi {G : Type*} [AddCommGroup G] (ψ : Pairing G) (b c c' : G) :
    chi ψ b c * chi ψ b c' = chi ψ b (c - c') := by
  simp [chi, map_sub, sgnZ_sub]

omit [Field F] in
/-- Orthogonality in the first argument. -/
theorem sum_chi_left {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ψ : Pairing G)
    (c : G) : ∑ b, chi ψ b c = if c = 0 then (Fintype.card G : ℝ) else 0 := by
  split_ifs with hc
  · subst hc; simp [chi, sgnZ]
  · obtain ⟨b₀, hb₀⟩ := ψ.right c hc
    have h1 : chi ψ b₀ c = -1 := by simp [chi, sgnZ, hb₀]
    have h2 : ∑ b, chi ψ b c = ∑ b, chi ψ (b + b₀) c :=
      (Fintype.sum_equiv (Equiv.addRight b₀) _ _ (fun b => rfl)).symm
    have h3 : ∀ b, chi ψ (b + b₀) c = chi ψ b c * chi ψ b₀ c := by
      intro b; simp [chi, map_add, sgnZ_add]
    simp_rw [h3, h1, mul_neg_one, Finset.sum_neg_distrib] at h2
    linarith

variable [Fintype F] [DecidableEq F]

/-- The normalized inner product of two codewords is the agreement probability. -/
theorem code_corr (p p' : F[X]) :
    𝔼 a : F, 𝔼 b : F, chi ψ b (p.eval a) * chi ψ b (p'.eval a) =
      pr (fun a : F => p.eval a = p'.eval a) := by
  unfold pr
  refine Finset.expect_congr rfl fun a _ => ?_
  simp_rw [chi_mul_chi]
  rw [Finset.expect_eq_sum_div_card, sum_chi_left, Finset.card_univ]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : p.eval a = p'.eval a
  · rw [ind_pos h, ite_eq_left (sub_eq_zero.mpr h), div_self hq]
  · rw [ind_neg h, ite_eq_right (fun h' => h (sub_eq_zero.mp h')), zero_div]

/-- **Distance of the code.** Distinct messages of degree below `R` give codewords with
normalized inner product in `[0, (R - 1)/Q]`. -/
theorem code_corr_le {R : ℕ} (hR : 1 ≤ R) {p p' : F[X]} (hp : p.natDegree < R)
    (hp' : p'.natDegree < R) (hne : p ≠ p') :
    0 ≤ 𝔼 a : F, 𝔼 b : F, chi ψ b (p.eval a) * chi ψ b (p'.eval a) ∧
      𝔼 a : F, 𝔼 b : F, chi ψ b (p.eval a) * chi ψ b (p'.eval a) ≤
        ((R - 1 : ℕ) : ℝ) / Fintype.card F := by
  classical
  rw [code_corr]
  refine ⟨pr_nonneg _, ?_⟩
  unfold pr
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  gcongr
  have hcard := card_agree_le (d := R - 1) (by omega) (by omega) hne
  calc ∑ a : F, ind (p.eval a = p'.eval a)
      = ((univ.filter fun a : F => p.eval a = p'.eval a).card : ℝ) := by
        rw [Finset.natCast_card_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : p.eval a = p'.eval a
        · rw [ind_pos h, ite_eq_left h]
        · rw [ind_neg h, ite_eq_right h]
    _ ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hcard

end Code

/-! ### Few codewords near a bounded vector -/

/-- **Cauchy–Schwarz list bound** (§19). Let `A` vectors `c i` bounded by one have pairwise
absolute inner products at most `γ`, and let each have absolute correlation at least `ζ > 0`
with a vector `w` bounded by one. Then `A² ζ² ≤ A + A² γ`; if `γ ≤ ζ²/2`, then `A ≤ 2/ζ²`. -/
theorem johnson {X : Type*} [Fintype X] [Nonempty X] {A : ℕ} (c : Fin A → X → ℝ)
    (w : X → ℝ) (hw : ∀ x, |w x| ≤ 1) (hc : ∀ i x, |c i x| ≤ 1) {γ ζ : ℝ} (hγ0 : 0 ≤ γ)
    (hζ0 : 0 < ζ) (hγ : ∀ i j, i ≠ j → |𝔼 x, c i x * c j x| ≤ γ)
    (hζ : ∀ i, ζ ≤ |𝔼 x, w x * c i x|) :
    (A : ℝ) ^ 2 * ζ ^ 2 ≤ A + A ^ 2 * γ ∧ (γ ≤ ζ ^ 2 / 2 → (A : ℝ) ≤ 2 / ζ ^ 2) := by
  classical
  -- orient the words towards `w`
  let s : Fin A → ℝ := fun i => if 0 ≤ 𝔼 x, w x * c i x then 1 else -1
  have hs : ∀ i, s i * s i = 1 := fun i => by by_cases h : 0 ≤ 𝔼 x, w x * c i x <;> simp [s, h]
  have hsabs : ∀ i, |s i| = 1 := fun i => by
    by_cases h : 0 ≤ 𝔼 x, w x * c i x <;> simp [s, h]
  let c' : Fin A → X → ℝ := fun i x => s i * c i x
  have hcorr : ∀ i, 𝔼 x, w x * c' i x = |𝔼 x, w x * c i x| := by
    intro i
    have : 𝔼 x, w x * c' i x = s i * 𝔼 x, w x * c i x := by
      rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun x _ => by simp only [c']; ring
    rw [this]
    by_cases h : 0 ≤ 𝔼 x, w x * c i x
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.mp h)]
  have hpair : ∀ i j, 𝔼 x, c' i x * c' j x ≤ if i = j then 1 else γ := by
    intro i j
    have : 𝔼 x, c' i x * c' j x = s i * s j * 𝔼 x, c i x * c j x := by
      rw [Finset.mul_expect]; exact Finset.expect_congr rfl fun x _ => by simp only [c']; ring
    rw [this]
    split_ifs with hij
    · subst hij
      rw [hs, one_mul]
      refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans
        (by rw [Fintype.expect_const])
      have := hc i x
      nlinarith [abs_le.mp this, sq_abs (c i x)]
    · calc s i * s j * 𝔼 x, c i x * c j x ≤ |s i * s j * 𝔼 x, c i x * c j x| := le_abs_self _
        _ = |𝔼 x, c i x * c j x| := by rw [abs_mul, abs_mul, hsabs, hsabs, one_mul, one_mul]
        _ ≤ γ := hγ i j hij
  let Sx : X → ℝ := fun x => ∑ i, c' i x
  have hlin : (A : ℝ) * ζ ≤ 𝔼 x, w x * Sx x := by
    have : 𝔼 x, w x * Sx x = ∑ i, 𝔼 x, w x * c' i x := by
      simp only [Sx, Finset.mul_sum]; rw [Finset.expect_sum_comm]
    rw [this]
    calc (A : ℝ) * ζ = ∑ _i : Fin A, ζ := by simp
      _ ≤ ∑ i, 𝔼 x, w x * c' i x := Finset.sum_le_sum fun i _ => by rw [hcorr]; exact hζ i
  have hsq : 𝔼 x, Sx x ^ 2 ≤ A + (A : ℝ) * (A - 1) * γ := by
    have : 𝔼 x, Sx x ^ 2 = ∑ i, ∑ j, 𝔼 x, c' i x * c' j x := by
      simp only [Sx, sq, Finset.sum_mul_sum]
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.expect_sum_comm _ _ _
    rw [this]
    calc ∑ i, ∑ j, 𝔼 x, c' i x * c' j x ≤ ∑ i : Fin A, ∑ j : Fin A, (if i = j then 1 else γ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = ∑ _i : Fin A, (1 + ((A : ℝ) - 1) * γ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq,
            Finset.filter_ne, ite_eq_left (Finset.mem_univ _), Finset.card_singleton,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rcases Nat.eq_zero_or_pos A with h0 | hpos
          · exact absurd i.2 (by omega)
          · rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hpos]; simp
      _ = A + (A : ℝ) * (A - 1) * γ := by simp; ring
  have hw2 : 𝔼 x, w x ^ 2 ≤ 1 := by
    refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans
      (by rw [Fintype.expect_const])
    have := hw x
    nlinarith [abs_le.mp this, sq_abs (w x)]
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset X) w Sx
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hmain : (A : ℝ) ^ 2 * ζ ^ 2 ≤ A + A ^ 2 * γ := by
    have h1 : ((A : ℝ) * ζ) ^ 2 ≤ (𝔼 x, w x * Sx x) ^ 2 := by
      have : 0 ≤ (A : ℝ) * ζ := by positivity
      exact pow_le_pow_left₀ this hlin 2
    have hsq0 : 0 ≤ 𝔼 x, Sx x ^ 2 := Finset.expect_nonneg fun x _ => sq_nonneg _
    have h2 : (𝔼 x, w x * Sx x) ^ 2 ≤ 𝔼 x, Sx x ^ 2 := by nlinarith [hcs, hw2]
    have h3 : (A : ℝ) * (A - 1) * γ ≤ A ^ 2 * γ := by nlinarith
    nlinarith [hsq]
  refine ⟨hmain, fun hgz => ?_⟩
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hApos : (0 : ℝ) < A := by exact_mod_cast hpos
    rw [le_div_iff₀ (by positivity)]
    have : (A : ℝ) ^ 2 * ζ ^ 2 ≤ A + A ^ 2 * (ζ ^ 2 / 2) :=
      hmain.trans (by gcongr)
    nlinarith

/-- **Design constant** (§19). With `ℓ ≤ 3 log₂ R`, `D ≥ (128/ρ) log₂ R` and
`j ≥ 0.6 ρ log₂ R` (with `λ = log₂ R > 0`), `e ℓ²/(j D) < 1/3`. -/
theorem design_numeric {ℓ D j ρ lam : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 3 * lam) (hD : 128 / ρ * lam ≤ D) (hj : 0.6 * ρ * lam ≤ j) :
    Real.exp 1 * ℓ ^ 2 / (j * D) < 1 / 3 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hjD : 0.6 * ρ * lam * (128 / ρ * lam) ≤ j * D := by
    have h1 : 0 ≤ 0.6 * ρ * lam := by positivity
    have h2 : 0 ≤ 128 / ρ * lam := by positivity
    exact mul_le_mul hj hD h2 (le_trans h1 hj)
  have hval : 0.6 * ρ * lam * (128 / ρ * lam) = 76.8 * lam ^ 2 := by
    field_simp; ring
  rw [hval] at hjD
  have hpos : 0 < j * D := lt_of_lt_of_le (by positivity) hjD
  rw [div_lt_iff₀ hpos]
  have hℓ2 : ℓ ^ 2 ≤ 9 * lam ^ 2 := by nlinarith
  have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [sq_nonneg lam]

end

end Leak.Reduce
