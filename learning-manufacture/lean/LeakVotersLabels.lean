import LeakVotersBasic
import LeakReduceExtract
import ExposureWalsh
import LeakReduceBudget

/-! # Even three labels suffice (voters.tex, §11)

A test `C` on `V₁ × V₂` (the first `k` bits `v` and the tail `z`) has normalized Walsh
coefficients `Ĉ(p, c) = 𝔼_{v,z} C(v, z) (-1)^{p(v) + c(z)}` at frequencies `(p, c)`, `p`, `c`
linear forms. The prefix energy of `p` is `E(p) = Σ_c Ĉ(p, c)²`.

Main results
* `energy_identity`: `E(p) = 𝔼_{z,v,v'} C(v,z) C(v',z) (-1)^{p(v) + p(v')}` (Parseval in `z`).
* `parseval`: `Σ_p E(p) = 𝔼 C²`, so `E(p) ≤ 1` for a test bounded by one; `coef_sq_le_energy`:
  every coefficient extending `p` has `Ĉ(p, c)² ≤ E(p)`.
* `argmax_heavy`: if the `B` child energies are nonnegative, sum to at most `E ≥ η²`, one of them
  exceeds `3E/4` and all estimates are within `η²/16`, the largest estimate (ties by order) is
  that child.
* `plurality_few_losers`: if a randomized estimator returns the label `i₀` with probability at
  least `0.99`, the plurality of its labels over the extractor maps (any maximizer of the vote
  counts) differs from `i₀` on fewer than `2^H` inputs (extractor interface, error `1/12`).
* `energy_iteration`: energies that never increase and fall by a quarter while at least `η²`
  are below `η²` after `J` steps once `(3/4)^J < η²`; `steps_numeric`: this holds for
  `J = ⌈log_{4/3}(1/η²)⌉ + 1`.
* `pr_hyperplane`, `restrict_hyperplane`: for `a ≠ 0`, `Pr[a(x) = 0] = 1/2` and
  `𝔼[C | a(x) = 0] = 𝔼 C + Ĉ(a)`.
* `rounds_error`: at most `s` rounds each changing acceptance by less than `η = 1/(32 s)` change
  it by less than `1/32` in total.
-/

namespace Leak.Voters
open Finset Leak.Reduce
open Exposure (F sign Mask cancel_mask mask_sum cases_bit sign_add)
open scoped BigOperators ProbeBounds.Sampling

noncomputable section

/-! ### Prefix energies -/

section Walsh
variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module F V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module F V₂] [Fintype V₂]

/-- The normalized Walsh coefficient at the frequency `(p, c)`. -/
def walsh (C : V₁ → V₂ → ℝ) (p : Mask V₁) (c : Mask V₂) : ℝ :=
  𝔼 x : V₁ × V₂, C x.1 x.2 * sign (p x.1 + c x.2)

/-- The prefix energy `E(p) = Σ_c Ĉ(p, c)²`. -/
def energy (C : V₁ → V₂ → ℝ) (p : Mask V₁) : ℝ := ∑ c : Mask V₂, walsh C p c ^ 2

/-- The partial transform in the prefix. -/
def partialW (C : V₁ → V₂ → ℝ) (p : Mask V₁) (z : V₂) : ℝ := 𝔼 v, C v z * sign (p v)

theorem walsh_eq (C : V₁ → V₂ → ℝ) (p : Mask V₁) (c : Mask V₂) :
    walsh C p c = 𝔼 z, partialW C p z * sign (c z) := by
  unfold walsh partialW
  rw [expect_prod, Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Finset.expect_mul]
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [sign_add]; ring

/-- Parseval in the tail. -/
theorem parseval_tail (g : V₂ → ℝ) :
    ∑ c : Mask V₂, (𝔼 z, g z * sign (c z)) ^ 2 = 𝔼 z, g z ^ 2 := by
  classical
  have hN : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [sq, Finset.expect_mul_expect]
  have h1 : ∀ c : Mask V₂, 𝔼 z, 𝔼 z', g z * sign (c z) * (g z' * sign (c z')) =
      𝔼 z, 𝔼 z', g z * g z' * (sign (c z) * sign (c z')) := fun c =>
    Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun z' _ => by ring
  simp_rw [h1, ← Finset.expect_sum_comm, ← Finset.mul_sum, mask_sum]
  refine Finset.expect_congr rfl fun z _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, card_univ]
  field_simp

/-- **The prefix energy identity.** -/
theorem energy_identity (C : V₁ → V₂ → ℝ) (p : Mask V₁) :
    energy C p = 𝔼 z, 𝔼 v, 𝔼 v', C v z * C v' z * sign (p v + p v') := by
  unfold energy
  simp_rw [walsh_eq, parseval_tail]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [partialW, sq, Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun v _ => Finset.expect_congr rfl fun v' _ => ?_
  rw [sign_add]; ring

theorem energy_eq (C : V₁ → V₂ → ℝ) (p : Mask V₁) :
    energy C p = 𝔼 z, partialW C p z ^ 2 := by
  unfold energy
  simp_rw [walsh_eq, parseval_tail]

/-- **Parseval.** -/
theorem parseval (C : V₁ → V₂ → ℝ) :
    ∑ p : Mask V₁, energy C p = 𝔼 x : V₁ × V₂, C x.1 x.2 ^ 2 := by
  simp_rw [energy_eq, ← Finset.expect_sum_comm, partialW, parseval_tail]
  rw [expect_prod, Finset.expect_comm]

theorem coef_sq_le_energy (C : V₁ → V₂ → ℝ) (p : Mask V₁) (c : Mask V₂) :
    walsh C p c ^ 2 ≤ energy C p :=
  Finset.single_le_sum (f := fun c => walsh C p c ^ 2) (fun _ _ => sq_nonneg _) (mem_univ c)

end Walsh

/-! ### Choosing a light child -/

/-- **The largest estimate is the heavy child.** -/
theorem argmax_heavy {B : ℕ} (e est : Fin B → ℝ) {E η : ℝ} (he : ∀ i, 0 ≤ e i)
    (hsum : ∑ i, e i ≤ E) (hE : η ^ 2 ≤ E) (i₀ : Fin B) (hi₀ : 3 / 4 * E < e i₀)
    (hest : ∀ i, |est i - e i| ≤ η ^ 2 / 16) (j : Fin B) (hj : ∀ i, est i ≤ est j) : j = i₀ := by
  by_contra hne
  have hpair : e j + e i₀ ≤ E := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := e) (subset_univ {j, i₀})
      (fun i _ _ => he i)
    rw [Finset.sum_pair hne] at this
    linarith
  have h1 := abs_le.mp (hest j)
  have h2 := abs_le.mp (hest i₀)
  have h3 := hj i₀
  nlinarith [sq_nonneg η]

open Classical in
/-- **Making the choice nearly unanimous.** If the estimator `Fe` (on `m'` coins) returns `i₀`
with probability at least `0.99` and `sel w` is a plurality label of `Fe(E_j w)` over the maps,
then `sel w ≠ i₀` for fewer than `2^H` inputs `w`. -/
theorem plurality_few_losers {S : Type*} [Fintype S] {L m' H B : ℕ}
    (Ext : Fin L → S → (Fin m' → Bool)) (hExt : ExtractorProperty Ext H (1 / 12))
    (Fe : (Fin m' → Bool) → Fin B) (i₀ : Fin B) (h99 : 0.99 ≤ pr (fun c => Fe c = i₀))
    (sel : S → Fin B) (hsel : ∀ w i, (univ.filter fun j => Fe (Ext j w) = i).card ≤
      (univ.filter fun j => Fe (Ext j w) = sel w).card) :
    (univ.filter fun w => sel w ≠ i₀).card < 2 ^ H := by
  by_contra hc
  push Not at hc
  set A := univ.filter fun w => sel w ≠ i₀
  have hA : A.Nonempty := by
    rw [← Finset.card_pos]; exact lt_of_lt_of_le (pow_pos (by norm_num) H) hc
  have hext := (abs_le.mp (hExt A hc (fun c => Fe c = i₀))).1
  have hhalf : ∀ w ∈ A, 𝔼 j, ind (Fe (Ext j w) = i₀) ≤ 1 / 2 := by
    intro w hw
    have hw' : sel w ≠ i₀ := (Finset.mem_filter.mp hw).2
    change pr (fun j => Fe (Ext j w) = i₀) ≤ 1 / 2
    rw [pr_eq_card]
    have hdisj : Disjoint (univ.filter fun j => Fe (Ext j w) = i₀)
        (univ.filter fun j => Fe (Ext j w) = sel w) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 => hw' (h2.symm.trans h1)
    have hu := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_univ ((univ.filter fun j => Fe (Ext j w) = i₀) ∪
      (univ.filter fun j => Fe (Ext j w) = sel w))
    have hs := hsel w i₀
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin L)) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; norm_num
    rw [div_le_iff₀ (by exact_mod_cast hpos)]
    have : 2 * (univ.filter fun j => Fe (Ext j w) = i₀).card ≤ Fintype.card (Fin L) := by omega
    have : (2 : ℝ) * (univ.filter fun j => Fe (Ext j w) = i₀).card ≤ Fintype.card (Fin L) := by
      exact_mod_cast this
    linarith
  have hle : 𝔼 w ∈ A, 𝔼 j, ind (Fe (Ext j w) = i₀) ≤ 1 / 2 :=
    (Finset.expect_le_expect (g := fun _ => (1 / 2 : ℝ)) hhalf).trans
      (by rw [Finset.expect_const hA])
  linarith

/-- **Energy iteration.** Energies that start at most one, never increase and fall by at least a
quarter while at least `η²` are below `η²` after `J` steps once `(3/4)^J < η²`. -/
theorem energy_iteration {E : ℕ → ℝ} {η : ℝ} {J : ℕ} (h0 : E 0 ≤ 1)
    (hmono : ∀ n, E (n + 1) ≤ E n) (hdrop : ∀ n, η ^ 2 ≤ E n → E (n + 1) ≤ 3 / 4 * E n)
    (hJ : (3 / 4 : ℝ) ^ J < η ^ 2) : E J < η ^ 2 := by
  have key : ∀ n, E n < η ^ 2 ∨ E n ≤ (3 / 4) ^ n := by
    intro n
    induction n with
    | zero => right; simpa using h0
    | succ n ih =>
      by_cases hn : E n < η ^ 2
      · left; exact lt_of_le_of_lt (hmono n) hn
      · push Not at hn
        right
        rcases ih with h | h
        · exact absurd h (not_lt.mpr hn)
        · rw [pow_succ]
          have := hdrop n hn
          nlinarith
  rcases key J with h | h
  · exact h
  · exact lt_of_le_of_lt h hJ

/-- **The number of steps**: `J = ⌈log_{4/3}(1/η²)⌉ + 1` gives `(3/4)^J < η²`. -/
theorem steps_numeric {η : ℝ} (hη : 0 < η) :
    (3 / 4 : ℝ) ^ (⌈Real.logb (4 / 3) (1 / η ^ 2)⌉₊ + 1) < η ^ 2 := by
  set L := Real.logb (4 / 3) (1 / η ^ 2)
  set J := ⌈L⌉₊ + 1 with hJ
  have hL : L < (J : ℝ) := by
    have := Nat.le_ceil L
    rw [hJ]; push_cast; linarith
  have h1 : (4 / 3 : ℝ) ^ L < (4 / 3 : ℝ) ^ (J : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hL
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
  have hpow : (3 / 4 : ℝ) ^ J * (4 / 3) ^ J = 1 := by
    rw [← mul_pow]; norm_num
  have hη2 : 0 < η ^ 2 := by positivity
  rw [div_lt_iff₀ hη2] at h1
  have hp : 0 < (3 / 4 : ℝ) ^ J := by positivity
  nlinarith

/-! ### Restriction to a hyperplane -/

section Hyper
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem pr_hyperplane {a : Mask V} (ha : a ≠ 0) : pr (fun x => a x = 0) = 1 / 2 := by
  have h := cancel_mask ha
  have hs : ∀ x, sign (a x) = 2 * ind (a x = 0) - 1 := fun x => by
    rcases cases_bit (a x) with h0 | h1
    · rw [h0, Exposure.sign_zero, ind_pos rfl]; norm_num
    · rw [h1, ind_neg (show ¬ ((1 : F) = 0) by decide)]; simp [sign]
  simp_rw [hs] at h
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
  unfold pr
  linarith

/-- **Restriction to `a(x) = 0`** changes the acceptance by the coefficient `Ĉ(a)`. -/
theorem restrict_hyperplane (C : V → ℝ) {a : Mask V} (ha : a ≠ 0) :
    𝔼 x ∈ univ.filter (fun x => a x = 0), C x = 𝔼 x, C x + 𝔼 x, C x * sign (a x) := by
  have hp := pr_hyperplane ha
  rw [pr_eq_card] at hp
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcard : ((univ.filter fun x => a x = 0).card : ℝ) = Fintype.card V / 2 := by
    field_simp at hp ⊢; linarith
  have hpt : ∀ x, (if a x = 0 then C x else 0) = (C x + C x * sign (a x)) / 2 := fun x => by
    rcases cases_bit (a x) with h0 | h1
    · simp only [h0, ↓reduceIte, Exposure.sign_zero]; ring
    · simp only [h1, one_ne_zero, ↓reduceIte]; simp [sign]
  rw [Finset.expect_eq_sum_div_card, hcard, Finset.sum_filter, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, card_univ]
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  field_simp

end Hyper

/-- **Total error of the rounds.** At most `s` rounds, each changing acceptance by less than
`η = 1/(32 s)`, change it by less than `1/32`. -/
theorem rounds_error {n s : ℕ} (hn : n ≤ s) (hs : 1 ≤ s) (Δ : Fin n → ℝ)
    (hΔ : ∀ i, |Δ i| < 1 / (32 * s)) : |∑ i, Δ i| < 1 / 32 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, mem_univ _⟩
  calc |∑ i, Δ i| ≤ ∑ i, |Δ i| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _i : Fin n, 1 / (32 * (s : ℝ)) := Finset.sum_lt_sum_of_nonempty hne fun i _ => hΔ i
    _ = n / (32 * s) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (n : ℝ) ≤ s := by exact_mod_cast hn
      linarith

end

end Leak.Voters
