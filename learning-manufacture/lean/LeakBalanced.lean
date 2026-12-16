module

public import LeakCube

/-! The signed density for balanced reads (§split). With balanced tables the product law is
uniform and `ψ_s = χ_s`. The correlation of `(-1)^{g(x)}` with any function of the reads is
at most the `L²` norm of the coefficients `C_g(s) = E g(x) χ_s(Z)`, and (eq:top) bounds the
part with `b - |s| ≤ m` by `η(g)^{1/2}`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U]

/-- `W(s) = E g(x) χ_s(Z)`. -/
def corr (S : System ι X U) (g : X → F) (s : Finset ι) : ℝ :=
  𝔼 x, 𝔼 u, sign (g x) * chi s (S.read x u)

omit [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U] in
theorem expect_expect_mul (c : ℝ) (G : X → U → ℝ) :
    𝔼 x, 𝔼 u, c * G x u = c * 𝔼 x, 𝔼 u, G x u := by
  simp_rw [← mul_expect]

/-- The correlation with a function of the reads, expanded in parities. -/
theorem corr_expand (S : System ι X U) (g : X → F) (G : (ι → F) → ℝ) :
    𝔼 x, 𝔼 u, sign (g x) * G (S.read x u) = ∑ s, walsh G s * corr S g s := by
  have h : ∀ x u, sign (g x) * G (S.read x u) =
      ∑ s, walsh G s * (sign (g x) * chi s (S.read x u)) := fun x u => by
    conv_lhs => rw [← walsh_inversion G (S.read x u)]
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  simp_rw [h, expect_sum_comm]
  refine sum_congr rfl fun s _ => ?_
  unfold corr
  rw [mul_expect]
  simp_rw [mul_expect]

/-- `|E g(x) G(Z)| ≤ ‖G‖₂ (Σ_s W(s)²)^{1/2}` with the uniform norm on the cube. -/
theorem corr_bound (S : System ι X U) (g : X → F) (G : (ι → F) → ℝ) :
    |𝔼 x, 𝔼 u, sign (g x) * G (S.read x u)| ≤
      Real.sqrt ((∑ z, G z ^ 2) / 2 ^ Fintype.card ι) *
        Real.sqrt (∑ s, corr S g s ^ 2) := by
  rw [corr_expand, ← walsh_parseval]
  exact abs_sum_mul_le _ _

/-- For a sign function of the reads: `|E (-1)^{g(x) + f(Z)}| ≤ (Σ_s W(s)²)^{1/2}`. -/
theorem sign_corr_bound (S : System ι X U) (g : X → F) (f : (ι → F) → F) :
    |𝔼 x, 𝔼 u, sign (g x + f (S.read x u))| ≤ Real.sqrt (∑ s, corr S g s ^ 2) := by
  have h := corr_bound S g (fun z => sign (f z))
  have h1 : (∑ z : ι → F, sign (f z) ^ 2) / 2 ^ Fintype.card ι = 1 := by
    have : ∀ z : ι → F, sign (f z) ^ 2 = 1 := fun z => by rw [sq, sign_mul_self]
    simp only [this, sum_const, card_univ, card_cube, nsmul_eq_mul, mul_one]
    push_cast; field_simp
  rw [h1, Real.sqrt_one, one_mul] at h
  simpa only [sign_add] using h

section Balanced

omit [Module F X] in
theorem marginal_of_balanced {T : X → F} (hT : Balanced T) (a : F) :
    (𝔼 y, if T y = a then (1:ℝ) else 0) = 1 / 2 := by
  have h1 : ∀ y, (if T y = 1 then (1:ℝ) else 0) = (1 - sign (T y)) / 2 := fun y => by
    rcases cases_bit (T y) with h | h <;> simp [h, sign]
  unfold Balanced at hT
  have hE : (𝔼 y, if T y = 1 then (1:ℝ) else 0) = 1 / 2 := by
    simp_rw [h1, ← expect_div, expect_sub_distrib, hT]
    simp
  rcases cases_bit a with rfl | rfl
  · have h0 : ∀ y, (if T y = 0 then (1:ℝ) else 0) = 1 - (if T y = 1 then (1:ℝ) else 0) :=
      fun y => by rcases cases_bit (T y) with h | h <;> simp [h]
    simp_rw [h0, expect_sub_distrib, hE]
    simp; norm_num
  · exact hE

variable (S : System ι X U)

omit [Fintype U] in
theorem prodLaw_of_balanced (h : ∀ j, Balanced (S.table j)) (z : ι → F) :
    S.prodLaw z = 1 / 2 ^ Fintype.card ι := by
  simp only [System.prodLaw, System.marginal, marginal_of_balanced (h _), prod_const,
    card_univ, one_div, inv_pow]

omit [Fintype ι] in
theorem coef_of_balanced (h : ∀ j, Balanced (S.table j)) (g : X → F) (s : Finset ι) :
    S.coef g s = corr S g s := by
  have hb : ∀ j, S.bias j = 0 := fun j => h j
  have hs : ∀ j, S.spread j = 1 := fun j => by simp [System.spread, hb]
  have hp : ∀ j a, S.psi j a = sign a := fun j a => by simp [System.psi, hb, hs]
  simp [System.coef, corr, System.psiSet, hp, chi]

omit [Fintype U] in
theorem norm2_of_balanced (h : ∀ j, Balanced (S.table j)) (P : (ι → F) → ℝ) :
    S.norm2 P = Real.sqrt ((∑ z, P z ^ 2) / 2 ^ Fintype.card ι) := by
  simp only [System.norm2, prodLaw_of_balanced S h, ← mul_sum]
  congr 1; ring

/-- (eq:top) bounds the coefficients with `b - |s| ≤ m`: their squares sum to at most
`η(g)^{1/2}`. The polynomial is `P = χ_{[b]} V_+`, of degree at most `m`. -/
theorem top_part (htop : TopBound) (h : ∀ j, Balanced (S.table j)) (g : X → F) {t m : ℕ}
    (hS : RankPromise S.shift t) (hm : 4 * m ≤ t) (hb : Fintype.card ι + 8 * m ≤ 3 * t) :
    ∑ s with Fintype.card ι - s.card ≤ m, corr S g s ^ 2 ≤ Real.sqrt (eta g) := by
  set a : Finset ι → ℝ := fun s => if Fintype.card ι - s.card ≤ m then corr S g s else 0
    with ha
  set A := ∑ s with Fintype.card ι - s.card ≤ m, corr S g s ^ 2 with hA
  have hA' : A = ∑ s, a s ^ 2 := by
    rw [hA, sum_filter]; exact sum_congr rfl fun s _ => by simp only [ha]; split_ifs <;> ring
  let P : (ι → F) → ℝ := fun z => ∑ s, a s * chi sᶜ z
  have hdeg : DegreeLE P m := by
    refine ⟨fun r => a rᶜ, fun r hr => ?_, fun z => ?_⟩
    · simp only [ha]
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by
        rw [card_compl]; have := card_le_univ r; omega))]
    · exact (Fintype.sum_equiv (compl_involutive.toPerm _) _ _
        (fun s => by simp)).symm
  have hcorr : 𝔼 x, 𝔼 u, sign (g x) * chi univ (S.read x u) * P (S.read x u) = A := by
    have : ∀ x u, sign (g x) * chi univ (S.read x u) * P (S.read x u) =
        ∑ s, a s * (sign (g x) * chi s (S.read x u)) := fun x u => by
      simp only [P, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [← chi_univ_mul_compl s (S.read x u), compl_eq_univ_sdiff]; ring
    simp_rw [this, expect_sum_comm]
    rw [hA']
    refine sum_congr rfl fun s _ => ?_
    rw [expect_expect_mul]
    simp only [ha]; split_ifs <;> simp [corr, sq]
  have hnorm : S.norm2 P ^ 2 = A := by
    rw [norm2_of_balanced S h, Real.sq_sqrt (by positivity)]
    have hp := parseval_sum (fun r => a rᶜ)
    have hP : ∀ z, P z = ∑ r, a rᶜ * chi r z := fun z =>
      (Fintype.sum_equiv (compl_involutive.toPerm _) _ _
        (fun s => by simp)).symm
    simp_rw [← hP] at hp
    rw [hp, hA']
    have : ∑ r : Finset ι, a rᶜ ^ 2 = ∑ s, a s ^ 2 :=
      Fintype.sum_equiv (compl_involutive.toPerm _) _ _ (fun s => by simp)
    rw [this]; field_simp
  have htb := htop ι X U S t m g P hS hm hb hdeg
  rw [hcorr, show S.norm2 P ^ 4 = (S.norm2 P ^ 2) ^ 2 by ring, hnorm] at htb
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have heta : 0 ≤ eta g := by
    unfold eta; exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _
  rw [Real.le_sqrt hA0 heta]
  rcases hA0.lt_or_eq with hpos | hzero
  · have : A ^ 2 * A ^ 2 ≤ eta g * A ^ 2 := by
      rw [abs_of_nonneg hA0] at htb; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [← hzero]; simpa using heta

/-- All coefficients: `Σ_s W(s)² ≤ η(g)^{1/2} + ε²`. -/
theorem total_mass (htop : TopBound) (h : ∀ j, Balanced (S.table j)) (g : X → F) {t m : ℕ}
    (hS : RankPromise S.shift t) (hm : 4 * m ≤ t) (hb : Fintype.card ι + 8 * m ≤ 3 * t) :
    ∑ s, corr S g s ^ 2 ≤ Real.sqrt (eta g) + S.bottomMass g m := by
  rw [← sum_filter_add_sum_filter_not univ (fun s : Finset ι => Fintype.card ι - s.card ≤ m)]
  refine add_le_add (top_part S htop h g hS hm hb) (le_of_eq ?_)
  unfold System.bottomMass
  refine sum_congr (by ext s; simp; have := card_le_univ s; omega) fun s _ => by
    rw [coef_of_balanced S h]

end Balanced

end Leak.Vector
