module

public import LeakSplit

/-! The signed density under the product law for arbitrary nonconstant tables (§split):
`{ψ_S}` is orthonormal in `L²(ρ)`, `ρ(z) Σ_S ψ_S(z) ψ_S(w) = 1[z = w]`, and (eq:density)
`E g(x) G(Z) = Σ_z ρ(z) V(z) G(z)` holds as an equality of signed measures. Consequently the
inversion accounting of §vector applies to the paper's split (eq:spliterr) `V = F + R` of each
nonzero character, with `‖F‖_{2,ρ}` and `‖R‖_{1,ρ}`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

theorem sum_F (f : F → ℝ) : ∑ a, f a = f 0 + f 1 := by
  have h : (univ : Finset F) = {0, 1} := by decide
  rw [h, sum_pair (by decide)]

section Density
variable {ι X U : Type} [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] (S : System ι X U)

theorem marginal_eq (j : ι) (a : F) : S.marginal j a = (1 + sign a * S.bias j) / 2 := by
  have h : ∀ y, (if S.table j y = a then (1:ℝ) else 0) = (1 + sign a * sign (S.table j y)) / 2 :=
    fun y => by
      rcases cases_bit a with rfl | rfl <;> rcases cases_bit (S.table j y) with h | h <;>
        simp [h, sign]
  unfold System.marginal System.bias
  simp_rw [h, ← expect_div, expect_add_distrib, ← mul_expect]
  simp

theorem marginal_pos {j : ι} (hT : ∃ y y', S.table j y ≠ S.table j y') (a : F) :
    0 < S.marginal j a := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, S.table j y = a := by
    obtain ⟨y, y', hne⟩ := hT
    rcases cases_bit a with rfl | rfl <;> rcases cases_bit (S.table j y) with h | h
    · exact ⟨y, h⟩
    · exact ⟨y', (cases_bit _).resolve_right fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨y', (cases_bit _).resolve_left fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨y, h⟩
  unfold System.marginal
  rw [Fintype.expect_eq_sum_div_card]
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) ?_) hc
  have := single_le_sum (f := fun y => if S.table j y = a then (1:ℝ) else 0)
    (fun y _ => by split_ifs <;> norm_num) (mem_univ y₀)
  simpa [hy₀] using this

theorem bias_sq_lt {j : ι} (hT : ∃ y y', S.table j y ≠ S.table j y') : S.bias j ^ 2 < 1 := by
  have h0 := marginal_pos S hT 0
  have h1 := marginal_pos S hT 1
  rw [marginal_eq] at h0 h1
  simp only [sign_zero, sign_one] at h0 h1
  nlinarith

/-- The two-point identities for one nonconstant read. -/
theorem two_point {j : ι} (hT : ∃ y y', S.table j y ≠ S.table j y') :
    (∑ a, S.marginal j a = 1) ∧ (∑ a, S.marginal j a * S.psi j a = 0) ∧
    (∑ a, S.marginal j a * S.psi j a ^ 2 = 1) ∧
    ∀ a a', S.marginal j a * (1 + S.psi j a * S.psi j a') = if a = a' then 1 else 0 := by
  have hb := bias_sq_lt S hT
  have ha : 0 < S.spread j := Real.sqrt_pos.2 (by linarith)
  have ha2 : S.spread j ^ 2 = 1 - S.bias j ^ 2 := Real.sq_sqrt (by linarith)
  have hm : ∀ a, S.marginal j a = (1 + sign a * S.bias j) / 2 := marginal_eq S j
  have hp : ∀ a, S.psi j a = (sign a - S.bias j) / S.spread j := fun a => rfl
  have hne : S.spread j ≠ 0 := ha.ne'
  refine ⟨?_, ?_, ?_, fun a a' => ?_⟩
  · rw [sum_F, hm, hm]; simp [sign_zero, sign_one]; ring
  · rw [sum_F, hm, hm, hp, hp]; simp only [sign_zero, sign_one]; field_simp; ring
  · rw [sum_F, hm, hm, hp, hp]; simp only [sign_zero, sign_one]
    field_simp
    rw [ha2]; ring
  · have h1b : (1:ℝ) - S.bias j ^ 2 ≠ 0 := by linarith
    have key : ∀ x y : ℝ, x / S.spread j * (y / S.spread j) = x * y / (1 - S.bias j ^ 2) := by
      intro x y; rw [div_mul_div_comm, ← sq, ha2]
    rw [hm, hp, hp, key]
    split_ifs with haa
    · subst haa
      rcases cases_bit a with rfl | rfl <;> simp only [sign_zero, sign_one] <;> field_simp <;>
        ring
    · rcases cases_bit a with rfl | rfl <;> rcases cases_bit a' with rfl | rfl
      · exact absurd rfl haa
      · simp only [sign_zero, sign_one]; rw [mul_eq_zero]; right; field_simp; ring
      · simp only [sign_zero, sign_one]; rw [mul_eq_zero]; right; field_simp; ring
      · exact absurd rfl haa

variable [Fintype ι] [Fintype U]

/-- `Σ_z Π_j f_j(z_j) = Π_j Σ_a f_j(a)`. -/
theorem sum_prod_coord (f : ι → F → ℝ) : ∑ z : ι → F, ∏ j, f j (z j) = ∏ j, ∑ a, f j a :=
  (Fintype.prod_sum f).symm

omit [Fintype U] in
theorem psiSet_eq (s : Finset ι) (z : ι → F) :
    S.psiSet s z = ∏ j, if j ∈ s then S.psi j (z j) else 1 := by
  rw [prod_ite_mem, univ_inter]; rfl

omit [Fintype U] in
/-- Orthonormality of `{ψ_S}` in `L²(ρ)`. -/
theorem ortho (hS : S.Nonconstant) (s s' : Finset ι) :
    ∑ z, S.prodLaw z * S.psiSet s z * S.psiSet s' z = if s = s' then 1 else 0 := by
  have h : ∀ z, S.prodLaw z * S.psiSet s z * S.psiSet s' z =
      ∏ j, (S.marginal j (z j) * (if j ∈ s then S.psi j (z j) else 1) *
        (if j ∈ s' then S.psi j (z j) else 1)) := fun z => by
    rw [psiSet_eq, psiSet_eq, System.prodLaw, ← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [h]
  have hpc := sum_prod_coord (fun j a => S.marginal j a * (if j ∈ s then S.psi j a else 1) *
    (if j ∈ s' then S.psi j a else 1))
  rw [hpc]
  have hj : ∀ j, ∑ a, S.marginal j a * (if j ∈ s then S.psi j a else 1) *
      (if j ∈ s' then S.psi j a else 1) = if (j ∈ s ↔ j ∈ s') then 1 else 0 := fun j => by
    obtain ⟨h1, h2, h3, -⟩ := two_point S (hS j)
    by_cases hs : j ∈ s <;> by_cases hs' : j ∈ s' <;> simp only [hs, hs', ite_true, ite_false,
      mul_one, iff_true, iff_false, not_true]
    · simpa [sq, mul_assoc] using h3
    · exact h2
    · simpa [mul_comm] using h2
    · exact h1
  simp_rw [hj]
  split_ifs with hss
  · subst hss; simp
  · obtain ⟨j, hj'⟩ : ∃ j, ¬ (j ∈ s ↔ j ∈ s') := by
      by_contra hall; push Not at hall; exact hss (ext hall)
    exact prod_eq_zero (mem_univ j) (by simp [hj'])

omit [Fintype U] in
/-- The kernel identity `ρ(z) Σ_S ψ_S(z) ψ_S(w) = 1[z = w]`. -/
theorem kernel (hS : S.Nonconstant) (z w : ι → F) :
    S.prodLaw z * ∑ s, S.psiSet s z * S.psiSet s w = if z = w then 1 else 0 := by
  have h1 : ∑ s : Finset ι, S.psiSet s z * S.psiSet s w =
      ∏ j, (1 + S.psi j (z j) * S.psi j (w j)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun s _ => by rw [System.psiSet, System.psiSet, ← prod_mul_distrib]
  rw [h1, System.prodLaw, ← prod_mul_distrib]
  have h2 : ∀ j, S.marginal j (z j) * (1 + S.psi j (z j) * S.psi j (w j)) =
      if z j = w j then 1 else 0 := fun j => (two_point S (hS j)).2.2.2 _ _
  simp_rw [h2]
  split_ifs with hzw
  · subst hzw; simp
  · obtain ⟨j, hj⟩ : ∃ j, z j ≠ w j := by
      by_contra hall; push Not at hall; exact hzw (funext hall)
    exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- (eq:density): `E g(x) G(Z) = Σ_z ρ(z) V(z) G(z)` for every real `G`. -/
theorem density_eq (hS : S.Nonconstant) (g : X → F) (G : (ι → F) → ℝ) :
    𝔼 x, 𝔼 u, sign (g x) * G (S.read x u) = ∑ z, S.prodLaw z * S.density g z * G z := by
  have h : ∀ x u, sign (g x) * G (S.read x u) =
      ∑ z, ∑ s, S.prodLaw z * (sign (g x) * S.psiSet s (S.read x u)) * S.psiSet s z * G z :=
    fun x u => by
      have hk : ∀ z, ∑ s, S.prodLaw z * (sign (g x) * S.psiSet s (S.read x u)) *
          S.psiSet s z * G z = sign (g x) * G z * (S.prodLaw z *
            ∑ s, S.psiSet s z * S.psiSet s (S.read x u)) := fun z => by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun s _ => by ring
      simp_rw [hk, kernel S hS]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp_rw [h, expect_sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [System.density, mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have : ∀ x u, S.prodLaw z * (sign (g x) * S.psiSet s (S.read x u)) * S.psiSet s z * G z =
      (S.prodLaw z * S.psiSet s z * G z) * (sign (g x) * S.psiSet s (S.read x u)) :=
    fun x u => by ring
  simp_rw [this, expect_expect_mul]
  rw [System.coef]; ring

omit [Fintype U] in
theorem prodLaw_nonneg (hS : S.Nonconstant) (z : ι → F) : 0 ≤ S.prodLaw z :=
  prod_nonneg fun j _ => (marginal_pos S (hS j) _).le

omit [Fintype U] in
theorem sum_prodLaw (hS : S.Nonconstant) : ∑ z, S.prodLaw z = 1 := by
  unfold System.prodLaw
  rw [sum_prod_coord]
  exact prod_eq_one fun j _ => (two_point S (hS j)).1

/-- The cell of a character is its signed density: `E[(-1)^{Σ_{i∈s} D_i} 1[Z = z]] =
ρ(z) V_s(z)`. -/
theorem cell_eq_density (hS : S.Nonconstant) {j : ℕ} (D : X → (Fin j → F))
    (s : Finset (Fin j)) (z : ι → F) :
    cell S D s z = S.prodLaw z * S.density (charSign D s) z := by
  have h := density_eq S hS (charSign D s) (fun w => ind (w = z))
  have hl : 𝔼 x, 𝔼 u, sign (charSign D s x) * ind (S.read x u = z) = cell S D s z := by
    unfold cell charSign; simp_rw [chi_eq_sign]
  rw [← hl, h]
  have : ∀ w, S.prodLaw w * S.density (charSign D s) w * ind (w = z) =
      ind (z = w) * (S.prodLaw w * S.density (charSign D s) w) := fun w => by
    rw [eq_comm (a := w)]; ring
  simp_rw [this, sum_ind_mul]

/-- **Theorem 1, the inversion step for arbitrary nonconstant tables.** If the signed density
`V_s` of every nonzero character of `D` splits as `F_s + R_s` with `‖F_s‖_{2,ρ} ≤ δ` and
`‖R_s‖_{1,ρ} ≤ κ` (the paper's (eq:spliterr)), then (eq:multi) holds with
`½ 2^{j/2} δ + 2^{j-1} κ` and, for uniform `D`, (eq:fiber) with `2^{j-1}(δ + κ)`. -/
theorem inversion_of_split (hS : S.Nonconstant) {j : ℕ} (D : X → (Fin j → F))
    (Fs Rs : Finset (Fin j) → (ι → F) → ℝ)
    (hsplit : ∀ s, s ≠ ∅ → ∀ z, S.density (charSign D s) z = Fs s z + Rs s z) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hF : ∀ s, s ≠ ∅ → S.norm2 (Fs s) ≤ δ)
    (hR : ∀ s, s ≠ ∅ → S.norm1 (Rs s) ≤ κ) :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) ≤
        Real.sqrt (2 ^ j) * δ / 2 + 2 ^ j * κ / 2 ∧
      ∀ a, prob (fun x (_ : U) => D x = a) = 1 / 2 ^ j →
        tv (S.condLaw D a) S.law ≤ 2 ^ j * (δ + κ) / 2 := by
  refine split_bounds S D S.prodLaw Fs (fun s z => S.prodLaw z * Rs s z)
    (prodLaw_nonneg S hS) (sum_prodLaw S hS) (fun s hs z => ?_) hδ hκ hF (fun s hs => ?_)
  · rw [cell_eq_density S hS, hsplit s hs]; ring
  · refine le_trans (le_of_eq ?_) (hR s hs)
    unfold System.norm1
    exact sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (prodLaw_nonneg S hS z)]

end Density

end Leak.Vector
