module

public import LeakWeilEta

/-! The cubic trace phase on the index space. The index is any finite binary
vector space with a surjective linear map onto the field; the paper's case is
the first `n'` bits of `x ∈ F₂ⁿ` read in an arbitrary binary basis. Every
binary Walsh coefficient of the phase is at most `6/√q`, a frequency that
does not factor through the field has coefficient zero, and the third
difference statistic is the same as on the field. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical

open Exposure Polynomial

/-! ### The degree-seven case over the field -/

section Field
variable {K : Type} [Field K] [Fintype K] [Algebra F K]

omit [Fintype K] [Algebra F K] in
theorem seven_natDegree {l : K} (hl : l ≠ 0) (a : K) :
    (C l * X^7 + C a * X).natDegree = 7 := by
  have h1 : (C l * X^7 : K[X]).natDegree = 7 := natDegree_C_mul_X_pow 7 l hl
  have h2 : (C a * X : K[X]).natDegree < 7 :=
    ((natDegree_C_mul_le a X).trans natDegree_X_le).trans_lt (by norm_num)
  rw [natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h2),h1]

/-- **Weil bound for `λx⁷ + ax`** (KSS Theorem 4.6 with `d = 7`, in characteristic two). -/
theorem weil_seven {l : K} (hl : l ≠ 0) (a : K) :
    |∑ x : K, sign (Algebra.trace F K (l*x^7 + a*x))| ≤ 6 * Real.sqrt (Fintype.card K) := by
  have h := odd_weil (f := C l * X^7 + C a * X) (by rw [seven_natDegree hl]; decide)
  rw [seven_natDegree hl] at h
  simp only [Polynomial.eval_add,eval_mul,eval_C,eval_pow,eval_X] at h
  norm_num at h
  simpa only [map_add] using h

/-- Every binary linear functional on the field is `y ↦ Tr(a y)`. -/
theorem mask_eq_trace (χ : Mask K) : ∃ a : K, ∀ y, χ y = Algebra.trace F K (a*y) := by
  have ht : Algebra.trace F K ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := Algebra.trace_surjective F K 1
    rw [he,LinearMap.zero_apply] at hz
    exact zero_ne_one hz
  obtain ⟨a,ha⟩ := Arithmetic.represent ht χ
  exact ⟨a,fun y => (DFunLike.congr_fun ha y).symm⟩

/-- Walsh coefficients of the cubic trace phase: `‖ĝ‖_∞ ≤ 6/√q`. -/
theorem walsh_seven {l : K} (hl : l ≠ 0) (χ : Mask K) :
    |𝔼 y, phase7 l y * sign (χ y)| ≤ 6 / Real.sqrt (Fintype.card K) := by
  obtain ⟨a,ha⟩ := mask_eq_trace χ
  have he (y : K) : phase7 l y * sign (χ y) = sign (Algebra.trace F K (l*y^7 + a*y)) := by
    rw [phase7,ha,← sign_add,map_add,mul_comm a y]
  simp only [he]
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,abs_div,Nat.abs_cast,div_le_div_iff₀ hq (by positivity)]
  refine (mul_le_mul_of_nonneg_right (weil_seven hl a) (by positivity)).trans_eq ?_
  rw [mul_assoc,Real.mul_self_sqrt hq.le]

end Field

/-! ### Pulling back along a surjective linear map -/

section Pullback
variable {V W : Type} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Fintype W]

/-- A surjective binary linear map pushes the uniform law forward to the uniform law. -/
theorem expect_surjective {π : V →ₗ[F] W} (hπ : Function.Surjective π) (G : W → ℝ) :
    𝔼 x, G (π x) = 𝔼 y, G y := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hs' (y : W) : π (s y) = y := DFunLike.congr_fun hs y
  let e : V ≃ W × LinearMap.ker π :=
    { toFun := fun x => (π x,⟨x - s (π x),by simp [LinearMap.mem_ker,hs']⟩)
      invFun := fun p => s p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨y,k,hk⟩ := p
        rw [LinearMap.mem_ker] at hk
        simp [hs',hk] }
  have hc : Fintype.card V = Fintype.card W * Fintype.card (LinearMap.ker π) := by
    rw [Fintype.card_congr e,Fintype.card_prod]
  have hk : 0 < Fintype.card (LinearMap.ker π) := Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Fintype.sum_equiv e.symm (fun p => G p.1) (fun x => G (π x)) (fun p => by
      simp [e,hs']),
    Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,hc,Nat.cast_mul]
  rw [← mul_sum,mul_comm (Fintype.card W : ℝ),mul_div_mul_left _ _ (by positivity)]

omit [Fintype W] in
/-- A Walsh frequency that does not vanish on the kernel sees nothing of a
function of the projection. -/
theorem walsh_kernel {π : V →ₗ[F] W} (G : W → ℝ) (χ : Mask V) {u : V} (hu : π u = 0)
    (hχ : χ u ≠ 0) : 𝔼 x, G (π x) * sign (χ x) = 0 := by
  have h1 : χ u = 1 := (cases_bit _).resolve_left hχ
  have he := Fintype.expect_equiv (Equiv.addRight u) (fun x => G (π x) * sign (χ x))
    (fun x => -(G (π x) * sign (χ x))) (fun x => by
      simp [map_add,hu,h1,sign_add,show sign 1 = -1 by simp [sign]])
  rw [expect_neg_distrib] at he
  linarith

omit [Fintype V] in
theorem walsh_factor {π : V →ₗ[F] W} (hπ : Function.Surjective π) (χ : Mask V)
    (hχ : ∀ u, π u = 0 → χ u = 0) : ∃ χ' : Mask W, ∀ x, χ x = χ' (π x) := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hs' (y : W) : π (s y) = y := DFunLike.congr_fun hs y
  refine ⟨χ.comp s,fun x => ?_⟩
  have hk := hχ (x - s (π x)) (by simp [hs'])
  rw [map_sub,sub_eq_zero] at hk
  exact hk

/-- Every Walsh coefficient of `G ∘ π` is a Walsh coefficient of `G` or zero. -/
theorem walsh_pullback {π : V →ₗ[F] W} (hπ : Function.Surjective π) (G : W → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hG : ∀ χ : Mask W, |𝔼 y, G y * sign (χ y)| ≤ B) (χ : Mask V) :
    |𝔼 x, G (π x) * sign (χ x)| ≤ B := by
  by_cases h : ∀ u, π u = 0 → χ u = 0
  · obtain ⟨χ',hχ'⟩ := walsh_factor hπ χ h
    simp only [hχ']
    rw [expect_surjective hπ (fun y => G y * sign (χ' y))]
    exact hG χ'
  push Not at h
  obtain ⟨u,hu,hχ⟩ := h
  rw [walsh_kernel G χ hu hχ,abs_zero]
  exact hB

theorem eta_pullback {π : V →ₗ[F] W} (hπ : Function.Surjective π) (G : W → ℝ) :
    eta (fun x => G (π x)) = eta G := by
  unfold eta
  have hin (h k : V) : (𝔼 x, G (π x) * G (π (x+h)) * G (π (x+k)) * G (π (x+h+k))) =
      𝔼 y, G y * G (y + π h) * G (y + π k) * G (y + π h + π k) := by
    simp only [map_add]
    exact expect_surjective hπ (fun y => G y * G (y + π h) * G (y + π k) * G (y + π h + π k))
  simp only [hin]
  rw [expect_surjective hπ (fun a => 𝔼 k, |𝔼 y, G y * G (y + a) * G (y + π k) *
    G (y + a + π k)|)]
  refine Finset.expect_congr rfl fun a _ => ?_
  exact expect_surjective hπ (fun b => |𝔼 y, G y * G (y + a) * G (y + b) * G (y + a + b)|)

end Pullback

/-! ### The phase on the index space -/

section Index
variable {V K : Type} [AddCommGroup V] [Module F V] [Fintype V]
  [Field K] [Fintype K] [Algebra F K]

/-- The paper's sign `g(x) = (-1)^{Tr(λ (x')⁷)}`, where `x' = π x` is the projected
index read in the field. -/
def indexPhase (π : V →ₗ[F] K) (l : K) (x : V) : ℝ := phase7 l (π x)

/-- `B_g = ‖ĝ‖_∞ ≤ 6/√N'` for every binary Walsh frequency on the index space. -/
theorem index_walsh {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0)
    (χ : Mask V) : |𝔼 x, indexPhase π l x * sign (χ x)| ≤ 6 / Real.sqrt (Fintype.card K) :=
  walsh_pullback hπ (phase7 l) (by positivity) (walsh_seven hl) χ

omit [Fintype K] in
/-- A frequency on an ignored bit has coefficient zero. -/
theorem index_walsh_ignored (π : V →ₗ[F] K) (l : K) (χ : Mask V) {u : V} (hu : π u = 0)
    (hχ : χ u ≠ 0) : 𝔼 x, indexPhase π l x * sign (χ x) = 0 :=
  walsh_kernel (phase7 l) χ hu hχ

/-- The mean of the phase. -/
theorem index_mean {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0) :
    |𝔼 x, indexPhase π l x| ≤ 6 / Real.sqrt (Fintype.card K) := by
  have h := index_walsh hπ hl 0
  simpa [sign_zero] using h

theorem index_eta {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0) :
    eta (indexPhase π l) ≤ 17 / Fintype.card K := by
  rw [show indexPhase π l = fun x => phase7 l (π x) from rfl,eta_pullback hπ]
  exact eta_seven hl

/-- With `n' ≥ n-1`, i.e. `|V| ≤ 2|K|`: `η(g) ≤ 34/N`. -/
theorem index_eta_N {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0)
    (hc : Fintype.card V ≤ 2 * Fintype.card K) :
    eta (indexPhase π l) ≤ 34 / Fintype.card V := by
  refine (index_eta hπ hl).trans ?_
  have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc' : (Fintype.card V : ℝ) ≤ 2 * Fintype.card K := by exact_mod_cast hc
  rw [div_le_div_iff₀ hK hV]
  linarith

/-- With `|V| ≤ 2|K|`: `B_g² ≤ 72/N` and `|E g| ≤ 6√(2/N)`. -/
theorem index_walsh_sq {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0)
    (hc : Fintype.card V ≤ 2 * Fintype.card K) (χ : Mask V) :
    |𝔼 x, indexPhase π l x * sign (χ x)|^2 ≤ 72 / Fintype.card V := by
  have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc' : (Fintype.card V : ℝ) ≤ 2 * Fintype.card K := by exact_mod_cast hc
  have h := index_walsh hπ hl χ
  have h0 := abs_nonneg (𝔼 x, indexPhase π l x * sign (χ x))
  refine (pow_le_pow_left₀ h0 h 2).trans ?_
  rw [div_pow,Real.sq_sqrt hK.le,div_le_div_iff₀ hK hV]
  nlinarith

theorem index_mean_N {π : V →ₗ[F] K} (hπ : Function.Surjective π) {l : K} (hl : l ≠ 0)
    (hc : Fintype.card V ≤ 2 * Fintype.card K) :
    |𝔼 x, indexPhase π l x| ≤ 6 * Real.sqrt (2 / Fintype.card V) := by
  have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hc' : (Fintype.card V : ℝ) ≤ 2 * Fintype.card K := by exact_mod_cast hc
  refine (index_mean hπ hl).trans ?_
  rw [div_eq_mul_inv,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 6),← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [inv_eq_one_div,div_le_div_iff₀ hK hV]
  linarith

end Index

/-! ### The binary index `x ∈ F₂ⁿ` and its first `n'` bits -/

/-- Restriction to the first `n'` coordinates. -/
def firstBits {n n' : ℕ} (h : n' ≤ n) : (Fin n → F) →ₗ[F] (Fin n' → F) :=
  LinearMap.funLeft F F (Fin.castLE h)

theorem firstBits_surjective {n n' : ℕ} (h : n' ≤ n) : Function.Surjective (firstBits h) :=
  LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective h)

/-- The projected index `x'` read in the field through an arbitrary binary basis `e`. -/
def readIndex {K : Type} [Field K] [Algebra F K] {n n' : ℕ} (h : n' ≤ n)
    (e : (Fin n' → F) ≃ₗ[F] K) : (Fin n → F) →ₗ[F] K :=
  e.toLinearMap.comp (firstBits h)

theorem readIndex_surjective {K : Type} [Field K] [Algebra F K] {n n' : ℕ} (h : n' ≤ n)
    (e : (Fin n' → F) ≃ₗ[F] K) : Function.Surjective (readIndex h e) :=
  e.surjective.comp (firstBits_surjective h)

theorem card_index (n : ℕ) : Fintype.card (Fin n → F) = 2^n := by
  simp [ZMod.card]

/-- For `n' = n` or `n' = n - 1`, the index space has at most twice as many points as the
field. -/
theorem card_index_le {K : Type} [Field K] [Fintype K] {n n' : ℕ}
    (hK : Fintype.card K = 2^n') (hn : n ≤ n' + 1) :
    Fintype.card (Fin n → F) ≤ 2 * Fintype.card K := by
  rw [card_index,hK,← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) hn

end Leak.Weil
