module

public import LeakBalanced

/-! Passing from the field `F_{2^{n'}}` to the index space. The index sign of Theorem 1 is
`g(x) = (-1)^{Tr(λ (x')^7)}` with `x'` a surjective binary linear image of `x`. A surjective
linear map pushes the uniform law forward to the uniform law, so `η` is unchanged and the
Walsh coefficients of `g` are those of the field sign (or zero). Every nonzero character of
`D = A((x')^7)` is again a cubic trace sign, by nondegeneracy of the trace pairing. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

variable {X E : Type} [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup E] [Module F E] [Fintype E]

/-- A surjective linear map pushes the uniform law forward to the uniform law. -/
theorem expect_comp_onto (π : X →ₗ[F] E) (hπ : Function.Surjective π) (f : E → ℝ) :
    𝔼 x, f (π x) = 𝔼 e, f e := by
  have hfib : ∀ e, #{x | π x = e} = #{x | π x = 0} := fun e =>
    AddMonoidHom.card_fiber_eq_of_mem_range π (hπ e) ⟨0, map_zero π⟩
  have hsum : ∀ f : E → ℝ, ∑ x, f (π x) = (#{x | π x = 0} : ℝ) * ∑ e, f e := by
    intro f
    rw [← sum_fiberwise univ π (fun x => f (π x)), mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, hfib,
      nsmul_eq_mul]
  have hc := hsum (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum, hc]
  have hE : (Fintype.card E : ℝ) ≠ 0 := by
    have : 0 < Fintype.card E := Fintype.card_pos
    positivity
  have h0 : (#{x | π x = 0} : ℝ) ≠ 0 := by
    have : 0 < #{x | π x = 0} := card_pos.2 ⟨0, by simp⟩
    positivity
  field_simp

/-- `η(h ∘ π) = η(h)` for surjective linear `π`. -/
theorem eta_comp (π : X →ₗ[F] E) (hπ : Function.Surjective π) (h : E → F) :
    eta (fun x => h (π x)) = eta h := by
  unfold eta
  simp only [map_add]
  have hin : ∀ a b : X, 𝔼 x, sign (h (π x) + h (π x + π a) + h (π x + π b) +
      h (π x + π a + π b)) = 𝔼 e, sign (h e + h (e + π a) + h (e + π b) + h (e + π a + π b)) :=
    fun a b => expect_comp_onto π hπ
      (fun e => sign (h e + h (e + π a) + h (e + π b) + h (e + π a + π b)))
  simp_rw [hin]
  rw [expect_comp_onto π hπ (fun p => 𝔼 b, |𝔼 e, sign (h e + h (e + p) + h (e + π b) +
    h (e + p + π b))|)]
  refine expect_congr rfl fun p _ => ?_
  exact expect_comp_onto π hπ (fun q => |𝔼 e, sign (h e + h (e + p) + h (e + q) +
    h (e + p + q))|)

/-- The Walsh coefficients of `h ∘ π` are Walsh coefficients of `h` or zero. -/
theorem fourier_comp (π : X →ₗ[F] E) (hπ : Function.Surjective π) {h : E → F} {B : ℝ}
    (hB : FourierBound h B) : FourierBound (fun x => h (π x)) B := by
  intro l
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  by_cases hk : ∃ k, π k = 0 ∧ l k ≠ 0
  · obtain ⟨k, hk0, hlk⟩ := hk
    have hl1 : l k = 1 := (cases_bit (l k)).resolve_left hlk
    have hzero : coeff (fun x => sign (h (π x))) l = 0 := by
      unfold coeff
      have hneg := Fintype.expect_equiv (Equiv.addRight k)
        (fun x => sign (h (π (x + k))) * sign (l (x + k)))
        (fun x => sign (h (π x)) * sign (l x)) (fun _ => rfl)
      have hrw : ∀ x, sign (h (π (x + k))) * sign (l (x + k)) =
          -(sign (h (π x)) * sign (l x)) := fun x => by
        rw [map_add, map_add, hk0, add_zero, hl1, sign_add, sign_one]; ring
      simp_rw [hrw, expect_neg_distrib] at hneg
      linarith
    rw [hzero, abs_zero]; exact hB0
  · push Not at hk
    obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
    have hl : ∀ x, l x = (l ∘ₗ σ) (π x) := fun x => by
      have h1 : π (x - σ (π x)) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply π σ, hσ, LinearMap.id_apply, sub_self]
      have h2 := hk _ h1
      rw [map_sub, sub_eq_zero] at h2
      simpa using h2
    have : coeff (fun x => sign (h (π x))) l = coeff (fun e => sign (h e)) (l ∘ₗ σ) := by
      unfold coeff
      simp_rw [hl]
      exact expect_comp_onto π hπ (fun e => sign (h e) * sign ((l ∘ₗ σ) e))
    rw [this]; exact hB _

/-- `χ_s(z) = (-1)^{Σ_{i ∈ s} z_i}`. -/
theorem chi_eq_sign {ι : Type} (s : Finset ι) (z : ι → F) :
    chi s z = sign (∑ i ∈ s, z i) := by
  rw [sign_sum]; rfl

/-- Every nonzero character of `A(y)` is a trace form `Tr(λ y)` with `λ ≠ 0`. -/
theorem character_trace (hdual : TraceDual) (E : Type) [Field E] [Fintype E] [Algebra F E]
    {j : ℕ} (A : E →ₗ[F] (Fin j → F)) (hA : Function.Surjective A) {s : Finset (Fin j)}
    (hs : s.Nonempty) :
    ∃ lam : E, lam ≠ 0 ∧ ∀ y, ∑ i ∈ s, A y i = Algebra.trace F E (lam * y) := by
  let φ : Mask E := (∑ i ∈ s, LinearMap.proj i) ∘ₗ A
  have hφ : ∀ y, φ y = ∑ i ∈ s, A y i := fun y => by simp [φ]
  obtain ⟨lam, hlam⟩ := hdual E φ
  refine ⟨lam, fun h0 => ?_, fun y => by rw [← hφ, hlam]⟩
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨y, hy⟩ := hA (Pi.single i₀ 1)
  have h1 : φ y = 1 := by
    rw [hφ, hy, sum_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => absurd hi₀ h)]
    simp
  rw [hlam, h0, zero_mul, map_zero] at h1
  exact zero_ne_one h1

end Leak.Vector
