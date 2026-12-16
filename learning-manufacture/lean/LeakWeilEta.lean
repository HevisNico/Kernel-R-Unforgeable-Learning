module

public import LeakWeilOdd

/-! The third-difference statistic of the cubic trace phase. The second
additive difference of `Tr(λ x^7)` is an affine sign in `x^4` whose
coefficient is a polynomial of degree sixteen in the second direction with
leading coefficient `λ^4 h^8`. Its mean is nonzero only at the roots of that
coefficient, which gives `η(g) ≤ 17/q`. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical

open Exposure Polynomial

/-- The statistic `η(g) = E_{h,k} |E_x g(x) g(x+h) g(x+k) g(x+h+k)|`. -/
def eta {V : Type} [AddCommGroup V] [Fintype V] (g : V → ℝ) : ℝ :=
  𝔼 h, 𝔼 k, |𝔼 x, g x * g (x+h) * g (x+k) * g (x+h+k)|

variable {K : Type} [Field K] [Fintype K] [Algebra F K]

theorem charTwo_of_algebra : CharP K 2 := charP_of_injective_algebraMap' F 2

/-- The absolute trace is invariant under squaring. -/
theorem trace_sq (y : K) : Algebra.trace F K (y^2) = Algebra.trace F K y := by
  have : CharP K 2 := charTwo_of_algebra
  apply FaithfulSMul.algebraMap_injective F K
  rw [FiniteField.algebraMap_trace_eq_sum_pow,FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨m,hm⟩ : ∃ m, Module.finrank F K = m+1 :=
    Nat.exists_eq_add_one_of_ne_zero (Module.finrank_pos (R := F) (M := K)).ne'
  have hq : Fintype.card K = 2^(m+1) := by
    rw [Module.card_eq_pow_finrank (K := F),hm,ZMod.card]
  have hs (i : ℕ) : (y^2)^(2^i) = y^(2^(i+1)) := by rw [← pow_mul,pow_succ']
  simp only [hs]
  rw [hm,sum_range_succ (fun i => y^(2^(i+1))),sum_range_succ' (fun i => y^(2^i)),pow_zero,
    pow_one,← hq,FiniteField.pow_card]

theorem trace_four (y : K) : Algebra.trace F K (y^4) = Algebra.trace F K y := by
  rw [show y^4 = (y^2)^2 by ring,trace_sq,trace_sq]

/-- Coefficient of `x^4` in the second difference of `λ x^7`, after moving all
terms to `x^4` with the Frobenius invariance of the trace. -/
def cubeCoeff (l h k : K) : K :=
  l*(h*k^2+h^2*k) + (l*(h*k^4+h^4*k))^2 + (l*(h^2*k^4+h^4*k^2))^4

theorem seven_difference (l x h k : K) :
    Algebra.trace F K (l*(x^7 + (x+h)^7 + (x+k)^7 + (x+h+k)^7)) =
      Algebra.trace F K (cubeCoeff l h k * x^4) + Algebra.trace F K (l*(h^7+k^7+(h+k)^7)) := by
  have : CharP K 2 := charTwo_of_algebra
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  have he : x^7 + (x+h)^7 + (x+k)^7 + (x+h+k)^7 =
      x^4*(h*k^2+h^2*k) + x^2*(h*k^4+h^4*k) + x*(h^2*k^4+h^4*k^2) + (h^7+k^7+(h+k)^7) := by
    linear_combination (7*h^6*x + 21*h^5*k*x + 21*h^5*x^2 + 52*h^4*k^2*x + 52*h^4*k*x^2 +
      35*h^4*x^3 + 70*h^3*k^3*x + 105*h^3*k^2*x^2 + 70*h^3*k*x^3 + 35*h^3*x^4 +
      52*h^2*k^4*x + 105*h^2*k^3*x^2 + 105*h^2*k^2*x^3 + 52*h^2*k*x^4 + 21*h^2*x^5 +
      21*h*k^5*x + 52*h*k^4*x^2 + 70*h*k^3*x^3 + 52*h*k^2*x^4 + 21*h*k*x^5 + 7*h*x^6 +
      7*k^6*x + 21*k^5*x^2 + 35*k^4*x^3 + 35*k^3*x^4 + 21*k^2*x^5 + 7*k*x^6 + 2*x^7) * h2
  have h1 : Algebra.trace F K (l*(x^2*(h*k^4+h^4*k))) =
      Algebra.trace F K ((l*(h*k^4+h^4*k))^2*x^4) := by
    rw [← trace_sq]; ring_nf
  have h3 : Algebra.trace F K (l*(x*(h^2*k^4+h^4*k^2))) =
      Algebra.trace F K ((l*(h^2*k^4+h^4*k^2))^4*x^4) := by
    rw [← trace_four]; ring_nf
  rw [he,mul_add,mul_add,mul_add,map_add,map_add,map_add,h1,h3,cubeCoeff,add_mul,add_mul,
    map_add,map_add]
  ring_nf

theorem quartic_injective : Function.Injective (fun x : K => x^4) := by
  have : CharP K 2 := charTwo_of_algebra
  intro x y he
  have h := sub_pow_char_pow (p := 2) (n := 2) x y
  simp only at he
  norm_num at h
  rw [he,sub_self] at h
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)

theorem sign_mean_quartic (c : K) (t : F) :
    𝔼 x : K, sign (Algebra.trace F K (c*x^4) + t) = if c = 0 then sign t else 0 := by
  have hb : Function.Bijective (fun x : K => x^4) :=
    Finite.injective_iff_bijective.mp quartic_injective
  rw [Fintype.expect_bijective (fun x : K => x^4) hb
    (fun x => sign (Algebra.trace F K (c*x^4) + t)) (fun y => sign (Algebra.trace F K (c*y) + t))
    (fun _ => rfl)]
  by_cases hc : c = 0
  · simp [hc]
  rw [ite_eq_right hc]
  obtain ⟨z,hz⟩ := Algebra.trace_surjective F K 1
  refine cancel_sign (c⁻¹*z) fun y => ?_
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hc,one_mul,map_add,hz]
  ring

/-- The cubic trace phase `y ↦ (-1)^{Tr(λ y^7)}`. -/
def phase7 (l : K) (y : K) : ℝ := sign (Algebra.trace F K (l*y^7))

theorem fourfold (l x h k : K) :
    phase7 l x * phase7 l (x+h) * phase7 l (x+k) * phase7 l (x+h+k) =
      sign (Algebra.trace F K (cubeCoeff l h k * x^4) +
        Algebra.trace F K (l*(h^7+k^7+(h+k)^7))) := by
  rw [← seven_difference,phase7,phase7,phase7,phase7,← sign_add,← sign_add,← sign_add,
    ← map_add,← map_add,← map_add]
  ring_nf

theorem inner_abs (l h k : K) :
    |𝔼 x, phase7 l x * phase7 l (x+h) * phase7 l (x+k) * phase7 l (x+h+k)| =
      if cubeCoeff l h k = 0 then 1 else 0 := by
  simp only [fourfold,sign_mean_quartic]
  split
  · exact abs_sign _
  · exact abs_zero

/-- The coefficient as a polynomial in the second direction. -/
def cubePoly (l h : K) : K[X] :=
  C (l^4*h^8) * X^16 + C (l^2*h^2 + l^4*h^16) * X^8 + C (l*h + l^2*h^8) * X^2 + C (l*h^2) * X

theorem cubePoly_eval (l h k : K) : (cubePoly l h).eval k = cubeCoeff l h k := by
  have : CharP K 2 := charTwo_of_algebra
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  simp only [cubePoly,cubeCoeff,Polynomial.eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination (-(2*h^14*k^10*l^4 + 3*h^12*k^12*l^4 + 2*h^10*k^14*l^4 + h^5*k^5*l^2)) * h2

omit [Fintype K] [Algebra F K] in
theorem cubePoly_coeff (l h : K) : (cubePoly l h).coeff 16 = l^4*h^8 := by
  rw [cubePoly,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    coeff_C_mul_X_pow,coeff_C_mul_X]
  norm_num

omit [Fintype K] [Algebra F K] in
theorem cubePoly_degree (l h : K) : (cubePoly l h).natDegree ≤ 16 := by
  unfold cubePoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ?_ ?_ ) ?_) ?_
  all_goals first
    | exact (natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
    | exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))

theorem root_count {l h : K} (hl : l ≠ 0) (hh : h ≠ 0) :
    (univ.filter fun k => cubeCoeff l h k = 0).card ≤ 16 := by
  have hp : cubePoly l h ≠ 0 := by
    intro he
    have := cubePoly_coeff l h
    rw [he,coeff_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hh) this.symm
  have hs : (univ.filter fun k => cubeCoeff l h k = 0) ⊆ (cubePoly l h).roots.toFinset := by
    intro k hk
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot,cubePoly_eval]
    exact (mem_filter.mp hk).2
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (cubePoly_degree l h)))

/-- **Third differences of the cubic trace phase.** For every nonzero `λ`,
`η(g) ≤ 17/q` where `g(y) = (-1)^{Tr(λ y^7)}` and `q = |K|`. -/
theorem eta_seven {l : K} (hl : l ≠ 0) : eta (phase7 l) ≤ 17 / Fintype.card K := by
  have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hrow (h : K) : (𝔼 k, |𝔼 x, phase7 l x * phase7 l (x+h) * phase7 l (x+k) *
      phase7 l (x+h+k)|) =
      ((univ.filter fun k => cubeCoeff l h k = 0).card : ℝ) / Fintype.card K := by
    simp only [inner_abs]
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hb (h : K) : ((univ.filter fun k => cubeCoeff l h k = 0).card : ℝ) ≤
      if h = 0 then (Fintype.card K : ℝ) else 16 := by
    split
    · exact_mod_cast card_le_univ _
    · exact_mod_cast root_count hl (by assumption)
  unfold eta
  simp only [hrow]
  rw [Fintype.expect_eq_sum_div_card,← sum_div]
  have hs : ∑ h : K, ((univ.filter fun k => cubeCoeff l h k = 0).card : ℝ) ≤
      17 * Fintype.card K := by
    refine (sum_le_sum fun h _ => hb h).trans ?_
    rw [sum_ite,sum_const,sum_const,filter_eq' univ (0:K),ite_eq_left (mem_univ _),card_singleton,
      filter_ne' univ (0:K),card_erase_of_mem (mem_univ _),card_univ]
    have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub h1]
    push_cast
    nlinarith
  rw [div_div,div_le_div_iff₀ (by positivity) hq]
  nlinarith

end Leak.Weil
