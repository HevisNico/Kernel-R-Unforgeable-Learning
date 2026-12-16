module

public import LeakWeilStepanov
public import LeakWeilPowerSums
public import ArithWeilDescent

/-! The odd-degree Weil bound over binary fields. The weight of a monic
polynomial is the binary sign of the trace of `∑ f_k p_k`, where `p_k` are
the power sums of its roots. It is multiplicative, it vanishes on average
in every degree at least `deg f`, and on orbit polynomials it is the trace
phase over the extension. The rough Stepanov estimate over all extensions
then descends to the sharp coefficient `deg f - 1`. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical

open Exposure Polynomial
open Arithmetic.Weil (Multiplicative totals monics mem_monics Uniform descend orbitPoly)

variable {K : Type} [Field K]

/-- `∑_{k=1}^{deg f} f_k p_k(P)`. -/
def phase (f P : K[X]) : K := ∑ i ∈ range f.natDegree, f.coeff (i+1) * psum (i+1) P

theorem phase_mul (f : K[X]) {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic) :
    phase f (P*Q) = phase f P + phase f Q := by
  rw [phase,phase,phase,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [psum_mul hP hQ,mul_add]

theorem phase_one (f : K[X]) : phase f 1 = 0 := by simp [phase,psum_one]

theorem phase_linear (f : K[X]) (x : K) : phase f (X - C x) = f.eval x - f.coeff 0 := by
  rw [eval_eq_sum_range,sum_range_succ',phase]
  simp only [psum_linear x (Nat.succ_pos _),pow_zero,mul_one,add_sub_cancel_right]

theorem phase_orbit {L : Type} [Fintype K] [Field L] [Fintype L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (f : K[X]) (x : L) :
    phase f (orbitPoly K x) = Algebra.trace K L
      ((f.map (algebraMap K L)).eval x - algebraMap K L (f.coeff 0)) := by
  rw [eval_eq_sum_range,natDegree_map,sum_range_succ']
  simp only [coeff_map,pow_zero,mul_one,add_sub_cancel_right,map_sum,phase]
  refine sum_congr rfl fun i _ => ?_
  rw [psum_orbit x (Nat.succ_pos _),← Algebra.smul_def,map_smul,smul_eq_mul]

theorem phase_shift {f P : K[X]} {N : ℕ} (hP : P.Monic) (hN : P.natDegree = N)
    (hd : f.natDegree ≤ N) (hd1 : 1 ≤ f.natDegree) (c : K) :
    phase f (P + C c * X^(N-f.natDegree)) =
      phase f P - f.leadingCoeff * ((f.natDegree:K) * c) := by
  set d := f.natDegree with hdd
  have hl : (C c * X^(N-d)).natDegree < P.natDegree :=
    (natDegree_C_mul_X_pow_le c _).trans_lt (by omega)
  have hN' : (P + C c * X^(N-d)).natDegree = N := by
    rw [natDegree_add_eq_left_of_natDegree_lt hl,hN]
  have hr := reverse_shift (c := c) hN hd hN'
  have h0 : P.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse,hP.leadingCoeff]
  obtain ⟨E,hE,hs⟩ := logSeries_shift h0 hd1 c
  have hk (i : ℕ) (hi : i < d) : psum (i+1) (P + C c * X^(N-d)) =
      psum (i+1) P + if i+1 = d then -((d:K)*c) else 0 := by
    rw [psum,hr,hs,map_add,← psum,PowerSeries.coeff_X_pow_mul']
    congr 1
    by_cases he : i+1 = d
    · rw [ite_eq_left (by omega),he,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply,hE,
        ite_eq_left rfl]
    rw [ite_eq_right (by omega),ite_eq_right he]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le' hd1
  have hsum : phase f (P + C c * X^(N-d)) =
      ∑ i ∈ range d, (f.coeff (i+1) * psum (i+1) P +
        f.coeff (i+1) * if i+1 = d then -((d:K)*c) else 0) := by
    rw [phase]
    exact sum_congr rfl fun i hi => by rw [hk i (mem_range.mp hi),mul_add]
  rw [hsum,sum_add_distrib,← phase,he,sum_range_succ,sum_eq_zero (fun i hi => by
    rw [ite_eq_right (by have := mem_range.mp hi; omega),mul_zero]),ite_eq_left rfl,← he,
    leadingCoeff,← hdd]
  ring

/-- The sign weight attached to an odd-degree polynomial. -/
def oddWeight [Algebra F K] (f P : K[X]) : ℂ := (sign (Algebra.trace F K (phase f P)) : ℂ)

section Weight
variable [Algebra F K]

theorem weight_one (f : K[X]) : oddWeight f 1 = 1 := by
  simp [oddWeight,phase_one,sign_zero]

theorem weight_mul (f : K[X]) : Multiplicative (oddWeight f) := by
  intro P Q hP hQ
  rw [oddWeight,oddWeight,oddWeight,phase_mul f hP hQ,map_add,sign_add,Complex.ofReal_mul]

theorem weight_linear (f : K[X]) (x : K) :
    oddWeight f (X - C x) = (sign (Algebra.trace F K (f.eval x - f.coeff 0)) : ℂ) := by
  rw [oddWeight,phase_linear]

omit [Algebra F K] in
theorem shift_mem [Fintype K] {N d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ N) (c : K) {P : K[X]}
    (hP : P ∈ monics K N) : P + C c * X^(N-d) ∈ monics K N := by
  obtain ⟨hm,hn⟩ := mem_monics.mp hP
  have hl : (C c * X^(N-d)).natDegree < P.natDegree :=
    (natDegree_C_mul_X_pow_le c _).trans_lt (by omega)
  exact mem_monics.mpr ⟨hm.add_of_left (degree_lt_degree hl),
    by rw [natDegree_add_eq_left_of_natDegree_lt hl,hn]⟩

theorem totals_vanish [Fintype K] {f : K[X]} (hf : Odd f.natDegree) {N : ℕ}
    (hN : f.natDegree ≤ N) : totals (oddWeight f) N = 0 := by
  have : CharP K 2 := charP_of_injective_algebraMap' F 2
  set d := f.natDegree with hdd
  have hd1 : 1 ≤ d := hf.pos
  have hdK : (d:K) = 1 := by
    obtain ⟨m,hm⟩ := hf
    rw [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_two,CharTwo.two_eq_zero,zero_mul,zero_add,
      Nat.cast_one]
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h; rw [h,natDegree_zero] at hdd; omega)
  obtain ⟨y,hy⟩ := Algebra.trace_surjective F K 1
  let c := -(f.leadingCoeff⁻¹ * y)
  have hc : -(f.leadingCoeff * ((d:K)*c)) = y := by
    simp only [c,hdK,one_mul,mul_neg,neg_neg,mul_inv_cancel_left₀ hlc]
  have hw (P : K[X]) (hP : P ∈ monics K N) :
      oddWeight f P = -oddWeight f (P + C c * X^(N-d)) := by
    obtain ⟨hm,hn⟩ := mem_monics.mp hP
    rw [oddWeight,oddWeight,phase_shift hm hn hN hd1 c,sub_eq_add_neg,hc,map_add,hy,sign_add]
    simp [sign]
  have he : totals (oddWeight f) N = -totals (oddWeight f) N := by
    rw [totals,← sum_neg_distrib]
    refine sum_nbij' (fun P => P + C c * X^(N-d)) (fun P => P + C (-c) * X^(N-d))
      (fun P hP => shift_mem hd1 hN c hP) (fun P hP => shift_mem hd1 hN (-c) hP)
      (fun P _ => by simp) (fun P _ => by simp) ?_
    exact hw
  have h2 : (2:ℂ)*totals (oddWeight f) N = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem odd_uniform [Fintype K] {f : K[X]} (hf : Odd f.natDegree) :
    Uniform (oddWeight f) (66*f.natDegree) := by
  intro L _ _ _ _ _
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := f.map (algebraMap K L) - C (algebraMap K L (f.coeff 0))
  have hg : g.natDegree = f.natDegree := by
    rw [natDegree_sub_C,natDegree_map]
  have he (x : L) : oddWeight f (orbitPoly K x) =
      (sign (Algebra.trace F L (g.eval x)) : ℂ) := by
    rw [oddWeight,phase_orbit,Algebra.trace_trace]
    simp only [g,eval_sub,eval_C]
  simp only [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  have h := rough_odd (K := L) (f := g) (by rw [hg]; exact hf)
  rwa [hg] at h

/-- **Odd-degree Weil bound in characteristic two.** For every polynomial `f`
of odd degree `d` over a finite field `K` of characteristic two,
`|∑_x (-1)^{Tr f(x)}| ≤ (d-1)√|K|`. -/
theorem odd_weil [Fintype K] {f : K[X]} (hf : Odd f.natDegree) :
    |∑ x : K, sign (Algebra.trace F K (f.eval x))| ≤
      ((f.natDegree:ℝ) - 1) * Real.sqrt (Fintype.card K) := by
  have hd1 : 1 ≤ f.natDegree := hf.pos
  have h := descend (N := f.natDegree - 1) (weight_mul f) (weight_one f)
    (fun i hi => totals_vanish hf (by omega)) (odd_uniform hf)
  simp only [weight_linear,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at h
  rw [Nat.cast_sub hd1,Nat.cast_one] at h
  have hs (x : K) : sign (Algebra.trace F K (f.eval x)) =
      sign (Algebra.trace F K (f.coeff 0)) * sign (Algebra.trace F K (f.eval x - f.coeff 0)) := by
    rw [← sign_add,← map_add,add_sub_cancel]
  simp only [hs,← mul_sum,abs_mul,abs_sign,one_mul]
  exact h

end Weight

end Leak.Weil
