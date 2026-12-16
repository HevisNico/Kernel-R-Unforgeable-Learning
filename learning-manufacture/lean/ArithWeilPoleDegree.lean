module

public import ArithWeilPoleWeight

/-! A perturbation of degree at most twice the number of poles
minus one flips the binary sign at one pole and leaves the other
logarithmic derivatives unchanged. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K J : Type} [Field K] {s : Finset J} {v : J → K} {i j : J} [Algebra F K] {c : J → K} {χ : Mask K}

omit [Algebra F K] in
theorem move_phase (hv : Set.InjOn v s) (hi : i ∈ s)
    (b : K) {P : K[X]} (hp : regular s v P) :
    polePhase s v c (move (v i) (adjust s v i b) P) = polePhase s v c P + c i*b := by
  let H := adjust s v i b
  have he (j) (hj : j ∈ s) :
      slope (move (v i) H P) (v j) = slope P (v j) + if j = i then b else 0 := by
    simp only [slope,move,H,Polynomial.eval_add,eval_mul,adjust_zero v i b hj,mul_zero,add_zero,
      derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,eval_C,
      adjust_derivative hv hi b hj,add_div]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,mul_comm (P.eval (v i)),mul_div_cancel_right₀ _ (hp i hi)]
    simp [h]
  calc
    _ = ∑ j ∈ s, (c j*slope P (v j) + if j = i then c i*b else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [he j hj,mul_add]
      by_cases h : j = i <;> simp [h]
    _ = _ := by simp [sum_add_distrib,hi,polePhase]

theorem pole_degree [Fintype K] (hv : Set.InjOn v s) (hi : i ∈ s)
    (hc : c i ≠ 0) (hχ : χ ≠ 0) (n : ℕ) (hn : 2*s.card-1 < n) :
    totals (poleWeight s v c χ) n = 0 := by
  have hy : ∃ y, χ y ≠ 0 := by
    by_contra! h
    exact hχ (LinearMap.ext h)
  obtain ⟨y,hy⟩ := hy
  let H := adjust s v i (y/c i)
  refine vanish (a := v i) (H := H) (by simp [H,adjust_zero v i _ hi])
    ((adjust_degree _ hi _).trans_lt hn) ?_
  intro P _
  have he : regular s v (move (v i) H P) ↔ regular s v P := by
    unfold regular
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    simp [move,H,adjust_zero v i _ hj]
  by_cases hp : regular s v P
  · rw [poleWeight,poleWeight,ite_eq_left (he.mpr hp),ite_eq_left hp,
      move_phase hv hi _ hp,mul_div_cancel₀ _ hc,map_add,Exposure.sign_add]
    simp [sign,hy]
  simp [poleWeight,he,hp]

end Arithmetic.Weil
