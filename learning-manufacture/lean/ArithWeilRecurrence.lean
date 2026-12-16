module

public import ArithWeilDivisors

/-! The finite Euler product identity. Count each marked divisor
first inside its ambient polynomial and then by its own degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}
variable {w : K[X] → ℂ}

theorem marked_total (w : K[X] → ℂ) (hp : P ∈ monics K N) :
    (N:ℂ)*w P = ∑ f ∈ primes K N, ∑ i ∈ range N,
      if f.natDegree ∣ i+1 ∧ f^((i+1)/f.natDegree) ∣ P then (f.natDegree:ℂ)*w P else 0 := by
  obtain ⟨hm,hd⟩ := mem_monics.mp hp
  have he := (count_marks hm.ne_zero hd.le).trans hd
  calc
    _ = (↑(∑ f ∈ primes K N, marks N f P):ℂ)*w P := by rw [he]
    _ = _ := by
      rw [Nat.cast_sum,sum_mul]
      refine sum_congr rfl fun f hf => ?_
      rw [marks_reindex (mem_primes.mp hf).2.1 hm.ne_zero hd.le,Nat.cast_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      split <;> simp

theorem recurrence (hw : Multiplicative w) : Recurrence (totals w) (moment w) := by
  intro n
  rw [← Nat.cast_one,← Nat.cast_add,totals,mul_sum]
  rw [sum_congr rfl (fun P hp => marked_total w hp),sum_comm]
  conv_lhs =>
    enter [2,f]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hn : i+1 ≤ n+1 := mem_range.mp hi
  rw [moment_expand _ (by omega) hn,sum_mul]
  refine sum_congr rfl fun f hf => ?_
  rw [packet_total hw (mem_primes.mp hf).1 hn,show n+1-(i+1) = n-i by omega]

theorem first_moment (hw : Multiplicative w) (h : w 1 = 1) :
    moment w 1 = totals w 1 := by
  simpa [totals_zero h] using (recurrence hw 0).symm

end Arithmetic.Weil
