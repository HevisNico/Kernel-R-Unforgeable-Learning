module

public import ArithWeilMultiplicity

/-! Summing the marks of all prime powers recovers the degree
of a nonzero polynomial. Grouping by total degree then gives the
indexing used in the coefficient recurrence. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

theorem count_marks (hp : P ≠ 0) (hn : P.natDegree ≤ N) :
    ∑ f ∈ primes K N, marks N f P = P.natDegree := by
  induction hn' : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hz : P.natDegree = 0
    · refine (sum_eq_zero fun f hf => ?_).trans (hn'.symm.trans hz).symm
      refine sum_eq_zero fun i _ => ite_eq_right ?_
      intro hd
      obtain ⟨hl,hu⟩ := degree_limit (mem_primes.mp hf).2.1 hp hd
      omega
    obtain ⟨g,hm,hg,Q,rfl⟩ := exists_monic_irreducible_factor P
      (not_isUnit_of_natDegree_pos P (Nat.pos_of_ne_zero hz))
    have hq := right_ne_zero_of_mul hp
    have hu := natDegree_mul hg.ne_zero hq
    have hd := hg.natDegree_pos
    have he : g ∈ primes K N := mem_primes.mpr ⟨hm,hg,by omega⟩
    rw [sum_congr rfl (fun f hf => mark_mul hf he hq (by omega)),sum_add_distrib,
      ih _ (by omega : Q.natDegree < n) hq (by omega) rfl]
    simp [he,← hn',hu,add_comm]

omit [Fintype K] in
theorem marks_reindex (hf : Irreducible f) (hp : P ≠ 0) (hn : P.natDegree ≤ N) :
    marks N f P = ∑ i ∈ range N,
      if f.natDegree ∣ i+1 ∧ f^((i+1)/f.natDegree) ∣ P then f.natDegree else 0 := by
  have hd := hf.natDegree_pos
  rw [marks,← sum_filter,← sum_filter]
  apply sum_bij' (fun i _ => f.natDegree*(i+1)-1) (fun j _ => (j+1)/f.natDegree-1)
  · intro i hi
    have he := (degree_limit hf hp (mem_filter.mp hi).2).2.trans hn
    have hu : 0 < f.natDegree*(i+1) := by positivity
    rw [mem_filter,mem_range,Nat.sub_add_cancel hu,Nat.mul_div_cancel_left _ hd]
    exact ⟨by omega,dvd_mul_right _ _,(mem_filter.mp hi).2⟩
  · intro j hj
    obtain ⟨hj,hv,he⟩ := mem_filter.mp hj
    have hh := Nat.mul_div_cancel' hv
    have hl := Nat.le_mul_of_pos_left ((j+1)/f.natDegree) hd
    have hu : 0 < (j+1)/f.natDegree := Nat.div_pos (Nat.le_of_dvd (by omega) hv) hd
    rw [mem_range] at hj
    rw [mem_filter,mem_range,Nat.sub_add_cancel hu]
    exact ⟨by omega,he⟩
  · intro i _
    rw [Nat.sub_add_cancel (by positivity : 0 < f.natDegree*(i+1)),Nat.mul_div_cancel_left _ hd,Nat.add_sub_cancel]
  · intro j hj
    have hv := (mem_filter.mp hj).2.1
    have hu := Nat.div_pos (Nat.le_of_dvd (by omega) hv) hd
    rw [Nat.sub_add_cancel hu,Nat.mul_div_cancel' hv,Nat.add_sub_cancel]
  exact fun _ _ => rfl

end Arithmetic.Weil
