module

public import ArithWeilMonic

/-! Mark a prime power divisor by the degree of its underlying
irreducible polynomial. Multiplication by one prime adds exactly its
degree to the count of marked factors. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

def marks (N : ℕ) (f P : K[X]) :=
  ∑ i ∈ range N, if f^(i+1) ∣ P then f.natDegree else 0

omit [Fintype K] in
theorem degree_limit (hf : Irreducible f) (hp : P ≠ 0) {i : ℕ} (h : f^i ∣ P) :
    i ≤ f.natDegree*i ∧ f.natDegree*i ≤ P.natDegree := by
  have hh := natDegree_le_of_dvd h hp
  rw [natDegree_pow] at hh
  exact ⟨Nat.le_mul_of_pos_left _ hf.natDegree_pos,by rwa [mul_comm]⟩

omit [Fintype K] in
theorem mark_self (hf : Irreducible f) (hq : Q ≠ 0) (hn : Q.natDegree < N) :
    marks N f (f*Q) = marks N f Q + f.natDegree := by
  cases N with
  | zero => omega
  | succ N =>
    have he (i : ℕ) : f^(i+1) ∣ f*Q ↔ f^i ∣ Q := by rw [pow_succ',mul_dvd_mul_iff_left hf.ne_zero]
    have hh : ¬ f^(N+1) ∣ Q := fun h =>
      (not_le.mpr hn) ((degree_limit hf hq h).1.trans (degree_limit hf hq h).2)
    simp only [marks,he]
    rw [sum_range_succ',sum_range_succ (fun i => if f^(i+1) ∣ Q then f.natDegree else 0)]
    simp [hh]

theorem mark_mul (hf : f ∈ primes K N) (hg : g ∈ primes K N) (hq : Q ≠ 0)
    (hn : Q.natDegree < N) :
    marks N f (g*Q) = marks N f Q + if f = g then g.natDegree else 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_primes.mp hf
  obtain ⟨h₃,h₄,_⟩ := mem_primes.mp hg
  by_cases he : f = g
  · subst g
    simpa using mark_self h₂ hq hn
  have hc : IsCoprime f g :=
    h₂.coprime_iff_not_dvd.mpr fun h => he (eq_of_monic_of_associated h₁ h₃ (h₂.associated_of_dvd h₄ h))
  have hd (i : ℕ) : f^(i+1) ∣ g*Q ↔ f^(i+1) ∣ Q :=
    ⟨hc.pow_left.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  simp [marks,hd,he]

end Arithmetic.Weil
