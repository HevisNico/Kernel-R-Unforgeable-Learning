module

public import ArithHasseSystem

/-! Count a trace class using a nonzero combination whose first D
Hasse derivatives vanish at every point of the class. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace BinarySum
variable {K : Type} [Field K] [CharP K 2] [Fintype K] {n B m D : ℕ}

omit [CharP K 2] in
theorem count_roots (P : K[X]) (s : Finset K)
    (h : ∀ x ∈ s, D ≤ P.rootMultiplicity x) : s.card*D ≤ P.natDegree := by
  have he : ∑ x ∈ s, P.rootMultiplicity x ≤ P.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    simp_rw [← Polynomial.count_roots]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => Nat.zero_le _)) ?_
    exact le_of_eq (sum_subset (subset_univ P.roots.toFinset) fun x _ hx =>
      Multiset.count_eq_zero.mpr (by simpa using hx)).symm
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum h).trans (he.trans (card_roots' P))

theorem count {f G : K[X]} (hf : f.natDegree ≤ m) (hg : (X*G).natDegree = m)
    (hf' : f.eval 0 ≠ 0) (hg' : G.eval 0 ≠ 0)
    (hq : Fintype.card K = 2^(n+1)) (hD : D ≤ 2^n)
    (hd : D*(2^n+B+2*D*m+1) < 2*(B*2^n)) (s : Finset K) (v : K)
    (hc : ∀ x ∈ s, (X*G).eval x ≠ 0 ∧
      (numerator f (X*G) n).eval x = (X*G).eval x ^ (2^n) * v) :
    s.card*D ≤ 2^(n+1)*(B+m) := by
  have hn : X*G ≠ 0 := mul_ne_zero X_ne_zero (by intro h; simp [h] at hg')
  choose Q hQ he using fun r : Fin D => fun a : Column n B =>
    short_column hf hg hn hq (r.isLt.trans_le hD) v a
  let L := 2^n+B+2*D*m+1
  have hl (r : Fin D) (a) : (Q r a).natDegree < L := by
    have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 r.isLt.le)
    exact (hQ r a).trans_lt (by unfold L; omega)
  obtain ⟨w,hw,hw'⟩ := solve Q hl (by
    simp only [Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact hd)
  refine (count_roots (combination f (X*G) w) s ?_).trans (degree_bound hf hg w)
  intro x hx
  obtain ⟨hz,hu⟩ := hc x hx
  refine mult (nonzero hf' hg' hw) ?_
  intro r hr
  have hh : (X*G).eval x ^ (2*r) * eval x (hasseDeriv r (combination f (X*G) w)) =
      (X*G).eval x ^ (2^n) * eval x (applyRow (Q ⟨r,hr⟩) w) := by
    rw [combination,map_sum,eval_finsetSum,mul_sum,applyRow,eval_finsetSum,mul_sum]
    apply sum_congr rfl
    intro a _
    have h := he ⟨r,hr⟩ a x hu
    rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]
    simp only [eval_mul,eval_C] at h ⊢
    rw [mul_left_comm,h,mul_left_comm]
  rw [hw',eval_zero,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hz)

end BinarySum

end Arithmetic
