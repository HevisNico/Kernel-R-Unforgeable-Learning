module

public import AndreevNaturalPairs

/-! # Finite tails of prime powers

Majorize a weight on integers by its possible representations as a
prime power and sum the geometric series for each base. The starting
power can be one or two according to which terms are to be discarded.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem geometric_step {p : K} (hp : 1 < p) (L : K) (j : ℕ) :
    L / p^(j+1) = L / p^j / (p-1) - L / p^(j+1) / (p-1) := by
  have pos := zero_lt_one.trans hp
  have h := sub_pos.mpr hp
  rw [pow_succ]
  field_simp

theorem geometric_tail {p L : K} (hp : 1 < p) (hl : 0 ≤ L) (j n : ℕ) :
    ∑ i ∈ range n, L / p^(j+i+1) ≤ L / p^j / (p-1) := by
  let f (i : ℕ) := L / p^(j+i) / (p-1)
  have nonneg : 0 ≤ f n :=
    div_nonneg (div_nonneg hl (pow_nonneg (zero_lt_one.trans hp).le _)) (sub_pos.mpr hp).le
  calc
    _ = ∑ i ∈ range n, (f i - f (i+1)) := by
      apply sum_congr rfl
      intro i _
      unfold f
      rw [← Nat.add_assoc, ← geometric_step hp]
    _ ≤ _ := by
      rw [sum_range_sub' f, show f 0 = L / p^j / (p-1) by simp [f]]
      exact sub_le_self _ nonneg

theorem power_cover (L w : ℕ → K) (n j : ℕ) (S : Finset ℕ)
    (base : ∀ p ∈ S, 1 < p ∧ 0 ≤ L p)
    (cover : ∀ m ∈ Icc 1 n, w m ≠ 0 → ∃ p ∈ S, ∃ i < n, p^(j+i+1) = m ∧
      w m = L p / (p:K)^(j+i+1)) :
    partialSum w n ≤ ∑ p ∈ S, L p / (p:K)^j / (p-1) := by
  let F (p i m : ℕ) : K := if p^(j+i+1) = m then L p / (p:K)^(j+i+1) else 0
  have nonneg (p : ℕ) (hp : p ∈ S) (i m : ℕ) : 0 ≤ F p i m := by
    unfold F
    split
    · exact div_nonneg (base p hp).2 (pow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  have bound (m : ℕ) (hm : m ∈ Icc 1 n) :
      w m ≤ ∑ p ∈ S, ∑ i ∈ range n, F p i m := by
    by_cases zero : w m = 0
    · rw [zero]
      exact sum_nonneg fun p hp => sum_nonneg fun i _ => nonneg p hp i m
    obtain ⟨p,hp,i,hi,eq,val⟩ := cover m hm zero
    have e : w m = F p i m := by unfold F; rw [ite_eq_left eq, val]
    rw [e]
    apply (single_le_sum (f := fun t => F p t m) (fun t _ => nonneg p hp t m)
      (mem_range.mpr hi)).trans
    exact single_le_sum (fun q hq => sum_nonneg fun i _ => nonneg q hq i m) hp
  apply (sum_le_sum bound).trans
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  have pos : (1:K) < p := by exact_mod_cast (base p hp).1
  apply le_trans _ (geometric_tail pos (base p hp).2 j n)
  apply sum_le_sum
  intro i _
  unfold F
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact div_nonneg (base p hp).2 (pow_nonneg (Nat.cast_nonneg _) _)

end Andreev.Tower
