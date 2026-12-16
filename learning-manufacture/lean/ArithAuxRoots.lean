module

public import ArithAuxLeading
public import ArithAuxWeights

/-! Count points of a prescribed nonzero character by their
multiplicities in the auxiliary polynomial. All derivative orders
used here are strictly below the characteristic. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B D : ℕ} [Fact p.Prime]

theorem multiplicity {f : (ZMod p)[X]} {u x : ZMod p} (hx : f.eval x ^ (p/2) = u)
    (hz : f.eval x ≠ 0) {w : Key p B → ZMod p} (hw : auxiliary f w ≠ 0)
    (he : ∀ r < D, condition f u w r = 0) (hd : D ≤ p) :
    D ≤ (auxiliary f w).rootMultiplicity x := by
  cases D with
  | zero => omega
  | succ d =>
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hw
    · intro r hr
      have hh := condition_eval f hx w r
      rw [he r (by omega),eval_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hz)
    intro r hr hn
    rw [mem_nonZeroDivisors_iff_ne_zero,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem weighted_roots (P : (ZMod p)[X]) (s : Finset (ZMod p))
    (h : ∀ x ∈ s, D ≤ P.rootMultiplicity x) : s.card*D ≤ P.natDegree := by
  have he : ∑ x ∈ s, P.rootMultiplicity x ≤ P.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq]
    simp_rw [← count_roots]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => Nat.zero_le _)) ?_
    exact le_of_eq (sum_subset (subset_univ P.roots.toFinset) fun x _ hx =>
      Multiset.count_eq_zero.mpr (by simpa using hx)).symm
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum h).trans (he.trans (card_roots' P))

theorem point_count {g : (ZMod p)[X]} (hg : g.eval 0 ≠ 0)
    (hf : (X*g).natDegree ≤ 32) (u : ZMod p) (s : Finset (ZMod p))
    (hc : ∀ x ∈ s, (X*g).eval x ^ (p/2) = u ∧ (X*g).eval x ≠ 0)
    (hl : D*(p/2+B+32*D+1) < 2*(B*(p/2))) (hd : D ≤ p) :
    s.card*D ≤ p*(B+33) := by
  obtain ⟨w,hw,he⟩ := weights hf u hl
  refine (weighted_roots (auxiliary (X*g) w) s ?_).trans (auxiliary_degree hf w)
  intro x hx
  exact multiplicity (hc x hx).1 (hc x hx).2 (auxiliary_ne hg hw) he hd

end CharacterSum

end Arithmetic
