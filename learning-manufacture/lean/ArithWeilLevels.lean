module

public import ArithWeilRoom

/-! The two nonzero quadratic levels give the character sum by subtraction. Zeros cost at most the degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial Exposure
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m t : ℕ}

def level (f : K[X]) (c : ℤ) := univ.filter (fun x => quadraticChar K (f.eval x) = c)

theorem levels (f : K[X]) :
    (∑ x, (quadraticChar K (f.eval x) : ℝ)) = ((level f 1).card:ℝ) - (level f (-1)).card ∧
    ((level f 1).card:ℝ) + (level f (-1)).card + (level f 0).card = Fintype.card K := by
  let h := fun (c : ℤ) (x : K) => ind (quadraticChar K (f.eval x) = c)
  have he (c) : ((level f c).card:ℝ) = ∑ x, h c x := by
    simp [level,h,ind]
  have hl (x) : (quadraticChar K (f.eval x) : ℝ) = h 1 x - h (-1) x ∧ h 1 x + h (-1) x + h 0 x = 1 := by
    by_cases hz : f.eval x = 0
    · norm_num [h,ind,hz]
    rcases quadraticChar_dichotomy hz with a|a <;> (simp only [h,ind,a]; norm_num)
  simp only [he,← sum_sub_distrib,← sum_add_distrib]
  exact ⟨sum_congr rfl fun x _ => (hl x).1,(sum_congr rfl fun x _ => (hl x).2).trans (by simp)⟩

theorem zeros {f : K[X]} (hf : f ≠ 0) : (level f 0).card ≤ f.natDegree := by
  have he : level f 0 ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hf]
    exact quadraticChar_eq_zero_iff.mp (mem_filter.mp hx).2
  exact (card_le_card he).trans (f.roots.toFinset_card_le.trans (card_roots' _))

end Arithmetic.Weil
