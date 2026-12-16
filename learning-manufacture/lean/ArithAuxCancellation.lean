module

public import ArithAuxScale

/-! Bounds for the two nonzero character classes give cancellation.
The exceptional zero set is bounded by the polynomial degree. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p t : ℕ} [Fact p.Prime]

theorem levels (f : (ZMod p)[X]) :
    (∑ x, character (f.eval x)) = ((level f 1).card:ℝ) - (level f (-1)).card ∧
    ((level f 1).card:ℝ) + (level f (-1)).card + (level f 0).card = p := by
  let h := fun (c : ℤ) (x : ZMod p) => ind (quadraticChar (ZMod p) (f.eval x) = c)
  have he (c) : ((level f c).card:ℝ) = ∑ x, h c x := by
    simp [level,h,ind]
  have hl (x) : character (f.eval x) = h 1 x - h (-1) x ∧ h 1 x + h (-1) x + h 0 x = 1 := by
    by_cases hz : f.eval x = 0
    · norm_num [h,character,ind,hz]
    rcases quadraticChar_dichotomy hz with a|a <;> (simp only [h,character,ind,a]; norm_num)
  simp only [he,← sum_sub_distrib,← sum_add_distrib]
  exact ⟨sum_congr rfl fun x _ => (hl x).1,(sum_congr rfl fun x _ => (hl x).2).trans (by simp)⟩

theorem zeros {f : (ZMod p)[X]} (hf : f ≠ 0) : (level f 0).card ≤ f.natDegree := by
  have he : level f 0 ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hf]
    exact quadraticChar_eq_zero_iff.mp (mem_filter.mp hx).2
  exact (card_le_card he).trans (f.roots.toFinset_card_le.trans (card_roots' _))

theorem cancel {g : (ZMod p)[X]} (hg : g.eval 0 ≠ 0)
    (hf : (X*g).natDegree ≤ 32) (ht : 1024 ≤ t) (hp : t^2 ≤ p) :
    |∑ x, character ((X*g).eval x)| * (t:ℝ) ≤ 2048*p := by
  have hn : g ≠ 0 := by intro h; simp [h] at hg
  have hz : ((level (X*g) 0).card:ℝ) ≤ 32 := by
    exact_mod_cast (zeros (mul_ne_zero X_ne_zero hn)).trans hf
  have h (c : ℤ) (hc : c ≠ 0) :
      ((level (X*g) c).card:ℝ)*(2*t) ≤ p*((t:ℝ)+1057) := by
    exact_mod_cast level_count hg hf ht hp hc
  obtain ⟨he,hs⟩ := levels (X*g)
  have htp : (t:ℝ) ≤ p := by exact_mod_cast (show t ≤ p by nlinarith)
  rw [he,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),← abs_mul,abs_le]
  have hh := congrArg (fun z : ℝ => z*t) hs
  have hu := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) t)
  constructor <;> linarith only [h 1 one_ne_zero,h (-1) (by decide),hh,htp,hu,
    (Nat.cast_nonneg (α := ℝ) p)]

end CharacterSum

end Arithmetic
