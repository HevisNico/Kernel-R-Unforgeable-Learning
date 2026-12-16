module

public import ArithTrialSpace
public import ArithTrialColors

/-! For a small full clock, the dyadic two-tree bound for polynomial
twists controls every deterministic interleaved computation. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {a T S k b : ℕ}
  {f : (I → F) → ℝ} (D : Interleaved I Q) (out : Q × Tape Q T a → ℝ)

theorem time (unit : ∀ s, |out s| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < budget (Fintype.card I) S a)
    (hn : 2^(70*k)*(2*budget (Fintype.card I) S a) ≤ Fintype.card I)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (hard : Twisted (Fintype.card I/2^(k+1)) f (1/2^b)) :
    |𝔼 x, f x * out (D.run a T x)| ≤ error k b := by
  let r := 2^(4*k)
  have hr : r = 2^(4*k) := rfl
  have hp : 0 < r := by rw [hr]; positivity
  obtain ⟨hl,_,hs⟩ := program_scale hk (by positivity) hn hr hb
  obtain ⟨B,hB,hT,ha,hu⟩ := blocks (by omega : 0 < k) hp hl
  have hh := D.direct out unit hf hard (ht.trans hT) hB hp ha
    (v := deviation (Fintype.card I) k) (by unfold deviation; positivity) (floor_deviation rfl)
  refine hh.trans (add_le_add (failure_bound (by omega) hr hB hu) ?_)
  rw [← mul_assoc]
  refine le_trans ?_ (states (space hw (clock_le (by positivity) hn ht)) hs)
  rw [Nat.cast_mul,mul_pow]
  have hq : Nonempty (Tape Q T a) := ⟨⟨[],Nat.zero_le _⟩⟩
  have hg : (1:ℝ) ≤ Fintype.card (Tape Q T a) := by exact_mod_cast Fintype.card_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hg hp.ne') (by positivity)) (by positivity)

end Interleaved

end Arithmetic
