module

public import ArithEpochChecks

/-! Summing the fixed-record estimate charges one length and one
exit state per epoch, and a state or rejection for every block. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  [Fintype Q] {e T r b m B : ℕ} {f : V → ℝ} (D : Epochs I V Q e T)
  (out : History Q e T → ℝ)

def count (Q : Type) [Fintype Q] (e T r : ℕ) :=
  Fintype.card (History Q e T) * Fintype.card (Cuts Q e r)

theorem records (unit : ∀ y, |out y| ≤ 1) (hT : T ≤ r*B) (he : 0 < e)
    (hb : b ≤ m) (hm : m ≤ Fintype.card I) (hard : SmallCubes I e m b f)
    (c : Fin r → Bool) :
    |𝔼 x, f x * D.retained out B m c x| ≤ (count Q e T r : ℝ) * (1/2^b) := by
  simp_rw [D.expand out B m hT,avg_sum]
  rw [count,Nat.cast_mul,mul_assoc]
  have hs (y : History Q e T) :
      |∑ g : Cuts Q e r, 𝔼 x, D.weight out y g * (f x * D.checks B m y g c x)| ≤
        (Fintype.card (Cuts Q e r):ℝ) * (1/2^b) := by
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro g _
    rw [← mul_expect,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (D.weight_le out unit y g)).trans
      (D.fixed he hb hm hard y g c)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hs y).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end Epochs

end Arithmetic
