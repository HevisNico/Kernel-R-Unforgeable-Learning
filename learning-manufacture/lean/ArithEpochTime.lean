module

public import ArithEpochWidth

/-! For a small horizon the output of any adaptive sequence of epochs
has small correlation. The cube estimate is the only input about the target. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  [Fintype Q] {e T S k b : ℕ} {f : V → ℝ} (D : Epochs I V Q e T)
  (out : History Q e T → ℝ)

theorem time (unit : ∀ y, |out y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shift (4*e) k)
    (hard : SmallCubes I e (Fintype.card I/2^(k+1)) b f) :
    |𝔼 x, f x * out (D.run x)| ≤ e*error k b := by
  let r := 2^(4*k)
  have hr : r = 2^(4*k) := rfl
  have hp : 0 < r := by rw [hr]; positivity
  have hx : 0 < k := by unfold threshold at hl; omega
  obtain ⟨hn,hb',ha⟩ := scale he hs hk hl hr hb
  obtain ⟨B,hB,hT,ht',hu⟩ := blocks hx hp hn
  have hi : 2^shift (4*e) k*b ≤ Fintype.card I := by
    rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  obtain ⟨hj,hm,_⟩ := lengths (by positivity) (hx.trans_le hb') hi rfl
  have hh := D.direct out unit hf (ht.trans hT) he hj hm hard hB hp ht'
    (v := deviation (Fintype.card I) k) (by unfold deviation; positivity) (floor_deviation rfl)
  rw [error,mul_add]
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left (failure_bound hx hr hB hu)
    (by positivity)) ?_)
  exact (cost hs hp hw (clock hs hk hl hr ht) ha).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast he))

end Epochs

end Arithmetic
