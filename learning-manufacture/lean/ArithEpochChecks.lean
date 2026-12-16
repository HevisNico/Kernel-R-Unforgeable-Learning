module

public import ArithEpochExpand
public import ArithEpochPairs

/-! Each accepted cut record is checked by one pair of real trees
per epoch, in the basis fixed by the proposed history. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds ProbeBounds.Time
namespace Epochs
variable {I V Q : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  {e T r b m B : ℕ} {f : V → ℝ} (D : Epochs I V Q e T)

def family (B m b : ℕ) (y : History Q e T) (g : Cuts Q e r) (c : Fin r → Bool)
    (j : Fin e × Bool) : Pairing V (Panel I b) (ratio (Fintype.card I) m b) :=
  let P := D.simulation y j.1
  tree_pair (D.stage y j.1).basis b (P.verifier B m noMarks noMarks (g j.1) c j.2)
    (P.misses _ _ _ _ _ _ _) Complex.re rfl
    (fun x => (Complex.abs_re_le_norm _).trans (P.bounded _ _ _ _ _ _ _ x))

omit [Fintype V] in
theorem product (y : History Q e T) (g : Cuts Q e r) (c : Fin r → Bool) (x : V) :
    (∏ j, (D.family B m b y g c j).value x) = D.checks B m y g c x := by
  rw [Fintype.prod_prod_type,checks]
  apply prod_congr rfl
  intro i _
  rw [check_eq]
  simp [family,tree_pair,word,mul_comm]

theorem fixed (he : 0 < e) (hb : b ≤ m) (hm : m ≤ Fintype.card I)
    (hard : SmallCubes I e m b f) (y : History Q e T) (g : Cuts Q e r) (c : Fin r → Bool) :
    |𝔼 x, f x * D.checks B m y g c x| ≤ 1/2^b := by
  simpa only [product] using pairs he hb hm hard (D.family B m b y g c)

end Epochs

end Arithmetic
