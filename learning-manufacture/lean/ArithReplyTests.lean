module

public import ArithInterleaved

/-! Freeze the entire schedule before applying the degree-four test.
The cost of enforcing replies does not grow with the number of questions. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {I Q : Type} [Fintype I] [DecidableEq I] {m T : ℕ} {ε : ℝ} {f : (I → F) → ℝ}

theorem filtered (D : Interleaved I Q) (hard : Twisted m f ε) (l : List (Entry Q T)) :
    Twisted m (fun x => ind (legal (D.truth x) l) * f x) ε := by
  induction l with
  | nil => simpa [legal,ind] using hard
  | cons e l ih =>
    have he (x) : ind (legal (D.truth x) (e::l)) * f x =
        ind (D.question e.1.val e.2.1 (replies l) x = e.2.2) *
          (ind (legal (D.truth x) l) * f x) := by
      by_cases h : legal (D.truth x) l <;> simp [legal,h,ind,truth]
    simp_rw [he]
    exact ih.gate (D.degree _ _ _) e.2.2

end Interleaved

end Arithmetic
