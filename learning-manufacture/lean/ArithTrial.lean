module

public import ArithTrajectory
public import ArithReplyTests

/-! Expand the retained computation by its unique transcript. The verifier
uses the guessed replies, and the final output rejects a different log. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Interleaved
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {a T m r B : ℕ}
  {ε : ℝ} {f : (I → F) → ℝ} (D : Interleaved I Q) (out : Q × Tape Q T a → ℝ)

def trial (g : Tape Q T a) := (D.machine a (proposal g)).pad T

def screened (g : Tape Q T a) (s : Q × Tape Q T a) := if s.2 = g then out s else 0

def selected (r B m : ℕ) (c : Fin r → Bool) (x : I → F) :=
  retained (D.trial (D.run a T x).2) out B m c x

omit [Fintype I] [DecidableEq I] [Fintype Q] in
theorem actual (x : I → F) (hT : T ≤ r*B) :
    (D.trial (D.run a T x).2).state x (r*B) = D.run a T x := by
  rw [trial,Program.padded,min_eq_right hT]
  exact D.transfer a (D.truth x) _ x T (replay (D.run a T x).2)

theorem trials (unit : ∀ s, |out s| ≤ 1) (hard : Twisted m f ε) (hT : T ≤ r*B)
    (c : Fin r → Bool) :
    |𝔼 x, f x * D.selected out r B m c x| ≤
      (Fintype.card (Tape Q T a):ℝ)*((Fintype.card (Q × Tape Q T a):ℝ)^r * ε) := by
  let G := fun (g : Tape Q T a) x =>
    ind (legal (D.truth x) g.val) * f x * retained (D.trial g) (screened out g) B m c x
  have he (x) : f x * D.selected out r B m c x = ∑ g, G g x := by
    rw [sum_eq_single (D.run a T x).2]
    · have hl := ((D.correct a x (D.run a T x).2).mpr rfl).1
      simp only [G,selected,retained,ind,ite_eq_left hl,one_mul,D.actual x hT,screened,
        ite_true]
    · intro g _ h
      by_cases hl : legal (D.truth x) g.val
      · have hn : ((D.machine a (proposal g)).state x T).2 ≠ g :=
          fun he => h ((D.correct a x g).mp ⟨hl,he⟩)
        simp [G,retained,screened,trial,Program.padded,min_eq_right hT,hn]
      simp [G,ind,hl]
    simp
  simp_rw [he,← Exposure.sum_avg]
  have hu (g : Tape Q T a) (s) : |screened out g s| ≤ 1 := by
    unfold screened
    split
    · exact unit s
    simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun g _ => Arithmetic.records (D.trial g) (screened out g) (hu g)
      (D.filtered hard g.val).test (B := B) c).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end Interleaved

end Arithmetic
