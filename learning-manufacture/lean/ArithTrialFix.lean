module

public import ArithTrialPrefix

/-! Hardwire high-bit answers only on ordinary slots. Polynomial slots
must pass their own reply to the transition, regardless of the dummy address. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
namespace Interleaved
variable {n j T : ℕ} {Q : Type} (D : Interleaved (Fin n) Q) (hj : 0 < j) (d a : ℕ)

def restrictWord : Interleaved (Fin j) Q where
  start := D.start
  asks := D.asks
  address t q l := if h : (D.address t q l).val < j then ⟨_,h⟩ else ⟨0,hj⟩
  question t q l x := D.question t q l (embed n d x)
  degree t q l := embed_degree (D.degree t q l) d
  step t q l u := D.step t q l (if l.length < a ∧ D.asks t q l = true then u
    else if (D.address t q l).val < j then u else bit (d.testBit ((D.address t q l).val-j)))

theorem restrict_step (x : Fin j → F) (s : Q × Tape Q T a) (t : ℕ) (ht : t < T) :
    (D.restrictWord hj d a).advance a ((D.restrictWord hj d a).truth x) t s
        (x ((D.restrictWord hj d a).address t s.1 (replies s.2.val))) =
      D.advance a (D.truth (embed n d x)) t s
        (embed n d x (D.address t s.1 (replies s.2.val))) := by
  have hl : (replies s.2.val).length = s.2.val.length := by simp [replies]
  by_cases h : s.2.val.length < a ∧ D.asks t s.1 (replies s.2.val) = true
  · simp [advance,restrictWord,truth,ht,hl,h]
  by_cases e : (D.address t s.1 (replies s.2.val)).val < j <;>
    simp [advance,restrictWord,ht,hl,h,e,embed]

theorem restrict_run (x : Fin j → F) :
    D.run a T (notationBits n (2^j*d+(indexWord j x).val)) =
      (D.restrictWord hj d a).run a T x := by
  rw [embed_word]
  let R := D.restrictWord hj d a
  suffices ∀ t ≤ T, (R.machine a (R.truth (T := T) x)).state x t =
      (D.machine a (D.truth (embed n d x))).state (embed n d x) t from (this T le_rfl).symm
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.state,Program.state,ih (by omega)]
    exact D.restrict_step hj d a x _ t ht

end Interleaved

end Arithmetic
