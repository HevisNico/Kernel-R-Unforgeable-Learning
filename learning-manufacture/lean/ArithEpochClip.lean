module

public import ArithEpochs

/-! The per-epoch clock can be shortened to any bound on the actual
total elapsed time. All observed boundary states and lengths are preserved. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q : Type} [AddCommGroup V] [Module F V] {e T U : ℕ}

def extend (hu : U ≤ T) (y : Exit Q U) : Exit Q T :=
  (⟨y.1.val,by omega⟩,y.2)

theorem shorten (P : Epoch I V Q) (hu : U ≤ T) (x : V)
    (ht : (P.result T x).1.val ≤ U) :
    extend hu (P.result U x) = P.result T x := by
  let y : Exit Q U := (⟨(P.result T x).1.val,Nat.lt_succ_of_le ht⟩,(P.result T x).2)
  have he : y = P.result U x := by
    obtain ⟨hl,hq,hs⟩ := (P.ends_iff x (P.result T x)).mpr rfl
    refine (P.ends_iff x y).mp ⟨hl,hq,?_⟩
    rcases hs with h|h
    · left; unfold y; simp only; omega
    exact Or.inr h
  rw [← he]
  rfl

variable (D : Epochs I V Q e T)

def clip (hu : U ≤ T) : Epochs I V Q e U where
  next i past := D.next i (fun j h => extend hu (past j h))

def elapsed (x : V) := ∑ i, (D.run x i).1.val

theorem clip_run (hu : U ≤ T) (x : V) (ht : D.elapsed x ≤ U) :
    (fun i => extend hu ((D.clip hu).run x i)) = D.run x := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hh : (D.clip hu).stage ((D.clip hu).run x) i = D.stage (D.run x) i :=
      congrArg (D.next i) (funext fun j => funext fun hj => ih j hj)
    have hl : (D.run x i).1.val ≤ U :=
      (single_le_sum (f := fun j => (D.run x j).1.val) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans ht
    have hc := ((D.clip hu).compatible x _).mpr rfl i
    have hd := (D.compatible x _).mpr rfl i
    rw [hd] at hl
    rw [hc,hh,hd]
    exact shorten _ hu x hl

end Epochs

end Arithmetic
