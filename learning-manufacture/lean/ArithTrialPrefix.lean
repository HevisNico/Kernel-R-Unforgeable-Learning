module

public import ArithTrialRandom
public import ArithPrefix

/-! Fixing high bits is an affine restriction. Its linear part extends
each difference direction by zero, preserving the degree bound. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {n j : ℕ}

def embed (n d : ℕ) (x : Fin j → F) (i : Fin n) : F :=
  if h : i.val < j then x ⟨_,h⟩ else bit (d.testBit (i.val-j))

def lowPart (n : ℕ) (x : Fin j → F) (i : Fin n) : F :=
  if h : i.val < j then x ⟨_,h⟩ else 0

theorem embed_word (n d : ℕ) (x : Fin j → F) :
    notationBits n (2^j*d+(indexWord j x).val) = embed n d x := by
  funext i
  rw [notationBits,Nat.testBit_two_pow_mul_add _ (indexWord j x).isLt]
  by_cases h : i.val < j
  · simp only [embed,dite_eq_left h,ite_eq_left h]
    exact low_read x ⟨_,h⟩
  simp only [embed,dite_eq_right h,ite_eq_right h]

theorem embed_degree {q : (Fin n → F) → F} (hq : DegreeAtMost Four q) (d : ℕ) :
    DegreeAtMost Four (fun x : Fin j → F => q (embed n d x)) := by
  intro u
  obtain ⟨c,hc⟩ := hq (fun i => lowPart n (u i))
  refine ⟨c,fun x => ?_⟩
  have he (t : Finset Four) :
      embed n d (x + ∑ i ∈ t, u i) = embed n d x + ∑ i ∈ t, lowPart n (u i) := by
    funext l
    by_cases h : l.val < j <;> simp [embed,lowPart,h,Finset.sum_apply]
  simp_rw [he]
  exact hc _

end Interleaved

end Arithmetic
