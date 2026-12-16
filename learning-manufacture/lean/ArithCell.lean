module

public import ArithZeros
public import ArithDigits

/-! On a binary cell every corner contributes a distinct linear factor.
The offset is arbitrary, so the estimate also applies inside a fixed prefix. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {n p : ℕ} [Fact p.Prime] {L : ℝ} {s : Finset (Fin n)}

def readDigits (s : Finset (Fin n)) (x : Fin n → F) : ↥s → F := fun i => x i.val

def cell (s : Finset (Fin n)) (u : ↥s → F) :=
  univ.filter fun x => readDigits s x = u

def Covers (s : Finset (Fin n)) (h : Four → Fin n → F) :=
  ∀ j, ∀ i ∉ s, h j i = 0

def residueBit (a : ZMod p) (x : Fin n → F) := residue (a + encode p x)

theorem cell_bound (hw : MixedBound p) (hp : 2^n < p)
    {h : Four → Fin n → F} (hf : Free h) (hd : Covers s h)
    (u : ↥s → F) (he : Expansion ((cell s u).image (encode p)) L) (a : ZMod p) :
    |∑ x ∈ cell s u, ∏ t : Finset Four, residueBit a (x+∑ i ∈ t, h i)| ≤
      L*(16*Real.sqrt p)+16 := by
  let y : Fin n → F := fun i => if hi : i ∈ s then u ⟨i,hi⟩ else 0
  let c : Finset Four → ZMod p :=
    fun t => a + (encode p (y+∑ i ∈ t, h i)-encode p y)
  have hc : Function.Injective c := by
    intro t r hr
    exact distinct hf (add_left_cancel ((encode_injective hp)
      (sub_left_inj.mp (add_left_cancel hr))))
  have hb := restricted_residue hw he hc
  rw [sum_image (encode_injective hp).injOn,Fintype.card_finset,
    show Fintype.card Four = 4 by decide] at hb
  norm_num at hb
  have ee (x) (hx : x ∈ cell s u) (t : Finset Four) :
      residueBit a (x+∑ i ∈ t, h i) = residue (encode p x + c t) := by
    have hs (i) (hi : i ∈ s) : y i = x i := by
      simpa only [y,readDigits,dite_eq_left hi] using (congrFun (mem_filter.mp hx).2 ⟨i,hi⟩).symm
    have hz (i) (hi : i ∉ s) : (∑ j ∈ t, h j) i = 0 := by
      rw [Finset.sum_apply]
      exact sum_eq_zero fun j _ => hd j i hi
    unfold residueBit c
    rw [encode_shift (p := p) hz hs]
    congr 1
    ring
  refine le_trans (le_of_eq (congrArg (fun r : ℝ => |r|) ?_)) hb
  exact sum_congr rfl fun x hx => prod_congr rfl fun t _ => ee x hx t

end Arithmetic
