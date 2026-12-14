module

public import TripleProgram

/-! Select the correct component by one comparison. -/
@[expose] public section
namespace GrowingDegree.Triple.Access
open Family

def pos (x : Input) := (finProdFinEquiv.symm x.row).2.val
def cut (q : ℕ) := blocks q * 2^count q
def shift (x : Input) := (pos x + x.q - cut x.q) % x.q

theorem posCode : NatCode pos := rowCode.mod lengthCode

theorem cutCode : NatCode (fun x => cut x.q) := by
  have inv : NatCode (fun x => ((3^count x.q+1)/2)^count x.q) :=
    ⟨.get .inversePower,fun _ => rfl⟩
  exact ((lengthCode.mul inv).mod (sizeCode (.inr rfl))).mul (sizeCode (.inl rfl))

theorem shiftCode : NatCode shift := by
  suffices h : NatCode (fun x => pos x + x.q - cut x.q) from h.mod lengthCode
  have e (x : Input) : cut x.q ≤ pos x + x.q := (fits _).trans (Nat.le_add_left _ _)
  unfold NatCode
  simp only [Int.ofNat_sub (e _)]
  exact (posCode.add lengthCode).int.sub cutCode.int

def idx (q b d : ℕ) : Fin d × Digits.State b (scale q) ≃ Fin (d*b^count q) :=
  (Equiv.prodCongr (Equiv.refl _) (Digits.index b (scale q))).trans finProdFinEquiv

theorem component_eq {b d : ℕ} (h : b = 2 ∨ b = 3) (hb : 2 ≤ b) (x : Input)
    (v : Fin d × Digits.State b (scale x.q)) :
    component hb x (idx x.q b d v).val =
      (idx x.q b d (Sheets.copies (Digits.sheets b (scale x.q) h) d (rowType x) x.slot v)).val := by
  have eq (z : Fin (d*b^count x.q)) :
      component hb x z.val =
        (idx x.q b d (Sheets.copies (Digits.sheets b (scale x.q) h) d (rowType x) x.slot
          ((idx x.q b d).symm z))).val := by rfl
  simpa only [Equiv.symm_apply_apply] using eq (idx x.q b d v)

def left (x : Input) := component (b := 2) (by decide) x (pos x) + x.q*x.slot.val
def right (x : Input) := cut x.q + component (b := 3) (by decide) x (shift x) + x.q*x.slot.val

theorem select (x : Input) :
    (if pos x < cut x.q then left x else right x) = (host x.q x.row x.slot).val := by
  suffices h : ∀ v : Space x.q, pos x = (index x.q v).val →
      (if pos x < cut x.q then left x else right x) =
        (index x.q (system x.q (rowType x) x.slot v)).val + x.q*x.slot.val by
    exact h ((index x.q).symm (finProdFinEquiv.symm x.row).2)
      (by rw [Equiv.apply_symm_apply]; rfl)
  rintro (v|v) e
  · change pos x = (idx x.q 2 (blocks x.q) v).val at e
    have lt : pos x < cut x.q := e.trans_lt (idx x.q 2 _ v).isLt
    rw [ite_eq_left lt,left,e,component_eq (.inl rfl)]
    rfl
  · let z := idx x.q 3 (tailBlocks x.q) v
    change pos x = cut x.q + z.val at e
    have p : pos x < x.q := (finProdFinEquiv.symm x.row).2.isLt
    have g : shift x = z.val := by
      rw [shift,show pos x + x.q - cut x.q = z.val + x.q by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega),right,g,component_eq (.inr rfl)]
    rfl

end GrowingDegree.Triple.Access
