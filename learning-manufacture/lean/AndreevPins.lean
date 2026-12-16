module

public import AndreevCircuit

/-! # Fixing the external inputs of a verifier, Section 10

The first e inputs of a verifier are external, the other n are witnesses.
We add one triple per external input. The polynomial construction can
use a fixed list of triples if the test at each new row asks for the
truth value of the corresponding bit. No witness bit is fixed.
-/

@[expose] public section
namespace Andreev

variable {e n v : ℕ}

def Net.inputLit : {v : ℕ} → Net n v → Fin n → Lit v
  | _, .inputs, i => ⟨some i, false⟩
  | _, .gate c _ _, i => (c.inputLit i).shift

theorem Net.inputLit_val (c : Net n v) (i : Fin n) (y : Bits v) :
    (c.inputLit i).val false y = c.read y i := by
  induction c with
  | inputs => rfl
  | gate c a b ih => rw [inputLit, Lit.val_shift, read, ih]

namespace Pins

def pin (l : Lit v) : Triple v := ⟨refLit, refLit, l⟩

def fixBit (l : Lit v) (b : Bool) : Triple v := pin (if b then l else l.flip)

theorem pin_pass (l : Lit v) (r : Bool) (y : Bits v) :
    (pin l).Pass r y ↔ r ≠ l.val r y := by
  change (r ≠ r ∨ r ≠ l.val r y) ↔ _
  simp

theorem switch (l : Lit v) (b r : Bool) (y : Bits v) :
    (fixBit l b).Pass r y ↔ ((pin l).Pass r y ↔ b = true) := by
  cases b <;> simp only [fixBit, Bool.false_eq_true, ↓reduceIte, pin_pass, Lit.val_flip]
  · cases l.val r y <;> cases r <;> decide
  · simp

variable (c : Circuit (e+n) v)

def external (i : Fin e) := c.net.inputLit (i.castAdd n)

def full := List.ofFn (fun i => pin (external c i)) ++ c.formula

def fixed (x : Bits e) := List.ofFn (fun i => fixBit (external c i) (x i)) ++ c.formula

def label (j : Fin (full c).length) : Lit e :=
  if h : j.val < e then ⟨some ⟨j.val, h⟩, false⟩ else refLit.flip

theorem length : (full c).length + 2*e + 3*n = 3*v + 1 := by
  have := c.length
  rw [full, List.length_append, List.length_ofFn]
  omega

theorem fixed_length (x : Bits e) : (fixed c x).length = (full c).length := by
  simp [fixed, full]

/-- Every new row reads a single external bit. The other rows always
request a true clause. The equivalence works in either orientation. -/
theorem tests (x : Bits e) (r : Bool) (y : Bits v) :
    (∀ j, ((full c).get j).Pass r y ↔ (label c j).val false x = true) ↔
      Holds (fixed c x) r y := by
  rw [Holds, List.forall_mem_iff_get]
  let eq := Fin.castOrderIso (fixed_length c x).symm
  rw [← eq.toEquiv.forall_congr_right]
  apply forall_congr'
  intro j
  change _ ↔ ((fixed c x).get (Fin.cast (fixed_length c x).symm j)).Pass r y
  rw [label, List.get_eq_getElem, List.get_eq_getElem]
  simp only [full, fixed]
  by_cases h : j.val < e
  · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact h), List.getElem_ofFn,
      List.getElem_append_left (by rw [List.length_ofFn]; exact h), List.getElem_ofFn, switch, dite_eq_left h]
    rfl
  · have le := le_of_not_gt h
    rw [List.getElem_append_right (by rw [List.length_ofFn]; exact le),
      List.getElem_append_right (by rw [List.length_ofFn]; exact le), dite_eq_right h, Lit.val_flip]
    simp [refLit, Lit.val]
    rfl

theorem holds (x : Bits e) (y : Bits v) :
    Holds (fixed c x) false y ↔
      (∀ i : Fin e, c.net.read y (i.castAdd n) = x i) ∧ Holds c.formula false y := by
  simp only [fixed, Holds, List.forall_mem_append, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, switch, pin_pass, external, Net.inputLit_val]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  cases c.net.read y (i.castAdd n) <;> cases x i <;> decide

abbrev Accepted (x : Bits e) := {w : Bits n // c.Accept (Fin.append x w)}

def encode (x : Bits e) (w : Accepted c x) : Solutions (fixed c x) :=
  ⟨c.net.run (Fin.append x w.val), (holds c x _).mpr ⟨by
    rw [Net.read_run]
    exact Fin.append_left _ _, (c.solutionEquiv ⟨_, w.property⟩).property⟩⟩

theorem encode_bijective (x : Bits e) : Function.Bijective (encode c x) := by
  constructor
  · intro a b h
    have eq := congrArg (fun z => c.net.read z.val) h
    change c.net.read (c.net.run (Fin.append x a.val)) =
      c.net.read (c.net.run (Fin.append x b.val)) at eq
    rw [Net.read_run, Net.read_run] at eq
    apply Subtype.ext
    funext j
    simpa only [Fin.append_right] using congrFun eq (Fin.natAdd e j)
  · intro y
    obtain ⟨pins, pass⟩ := (holds c x _).mp y.property
    let w := fun i : Fin n => c.net.read y.val (Fin.natAdd e i)
    have h : Fin.append x w = c.net.read y.val := by
      exact (congrArg (fun z => Fin.append z w) (funext pins).symm).trans
        Fin.append_castAdd_natAdd
    obtain ⟨out, net⟩ := (c.holds_iff _).mp pass
    have run : c.net.run (Fin.append x w) = y.val := by rw [h, c.net.unique _ net]
    exact ⟨⟨w, by rw [Circuit.Accept, run]; exact out⟩, Subtype.ext run⟩

end Pins
end Andreev
