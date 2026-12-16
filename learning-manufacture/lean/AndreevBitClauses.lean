module

public import AndreevBitKernel

/-! # Programming a site from the signed triples

Wire zero is the reference. The other wires are numbered in order of
creation so that a shift preserves the stored number. Beyond the end
of the list, three positive copies of the reference give the zero
coefficient vector in characteristic three.
-/

@[expose] public section
namespace Andreev.BitProgram.Clauses

abbrev Literal := ℕ × Bool
abbrev Row := Literal × Literal × Literal
abbrev Data := List Row × ℕ × ℕ

variable {v p D : ℕ}

def index : Var v → ℕ
  | none => 0
  | some i => v-i.val

theorem injective : Function.Injective (index (v := v)) := by
  rintro (_|i) (_|j) <;> simp [index] <;> omega

theorem bound (i : Var v) : index i < v+1 := by
  cases i <;> simp [index]

def literal (a : Lit v) : Literal := (index a.wire, a.negated)
def row (t : Triple v) : Row := (literal t.a, literal t.b, literal t.c)
def ref : Literal := (0,false)
def pad : Row := (ref,ref,ref)

def weight (a : Literal) (i : ℕ) :=
  if a.1 = i then if a.2 then 2 else 1 else 0

def coeff (t : Row) (i : ℕ) :=
  (weight t.1 i + weight t.2.1 i + weight t.2.2 i) % 3

def targets (z : Data) :=
  List.ofFn fun j : Fin z.2.2 => coeff (read z.1 j.val pad) z.2.1

def program (x : Column.Site × List Row × ℕ) :=
  Column.solve (x.1.2.1, Column.kernel x.1, targets (x.2.1, x.2.2, x.1.2.1))

open Fast in
theorem fast_ref {A : Type} [Width A] : Fast (fun _ : A => ref) :=
  zero.pair (constBool false)

open Fast in
theorem fast_weight : Fast (fun x : Literal × ℕ => weight x.1 x.2) :=
  ((fst.comp fst).eq snd).cond ((snd.comp fst).pick (constNat 2) (constNat 1)) zero

open Fast in
theorem fast_coeff : Fast (fun x : Row × ℕ => coeff x.1 x.2) := by
  have a : Fast (fun x : Row × ℕ => x.1.1) := fst.comp fst
  have bc : Fast (fun x : Row × ℕ => x.1.2) := snd.comp fst
  exact (((fast_weight.comp (a.pair snd)).add
    (fast_weight.comp ((fst.comp bc).pair snd))).add
    (fast_weight.comp ((snd.comp bc).pair snd))).mod (constNat 3)

open Fast in
theorem fast_targets : Fast targets := by
  have blank : Fast (fun _ : Data × ℕ => pad) := fast_ref.pair (fast_ref.pair fast_ref)
  exact (snd.comp snd).table (fast_coeff.comp
    (((fst.comp fst).get snd blank).pair (fst.comp (snd.comp fst))))

open Fast in
theorem fast_program : Fast program := by
  have d : Fast (fun x : Column.Site × List Row × ℕ => x.1.2.1) :=
    fst.comp (snd.comp fst)
  exact Column.fast.comp (d.pair ((Column.fast_kernel.comp fst).pair
    (fast_targets.comp ((fst.comp snd).pair ((snd.comp snd).pair d)))))

theorem weight_spec (a : Lit v) (i : Var v) :
    (weight (literal a) (index i) : ZMod 3) = a.coeff i := by
  simp only [weight, literal, injective.eq_iff, Lit.coeff]
  split
  · by_cases h : a.negated = true <;> simp only [h, ite_true] <;> decide
  · rfl

theorem coeff_spec (t : Triple v) (i : Var v) :
    coeff (row t) (index i) = (t.coeff i).val := by
  rw [coeff, ← ZMod.val_natCast, Nat.cast_add, Nat.cast_add]
  simp only [row, weight_spec, Triple.coeff]

theorem pad_zero (i : ℕ) : coeff pad i = 0 := by
  unfold coeff weight pad ref
  split <;> decide

theorem targets_spec [NeZero D] (F : List (Triple v)) (i : Var v) :
    targets (F.map row,index i,D) = Column.pack (D := D) (target F i) := by
  unfold targets Column.pack
  congr 1
  funext j
  simp only [read, List.getElem?_map, target, fin_value]
  split
  · next h => rw [List.getElem?_eq_getElem h]; exact coeff_spec _ _
  · next h => rw [List.getElem?_eq_none (by omega)]; exact pad_zero _

theorem program_spec [NeZero D] [Fact p.Prime] (s : Sites v (ZMod p))
    (h : 3 ∣ p-1) {ζ : ZMod p} (hz : Units.root p D = ζ.val)
    (F : List (Triple v)) (i : Var v) (l : Fin D) :
    read (program ((p,D,(s.a i).val), F.map row, index i)) l.val 0 =
      exponents F (s.values ζ (Units.coord (by decide) h)) i l := by
  simp only [program, Column.kernel_spec s i h hz, targets_spec]
  exact Column.column_spec _ _ _ _

end Andreev.BitProgram.Clauses
