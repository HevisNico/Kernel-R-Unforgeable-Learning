module

public import AndreevBitMatrixRank

/-! # The auxiliary rank test, including construction of every column -/

@[expose] public section
namespace Andreev.BitProgram.Auxiliary
open Forward (Config)
abbrev Data := Config × List ℕ
abbrev Probe := Data × ℕ × Mask.Bits

def trit (p a : ℕ) := Units.log p (Units.gen p) a % 3
def valid (p a : ℕ) :=
  !(decide (a = 0)) && !(decide (trit p a = 0)) && decide (trit p (difference p 1 a) = 0)
def prefer (x : Data × ℕ) :=
  let p := x.1.1.1
  !(decide (x.2 = 0)) && decide (trit p x.2 = 1) && decide (trit p (difference p 1 x.2) = 0)

def bitAt (p D a u : ℕ) :=
  Units.log p (Units.gen p) (difference p 1 (u * power p a D % p)) % 2

def field (z : Data) := z.1.1
def width (z : Data) := z.1.2.2+1
def number (z : Data) := 2 * width z
def dim (z : Probe) := Mask.card (field z.1) z.2.2

def entry (z : Probe) (i j : ℕ) :=
  let p := field z.1
  bitAt p z.1.1.2.1 (read z.1.2 j 0) (read (Mask.values p z.2.2) i 0)

def test : Mask.Test Data := fun z =>
  let p := field z.1
  decide (dim z = z.2.1) &&
    decide (∀ i < p, (!Mask.mem z.2.2 i || valid p i) = true) &&
    decide (min z.2.1 (width z.1) ≤ Binary.measure (width z.1) (dim z) (entry z))

def search (z : Data) := Mask.values (field z) (Mask.preferred field number test prefer z)

theorem fast_field : Fast field := Fast.fst.comp .fst
theorem fast_width : Fast width := Fast.inc.comp (Fast.snd.comp (Fast.snd.comp .fst))
theorem fast_number : Fast number := (Fast.constNat 2).mul fast_width

open Fast in
theorem fast_prefer : Fast prefer := by
  have p : Fast (fun x : Data × ℕ => x.1.1.1) := fast_field.comp fst
  exact ((snd.eq zero).neg.and ((p.char snd (constNat 3)).eq (constNat 1))).and
    ((p.char (p.diff (constNat 1) snd) (constNat 3)).eq zero)

open Fast in
theorem fast_valid : Fast (fun x : ℕ × ℕ => valid x.1 x.2) :=
  ((snd.eq zero).neg.and ((fst.char snd (constNat 3)).eq zero).neg).and
    ((fst.char (fst.diff (constNat 1) snd) (constNat 3)).eq zero)

open Fast in
theorem fast_bit : Fast (fun x : (ℕ × ℕ) × ℕ × ℕ => bitAt x.1.1 x.1.2 x.2.1 x.2.2) := by
  have p : Fast (fun x : (ℕ × ℕ) × ℕ × ℕ => x.1.1) := fst.comp fst
  have y := p.powMod (fst.comp snd) (snd.comp fst)
  exact p.char (p.diff (constNat 1) (((snd.comp snd).mul y).mod p)) (constNat 2)

open Fast in
theorem fast_entry : Fast (fun x : (Probe × ℕ) × ℕ => entry x.1.1 x.1.2 x.2) := by
  have z : Fast (fun x : (Probe × ℕ) × ℕ => x.1.1) := fst.comp fst
  have x := fst.comp z
  have p := fast_field.comp x
  have d := fst.comp (snd.comp (fst.comp x))
  have u := Mask.fast_values.comp (p.pair (snd.comp (snd.comp z)))
  exact fast_bit.comp ((p.pair d).pair
    (((snd.comp x).get snd zero).pair (u.get (snd.comp fst) zero)))

open Fast in
theorem fast_test : Fast test := by
  have z : Fast (fun x : Probe => x.1) := fst
  have w := fast_width.comp z
  have p := fast_field.comp z
  have k : Fast (fun x : Probe => x.2.1) := fst.comp snd
  have s : Fast (fun x : Probe => x.2.2) := snd.comp snd
  have m := Mask.fast_card.comp (p.pair s)
  have low : Fast (fun x : Probe => min x.2.1 (width x.1)) :=
    ((k.le w).cond k w).congr fun x => by split <;> omega
  have ok := p.all ((Mask.fast_mem.comp ((s.comp fst).pair snd)).imp
    (fast_valid.comp ((p.comp fst).pair snd)))
  exact ((m.eq k).and ok).and (low.le (Binary.fast_measure w m fast_entry))

theorem fast : Fast search := Mask.fast_values.comp
  (fast_field.pair (Mask.fast_preferred fast_field fast_number fast_test fast_prefer))

variable {p D v : ℕ} [hp : Fact p.Prime] (h₂ : 2 ∣ p-1) (h₃ : 3 ∣ p-1)

theorem sub_one (x : ZMod p) : difference p 1 x.val = (1-x).val := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [← ZMod.val_one p, difference_val]

theorem trit_spec (a : ZMod p) :
    trit p a.val = ((Units.coord (by decide) h₃).val a).val := Units.coord_val _ _ _

theorem bit_spec (a u : ZMod p) :
    bitAt p D a.val u.val = ((Units.coord (by decide) h₂).val (1-u*a^D)).val := by
  rw [bitAt, power_val, ← ZMod.val_mul, sub_one, Units.coord_val (by decide) h₂]

theorem valid_spec (a : ZMod p) :
    valid p a.val = Roots.validTest (Units.coord (by decide) h₃) a := by
  rw [Bool.eq_iff_iff]
  simp only [valid, trit_spec h₃, sub_one, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Roots.validTest, ZMod.val_eq_zero, and_assoc]

theorem pref_spec (xs : List ℕ) (a : ZMod p) :
    prefer (((p,D,v),xs),a.val) = Roots.firstClass (Units.coord (by decide) h₃) a := by
  have one (x : ZMod 3) : x.val = 1 ↔ x = 1 :=
    (ZMod.val_injective 3).eq_iff (b := 1)
  rw [Bool.eq_iff_iff]
  simp only [prefer, trit_spec h₃, sub_one, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Roots.firstClass, ZMod.val_eq_zero, one, and_assoc]

variable (xs : List (ZMod p))

def input (v D : ℕ) (xs : List (ZMod p)) : Data := ((p,D,v),xs.map ZMod.val)

def bases (v : ℕ) (xs : List (ZMod p)) := Ordered.lookup (finSuccEquiv v).symm xs

theorem measure (v D k : ℕ) {s S} (model : Mask.Models s (S : Finset (ZMod p))) :
    Binary.measure (v+1) (Mask.card p s) (entry (input v D xs,k,s)) =
      (Elimination.measure (finSuccEquiv v).symm (Tableau.elems p) S []
        (Roots.columnOf D (bases v xs) (Units.coord (by decide) h₂))).1 := by
  rw [Elimination.measure, List.nil_append]
  apply Binary.measure_spec
  · rw [List.length_map, Elimination.length Tableau.covers, model.size]
  intro i hi j
  rw [List.length_map] at hi
  rw [List.getElem_map]
  dsimp only [entry, input, field]
  rw [model.ordered, Enum.read_map hi, Enum.lookup, bit_spec h₂]
  rfl

theorem checks (v D : ℕ) :
    Mask.Checks test (input v D xs)
      (Roots.testOf D (bases v xs) (Units.coord (by decide) h₂)
        (Units.coord (by decide) h₃) (Tableau.elems p)) := by
  intro k s S model
  have ok := model.all (valid p) _ (valid_spec h₃)
  have size : dim (input v D xs,k,s) = Mask.card p s := rfl
  have w : width (input v D xs) = v+1 := rfl
  have hp' : field (input v D xs) = p := rfl
  simp only [test, size, w, hp', measure h₂ xs v D k model, ok, Roots.testOf]
  rw [model.size]

theorem spec (v D : ℕ) :
    search (input v D xs) =
      (Elimination.select (Tableau.elems p)
        (Scan.preferred (Roots.firstClass (Units.coord (by decide) h₃))
          (Roots.testOf D (bases v xs) (Units.coord (by decide) h₂)
            (Units.coord (by decide) h₃) (Tableau.elems p)) (2*(v+1)) (Tableau.elems p)).1).map
        ZMod.val := by
  have e := Mask.preferred_spec (q := p) (p := field) (n := number) (prefer := prefer)
    (input v D xs) _ _ rfl (checks h₂ h₃ xs v D) (pref_spec h₃ _)
  exact e.ordered

end Andreev.BitProgram.Auxiliary
