module

public import AndreevFamilies

/-! # Binary layouts of the typed program registers

Counters are unary with a zero terminator. Lists store a one before
each element and a final zero. Concatenation suffices for pairs.
Every width carries the format and the exact binary encoding it counts.
-/

@[expose] public section
namespace Andreev.BitProgram

inductive Format
  | bit
  | unary
  | pair (left right : Format)
  | many (elem : Format)

def number : ℕ → List Bool
  | 0 => [false]
  | n+1 => true :: number n

theorem number_length (n : ℕ) : (number n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number,List.length_cons,ih]

inductive Fits : Format → List Bool → Prop
  | bit (b : Bool) : Fits .bit [b]
  | unary (n : ℕ) : Fits .unary (number n)
  | pair {p q x y} : Fits p x → Fits q y → Fits (.pair p q) (x ++ y)
  | nil {p} : Fits (.many p) [false]
  | cons {p x y} : Fits p x → Fits (.many p) y → Fits (.many p) (true :: (x ++ y))

class Width (A : Type) where
  bits : A → ℕ
  layout : Format
  pack : A → List Bool
  fits : ∀ a, Fits layout (pack a)
  size : ∀ a, (pack a).length = bits a

export Width (bits)

instance : Width ℕ := ⟨fun n => n+1,.unary,number,Fits.unary,number_length⟩
instance : Width Bool := ⟨fun _ => 1,.bit,fun b => [b],Fits.bit,fun _ => rfl⟩

def formatOf (A : Type) [u : Width A] := u.layout
def wire {A : Type} [Width A] (x : A) := Width.pack x

theorem wire_fits {A : Type} [Width A] (x : A) : Fits (formatOf A) (wire x) := Width.fits x

@[simp] theorem wire_size {A : Type} [Width A] (x : A) : (wire x).length = bits x := Width.size x

instance {A B : Type} [Width A] [Width B] : Width (A × B) where
  bits x := bits x.1 + bits x.2
  layout := .pair (formatOf A) (formatOf B)
  pack x := wire x.1 ++ wire x.2
  fits x := .pair (wire_fits _) (wire_fits _)
  size x := by simp

def listBits {A : Type} [Width A] : List A → ℕ
  | [] => 1
  | x :: xs => 1 + bits x + listBits xs


def listWire {A : Type} [Width A] : List A → List Bool
  | [] => [false]
  | x :: xs => true :: (wire x ++ listWire xs)

instance {A : Type} [Width A] : Width (List A) where
  bits := listBits
  layout := .many (formatOf A)
  pack := listWire
  fits l := by
    induction l with
    | nil => exact .nil
    | cons x _ ih => exact .cons (wire_fits x) ih
  size l := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [listWire,List.length_cons,List.length_append,wire_size,ih,listBits]; omega

variable {A B : Type}

theorem wire_pair [Width A] [Width B] (x : A) (y : B) : wire (x,y) = wire x ++ wire y := rfl
theorem wire_nat (n : ℕ) : wire n = number n := rfl
theorem wire_bool (b : Bool) : wire b = [b] := rfl
theorem wire_nil [Width A] : wire ([] : List A) = [false] := rfl
theorem wire_cons [Width A] (x : A) (xs : List A) :
    wire (x :: xs) = true :: (wire x ++ wire xs) := rfl

@[simp] theorem nat_bits (n : ℕ) : bits n = n+1 := rfl
@[simp] theorem bool_bits (b : Bool) : bits b = 1 := rfl
@[simp] theorem pair_bits [Width A] [Width B] (x : A × B) :
    bits x = bits x.1 + bits x.2 := rfl
@[simp] theorem nil_bits [Width A] : bits ([] : List A) = 1 := rfl
@[simp] theorem cons_bits [Width A] (x : A) (xs : List A) :
    bits (x::xs) = 1 + bits x + bits xs := rfl

end Andreev.BitProgram
