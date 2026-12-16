module

public import AndreevFamilies

/-! # A bounded loop language with bit costs

Counters are unary stacks. Increment, predecessor and a test for an empty
stack touch a bounded number of bits. Pairs are concatenated and lists
have a one-bit tag at every constructor. Each operation pays for its
inputs and output, so that copying a register or a list is charged.
A loop gets a read-only input, a unary index and the current state.

The two indices of a program are its denotation and its running time.
There is no constructor for an arbitrary function on natural numbers.
A polynomial bound is uniform over all inputs to the same program.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

class Width (A : Type) where
  bits : A → ℕ

export Width (bits)

instance : Width ℕ := ⟨fun n => n+1⟩
instance : Width Bool := ⟨fun _ => 1⟩
instance {A B : Type} [Width A] [Width B] : Width (A × B) := ⟨fun x => bits x.1 + bits x.2⟩

def listBits {A : Type} [Width A] : List A → ℕ
  | [] => 1
  | x :: xs => 1 + bits x + listBits xs

instance {A : Type} [Width A] : Width (List A) := ⟨listBits⟩

variable {A B C : Type}

@[simp] theorem nat_bits (n : ℕ) : bits n = n+1 := rfl
@[simp] theorem bool_bits (b : Bool) : bits b = 1 := rfl
@[simp] theorem pair_bits [Width A] [Width B] (x : A × B) :
    bits x = bits x.1 + bits x.2 := rfl
@[simp] theorem nil_bits [Width A] : bits ([] : List A) = 1 := rfl
@[simp] theorem cons_bits [Width A] (x : A) (xs : List A) :
    bits (x::xs) = 1 + bits x + bits xs := rfl

def state (initial : A → B) (body : A × ℕ × B → B) (x : A) : ℕ → B
  | 0 => initial x
  | i+1 => body (x, i, state initial body x i)

def charge [Width A] [Width B] (f : A → B) (x : A) := bits x + bits (f x) + 1

def loopTime [Width A] [Width B] (n : A → ℕ) (start : A → B) (body : A × ℕ × B → B)
    (cn cs : A → ℕ) (cb : A × ℕ × B → ℕ) (x : A) :=
  cn x + cs x + charge (fun y => state start body y (n y)) x +
    ∑ i ∈ Finset.range (n x), (let y := (x, i, state start body x i)
      cb y + bits y + 1)

inductive Code : {X Y : Type} → (X → Y) → (X → ℕ) → Type 1 where
  | ident {A : Type} [Width A] : Code (id : A → A) (charge id)
  | left {A B : Type} [Width A] [Width B] : Code (Prod.fst : A × B → A) (charge Prod.fst)
  | right {A B : Type} [Width A] [Width B] : Code (Prod.snd : A × B → B) (charge Prod.snd)
  | zero {A : Type} [Width A] : Code (fun _ : A => 0) (charge (fun _ => (0 : ℕ)))
  | flag {A : Type} [Width A] (b : Bool) : Code (fun _ : A => b) (charge (fun _ => b))
  | inc : Code Nat.succ (charge Nat.succ)
  | dec : Code Nat.pred (charge Nat.pred)
  | empty : Code (fun n : ℕ => decide (n = 0)) (charge (fun n : ℕ => decide (n = 0)))
  | select {A : Type} [Width A] : Code (fun z : Bool × A × A => if z.1 then z.2.1 else z.2.2)
      (charge (fun z => if z.1 then z.2.1 else z.2.2))
  | nil {A B : Type} [Width A] [Width B] : Code (fun _ : A => ([] : List B)) (charge (fun _ => ([] : List B)))
  | push {A : Type} [Width A] : Code (fun z : A × List A => z.1 :: z.2) (charge (fun z => z.1 :: z.2))
  | pop {A : Type} [Width A] : Code (List.tail : List A → List A) (charge List.tail)
  | peek {A : Type} [Width A] : Code (fun z : List A × A => z.1.headD z.2) (charge (fun z => z.1.headD z.2))
  | done {A : Type} [Width A] : Code (List.isEmpty : List A → Bool) (charge List.isEmpty)
  | pair {A B C : Type} [Width A] [Width B] [Width C] {f : A → B} {g : A → C} {p q : A → ℕ} :
      Code f p → Code g q → Code (fun x => (f x, g x))
        (fun x => p x + q x + charge (fun y => (f y, g y)) x)
  | seq {A B C : Type} [Width A] [Width B] [Width C] {f : A → B} {g : B → C} {p : A → ℕ} {q : B → ℕ} :
      Code f p → Code g q → Code (fun x => g (f x))
        (fun x => p x + q (f x) + charge (fun y => g (f y)) x)
  | loop {A B : Type} [Width A] [Width B] {n : A → ℕ} {s : A → B} {f : A × ℕ × B → B}
      {p q : A → ℕ} {r : A × ℕ × B → ℕ} :
      Code n p → Code s q → Code f r → Code (fun x => state s f x (n x)) (loopTime n s f p q r)

variable [Width A] [Width B] [Width C]

def Fast (f : A → B) : Prop :=
  ∃ (t : A → ℕ) (p : ℕ → ℕ), Nonempty (Code f t) ∧ Poly p ∧
    ∀ x m, bits x ≤ m → t x ≤ p m ∧ bits (f x) ≤ p m

theorem poly_mul {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun m => f m * g m) := by
  obtain ⟨a, k, f⟩ := hf
  obtain ⟨b, l, g⟩ := hg
  refine ⟨a*b, k+l, fun i => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul (f i) (g i)

theorem poly_comp {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun m => f (g m)) := by
  obtain ⟨a, k, h⟩ := hf
  exact (((hg.add (.const 1)).pow k).scale a).mono fun _ => h _

namespace Fast

theorem basic {f : A → B} (c : Code f (charge f))
    (h : ∀ x, bits (f x) ≤ bits x + 1) : Fast f := by
  refine ⟨_, _, ⟨c⟩, (Poly.linear.add (.const 1)).scale 2, fun x m hm => ?_⟩
  unfold charge
  have := h x
  omega

theorem id' : Fast (id : A → A) := basic .ident fun _ => by simp
theorem fst : Fast (Prod.fst : A × B → A) := basic .left fun _ => by simp; omega
theorem snd : Fast (Prod.snd : A × B → B) := basic .right fun _ => by simp; omega
theorem zero : Fast (fun _ : A => (0 : ℕ)) := basic .zero fun _ => by simp
theorem constBool (b : Bool) : Fast (fun _ : A => b) := basic (.flag b) fun _ => by simp
theorem inc : Fast Nat.succ := basic .inc fun _ => le_rfl
theorem dec : Fast Nat.pred := basic .dec fun _ => by simp; omega
theorem empty : Fast (fun n : ℕ => decide (n = 0)) := basic .empty fun _ => by simp
theorem select : Fast (fun z : Bool × A × A => if z.1 then z.2.1 else z.2.2) :=
  basic .select fun x => by simp only [pair_bits, bool_bits]; split <;> omega
theorem nil : Fast (fun _ : A => ([] : List B)) := basic .nil fun _ => by simp
theorem push : Fast (fun z : A × List A => z.1 :: z.2) := basic .push fun _ => by simp; omega
theorem pop : Fast (List.tail : List A → List A) :=
  basic .pop fun x => by cases x <;> simp; omega
theorem peek : Fast (fun z : List A × A => z.1.headD z.2) :=
  basic .peek fun ⟨xs,_⟩ => by cases xs <;> simp <;> omega
theorem done : Fast (List.isEmpty : List A → Bool) := basic .done fun _ => by simp

theorem pair {f : A → B} {g : A → C} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x, g x)) := by
  obtain ⟨_, _, ⟨a⟩, p, h⟩ := hf
  obtain ⟨_, _, ⟨b⟩, q, k⟩ := hg
  refine ⟨_, _, ⟨a.pair b⟩, (((p.add q).scale 2).add .linear).add (.const 1), fun x m hm => ?_⟩
  have := h x m hm
  have := k x m hm
  simp only [charge, pair_bits]
  omega

theorem comp {f : A → B} {g : B → C} (hg : Fast g) (hf : Fast f) :
    Fast (fun x => g (f x)) := by
  obtain ⟨_, p, ⟨a⟩, hp, h⟩ := hf
  obtain ⟨_, _, ⟨b⟩, hq, k⟩ := hg
  refine ⟨_, _, ⟨a.seq b⟩, ((hp.add ((poly_comp hq hp).scale 2)).add .linear).add (.const 1),
    fun x m hm => ?_⟩
  obtain ⟨t, l⟩ := h x m hm
  have := k (f x) (p m) l
  dsimp only [charge]
  omega

theorem congr {f g : A → B} (hf : Fast f) (eq : ∀ x, f x = g x) : Fast g :=
  funext eq ▸ hf

end Fast
end Andreev.BitProgram
