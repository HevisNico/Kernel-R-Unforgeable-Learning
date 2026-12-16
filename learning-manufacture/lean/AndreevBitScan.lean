module

public import AndreevBitMask
public import AndreevPreferred

/-! # A bounded scan for simultaneous rank growth -/

@[expose] public section
namespace Andreev.BitProgram.Mask
open Families

variable {A : Type}

abbrev Test (A : Type) := A × ℕ × Bits → Bool
abbrev Probe (A : Type) := (A × ℕ × Bits) × ℕ → Bool

def tryAdd (p : A → ℕ) (f : Test A) : Probe A := fun x =>
  f (x.1.1,x.1.2.1,add (p x.1.1) x.1.2.2 x.2)

def step (p : A → ℕ) (f : Test A) (z : A × ℕ × Bits) :=
  let i := first (tryAdd p f) (z.1,z.2.1+1,z.2.2) (p z.1)
  if i < p z.1 then add (p z.1) z.2.2 i else z.2.2

def run (p : A → ℕ) (f : Test A) (x : A) : ℕ → Bits
  | 0 => []
  | i+1 => step p f (x,i,run p f x i)

variable [Width A] {p n : A → ℕ} {f : Test A}

open Fast in
theorem fast_try (hp : Fast p) (hf : Fast f) : Fast (tryAdd p f) := by
  have x : Fast (fun x : (A × ℕ × Bits) × ℕ => x.1.1) := fst.comp fst
  have a := fast_add.comp (((hp.comp x).pair (snd.comp (snd.comp fst))).pair snd)
  exact hf.comp (x.pair ((fst.comp (snd.comp fst)).pair a))

open Fast in
theorem fast_step (hp : Fast p) (hf : Fast f) : Fast (step p f) := by
  have x : Fast (fun x : A × ℕ × Bits => x.1) := fst
  have s : Fast (fun x : A × ℕ × Bits => x.2.2) := snd.comp snd
  have m := hp.comp x
  have i := (m.search (fast_try hp hf)).comp
    (x.pair ((inc.comp (fst.comp snd)).pair s))
  exact (i.lt m).cond (fast_add.comp ((m.pair s).pair i)) s

omit [Width A] in
theorem run_size (x : A) (i : ℕ) : bits (run p f x i) ≤ p x*(1+1)+1 := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run, step]
    split
    · exact add_size _ _ _
    · exact ih

theorem fast_run (hp : Fast p) (hf : Fast f) (hn : Fast n) :
    Fast (fun x => run p f x (n x)) := by
  obtain ⟨_,q,_,poly,le⟩ := id hp
  refine Fast.iterate hn .nil (fast_step hp hf) (run p f) (fun _ => rfl)
    (fun _ _ _ => rfl) ((poly.scale 2).add (.const 1)) ?_
  intro x m h i _
  have := (le _ _ h).2
  rw [nat_bits] at this
  have := run_size (p := p) (f := f) x i
  omega

variable {q : ℕ} [NeZero q] (x : A) (t : ℕ → Finset (ZMod q) → Bool × ℕ)

def Checks (f : Test A) (x : A) (t : ℕ → Finset (ZMod q) → Bool × ℕ) :=
  ∀ (k : ℕ) {s S}, Models s S → f (x,k,s) = (t k S).1

omit [Width A] in
theorem run_spec (eq : p x = q) (checks : Checks f x t) (i : ℕ) :
    Models (run p f x i) (Scan.run (Tableau.elems q) t i).1 := by
  induction i with
  | zero => exact empty
  | succ i ih =>
    let s := run p f x i
    let S := (Scan.run (Tableau.elems q) t i).1
    let z := (x,i+1,s)
    have probe (a : ZMod q) :
        tryAdd p f (z,a.val) = (t (i+1) (insert a S)).1 := by
      dsimp only [tryAdd, z]
      rw [eq]
      exact checks _ (ih.added _)
    have found := Enum.find_field (tryAdd p f) z (fun a => (t (i+1) (insert a S)).1) probe
    rw [run, step, Scan.run]
    dsimp only
    rw [Enum.weighted_find]
    change Models (if first (tryAdd p f) z (p x) < p x then
      add (p x) s (first (tryAdd p f) z (p x)) else s)
      (((Tableau.elems q).find? fun a => (t (i+1) (insert a S)).1).elim S fun a => insert a S)
    rw [found, eq]
    split
    · next lt =>
      have h := ih.added (first (tryAdd p f) z q : ZMod q)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt] at h
      exact h
    · exact ih

end Andreev.BitProgram.Mask
