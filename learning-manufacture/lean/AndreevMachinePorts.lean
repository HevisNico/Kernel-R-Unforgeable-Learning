module

public import AndreevMachineGrid

/-! # A fixed finite predicate for each space-time address

A port either reads a flag computed by the constructor or points to
one of the five cells inspected by the local transition rule.
-/

@[expose] public section
noncomputable section
namespace Andreev.Machine.Grid
open BitProgram BitProgram.Gates Builder

inductive Flag
  | start | more | last | zero | next | free | available | value
  deriving DecidableEq

instance : Fintype Flag where
  elems := {.start,.more,.last,.zero,.next,.free,.available,.value}
  complete i := by cases i <;> simp

inductive Site
  | current | future | head | prev | next
  deriving DecidableEq

instance : Fintype Site where
  elems := {.current,.future,.head,.prev,.next}
  complete i := by cases i <;> simp

abbrev Port (P : Program) := Flag ⊕ Site × Cell P

def coord (t i : ℕ) : Site → ℕ × ℕ
  | .current => (t,i)
  | .future => (t+1,i)
  | .head => (t,0)
  | .prev => (t,i-1)
  | .next => (t,i+1)

def flagAt (V : Checker) (x : Message) (t i : ℕ) : Flag → Bool
  | .start => decide (t = 0)
  | .more => decide (t < V.time.atSize x.1)
  | .last => decide (t = V.time.atSize x.1)
  | .zero => decide (i = 0)
  | .next => decide (i+1 < depth V x.1)
  | .free => decide (i < V.limit.atSize x.1)
  | .available => decide (i < x.1)
  | .value => read x.2 i false

def ports (V : Checker) (x : Message) (t i : ℕ) (b : Bits (size V x.1)) :
    Port V.machine → Bool
  | .inl f => flagAt V x t i f
  | .inr (s,c) => field V x.1 b (coord t i s).1 (coord t i s).2 c

def relation (P : Program) (u : Port P → Bool) : Prop :=
  let f (k : Flag) := u (.inl k)
  let get (s : Site) := readCell P fun c => u (.inr (s,c))
  let a := get .current
  let r := if f .next then (get .next).2 else blank
  let x := if f .available then some (f .value) else none
  recordCell a = (fun c => u (.inr (.current,c))) ∧
    (f .start = true → initial P a r x (f .free)) ∧
    (f .more = true → get .future = step P (f .zero) (get .head) (get .prev).2 a.2 r) ∧
    (f .last = true → accepted P (get .head))

theorem bitAt (x : Tape) (i : ℕ) :
    (if i < x.length then some (read x i false) else none) = x[i]? := by
  split
  · next h => simp [BitProgram.read,h]
  · next h => exact (List.getElem?_eq_none (Nat.le_of_not_gt h)).symm

theorem relation_eq (V : Checker) (x : Tape) (t i : ℕ) (b : Bits (size V x.length)) :
    relation V.machine (ports V (raw x) t i b) ↔
      recordCell (unroll V x.length b t i) = field V x.length b t i ∧
        Local V x.length x (unroll V x.length b) t i := by
  let a := unroll V x.length b
  let r := if decide (i+1 < depth V x.length) then (a t (i+1)).2 else blank
  let y := if decide (i < x.length) then some (read x i false) else none
  change (_ ∧
    (decide (t = 0) = true → initial V.machine (a t i) r y (decide (i < V.limit.atSize x.length))) ∧
    (decide (t < V.time.atSize x.length) = true → a (t+1) i =
      step V.machine (decide (i = 0)) (a t 0) (a t (i-1)).2 (a t i).2 r) ∧
    (decide (t = V.time.atSize x.length) = true → accepted V.machine (a t 0))) ↔ _
  have re : r = neighbor V x.length i (a t (i+1)) := by simp [r,neighbor]
  have ye : y = x[i]? := by simpa [y] using bitAt x i
  rw [re,ye,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  rfl

def count (V : Checker) (x : Message) := size V x.1

def tests (V : Checker) (x : Message) := rows V x.1

def timeAt (V : Checker) (z : Addr) := z.2 / depth V z.1.1

def depthAt (V : Checker) (z : Addr) := z.2 % depth V z.1.1

def sample (V : Checker) (x : Message) (j : ℕ) (b : Bits (count V x)) :=
  ports V x (timeAt V (x,j)) (depthAt V (x,j)) b

theorem all_sites (V : Checker) (n : ℕ) (L : ℕ → ℕ → Prop) :
    (∀ j < rows V n, L (j / depth V n) (j % depth V n)) ↔
      ∀ t ≤ V.time.atSize n, ∀ i < depth V n, L t i := by
  have pos := depth_pos V n
  constructor
  · intro h t ht i hi
    have le := Nat.mul_le_mul_left (depth V n) (Nat.succ_le_succ ht)
    rw [Nat.mul_succ (depth V n) t,Nat.mul_comm _ (V.time.atSize n + 1)] at le
    have lt : depth V n*t+i < rows V n := by unfold rows; omega
    simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hi] using h _ lt
  · intro h j hj
    exact h _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hj)) _ (Nat.mod_lt _ pos)

theorem legal_iff (V : Checker) (x : Tape) (b : Bits (size V x.length)) :
    (∀ j < tests V (raw x), relation V.machine (sample V (raw x) j b)) ↔ Legal V x b := by
  have all := all_sites V x.length (fun t i => relation V.machine (ports V (raw x) t i b))
  apply all.trans
  simp only [relation_eq,Legal,Exact,Valid,forall_and]

end Andreev.Machine.Grid
