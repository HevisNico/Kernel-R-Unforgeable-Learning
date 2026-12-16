module

public import ExposureWalsh

/-! A clocked preorder traversal. A layer can wake a waiting state
before visiting a node. Only visits to active internal nodes read a bit.
The second component of the result counts these actual reads. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace PreorderClock
variable {I : Type} [DecidableEq I]

abbrev State (I : Type) := Option (I ⊕ F)
abbrev Layer (I : Type) := Option I × (I ⊕ F)

def ready (w : Option I) (q : State I) :=
  q = none ∨ ∃ i, q = some (.inl i) ∧ w = some i

def visit (x : I → F) (e : Layer I) (q : State I) : State I × ℕ :=
  if ready e.1 q then
    match e.2 with
    | .inl i => (if x i = 0 then none else some (.inl i),1)
    | .inr b => (some (.inr b),0)
  else (q,0)

def run (x : I → F) : List (Layer I) → State I → State I × ℕ
  | [], q => (q,0)
  | e :: l, q =>
    let a := visit x e q
    let b := run x l a.1
    (b.1,a.2+b.2)

omit [DecidableEq I] in
theorem append (x : I → F) (l r : List (Layer I)) (q : State I) :
    run x (l ++ r) q =
      ((run x r (run x l q).1).1,(run x l q).2 + (run x r (run x l q).1).2) := by
  induction l generalizing q with
  | nil => simp [run]
  | cons e l ih => simp only [List.cons_append,run,ih,add_assoc]

def schedule : List I → ((I → F) → F) → Option I → List (Layer I)
  | [], f, w => [(w,.inr (f 0))]
  | i :: l, f, w => (w,.inl i) ::
      (schedule l (fun y => f (Function.update y i 0)) none ++
       schedule l (fun y => f (Function.update y i 1)) (some i))

theorem layers (l : List I) (f : (I → F) → F) (w : Option I) :
    (schedule l f w).length + 1 = 2^(l.length+1) := by
  induction l generalizing f w with
  | nil => simp [schedule]
  | cons i l ih =>
    simp only [schedule,List.length_cons,List.length_append]
    rw [pow_succ]
    have h₀ := ih (fun y => f (Function.update y i 0)) none
    have h₁ := ih (fun y => f (Function.update y i 1)) (some i)
    omega

end PreorderClock

end Arithmetic
