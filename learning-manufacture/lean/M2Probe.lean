module

public import M2Template

/-! Only gate endpoints move. Fixing every other word simulates one whole support probe with one trit query. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

abbrev Trit := ZMod 3
abbrev Vec (e : ℕ) := Fin e → Trit
abbrev Data (e n : ℕ) := Fin e → Vec n

variable {e n p : ℕ} {J A Q : Type}

def Local (view : Data e n → J → A) :=
  ∀ j, ∃ i : Fin e, ∃ a : Fin n, ∀ x y : Data e n, x i a = y i a → view x j = view y j

namespace Local
variable {view : Data e n → J → A} (h : Local view)

def address (j : J) : Fin n := (h j).choose_spec.choose

def read (P : Program J A Q) (x : Data e n) (i : Fin e) : Program (Fin n) Trit Q where
  start := P.start
  query t q := h.address (P.query t q)
  step t q z := P.step t q (view (Function.update x i (fun _ => z)) (P.query t q))

theorem state (P : Program J A Q) (x : Data e n) (i : Fin e) (w : Vec n) (T : ℕ) :
    (h.read P x i).state w T = P.state (view (Function.update x i w)) T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [Program.state,ih,Program.state]
    let j := P.query t (P.state (view (Function.update x i w)) t)
    apply congrArg (P.step t _)
    apply (h j).choose_spec.choose_spec
    by_cases b : (h j).choose = i
    · simp [b,read,address,j]
    simp [Function.update_of_ne b]

end Local

variable [NeZero p] {V G : Type} [Fintype V] [Fintype G]

def Routed (π : Data e n → ZMod p → Equiv.Perm G) :=
  ∀ i g, ∃ t : Fin e, ∃ a : Fin n, ∀ x y : Data e n, x t a = y t a →
    (π x i).symm g = (π y i).symm g

theorem locality [NeZero e] [NeZero n] (F : ZMod p → Branch V G)
    {π : Data e n → ZMod p → Equiv.Perm G} (h : Routed π) :
    Local (fun x => (diagram F).support (rotation (π x))) := by
  have aux (d : Face (Eqn p V G)) :
      ∃ t : Fin e, ∃ a : Fin n, ∀ x y : Data e n, x t a = y t a →
      (rotation (π x)).symm d = (rotation (π y)).symm d := by
    rcases d with _|⟨⟨i,b|v|g⟩,s⟩
    · exact ⟨0,0,fun _ _ _ => rfl⟩
    · exact ⟨0,0,fun _ _ _ => by cases s <;> rfl⟩
    · exact ⟨0,0,fun _ _ _ => by cases s <;> rfl⟩
    obtain ⟨t,a,u⟩ := h i g
    refine ⟨t,a,fun x y eq => ?_⟩
    cases s <;> simp [rotation,rotate,u x y eq]
  rintro ((_ | j) | o | o)
  · exact ⟨0,0,fun _ _ _ => rfl⟩
  · exact ⟨0,0,fun _ _ _ => rfl⟩
  · exact ⟨0,0,fun _ _ _ => rfl⟩
  obtain ⟨t,a,w⟩ := aux o.1
  refine ⟨t,a,fun x y eq => ?_⟩
  simp only [Diagram.support,w x y eq]

end ProbeBounds.Time.Deletion
