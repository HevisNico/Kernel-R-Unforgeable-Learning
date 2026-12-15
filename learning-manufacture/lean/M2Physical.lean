module

public import M2Cover

/-! The switched branch equations as a concrete family of port diagrams. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

abbrev Row (V G : Type) := Bool ⊕ V ⊕ G
abbrev Eqn (p : ℕ) (V G : Type) := ZMod p × Row V G
variable {p : ℕ} [NeZero p] {V G : Type}

def cols : Face (Eqn p V G) → ℕ
  | none => 1
  | some ((_,.inl true),false) => 1
  | _ => 2

def atom (F : ZMod p → Branch V G) : Face (Eqn p V G) → ℕ → Signal p V
  | none, _ => none
  | some ((i,.inl false),_), j => sw (if j = 0 then i else i+1)
  | some ((i,.inl true),true), j => if j = 0 then rail i true (F i).one else sw (i+1)
  | some ((_,.inl true),false), _ => none
  | some ((i,.inr (.inl v)),b), j =>
    if j = 0 then rail i b v else sw (if b then i+1 else i)
  | some ((i,.inr (.inr g)),true), j =>
    if j = 0 then rail i true ((F i).left g) else rail i false ((F i).right g)
  | some ((i,.inr (.inr g)),false), j =>
    if j = 0 then rail i true ((F i).result g) else sw (i+1)

def diagram (F : ZMod p → Branch V G) : Diagram (Eqn p V G) (Signal p V) where
  arity := cols
  bound := by intro d; unfold cols; split <;> decide
  src d j := atom F d j.val

def rotate (π : ZMod p → Equiv.Perm G) : Face (Eqn p V G) → Face (Eqn p V G)
  | some ((i,.inr (.inr g)),false) => some ((i,.inr (.inr (π i g))),false)
  | d => d

def rotation (π : ZMod p → Equiv.Perm G) : Equiv.Perm (Face (Eqn p V G)) where
  toFun := rotate π
  invFun := rotate (fun i => (π i).symm)
  left_inv := by
    rintro (_|⟨⟨i,b|v|g⟩,s⟩) <;> simp [rotate]; cases s <;> simp
  right_inv := by
    rintro (_|⟨⟨i,b|v|g⟩,s⟩) <;> simp [rotate]; cases s <;> simp

def shifted (F : ZMod p → Branch V G) (π : ZMod p → Equiv.Perm G) (i : ZMod p) :=
  { F i with result := fun g => (F i).result (π i g) }

omit [NeZero p] in
theorem tally (F : ZMod p → Branch V G) (s : Signal p V → ℕ) (d : Face (Eqn p V G)) :
    (diagram F).total s d = ∑ j ∈ Finset.range (cols d), s (atom F d j) :=
  Fin.sum_univ_eq_sum_range (fun j => s (atom F d j)) _

omit [NeZero p] in
theorem solves_iff (F : ZMod p → Branch V G) (π : ZMod p → Equiv.Perm G) (s : Signal p V → ℕ) :
    (diagram F).Solves (rotation π) s ↔ Valid (shifted F π) s := by
  have aux : Valid (shifted F π) s ↔ s none = 1 ∧
      (∀ i, s (sw i) + s (sw (i+1)) ≤ 1) ∧
      (∀ i a, pair (s (rail i true a) + s (sw (i+1))) (s (rail i false a) + s (sw i))) ∧
      (∀ i, pair (s (rail i true (F i).one) + s (sw (i+1))) (s none)) ∧
      ∀ i g, pair (s (rail i true ((F i).left g)) + s (rail i false ((F i).right g)))
        (s (rail i true ((F i).result (π i g))) + s (sw (i+1))) :=
    ⟨fun h => ⟨h.unit,h.cap,h.tie,h.pin,h.gate⟩,
      fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩
  rw [aux]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨?_,fun i => ?_,fun i a => ?_,fun i => ?_,fun i g => ?_⟩
    · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom] using u
    · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom,pair]
        using h (i,.inl false)
    · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom]
        using h (i,.inr (.inl a))
    · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom]
        using h (i,.inl true)
    simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom]
      using h (i,.inr (.inr g))
  rintro ⟨a,b,c,d,e⟩
  refine ⟨by simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom] using a,?_⟩
  rintro ⟨i,(_|_)|v|g⟩
  · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom,pair] using b i
  · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom] using d i
  · simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom] using c i v
  simpa [tally,rotation,rotate,cols,Finset.sum_range_succ,atom] using e i g

end ProbeBounds.Time.Deletion
