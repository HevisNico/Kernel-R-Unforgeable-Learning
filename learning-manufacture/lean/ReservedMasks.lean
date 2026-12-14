module

public import FibreComparison
public import Mathlib.Data.Fin.Tuple.Basic

/-! Local Tri-Sum-And encodings and the direction of the tree coupling (§§3–4). -/
@[expose] public section
namespace GrowingDegree.Masks

open scoped BigOperators
abbrev Four := Bool × Bool × Bool × Bool
abbrev Three := Bool × Bool × Bool

def tri (a b c u v : Bool) : Bool := a ^^ b ^^ c ^^ (u && v)

def root (f : Bool) : Four ≃ {w : Bool × Four //
    tri w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 = f} where
  toFun
    | (b,c,u,v) => ⟨(tri f b c u v,b,c,u,v), by
        change tri (tri f b c u v) b c u v = f
        cases f <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl⟩
  invFun w := w.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a,b,c,u,v⟩,h⟩
    change tri a b c u v = f at h
    subst f
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change tri (tri a b c u v) b c u v = a
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

def linear (u v : Bool) : Four ≃ Four where
  toFun
    | (r,s,t,w) => (t ^^ (s && u),w ^^ (r && v),u ^^ r,v ^^ s)
  invFun
    | (a,b,c,d) => (u ^^ c,v ^^ d,a ^^ ((v ^^ d) && u),b ^^ ((u ^^ c) && v))
  left_inv := by
    rintro ⟨r,s,t,w⟩
    simp
  right_inv := by
    rintro ⟨a,b,c,d⟩
    simp

theorem linear_constant (u v l r s t w : Bool) :
    let a := linear u v (r,s,t,w)
    tri ((u && v) ^^ l) a.1 a.2.1 a.2.2.1 a.2.2.2 = tri l t w r s := by
  revert u v l r s t w
  decide

/-- A missing choice represents an inactive product row. -/
def route (h : Bool) (slot : Option (Fin 3)) : Three → Three
  | (a,b,c) => match slot with
    | none => (a,b,c)
    | some 0 => (h ^^ a,b,c)
    | some 1 => (a,h ^^ b,c)
    | some 2 => (a,b,h ^^ c)

def productMask (h : Bool) (slot : Option (Fin 3)) : Three ≃ Three :=
  Function.Involutive.toPerm (route h slot) (by
    rintro ⟨a,b,c⟩
    revert h slot a b c
    decide)

theorem product_constant (h l a b c : Bool) (slot : Option (Fin 3)) :
    let u := route h slot (a,b,c)
    tri u.1 u.2.1 u.2.2 (h ^^ l) slot.isSome = tri a b c l slot.isSome := by
  revert h l a b c slot
  decide

/-- All choices can depend on the reserved bits. The fresh mask is sampled
only after the choice, even on failure (where the identity can be used). -/
def reserve {R M : Type*} (e : R → M ≃ M) : R × M ≃ R × M where
  toFun w := (w.1,e w.1 w.2)
  invFun w := (w.1,(e w.1).symm w.2)
  left_inv w := by simp
  right_inv w := by simp

theorem reserved_law {R M : Type*} [Fintype R] [Fintype M]
    (e : R → M ≃ M) (T : R × M → ℝ) :
    (𝔼 w, T (reserve e w)) = 𝔼 w, T w :=
  Fintype.expect_equiv (reserve e) _ _ (fun _ => rfl)


/-- Active product rows already incorporate their reserved bit. Each row
is a whole tuple of children, including all three possible continuations. -/
structure Requests (V : Type*) where
  linearRow : V → (Fin 4 → V) → Prop
  activeRow : V → (Fin 3 → V) → Prop

variable {V W : Type*}

def feasible (T : Requests V) : ℕ → ℕ → V → Prop
  | _, 0, _ => True
  | 0, _+1, _ => False
  | r+1, t+1, v =>
    (∀ a, T.linearRow v a → ∀ i, feasible T r t (a i)) ∧
    (∀ a, T.activeRow v a → ∃ i, feasible T r (t+1) (a i))
termination_by r _ _ => r

structure MatchRows (T : Requests V) (U : Requests W) (f : V → W) : Prop where
  linear : ∀ v a, T.linearRow v a → U.linearRow (f v) (f ∘ a)
  active : ∀ v a, T.activeRow v a → U.activeRow (f v) (f ∘ a)

theorem restrict {T : Requests V} {U : Requests W} {f : V → W}
    (m : MatchRows T U f) (r t : ℕ) (v : V) :
    feasible U r t (f v) → feasible T r t v := by
  induction r generalizing t v with
  | zero => cases t <;> simp [feasible]
  | succ r ih =>
    cases t with
    | zero => simp [feasible]
    | succ t =>
      simp only [feasible]
      intro h
      constructor
      · intro a ha i
        exact ih t _ (h.1 _ (m.linear v a ha) i)
      · intro a ha
        obtain ⟨i,hi⟩ := h.2 _ (m.active v a ha)
        exact ⟨i,ih _ _ hi⟩

/-- Only a match on the tree event is needed. The ideal failure probability
on the right is unconditional. -/
theorem joint_bound {Ω : Type*} [Fintype Ω] (tree : Ω → Prop)
    (T : Ω → Requests V) (U : Ω → Requests W) (v : V) (f : Ω → V → W)
    (matched : ∀ ω, tree ω → MatchRows (T ω) (U ω) (f ω)) (r t : ℕ)
    [DecidablePred fun ω => tree ω ∧ ¬ feasible (T ω) r t v]
    [DecidablePred fun ω => ¬ feasible (U ω) r t (f ω v)] :
    (𝔼 ω, if tree ω ∧ ¬ feasible (T ω) r t v then (1:ℝ) else 0) ≤
      𝔼 ω, if ¬ feasible (U ω) r t (f ω v) then (1:ℝ) else 0 := by
  refine Finset.expect_le_expect ?_
  intro ω _
  split
  · next h =>
      rw [ite_eq_left (mt (restrict (matched ω h.1) r t v) h.2)]
  · split <;> norm_num

end GrowingDegree.Masks
