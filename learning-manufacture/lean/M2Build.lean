module

public import M2Reduction

/-! Extend a functional circuit by a binary gate, retaining every previously computed wire. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

structure Graph (n : ℕ) where
  W : Type
  R : Type
  [fw : Fintype W]
  [fr : Fintype R]
  C : Circuit n W R
  val : Vec n → W → Trit
  ok : ∀ x, C.Holds x (val x)
  unique : ∀ x u, C.Holds x u → u = val x

attribute [instance] Graph.fw Graph.fr
variable {n : ℕ} {G H J : Graph n} {a b : ℕ}

def Graph.cost (G : Graph n) := Fintype.card G.W + Fintype.card G.R
def Graph.Has (G : Graph n) (f : Vec n → Trit) := ∃ i, ∀ x, G.val x i = f x
def Within (G H : Graph n) (a : ℕ) :=
  (∀ {f}, G.Has f → H.Has f) ∧ H.cost ≤ G.cost + a

theorem Within.refl (G : Graph n) : Within G G 0 := ⟨fun h => h,by simp⟩
theorem Within.trans (u : Within G H a) (v : Within H J b) : Within G J (a+b) :=
  ⟨fun h => v.1 (u.1 h),by have := u.2; have := v.2; omega⟩
theorem Within.mono (u : Within G H a) (v : a ≤ b) : Within G H b :=
  ⟨u.1,u.2.trans (Nat.add_le_add_left v _)⟩

theorem append_gate {f g : Vec n → Trit} (hf : G.Has f) (hg : G.Has g)
    (op : Trit → Trit → Trit) :
    ∃ H, Within G H 2 ∧ H.Has (fun x => op (f x) (g x)) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  let C : Circuit n (Option G.W) (Option G.R) :=
    ⟨fun k => some (G.C.input k),none,
     fun r => some (r.elim i G.C.left),fun r => some (r.elim j G.C.right),
     fun r => r.map G.C.dest,fun r => r.elim op G.C.op⟩
  let v (x : Vec n) (k : Option G.W) := k.elim (op (f x) (g x)) (G.val x)
  have ok (x) : C.Holds x (v x) := by
    refine ⟨(G.ok x).1,?_⟩
    rintro (_|r)
    · exact congrArg₂ op (hi x).symm (hj x).symm
    exact (G.ok x).2 r
  have uniq (x u) (h : C.Holds x u) : u = v x := by
    have e := G.unique x (fun k => u (some k)) ⟨h.1,fun r => h.2 (some r)⟩
    funext k
    cases k with
    | some k => exact congrFun e k
    | none => exact (h.2 none).trans (congrArg₂ op ((congrFun e i).trans (hi x))
        ((congrFun e j).trans (hj x)))
  let H : Graph n := { W := Option G.W, R := Option G.R, C := C, val := v, ok := ok, unique := uniq }
  refine ⟨H,⟨?_,?_⟩,none,fun _ => rfl⟩
  · rintro f ⟨k,h⟩
    exact ⟨some k,h⟩
  simp only [Graph.cost,H,Fintype.card_option]
  omega

theorem start (n : ℕ) [NeZero n] : ∃ G : Graph n, G.cost ≤ n+2 ∧
    G.Has (fun _ => 0) ∧ ∀ i, G.Has (fun x => x i) := by
  let C : Circuit n (Fin n) Empty := ⟨id,0,Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩
  let G : Graph n := { W := Fin n, R := Empty, C := C, val := id
                       ok := fun _ => ⟨fun _ => rfl,fun r => r.elim⟩
                       unique := fun _ _ h => funext h.1 }
  have u (i : Fin n) : G.Has (fun x => x i) := ⟨i,fun _ => rfl⟩
  obtain ⟨H,h,z⟩ := append_gate (u 0) (u 0) (fun _ _ => 0)
  exact ⟨H,by simpa [Graph.cost,G] using h.2,z,fun i => h.1 (u i)⟩

end ProbeBounds.Time.Deletion
