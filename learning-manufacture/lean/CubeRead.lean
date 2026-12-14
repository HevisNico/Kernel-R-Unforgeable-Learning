module

public import CubeLayout
public import CubeCore

/-! The indexed ternary rows compute exactly the recursive chain law. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Chains

variable {l : ℕ}

theorem core_simple {j k : Core l}
    (f : ∀ a, ∃ b, core j a = core k b) (g : ∀ a, ∃ b, core k a = core j b) : j = k := by
  apply ordered_inj
  funext a
  obtain ⟨b,h⟩ := f a
  obtain ⟨c,u⟩ := g a
  cases e : core j a with
  | some v =>
    have eq := (fixed_column e).symm.trans (fixed_column (h.symm.trans e))
    subst b; exact e.symm.trans h
  | none =>
    cases t : core k a with
    | none => rfl
    | some v =>
      have eq := (fixed_column t).symm.trans (fixed_column (u.symm.trans t))
      subst c
      rw [e] at u
      exact u.symm.trans t

def six (v : Chains.Seed A) : Fin 6 → A :=
  ![v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2]

def old (l : ℕ) : (A × Input l) ≃ (Old l → A) where
  toFun p
    | none => p.1
    | some (i,t) => six (p.2 i) t
  invFun v := (v none,fun i => (v (some (i,0)),v (some (i,1)),v (some (i,2)),
    v (some (i,3)),v (some (i,4)),v (some (i,5))))
  left_inv _ := rfl
  right_inv v := by
    funext j
    rcases j with _|⟨i,a⟩
    · rfl
    fin_cases a <;> rfl

def traceAt (z : A) (v : Input l) (t : Fin 6) : Fin (l+1) → A :=
  Fin.cases z (fun i => six (v i) t)

theorem read_prev (z : A) (v : Input l) (t : Fin 6) (i : Fin (l+1)) :
    old l (z,v) (prev t i) = traceAt z v t i := by
  cases i using Fin.cases <;> simp [prev,traceAt] <;> rfl

theorem advance (z : A) (v : Input (l+1)) (t : Fin 6) (i : Fin (l+1)) :
    traceAt z v t i.succ = traceAt (six (v 0) t) (Fin.tail v) t i := by
  cases i using Fin.cases <;> simp [traceAt,Fin.tail]; rfl

theorem center_read (x y z : A) (v : Input l) :
    central l x y z v =
      traceAt x v 0 (Fin.last l) * z * traceAt y v 1 (Fin.last l) := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih =>
    rw [central,ih,show Fin.last (l+1) = (Fin.last l).succ from rfl,advance,advance]
    rfl

theorem row_read (x y : A) (v : Input l) (i : Fin l) :
    rows l x y v i = (step (traceAt x v 0 i.castSucc) (traceAt y v 1 i.castSucc) (v i)).1 := by
  induction l generalizing x y with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    cases i using Fin.cases with
    | zero => simp [rows,encode,traceAt]
    | succ i =>
      have eq : rows (l+1) x y v i.succ =
          rows l (v 0).1 (v 0).2.1 (Fin.tail v) i := by simp [rows,encode]
      rw [eq,ih,Fin.castSucc_succ,advance,advance]
      rfl

def product {V : Type} (x : V → A) (w : Fin 3 → V) := x (w 0) * x (w 1) * x (w 2)

theorem core_read (z : A) (v : Input l) (j : Core l) :
    product (old l (z,v)) (core j) = original z v j := by
  rcases j with _|⟨i,a⟩
  · change old l (z,v) (prev 0 (Fin.last l)) * z * old l (z,v) (prev 1 (Fin.last l)) =
      central l z z z v
    rw [read_prev,read_prev,center_read]
  change _ = four (rows l z z v i) a
  rw [row_read]
  fin_cases a <;> simp [product,core,line,read_prev] <;> rfl

end GrowingDegree.Cube
