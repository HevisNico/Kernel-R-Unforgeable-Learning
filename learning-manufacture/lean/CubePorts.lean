module

public import CubeLayout

/-! The two incidences of each chain variable use colours zero and
one. The centre also uses colour two at the designated vertex. -/
@[expose] public section
namespace GrowingDegree.Cube
variable {l : ℕ}

def colour : Core l → Fin 3 → Fin 4
  | none => ![0,2,1]
  | some (_,a) => fun _ => ![0,1,0,1] a

def missing : Holes l → Old l × Fin 4
  | none => (none,3)
  | some (v,a) => (some v,a.succ.succ)

def count (l : ℕ) := 12*l+1

def holes (l : ℕ) : Holes l ≃ Fin (count l) :=
  ((Equiv.optionCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv)).trans (finSuccEquiv _).symm).trans (finCongr (by unfold count; omega))

def Supplied (v : Old l) (c : Fin 4) :=
  ∃ j a, core j a = v ∧ colour j a = c

theorem endpoints (k : Fin (l+1)) :
    Supplied (prev 0 k) 0 ∧ Supplied (prev 1 k) 1 := by
  cases k using Fin.lastCases with
  | last => exact ⟨⟨none,0,rfl,rfl⟩,⟨none,2,rfl,rfl⟩⟩
  | cast i => exact ⟨⟨some (i,0),0,rfl,rfl⟩,⟨some (i,3),2,rfl,rfl⟩⟩

theorem filled (v : Old l) : Supplied v 0 ∧ Supplied v 1 := by
  rcases v with _|⟨i,t⟩
  · exact endpoints (l := l) 0
  have e := endpoints i.succ
  simp only [prev,Fin.cases_succ] at e
  fin_cases t
  · exact ⟨e.1,⟨some (i,1),0,rfl,rfl⟩⟩
  · exact ⟨⟨some (i,2),2,rfl,rfl⟩,e.2⟩
  · exact ⟨⟨some (i,0),1,rfl,rfl⟩,⟨some (i,1),1,rfl,rfl⟩⟩
  · exact ⟨⟨some (i,0),2,rfl,rfl⟩,⟨some (i,1),2,rfl,rfl⟩⟩
  · exact ⟨⟨some (i,2),0,rfl,rfl⟩,⟨some (i,3),0,rfl,rfl⟩⟩
  exact ⟨⟨some (i,2),1,rfl,rfl⟩,⟨some (i,3),1,rfl,rfl⟩⟩

theorem complete (v : Old l) (c : Fin 4) :
    Supplied v c ∨ ∃ h : Holes l, missing h = (v,c) := by
  fin_cases c
  · exact .inl (filled v).1
  · exact .inl (filled v).2
  · cases v with
    | none => exact .inl ⟨none,1,rfl,rfl⟩
    | some w => exact .inr ⟨some (w,0),rfl⟩
  cases v with
  | none => exact .inr ⟨none,rfl⟩
  | some w => exact .inr ⟨some (w,1),rfl⟩

end GrowingDegree.Cube
