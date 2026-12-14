module

public import CubeRead
public import CubePorts

/-! Complete the missing incidences using a matching. The old
factor is on the right, which amounts to a rowwise permutation. -/
@[expose] public section
namespace GrowingDegree.Cube
open Triple Triple.Aux

abbrev Vertex (l : ℕ) := Old l ⊕ Fresh (count l)
abbrev Index (l : ℕ) := Core l ⊕ Key (count l)

def vertex (l : ℕ) : Vertex l ≃ Fin (30*l+3) :=
  ((Equiv.sumCongr ((Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm)
    finProdFinEquiv).trans finSumFinEquiv).trans (finCongr (by unfold count; omega))
def index (l : ℕ) : Index l ≃ Fin (40*l+4) :=
  ((Equiv.sumCongr ((Equiv.optionCongr finProdFinEquiv).trans (finSuccEquiv _).symm)
    finProdFinEquiv).trans finSumFinEquiv).trans (finCongr (by unfold count; omega))

variable {l R : ℕ} (F : Sheets (Fin (count l)))

def gapAt (k : Key (count l)) := missing ((holes l).symm k.2)

def extra (k : Key (count l)) (a : Fin 3) : Vertex l :=
  if k.1 = 0 ∧ a = 2 then .inl (gapAt k).1 else .inr (real (slot F k a))

def wire : Index l → Fin 3 → Vertex l
  | .inl j => fun a => .inl (core j a)
  | .inr k => extra F k

def port : Index l → Fin 3 → Fin 4
  | .inl j => colour j
  | .inr k => fun a =>
    if k.1 = 0 then (if a = 2 then (gapAt k).2 else 3) else a.castSucc

theorem cover_old (v : Old l) (c : Fin 4) :
    ∃ j a, wire F j a = .inl v ∧ port j a = c := by
  rcases complete v c with ⟨j,a,h,g⟩|⟨t,h⟩
  · exact ⟨.inl j,a,congrArg Sum.inl h,g⟩
  exact ⟨.inr (0,holes l t),2,by simp [wire,extra,gapAt,h],by simp [port,gapAt,h]⟩

theorem cover_new (v : Fresh (count l)) (c : Fin 4) :
    ∃ j a, wire F j a = .inr v ∧ port j a = c := by
  obtain ⟨t,x⟩ := v
  cases c using Fin.lastCases with
  | last =>
    let k : Key (count l) := (0,(F 0 t.castSucc).symm x)
    refine ⟨.inr k,t.castSucc,?_,?_⟩
    · fin_cases t <;> simp [wire,extra,k,slot,real,col,Fin.castSucc]
    fin_cases t <;> rfl
  | cast a =>
    let k : Key (count l) := (t.succ,(F t.succ.castSucc a).symm x)
    refine ⟨.inr k,a,?_,?_⟩
    · fin_cases t <;> simp [wire,extra,k,slot,real,col]
    fin_cases t <;> rfl

variable {F}

theorem fresh_equal {k j : Key (count l)} {a b : Fin 3}
    (h : ¬ (k.1 = 0 ∧ a = 2)) (eq : extra F k a = extra F j b) :
    slot F k a = slot F j b := by
  rw [extra,ite_eq_right h,extra] at eq
  split at eq
  · contradiction
  next t =>
    have e := congrArg inc (Sum.inr.inj eq)
    rwa [inc_real (mt (only _ _).mp h),inc_real (mt (only _ _).mp t)] at e

theorem slots_inj (hl : 0 < l) (g : Sheets.Good F (Aux.bound R))
    (j : Index l) : Function.Injective (wire F j) := by
  cases j with
  | inl j => exact fun _ _ h => unique_slots hl j (Sum.inl.inj h)
  | inr k =>
    intro a b eq
    change extra F k a = extra F k b at eq
    by_cases h : k.1 = 0 ∧ a = 2
    · by_cases t : k.1 = 0 ∧ b = 2
      · exact h.2.trans t.2.symm
      rw [extra,ite_eq_left h,extra,ite_eq_right t] at eq
      contradiction
    exact distinct g _ _ (Prod.mk.inj (fresh_equal h eq)).2

end GrowingDegree.Cube
