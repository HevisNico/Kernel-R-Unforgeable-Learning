module

public import CubeHost

/-! Transport between the numbered seed and its independent blocks. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Triple Triple.Aux

abbrev Coins (l : ℕ) := Input l × (Fresh (count l) → A)
variable {l R : ℕ} {F : Sheets (Fin (count l))}

def designated (l : ℕ) := vertex l (.inl none)

def coins (l : ℕ) : (A × Coins l) ≃ Seed (30*l+3) :=
  (((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (old l) (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowCongr (vertex l) (Equiv.refl A))

def assignment (z : A) (s : Coins l) : Vertex l → A :=
  Sum.elim (old l (z,s.1)) s.2

theorem read (z : A) (s : Coins l) (v : Vertex l) :
    coins l (z,s) (vertex l v) = assignment z s v := by
  change assignment z s ((vertex l).symm (vertex l v)) = _
  rw [Equiv.symm_apply_apply]

def fixing (l : ℕ) (p : Option A) : Pin (30*l+3) := p.map (fun g => (designated l,g))

theorem pin_read (p : Option A) (z : A) (s : Coins l) (v : Vertex l) :
    applyPin (fixing l p) (coins l (z,s)) (vertex l v) = assignment (p.getD z) s v := by
  cases p with
  | none => exact read z s v
  | some a =>
    change Function.update (coins l (z,s)) (vertex l (.inl none)) a (vertex l v) =
      assignment a s v
    rcases v with (_|⟨i,t⟩)|v
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne ((vertex l).injective.ne (by simp)),read]; rfl
    rw [Function.update_of_ne ((vertex l).injective.ne (by simp)),read]; rfl

def factorAt (z : A) (x : Input l) (k : Key (count l)) : A :=
  if k.1 = 0 then old l (z,x) (gapAt k).1 else 1

theorem extra_read (z : A) (s : Coins l) (k : Key (count l)) :
    product (assignment z s) (extra F k) = raw F s.2 k * factorAt z s.1 k := by
  by_cases e : k.1 = 0 <;> simp [product,extra,assignment,raw,factorAt,e]

def joint (F : Sheets (Fin (count l))) (z : A) (s : Coins l) : Index l → A :=
  Sum.elim (original z s.1) (fun k => raw F s.2 k * factorAt z s.1 k)

theorem read_host (hl : 0 < l) (g : Sheets.Good F (Aux.bound R))
    (p : Option A) (z : A) (s : Coins l) (j : Index l) :
    generator (Cube.host hl g) (fixing l p) (coins l (z,s)) (index l j) =
      joint F (p.getD z) s j := by
  simp only [generator,eval,Cube.host,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,pin_read]
  cases j with
  | inl i => exact core_read _ _ i
  | inr k => exact extra_read _ _ k

end GrowingDegree.Cube
