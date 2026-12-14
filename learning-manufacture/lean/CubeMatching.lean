module

public import CubeCover
public import CubeProjection

/-! The matching consumes exactly one incidence of each new variable. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Aux
open Words Sheets
open scoped BigOperators Classical
variable {q R d : ℕ} {F : Sheets (Fin q)}

theorem only (i a : Fin 3) : col i a = 2 ↔ i = 0 ∧ a = 2 := by
  unfold col; split_ifs <;> simp_all

theorem separate {k l : Key q} (hk : k.1 = 0) (hl : l.1 = 0)
    {a b : Fin 3} (e : slot F k a = slot F l b) : k = l := by
  simp [slot,col,hk,hl] at e
  obtain ⟨rfl,h⟩ := e
  exact Prod.ext (hk.trans hl.symm) ((F _ _).injective h)

def pattern (g : Good F (bound R)) : Mixed.Pattern (host g) where
  bin k := (finProdFinEquiv.symm k).1 = 0
  separate := by
    intro k l hk hl a b h
    exact finProdFinEquiv.symm.injective (separate (F := F) hk hl (a := a) (b := b)
      (finProdFinEquiv.injective h))
  leaf := by
    intro k hk l b h
    have e : slot F (finProdFinEquiv.symm k) 2 = slot F (finProdFinEquiv.symm l) b :=
      finProdFinEquiv.injective h
    have he := (Prod.mk.inj e).1
    have hl := ((only _ _).mp (he.symm.trans ((only _ _).mpr ⟨hk,rfl⟩))).1
    exact finProdFinEquiv.symm.injective (separate hk hl e)

def real (k : Key q) : Fresh q := (if k.1 = 0 then 0 else 1,k.2)
def inc (u : Fresh q) : Key q := (u.1.castSucc,u.2)

theorem real_inc (u : Fresh q) : real (inc u) = u := by
  obtain ⟨i,x⟩ := u
  fin_cases i <;> rfl

theorem inc_real {k : Key q} (h : k.1 ≠ 2) : inc (real k) = k := by
  obtain ⟨i,x⟩ := k
  change i ≠ 2 at h
  fin_cases i <;> first | rfl | contradiction

def raw (F : Sheets (Fin q)) (x : Fresh q → A) (k : Key q) :=
  let v := fun a => x (real (slot F k a))
  if k.1 = 0 then v 0 * v 1 else v 0 * v 1 * v 2

def restrict (s : Seed (3*q)) (u : Fresh q) := s (finProdFinEquiv (inc u))

theorem observed (g : Good F (bound R)) (s : Seed (3*q)) (k : Key q) :
    Mixed.eval (pattern g) s (finProdFinEquiv k) = raw F (restrict s) k := by
  have eq (a : Fin 3) (ha : ¬ (k.1 = 0 ∧ a = 2)) :
      restrict s (real (slot F k a)) = s (finProdFinEquiv (slot F k a)) := by
    rw [restrict,inc_real (mt (only _ _).mp ha)]
  by_cases e : k.1 = 0
  · simp only [Mixed.eval,Mixed.offset,pattern,host,Function.Embedding.coeFn_mk,
      Equiv.symm_apply_apply,raw,e,ite_eq_left,eq 0 (by simp),eq 1 (by simp)]
  simp only [Mixed.eval,Mixed.offset,pattern,host,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,raw,ite_eq_right e,eq 0 (by simp),eq 1 (by simp),
    eq 2 (by simp [e]),mul_assoc]

def split : Seed (3*q) ≃ (Fresh q → A) × Seed q where
  toFun s := (restrict s,fun i => s (finProdFinEquiv (2,i)))
  invFun x j :=
    let k := finProdFinEquiv.symm j
    if k.1 = 2 then x.2 k.2 else x.1 (real k)
  left_inv := by
    intro s
    funext j
    obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    fin_cases a <;> rfl
  right_inv := by
    intro x
    apply Prod.ext
    · funext u
      simp only [restrict,Equiv.symm_apply_apply,real_inc]
      obtain ⟨a,i⟩ := u
      fin_cases a <;> rfl
    funext i
    simp

end GrowingDegree.Triple.Aux
