module

public import TripleLengths

/-! A cover with one matching layer and two layers of ternary rows.
A private leaf pads each matching edge to arity three. -/
@[expose] public section
namespace GrowingDegree.Triple.Aux
open Cover Sheets

variable {q R : ℕ}

def bound (R : ℕ) := 2*Chart.radius (2*(R+1)+1+1)

def system (q : ℕ) : Sheets (Fin q) := fun i a =>
  ((Family.index q).symm.trans (Family.system q i a)).trans (Family.index q)

theorem good (room : 25*(2*(R+1)+1+1) < Family.scale q) : Good (system q) (bound R) := by
  have g : bound R < 2*(2:ℤ)^Family.scale q := by
    rw [bound,Chart.radius,← pow_mul]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide) room) (by decide)
  have old : Good (Family.system q) (bound R) :=
    ((Digits.good (.inl rfl) g).copies _).join ((Digits.good (.inr rfl) g).copies _)
  intro x
  obtain ⟨M,r,c,p,u,t⟩ := old ((Family.index q).symm x)
  refine ⟨M,r ∘ (Family.index q).symm,c ∘ (Family.index q).symm,p,u,?_⟩
  intro i a y
  simpa only [Function.comp_apply,system,Equiv.trans_apply,Equiv.symm_apply_apply]
    using t i a ((Family.index q).symm y)

abbrev Key (q : ℕ) := Fin 3 × Fin q
abbrev Fresh (q : ℕ) := Fin 2 × Fin q
def col (i a : Fin 3) : Fin 3 := if i = 0 then a else if i = 1 then 0 else 1

variable {F : Sheets (Fin q)}
def slot (F : Sheets (Fin q)) (k : Key q) (a : Fin 3) : Key q :=
  (col k.1 a,F k.1.castSucc a k.2)

theorem distinct (g : Good F (bound R)) (i : Fin 4) (x : Fin q) {a b : Fin 3}
    (h : F i a x = F i b x) : a = b := by
  obtain ⟨M,r,c,p,u,t⟩ := g x
  have v (l) := (t i l x).trans (u.apply (tag i l))
  have small : Small (Chart.radius (2*(R+1)+1)) start := by
    have e : (1:ℤ) ≤ Chart.radius (2*(R+1)+1) := one_le_pow₀ (by norm_num)
    simp [Cover.Small,start,e,le_trans (by decide : (0:ℤ) ≤ 1) e]
  have z := v a
  rw [h] at z
  have eq := (z.symm.trans (v b)).eq (Chart.grow _ small) (Chart.grow _ small) p
  have ca := enter (tag i a) start (.inl rfl)
  rw [eq] at ca
  exact (tag_inj (Cover.unique ca (enter _ _ (.inl rfl)))).2

def host (g : Good F (bound R)) : Host (3*q) (3*q) := fun k =>
  ⟨fun a => finProdFinEquiv (slot F (finProdFinEquiv.symm k) a),
    fun _ _ h => distinct g _ _ (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

def paint (g : Good F (bound R)) : Painting (host g) where
  label k a := tag (finProdFinEquiv.symm k).1.castSucc a
  atRow := fun _ _ _ h => (tag_inj h).2
  atVertex := by
    intro k l a b h t
    obtain ⟨eq,rfl⟩ := tag_inj t
    have d := (Prod.mk.inj (finProdFinEquiv.injective h)).2
    change F (finProdFinEquiv.symm k).1.castSucc a (finProdFinEquiv.symm k).2 = F (finProdFinEquiv.symm l).1.castSucc a (finProdFinEquiv.symm l).2 at d
    rw [eq] at d
    exact finProdFinEquiv.symm.injective
      (Prod.ext (Fin.castSucc_injective _ eq) ((F _ _).injective d))

theorem clean (g : Good F (bound R)) (j : Fin (3*q)) : Clean (host g) j R := by
  obtain ⟨M,r,c,p,u,t⟩ := g (finProdFinEquiv.symm j).2
  let z : Node (3*q) (3*q) → Point := Sum.elim (fun k => r (finProdFinEquiv.symm k).2)
    (fun v => c (finProdFinEquiv.symm v).2)
  have st (k a) : Same M (z (.inr (host g k a)))
      (move ((paint g).label k a) (z (.inl k))) := by
    change Same M (c (finProdFinEquiv.symm (finProdFinEquiv (slot F
      (finProdFinEquiv.symm k) a))).2) _
    rw [Equiv.symm_apply_apply]
    exact t _ _ _
  exact (paint g).clean (j := j) ⟨M,z,u,st⟩ p

end GrowingDegree.Triple.Aux
