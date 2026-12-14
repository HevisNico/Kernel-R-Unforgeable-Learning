module

public import CubeMatching

/-! Restore the old factors after conditioning. The factors simply
permute the one-hot coordinates at the corresponding rows. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Triple
open scoped BigOperators Classical

variable {J K X Y : Type} {d : ℕ}

def hot (i : J × A) (y : J → A) := decide (y i.1 = i.2)

def Gap [DecidableEq J] [Fintype X] [Fintype J] (f : X → J → A) (d : ℕ) (δ : ℝ) :=
  ∀ T, Poly hot d T → |(𝔼 x, bit (T (f x))) - uniform T| ≤ δ

theorem avg [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    (𝔼 x, f (e x)) = 𝔼 y, f y := Fintype.expect_equiv e _ _ fun _ => rfl

theorem pair [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem forget [Fintype X] [Fintype Y] [Nonempty Y] {Z : Type} [Fintype Z]
    (e : Z ≃ X × Y) (f : X → ℝ) :
    (𝔼 z, f (e z).1) = 𝔼 x, f x := by
  rw [avg e (fun p => f p.1),pair]
  simp

theorem rename [DecidableEq J] [DecidableEq K] [Fintype J] [Fintype K] [Fintype X] [Fintype Y]
    {f : X → J → A} {δ : ℝ} (h : Gap f d δ)
    (e : Y ≃ X) (r : K ≃ J) {g : Y → K → A}
    (eq : ∀ y k, g y k = f (e y) (r k)) : Gap g d δ := by
  let a := Equiv.arrowCongr r.symm (Equiv.refl A)
  intro T ht
  have t := h (fun u => T (a u)) (ht.substitute a (fun i => Poly.coord (r i.1,i.2)))
  have u : g = fun y => a (f (e y)) := funext fun y => funext (eq y)
  unfold uniform at *
  rw [u,avg e (fun x => bit (T (a (f x)))),← avg a (fun x => bit (T x))]
  exact t

variable {q R : ℕ} {F : Sheets (Fin q)}
open Triple.Aux

theorem auxiliary (g : Sheets.Good F (Aux.bound R)) (hd : 2 ≤ d)
    (room : 59 * 4^TriSum.needed d ≤ 2^(R/2)) (r : Key q → A) :
    Gap (fun x k => raw F x k * r k) d (↑(3*q)*(1/2:ℝ)^d) := by
  let a : Seed (3*q) ≃ (Key q → A) := {
    toFun := fun s k => s (finProdFinEquiv k) * r k
    invFun := fun y j => y (finProdFinEquiv.symm j) * (r (finProdFinEquiv.symm j))⁻¹
    left_inv := by intro s; funext j; simp only [Equiv.apply_symm_apply,mul_inv_cancel_right]
    right_inv := by intro y; funext k; simp }
  intro T ht
  have lit (i : Key q × A) : Poly coord 1 (fun s => hot i (a s)) := by
    have e : (fun s => hot i (a s)) =
        coord (finProdFinEquiv i.1,i.2*(r i.1)⁻¹) := by
      funext s
      simp [hot,a,coord]
      constructor
      · intro h; rw [← h]; simp
      intro h; rw [h]; simp
    rw [e]
    exact .coord _
  have t := Mixed.bound (pattern g) (clean g) hd room (fun y => T (a y)) (ht.substitute a lit)
  have e (s : Seed (3*q)) : a (Mixed.eval (pattern g) s) =
      fun k => raw F ((Aux.split s).1) k * r k :=
    funext fun k => congrArg (· * r k) (observed g s k)
  unfold law at t; unfold uniform at *
  simp_rw [e] at t
  rw [forget Aux.split (fun x => bit (T (fun k => raw F x k * r k))),
    avg a (fun y => bit (T y))] at t
  exact t

end GrowingDegree.Cube
