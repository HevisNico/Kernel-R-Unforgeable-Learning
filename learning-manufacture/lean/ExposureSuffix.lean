module

public import ExposureRare

/-! A fresh-address suffix is a permutation into a transcript and a
residual word. Each reply selects its own next permutation. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {m d : ℕ}

abbrev Layout (m d : ℕ) := Word (m+d) ≃ Word d × Word m

def splitBit {n : ℕ} (i : Fin (n+1)) : Word (n+1) ≃ Bool × Word n :=
  (Equiv.arrowCongr (Equiv.swap i 0) (Equiv.refl Bool)).trans
    (Fin.consEquiv (n := n) (fun _ => Bool)).symm

def route {X Y Z : Type} (e : Bool → X ≃ Y × Z) :
    Bool × X ≃ (Bool × Y) × Z where
  toFun p := ((p.1,(e p.1 p.2).1),(e p.1 p.2).2)
  invFun p := (p.1.1,(e p.1.1).symm (p.1.2,p.2))
  left_inv p := by simp
  right_inv p := by simp

def layoutFork (i : Fin (m+d+1)) (e : Layout m d × Layout m d) : Layout m (d+1) :=
  ((splitBit i).trans (route (fun b => if b then e.1 else e.2))).trans
    (Equiv.prodCongr (Fin.consEquiv (n := d) (fun _ => Bool)) (Equiv.refl _))

def layouts (m : ℕ) : (d : ℕ) → Finset (Layout m d)
  | 0 => {⟨fun x => (fun _ => false,x),Prod.snd,fun _ => rfl,fun x => by
      exact Prod.ext (Subsingleton.elim _ _) rfl⟩}
  | d+1 => (univ ×ˢ (layouts m d ×ˢ layouts m d)).image fun p => layoutFork p.1 p.2

theorem layout_count (m d : ℕ) :
    (layouts m d).card * (m+d+2) ≤ (m+2)^(2^d) := by
  induction d with
  | zero => simp [layouts]
  | succ d ih =>
    rw [layouts,pow_succ 2 d,pow_mul]
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [mul_pow,sq,mul_comm (m+d+1),mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)

end Exposure
