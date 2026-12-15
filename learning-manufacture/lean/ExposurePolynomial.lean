module

public import ExposureUniform

/-! The polynomial construction gives the exact law, including changes to
coefficient bits along the face. The same maps work for every direction. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Module
variable {E D I Y : Type} [Field E] [Fintype E] [Algebra F E]
  [Field D] [Fintype D] [Algebra F D] [Fintype I] [DecidableEq I]
  {K r : ℕ}

theorem exact_table {Y : Type} [Fintype Y] [AddCommGroup Y] [Module F Y]
    (Z : (I → F) →ₗ[F] E) (A : (I → F) →ₗ[F] (Fin (2^K) → E))
    (P : E →ₗ[F] Y) (hp : Function.Surjective P)
    (j : (Fin (2^K) → E) →ₗ[F] (I → F))
    (hj : ∀ u, A (j u) = u) (hz : ∀ u, Z (j u) = 0)
    (hw : ∀ s : Finset I, s.card = K → Function.Injective (fun z => Z (vector s z)))
    (s : Finset I) (hs : s.card = K) (p : (Bits ↥s → Y) → ℝ) :
    (𝔼 x, p (table (fun x => output Z A P (coords I x)) s x)) = 𝔼 y, p y := by
  let e := fun c => (coords I).trans ((Equiv.addRight (j c)).trans (coords I).symm)
  refine uniform_action _ e p ?_
  intro x
  obtain ⟨g,hg,he⟩ := output_action Z A P hp j hj hz (vector s) (hw s hs)
    (by simp [Bits,hs]) (coords I x)
  refine ⟨g,hg,fun a b => ?_⟩
  funext z
  simpa only [Pi.add_apply,table,coords_shift,e,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.coe_addRight] using congrFun (he a b) z

theorem polynomial_law (α : I ↪ D) (dim : K * finrank F D ≤ finrank F E)
    (room : finrank F E * (2^K + 1) ≤ Fintype.card I) (out : r ≤ finrank F E) :
    ∃ (Z : (I → F) →ₗ[F] E) (A : (I → F) →ₗ[F] (Fin (2^K) → E))
      (P : E →ₗ[F] (Fin r → F)), Function.Surjective P ∧
      TableLaw (fun x => (coords (Fin r)).symm (output Z A P (coords I x))) K 0 := by
  obtain ⟨L,hL⟩ := embed (V := Fin K → D) (W := E) (by
    rw [finrank_pi_fintype]
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using dim)
  let Z := L.comp (address α K)
  obtain ⟨A,j,hj,hz⟩ := complement (U := Fin (2^K) → E) Z (by
    rw [finrank_pi_fintype,finrank_pi,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rwa [mul_add,mul_one,mul_comm (finrank F E),add_comm] at room)
  obtain ⟨P,hP⟩ := projection (V := E) (W := Fin r → F)
    (by rwa [finrank_pi,Fintype.card_fin])
  have hw (s : Finset I) (hs : s.card = K) :
      Function.Injective (fun z => Z (vector s z)) := hL.comp (separate α.injective hs)
  refine ⟨Z,A,P,hP,fun s hs p => ?_⟩
  let w := Equiv.arrowCongr (Equiv.refl (Bits ↥s)) (coords (Fin r)).symm
  have he := exact_table Z A P hP j hj hz hw s hs (fun y => ind (p (w y)))
  rw [add_zero]
  exact he.le.trans (Fintype.expect_equiv w (fun y => ind (p (w y))) (fun y => ind (p y))
    (fun _ => rfl)).le

end Exposure
