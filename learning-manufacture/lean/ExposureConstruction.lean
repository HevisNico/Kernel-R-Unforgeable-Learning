module

public import ExposurePolynomial
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Realize the two auxiliary fields for any admissible dimensions, then
discharge the dimension constraints at the logarithmic stopping scale. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Module
variable {K k n d s r : ℕ}

theorem exact_distribution (hd : 0 < d) (hs : 0 < s) (hα : n ≤ 2^d)
    (dim : K*d ≤ s) (room : s*(2^K+1) ≤ n) (hr : r ≤ s) :
    ∃ (Z : (Fin n → F) →ₗ[F] GaloisField 2 s)
      (A : (Fin n → F) →ₗ[F] (Fin (2^K) → GaloisField 2 s))
      (P : GaloisField 2 s →ₗ[F] (Fin r → F)), Function.Surjective P ∧
        TableLaw (fun x => (coords (Fin r)).symm (output Z A P (coords (Fin n) x))) K 0 := by
  let : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  let : Fintype (GaloisField 2 s) := Fintype.ofFinite _
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := GaloisField 2 d) (by
      rwa [Fintype.card_fin,← Nat.card_eq_fintype_card,GaloisField.card _ _ hd.ne'])
  exact polynomial_law α (by rwa [GaloisField.finrank _ hd.ne',GaloisField.finrank _ hs.ne'])
    (by rwa [GaloisField.finrank _ hs.ne',Fintype.card_fin])
    (by rwa [GaloisField.finrank _ hs.ne'])

theorem room_at_scale (hk : 10 ≤ K) : K*(2*K+2)*(2^K+1) ≤ 2^(2*K) := by
  have he : K*(2*K+2)*2 ≤ 2^K := by
    induction K, hk using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; nlinarith
  calc
    _ ≤ K*(2*K+2)*(2*2^K) := Nat.mul_le_mul_left _ (by
      have : 0 < (2:ℕ)^K := by positivity
      omega)
    _ ≤ _ := by
      rw [← mul_assoc,show (2:ℕ)^(2*K) = 2^K * 2^K by rw [two_mul,pow_add]]
      exact Nat.mul_le_mul_right _ he

/-- A single deterministic table function works against both orders of observation. -/
theorem logarithmic_faces (hn : 0 < n) (hk : 10 ≤ Nat.log 2 n / 2)
    (hr : r ≤ Nat.log 2 n / 2) :
    ∃ f : Word n → Word r, TableLaw f (Nat.log 2 n / 2) 0 := by
  let m := Nat.log 2 n / 2
  have hm : 10 ≤ m := hk
  have h₁ : n ≤ 2^(2*m+2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  have h₂ : 2^(2*m) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by unfold m; omega : 2*m ≤ Nat.log 2 n)).trans
      (Nat.pow_log_le_self _ hn.ne')
  have ho : r ≤ m*(2*m+2) := hr.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨Z,A,P,_,hP⟩ := exact_distribution (by omega : 0 < 2*m+2) (by positivity)
    h₁ le_rfl ((room_at_scale hm).trans h₂) ho
  exact ⟨_,hP⟩

end Exposure
