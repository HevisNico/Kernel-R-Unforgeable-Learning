module

public import ArithWitnesses

/-! Every accepting pair of overlapping families is charged to a single
record. The conservative overlap cap counts all blocks on each side. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I : Type} [Fintype I] [DecidableEq I] {r B m a b : ℕ} {f : (I → F) → ℝ}

def CubePrice (m b : ℕ) (f : (I → F) → ℝ) :=
  (𝔼 z : Four → Panel I b, 𝔼 w, cube f (dirs (fun _ => incidence) z w)) ≤
    (ratio (Fintype.card I) m b ^ 4 * (1/2^b))^16

namespace BlockPaths

theorem mass (D : BlockPaths I r B a) (c : Fin r → Bool) (ha : 1 ≤ a)
    (hf : ∀ x, D.accepts x → f x = 1) (hb : b ≤ m) (hm : m ≤ Fintype.card I)
    (h : CubePrice m b f) :
    Exposure.prob (D.recorded c m) ≤ ((a:ℝ)^r)^4 * (1/2^b) := by
  have hn : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.choose_pos (hb.trans hm))
  have hp : 0 < ratio (Fintype.card I) m b :=
    div_pos (by exact_mod_cast Nat.choose_pos hb)
      (by exact_mod_cast Nat.choose_pos (hb.trans hm))
  let C := fun i : Bool => weighted (b := b) (LinearEquiv.refl F _) (freeSet c i m)
    (free_count c i hm) (D.side c i m) (D.side_local c i) (fun _ => 1)
    (fun _ => by norm_num) ((a:ℝ)^r) (by positivity) (D.side_cap c i ha m)
  have he (i x) : (C i).total x = D.count c m i x := by
    simp [C,weighted,Cylinders.total,count]
  have hh := (overlapping C f).trans h
  simp only [he,Fintype.card_bool,
    show ∀ i, (C i).overlap = (a:ℝ)^r from fun _ => rfl,prod_const,card_univ] at hh
  rw [← pow_mul,← pow_mul] at hh
  unfold Exposure.prob
  refine (expect_le_expect (fun x _ => D.dominates c hf x)).trans ?_
  rw [mul_comm _ (1/(2:ℝ)^b),← div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity)
  rw [← mul_div_assoc]
  exact hh

end BlockPaths

end Arithmetic
