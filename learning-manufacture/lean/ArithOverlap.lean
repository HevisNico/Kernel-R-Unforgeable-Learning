module

public import ArithCylinders
public import ArithLeaves

/-! The weighted simultaneous estimate with pointwise overlap costs.
Each family may choose its own binary basis and its own free coordinates. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {C V A S : Type} [Fintype C] [DecidableEq C] [AddCommGroup V] [Fintype A]
  [Fintype S] [DecidableEq S] {π₀ : ℝ}

def Cylinders.pair (D : Cylinders C V A π₀) : RandomPair V A (C → F) π₀ where
  u := D.u
  inj := D.inj
  value x := D.total x / D.overlap^2
  test σ b x a := signedSum (D.piece b x a) σ
  unit σ b x a := (signed_unit (D.piece_unit b x a) σ).trans_eq (div_self D.pos.ne')
  mean x := by
    simp_rw [Fintype.prod_bool,D.piece_mean,mul_mul_mul_comm π₀ _ π₀ _,← mul_expect,diagonal]
    rw [D.part_mass,sq π₀]
  stable x z := by
    simp only [Fintype.prod_bool,Fintype.sum_bool,diagonal]
    exact sum_congr rfl fun i _ => D.common _ _ _ i

variable [Fintype V] [Nonempty A]

theorem overlapping (D : S → Cylinders C V A π₀) (f : V → ℝ) :
    ((π₀^2)^Fintype.card S * (𝔼 x, f x * ∏ i, (D i).total x) /
      (∏ i, (D i).overlap^2))^(2^(Fintype.card S*2)) ≤
      𝔼 z, 𝔼 w, cube f (dirs (fun j : S × Bool => (D j.1).u) z w) := by
  have hh := random_simultaneous (fun i => (D i).pair) f
  simp only [Cylinders.pair,prod_div_distrib,← mul_div_assoc,← expect_div] at hh
  exact hh

open ProbeBounds

def weighted {I : Type} [Fintype I] [DecidableEq I] [Module F V] {m b : ℕ}
    (B : (I → F) ≃ₗ[F] V) (freeSet : C → Finset I) (hf : ∀ i, (freeSet i).card = m)
    (member : C → (I → F) → Prop)
    (hs : ∀ i x y, (∀ j ∉ freeSet i, x j = y j) → (member i x ↔ member i y))
    (weight : C → ℝ) (hw : ∀ i, |weight i| ≤ 1) (a : ℝ) (ha : 0 < a)
    (hc : ∀ x, (∑ i, ind (member i x)) ≤ a) :
    Cylinders C V (Panel I b) (ratio (Fintype.card I) m b) where
  u d := B (incidence d)
  inj := B.injective.comp incidence_injective
  member i x := member i (B.symm x)
  allowed i := avoids (freeSet i)
  freq i := by
    simp only [Exposure.prob,Exposure.ind,real_gate,avoid_prob,ratio,hf,mul_one]
  free i d x h := by
    apply hs
    intro j hj
    simp [incidence,show j ∉ d.val from fun he => hj (h he)]
  weight := weight
  unit := hw
  overlap := a
  pos := ha
  cap x := hc _

end Arithmetic
