module

public import ArithLower

/-! Two trees per epoch give four directions per epoch. This criterion
allows all trees to use different binary coordinate systems. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
namespace Epochs
variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Fintype V]
  {e b m : ℕ} {f : V → ℝ}

abbrev Axes (e : ℕ) := (Fin e × Bool) × Bool

def SmallCubes (I : Type) [Fintype I] [DecidableEq I] (e m b : ℕ) (f : V → ℝ) :=
  ∀ u : Axes e → Panel I b → V, (∀ i, Function.Injective (u i)) →
    (𝔼 z, 𝔼 w, cube f (dirs u z w)) ≤
      (ratio (Fintype.card I) m b ^ (4*e) * (1/2^b))^(2^(4*e))

theorem pairs (he : 0 < e) (hb : b ≤ m) (hm : m ≤ Fintype.card I)
    (hard : SmallCubes I e m b f)
    (D : Fin e × Bool → Pairing V (Panel I b) (ratio (Fintype.card I) m b)) :
    |𝔼 x, f x * ∏ j, (D j).value x| ≤ 1/2^b := by
  have hc : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have : Nonempty (Panel I b) :=
    Fintype.card_pos_iff.mp (hc.symm ▸ Nat.choose_pos (hb.trans hm))
  have hp : 0 < ratio (Fintype.card I) m b :=
    div_pos (by exact_mod_cast Nat.choose_pos hb)
      (by exact_mod_cast Nat.choose_pos (hb.trans hm))
  have hh := (simultaneous D f).trans (hard (slots D) (fun i => (D i.1).inj))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,← pow_mul,
    show 2*(e*2) = 4*e by omega,show e*2*2 = 4*e by omega] at hh
  have hEven : Even (2^(4*e) : ℕ) := by
    rw [show 4*e = 4*e-1+1 by omega,pow_succ']
    exact even_two_mul _
  apply le_of_mul_le_mul_left _ (pow_pos hp (4*e))
  apply le_of_pow_le_pow_left₀ (Nat.two_pow_pos (4*e)).ne' (by positivity)
  rw [mul_pow,hEven.pow_abs,← mul_pow]
  exact hh

end Epochs

end Arithmetic
