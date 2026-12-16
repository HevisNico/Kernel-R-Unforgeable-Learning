module

public import ArithWeilAverage
public import ArithWeilArtinSum

/-! Translations by z raised to p minus z preserve the trace phase. The shifted quadratic estimates then give a uniform bound. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [Nonempty J]

theorem trace_power {L : Type} [Field L] [Fintype L] [Algebra (ZMod p) L] (z : L) :
    Algebra.trace (ZMod p) L (z^p) = Algebra.trace (ZMod p) L z := by
  have he := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) z
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card] at he
  exact he

theorem mixed_uniform (ho : p ≠ 2) {v : J → ZMod p}
    (hv : Function.Injective v) (ψ : AddChar (ZMod p) ℂ) :
    Uniform (mixedWeight v ψ) (68*((↑(Fintype.card J*p):ℝ)+1)) := by
  intro L _ _ _ _ _
  let : CharP L p := (Algebra.charP_iff (ZMod p) L p).mp inferInstance
  have hr : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; exact ho
  simp only [mixed_orbit hr]
  apply average (fun x => ψ (Algebra.trace (ZMod p) L x))
    (fun x => (quadraticChar L (∏ j, (x-algebraMap (ZMod p) L (v j))) : ℂ))
    (fun z => z^p-z) _ (fun x => ψ.norm_apply _)
  · intro x z
    rw [map_add,map_sub,trace_power,sub_self,zero_add]
  intro x
  let d := fun j => x-algebraMap (ZMod p) L (v j)
  have hd : Function.Injective d := fun _ _ h =>
    hv ((algebraMap (ZMod p) L).injective (sub_right_inj.mp h))
  simpa only [d,← add_sub_assoc] using artin_sum ho hd

end Arithmetic.Weil
