module

public import LeakDefs
public import LeakWeilProjection

/-! # The field facts of §opposite in the shared model

The part `weil` proves the estimates on the cubic trace phase `y ↦ (-1)^{Tr(λ y⁷)}` with real
signs (`Leak.Weil.phase7`, `Leak.Weil.eta`). This file restates them for the bit-valued
`cubicTrace` of `LeakDefs`, which discharges the interface `TraceFacts`:

* `traceEta`: `η(g) ≤ 17/N'` (`Leak.Weil.eta_seven`), using `sign (a + b) = sign a · sign b`;
* `traceFourier`: `B_g ≤ 6/√N'` (`Leak.Weil.walsh_seven`, the Weil bound for `λX⁷ + aX`);
* `traceDual`: every binary linear form is `y ↦ Tr(λ y)` (`Leak.Weil.mask_eq_trace`);
* `seventhPower`: `y ↦ y⁷` is bijective when `3 ∤ n'` (`Leak.Weil.seven_bijective_iff`). -/
@[expose] public section
noncomputable section
namespace Leak.Bridge
open Finset Exposure
open scoped BigOperators Classical

/-- `η` of a bit-valued function is `η` of its real sign. -/
theorem eta_eq_weil {X : Type} [AddCommGroup X] [Module F X] [Fintype X] (g : X → F) :
    Leak.eta g = Leak.Weil.eta (fun x => sign (g x)) := by
  unfold Leak.eta Leak.Weil.eta
  simp only [sign_add]

/-- The cubic trace sign is the phase of part `weil`. -/
theorem sign_cubicTrace (E : Type) [Field E] [Fintype E] [Algebra F E] (lam : E) :
    (fun x => sign (cubicTrace E lam x)) = Leak.Weil.phase7 lam := rfl

/-- §opposite: `η(g) ≤ 17/N'` for `g = Tr(λ y⁷)`, `λ ≠ 0`. -/
theorem traceEta : TraceEta := by
  intro E _ _ _ lam hlam
  rw [eta_eq_weil, sign_cubicTrace]
  exact Leak.Weil.eta_seven hlam

/-- §opposite: every Walsh coefficient of `(-1)^{Tr(λ y⁷)}`, `λ ≠ 0`, is at most `6/√N'`. -/
theorem traceFourier : TraceFourier := by
  intro E _ _ _ lam hlam l
  exact Leak.Weil.walsh_seven hlam l

/-- Nondegeneracy of the trace pairing. -/
theorem traceDual : TraceDual := by
  intro E _ _ _ φ
  exact Leak.Weil.mask_eq_trace φ

/-- `y ↦ y⁷` permutes `F_{2^{n'}}` when `3 ∤ n'`. -/
theorem seventhPower : SeventhPower := by
  intro E _ _ _ h3
  have hK : Fintype.card E = 2 ^ Module.finrank F E := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
  exact (Leak.Weil.seven_bijective_iff hK).mpr h3

/-- All field facts used by Theorem 1 hold. -/
theorem traceFacts : TraceFacts := ⟨traceEta, traceFourier, traceDual, seventhPower⟩

end Leak.Bridge
