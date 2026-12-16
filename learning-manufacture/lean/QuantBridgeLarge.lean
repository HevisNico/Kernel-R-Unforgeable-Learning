module

public import QuantLarge
public import QuantSampler

/-! # The large-field interface of Theorem `sampler` is a theorem

Section "A list for all sufficiently large fields" (label `large`) of the note *Quantified
derandomization for polynomials and depth-three circuits*. The assembly of Theorem `sampler` in
`QuantSampler` takes the large-field case through the named interface `LargeFieldSampler`. Here
it is discharged by the large-field theorem `Quant.Large.sampler_large`: the threshold is
`T = 2D/η` (`Quant.Large.threshold`) and the list is `Quant.Large.largeList`. -/

@[expose] public section

namespace Quant

universe u

/-- **The interface `LargeFieldSampler` holds** (Theorem `sampler` for all fields with
`q ≥ 2D/η`, Section `large` of the note). -/
theorem largeFieldSampler : LargeFieldSampler.{u} := by
  intro C a ε hC hε0 hε1
  obtain ⟨K, hK⟩ := Quant.Large.sampler_large C a ε hC hε0 hε1
  exact ⟨Quant.Large.threshold C a ε, K, fun n F _ _ _ hq =>
    ⟨Quant.Large.largeList C a ε n F, hK n F hq⟩⟩

end Quant
