module

public import QuantBallCritical
public import QuantBridgeLarge

/-! # Theorem `robust` discharges the interface of Corollary `labels`

Section "Selection at the critical degree" (label `critical`) of the note *Quantified
derandomization for polynomials and depth-three circuits*. The ball part proves Corollary
`labels` (`Quant.Ball.labels`) for an arbitrary list, assuming the conclusion of Theorem `robust`
for it through the named interface `Quant.Ball.RobustSampling`. Here that interface is derived
from Theorem `robust` (`Quant.Small.robust`) of the bounded-field part.

Encodings: the ball part reads a list `S : List X` with frequencies `listFrac`, and the
projected labels `π ∘ F` as bits of `ZMod 2`; the sampler part reads a family
`S : Fin N → Fin n → F` with `prob`, and functions with values in the field `F`. The bits are
embedded by `bitF : ZMod 2 → F` (`0 ↦ 0`, `1 ↦ 1`, the inclusion `{0,1} ⊆ F_q` of the note), and
a family is read as the list `List.ofFn S` (same entries, same multiplicities). For a bit `b`,
the function `g = bitF ∘ G - (1 - bitF b)` of the note has support `{G = b}`. -/

@[expose] public section

noncomputable section

namespace Quant

open Finset

namespace Assembly

/-- The bits `0, 1` of `F_2` as the elements `0, 1` of a field (the inclusion
`{0,1} ⊆ F_q` of Section `critical`). -/
def bitF {F : Type*} [Field F] (b : ZMod 2) : F := if b = 0 then 0 else 1

@[simp] theorem bitF_zero {F : Type*} [Field F] : bitF (0 : ZMod 2) = (0 : F) := rfl

@[simp] theorem bitF_one {F : Type*} [Field F] : bitF (1 : ZMod 2) = (1 : F) := by
  simp [bitF]

/-- The support of `g = bitF ∘ G - (1 - bitF b)` is `{G = b}`. -/
theorem bitF_sub_ne_zero_iff {F : Type*} [Field F] (c b : ZMod 2) :
    bitF c - (1 - bitF b) ≠ (0 : F) ↔ c = b := by
  rcases Ball.zmod2_cases c with rfl | rfl <;> rcases Ball.zmod2_cases b with rfl | rfl <;>
    simp

/-- The list `List.ofFn S` has the same frequencies as the uniform index of `S`. -/
theorem listFrac_ofFn {α : Type*} {N : ℕ} (S : Fin N → α) (p : α → Prop) [DecidablePred p] :
    Ball.listFrac (List.ofFn S) p = Small.prob S {x | p x} := by
  classical
  rw [Ball.listFrac, ← List.countP_eq_length_filter, Quant.Large.countP_ofFn, List.length_ofFn,
    Small.prob_eq_card, Fintype.card_fin]
  congr 3

end Assembly

open Assembly

/-- **Theorem `robust` gives the interface `RobustSampling` of Corollary `labels`.** Let `S`
have the sampling property of Theorem `sampler` with `C = 1` and allowance `a + k`. If
`bitF ∘ G` agrees off `B` with a polynomial of degree at most `(q-1)d + a`, then the list
`List.ofFn S` satisfies `RobustSampling` for `G` with `δ = q^{-d}`, `ρ = ρ_k(B)` and the same
`ε`. -/
theorem robustSampling_of_samplerProp {F : Type*} [Field F] [Fintype F] {n N : ℕ} (hN : 0 < N)
    {S : Fin N → Fin n → F} {a k : ℕ} {ε : ℝ} (hS : Small.SamplerProp 1 (a + k) ε S) {d : ℕ}
    {G : (Fin n → F) → ZMod 2} {B : Set (Fin n → F)} {P : (Fin n → F) → F}
    (hP : Small.IsPolyFn ((Fintype.card F - 1) * d + a) P)
    (hGP : ∀ x, x ∉ B → bitF (G x) = P x) :
    Ball.RobustSampling (List.ofFn S) G ((Fintype.card F : ℝ) ^ d)⁻¹ (Small.rhok k B) ε := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  intro b hb
  set g : (Fin n → F) → F := fun x => bitF (G x) - (1 - bitF b) with hgdef
  have hsupp : {x | g x ≠ 0} = {x | G x = b} := by
    ext x
    simp only [Set.mem_ofPred_eq, hgdef]
    exact bitF_sub_ne_zero_iff (G x) b
  have hcardX : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  have hU : Small.probU {x | g x ≠ 0} =
      ((univ.filter fun x => G x = b).card : ℝ) / Fintype.card (Fin n → F) := by
    rw [hsupp, Small.probU, Small.prob_eq_card, Fintype.card_fun, Fintype.card_fin]
    congr 2
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have hg : Small.probU {x | g x ≠ 0} ≤ 1 / (Fintype.card F : ℝ) ^ d := by
    rw [hU, hcardX, div_le_iff₀ hq]
    rw [hcardX] at hb
    calc ((univ.filter fun x => G x = b).card : ℝ) ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ *
          (Fintype.card F : ℝ) ^ n := hb
      _ = 1 / (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ n := by rw [one_div]
  have hP' : Small.IsPolyFn ((Fintype.card F - 1) * d + a) (fun x => P x - (1 - bitF b)) :=
    hP.sub (Small.IsPolyFn.const _)
  have hgP : ∀ x, x ∉ B → g x = P x - (1 - bitF b) := by
    intro x hx
    simp only [hgdef, hGP x hx]
  have key := Small.robust (le_refl (1 : ℝ)) hS hg hP' hgP
  rw [hsupp] at key
  rw [listFrac_ofFn]
  have hU' : Small.probU {x | G x = b} =
      ((univ.filter fun x => G x = b).card : ℝ) / Fintype.card (Fin n → F) := by
    rw [← hsupp, hU]
  rw [← hU']
  exact key

end Quant
