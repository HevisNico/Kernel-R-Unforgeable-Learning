module

public import IrrevObserverRecords
public import Mathlib.Data.Finset.Sum

/-! # Independent blocks of noise and reset sites

Helpers for plugging the concrete noise of rules (9) into the observer part
(`papers/local-arrow-of-time/arrow.tex`, "Converting spatial dependence into a time arrow").
There `Z` consists of three independent draws from a noise law `q` on `m` sites, and the sites
outside the three groups are reset to fair bits.

* `blockLaw q` : on `Cfg (ι × W)`, independent blocks `z (i, ·)` with laws `q i`.
  `kWiseUniform_blockLaw` : independent `k`-wise uniform blocks form a `k`-wise uniform law
  (a set of at most `k` sites meets each block in at most `k` sites).
* `sumLaw q₁ q₂` : on `Cfg (V₁ ⊕ V₂)`, independent laws on the two parts.
  `kWiseUniform_sumLaw` : the same for two parts.
* Reset sites. `addKernel_reset` : the rule `Y = σ X + Z` on `V ⊕ R` with `σ` acting as
  `sitePerm τ` on `V` and as the identity on `R`, and noise `q ⊗ uniform`, is the rule on `V`
  times fresh fair bits on `R` (whatever the old values on `R`). `reset_kWiseFresh` : it is
  `k`-wise fresh, and so is its reversal, when `q` is `k`-wise uniform.
-/

@[expose] public section
noncomputable section

namespace Irrev.Observer

open Finset

section Blocks

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- Independent blocks: the block `z (i, ·)` has law `q i`. -/
def blockLaw (q : ι → Cfg W → ℝ) (z : Cfg (ι × W)) : ℝ :=
  ∏ i, q i fun w => z (i, w)

/-- The sites of `S` in block `i`. -/
def blockSites (S : Finset (ι × W)) (i : ι) : Finset W :=
  univ.filter fun w => (i, w) ∈ S

theorem card_eq_sum_blockSites (S : Finset (ι × W)) :
    S.card = ∑ i, (blockSites S i).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  refine card_nbij' Prod.snd (fun w => (i, w)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter] at hp
    simp only [mem_coe, blockSites, mem_filter, mem_univ, true_and]
    rw [← hp.2]; exact hp.1
  · intro w hw
    simp only [mem_coe, blockSites, mem_filter, mem_univ, true_and] at hw
    simp only [mem_coe, mem_filter]
    exact ⟨hw, trivial⟩
  · intro p hp
    simp only [mem_coe, mem_filter] at hp
    rw [← hp.2]
  · intro w _
    rfl

theorem card_blockSites_le (S : Finset (ι × W)) (i : ι) : (blockSites S i).card ≤ S.card := by
  rw [card_eq_sum_blockSites S]
  exact single_le_sum (f := fun j => (blockSites S j).card) (fun _ _ => Nat.zero_le _)
    (mem_univ i)

theorem cylMass_blockLaw (q : ι → Cfg W → ℝ) (S : Finset (ι × W)) (a : Cfg (ι × W)) :
    cylMass (blockLaw q) S a =
      recordMass (prodLaw q) (blockSites S) (fun i w => a (i, w)) := by
  unfold cylMass cyl recordMass
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.curry ι W (ZMod 2)) _ _ fun z => ?_
  refine ite_congr_iff ?_ _ _
  simp only [blockSites, mem_filter, mem_univ, true_and, Equiv.curry_apply, Function.curry_apply]
  constructor
  · intro h i w hw; exact h (i, w) hw
  · intro h p hp; exact h p.1 p.2 hp

/-- Independent `k`-wise uniform blocks form a `k`-wise uniform law. -/
theorem kWiseUniform_blockLaw {k : ℕ} {q : ι → Cfg W → ℝ} (h : ∀ i, KWiseUniform k (q i)) :
    KWiseUniform k (blockLaw q) := by
  intro S hS a
  rw [cylMass_blockLaw, recordMass_prodLaw]
  rw [prod_congr rfl fun i _ => h i (blockSites S i) ((card_blockSites_le S i).trans hS) _]
  rw [prod_pow_eq_pow_sum, ← card_eq_sum_blockSites]

end Blocks

section Sum

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Independent laws on the two parts of `V₁ ⊕ V₂`. -/
def sumLaw (q₁ : Cfg V₁ → ℝ) (q₂ : Cfg V₂ → ℝ) (z : Cfg (V₁ ⊕ V₂)) : ℝ :=
  q₁ (fun v => z (.inl v)) * q₂ (fun v => z (.inr v))

theorem cylMass_sumLaw (q₁ : Cfg V₁ → ℝ) (q₂ : Cfg V₂ → ℝ) (S : Finset (V₁ ⊕ V₂))
    (a : Cfg (V₁ ⊕ V₂)) :
    cylMass (sumLaw q₁ q₂) S a =
      cylMass q₁ S.toLeft (fun v => a (.inl v)) * cylMass q₂ S.toRight (fun v => a (.inr v)) := by
  unfold cylMass cyl
  simp only [sum_filter]
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V₁ V₂ (ZMod 2)) _ _ fun z => ?_
  rw [ite_zero_mul_ite_zero]
  refine ite_congr_iff ?_ _ _
  simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
    mem_toLeft, mem_toRight]
  constructor
  · intro h
    exact ⟨fun v hv => h _ hv, fun v hv => h _ hv⟩
  · rintro ⟨h₁, h₂⟩ (v | v) hv
    · exact h₁ v hv
    · exact h₂ v hv

/-- Independent `k`-wise uniform laws on the two parts form a `k`-wise uniform law. -/
theorem kWiseUniform_sumLaw {k : ℕ} {q₁ : Cfg V₁ → ℝ} {q₂ : Cfg V₂ → ℝ}
    (h₁ : KWiseUniform k q₁) (h₂ : KWiseUniform k q₂) : KWiseUniform k (sumLaw q₁ q₂) := by
  intro S hS a
  have hl : S.toLeft.card ≤ k := le_trans (by rw [← card_toLeft_add_card_toRight]; omega) hS
  have hr : S.toRight.card ≤ k := le_trans (by rw [← card_toLeft_add_card_toRight]; omega) hS
  rw [cylMass_sumLaw, h₁ _ hl, h₂ _ hr, ← pow_add, card_toLeft_add_card_toRight]

end Sum

section Reset

variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]

omit [Fintype V] [DecidableEq V] [DecidableEq R] in
/-- Reset sites: on `V ⊕ R`, the rule `Y = σ X + Z` with `σ` acting as `sitePerm τ` on `V` and
as the identity on `R`, and noise `q ⊗ uniform`, is the rule `addKernel (sitePerm τ) q` on `V`
times fresh fair bits on `R`, whatever the old values on `R`. -/
theorem addKernel_reset (τ : V ≃ V) (q : Cfg V → ℝ) (x y : Cfg (V ⊕ R)) :
    addKernel ⇑(sitePerm (τ.sumCongr (Equiv.refl R))) (sumLaw q (uniformLaw R)) x y =
      addKernel ⇑(sitePerm τ) q (fun v => x (.inl v)) (fun v => y (.inl v)) *
        uniformLaw R fun r => y (.inr r) := by
  rfl

/-- The reset rule and its reversal are `k`-wise fresh when `q` is `k`-wise uniform. -/
theorem reset_kWiseFresh {k : ℕ} (τ : V ≃ V) {q : Cfg V → ℝ} (hq : KWiseUniform k q) :
    KWiseFresh k (addKernel ⇑(sitePerm (τ.sumCongr (Equiv.refl R))) (sumLaw q (uniformLaw R))) ∧
      KWiseFresh k
        (revKernel (addKernel ⇑(sitePerm (τ.sumCongr (Equiv.refl R)))
          (sumLaw q (uniformLaw R)))) := by
  have h := kWiseUniform_sumLaw hq (kWiseUniform_uniformLaw (V := R) k)
  exact ⟨(kWiseFresh_addKernel_iff _ _).2 h, kWiseFresh_rev_sitePerm _ h⟩

end Reset

end Irrev.Observer
