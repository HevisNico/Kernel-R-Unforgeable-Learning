module

public import ArithCell

/-! Sum the cell bounds and control the number of fixed binary digits
for four differences of independently selected panels. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {n p b : ℕ} [Fact p.Prime] {L : ℝ}

/-- The digit restriction input, with all Fourier norm losses recorded in L. -/
def DigitBudget (p n b : ℕ) [Fact p.Prime] (L : ℝ) : Prop :=
  ∀ s : Finset (Fin n), s.card ≤ 8*b → ∀ u : ↥s → F,
    Expansion ((cell s u).image (encode p)) L

def digitCost (p n b : ℕ) (L : ℝ) := (2:ℝ)^(8*b)*(L*(16*Real.sqrt p)+16)/2^n

theorem residue_cube (hw : MixedBound p) (hp : 2^n < p)
    (hl : 0 ≤ L) (hb : DigitBudget p n b L) {s : Finset (Fin n)} (hs : s.card ≤ 8*b)
    {h : Four → Fin n → F} (hf : Free h) (hd : Covers s h) (a : ZMod p) :
    |cube (residueBit a) h| ≤ digitCost p n b L := by
  rw [cube,powerset_univ,expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,
    ← sum_fiberwise _ (readDigits s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun u _ => cell_bound hw hp hf hd u (hb s hs u) a).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)

open ProbeBounds

theorem panel_cover (z w : Four → Panel (Fin n) b) :
    ∃ s : Finset (Fin n), s.card ≤ 8*b ∧ Covers s (dirs (fun _ => incidence) z w) := by
  let U := fun i => (z i).val ∪ (w i).val
  refine ⟨univ.biUnion U,card_biUnion_le.trans ?_,?_⟩
  · have pc (u : Panel (Fin n) b) : u.val.card = b := (mem_powersetCard.mp u.property).2
    refine (sum_le_sum (fun i (_ : i ∈ univ) => (card_union_le (z i).val (w i).val).trans
      (add_le_add (pc _).le (pc _).le))).trans ?_
    rw [sum_const,card_univ,show Fintype.card Four = 4 by decide,smul_eq_mul]
    omega
  intro i j hj
  have hh : j ∉ U i := fun e => hj (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)
  simp only [U,mem_union,not_or] at hh
  simp [dirs,incidence,hh]

end Arithmetic
