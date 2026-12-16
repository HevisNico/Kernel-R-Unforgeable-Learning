module

public import LeakDefs

/-! The consensus problem (§task). At most one word fails, and a word with correlation
`c̄ = E_{x,u,i}(-1)^{y_x + V_i(x,u)}` has a fraction `p ≥ (1 - 5c̄)/6` of witness seeds. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

variable {X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]
  {L b : ℕ}

namespace Consensus'
variable (C : Consensus X U L b)

/-- Two different values at one index have total support at most one. -/
theorem support_add_le (y y' : X → F) (x : X) (u : U) (h : y x ≠ y' x) :
    C.support y x u + C.support y' x u ≤ 1 := by
  unfold Consensus.support
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  rw [← add_div, div_le_one (by exact_mod_cast hL)]
  have hdis : Disjoint (univ.filter fun i => C.vote i x u = y x)
      (univ.filter fun i => C.vote i x u = y' x) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    exact h (h1.symm.trans h2)
  have := card_union_of_disjoint hdis
  have hle := card_le_univ ((univ.filter fun i => C.vote i x u = y x) ∪
    (univ.filter fun i => C.vote i x u = y' x))
  rw [Fintype.card_fin] at hle
  exact_mod_cast this ▸ hle

/-- `2^⌊√r⌋` is at most half of the `2^r` seeds once `r ≥ 2`. -/
theorem threshold_le_half {r : ℕ} (hr : 2 ≤ r) : 2 * 2 ^ Nat.sqrt r ≤ 2 ^ r := by
  have h := Nat.sqrt_lt_self (show 1 < r by omega)
  calc 2 * 2 ^ Nat.sqrt r = 2 ^ (Nat.sqrt r + 1) := by ring
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h

/-- **At most one word fails.** Each failing word has more than half of the seeds giving
strict support above `3/5` at every index; two such sets meet. -/
theorem at_most_one_fails [Fintype X] [Fintype U] {r : ℕ} (hU : Fintype.card U = 2 ^ r)
    (hr : 2 ≤ r) {y y' : X → F} (hy : ¬ C.Avoids r y) (hy' : ¬ C.Avoids r y') : y = y' := by
  unfold Consensus.Avoids at hy hy'
  push Not at hy hy'
  have hhalf := threshold_le_half hr
  have hcov : (C.witnesses y ∪ C.witnesses y').card < Fintype.card U :=
    (card_union_le _ _).trans_lt (by rw [hU]; omega)
  obtain ⟨u, hu⟩ : ∃ u, u ∉ C.witnesses y ∪ C.witnesses y' := by
    by_contra hall
    push Not at hall
    have : C.witnesses y ∪ C.witnesses y' = univ := eq_univ_of_forall hall
    rw [this, card_univ] at hcov
    exact lt_irrefl _ hcov
  simp only [mem_union, Consensus.witnesses, mem_filter, mem_univ, true_and,
    Consensus.Witness, not_or, not_exists, not_le] at hu
  funext x
  by_contra hne
  have := support_add_le C y y' x u hne
  linarith [hu.1 x, hu.2 x]

/-- The correlation `c̄ = E_{x,u,i} (-1)^{y_x + V_i(x,u)}` of a word with the votes. -/
def _root_.Leak.Consensus.agreement [Fintype X] [Fintype U] (y : X → F) : ℝ :=
  𝔼 x, 𝔼 u, 𝔼 i : Fin L, sign (y x + C.vote i x u)

theorem vote_mean (y : X → F) (x : X) (u : U) (hL : 1 ≤ L) :
    𝔼 i : Fin L, sign (y x + C.vote i x u) = 2 * C.support y x u - 1 := by
  have hs : ∀ i, sign (y x + C.vote i x u) =
      2 * (if C.vote i x u = y x then (1:ℝ) else 0) - 1 := fun i => by
    by_cases h : C.vote i x u = y x
    · simp [h, double_zero, sign]; norm_num
    · have : y x + C.vote i x u ≠ 0 := fun h0 => h (eq_of_sub_eq_zero (by
        rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]; exact h0))
      simp [h, this, sign]
  have hL0 : (L:ℝ) ≠ 0 := by have : (0:ℝ) < L := by exact_mod_cast hL
                             exact this.ne'
  simp only [hs, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Consensus.support,
    sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp

/-- **The unconditional range.** A nonwitness seed contributes at least `1/5`, so
`c̄ ≥ (1-p)/5 - p`, that is `p ≥ (1 - 5c̄)/6` for the fraction `p` of witness seeds. -/
theorem witness_fraction [Fintype X] [Fintype U] [Nonempty X] (hL : 1 ≤ L) (y : X → F) :
    (1 - 5 * C.agreement y) / 6 ≤ ((C.witnesses y).card : ℝ) / Fintype.card U := by
  have hU0 : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hseed : ∀ u, (if u ∈ C.witnesses y then (-1:ℝ) else 1/5) ≤
      𝔼 x, 𝔼 i : Fin L, sign (y x + C.vote i x u) := by
    intro u
    simp only [vote_mean C y _ u hL]
    split_ifs with hu
    · rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
      calc (-1:ℝ) * Fintype.card X = ∑ _x : X, (-1:ℝ) := by simp
        _ ≤ ∑ x, (2 * C.support y x u - 1) := sum_le_sum fun x _ => by
            have : 0 ≤ C.support y x u := by unfold Consensus.support; positivity
            linarith
    · simp only [Consensus.witnesses, mem_filter, mem_univ, true_and, Consensus.Witness,
        not_exists, not_le] at hu
      rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
      calc 1 / 5 * (Fintype.card X : ℝ) = ∑ _x : X, (1/5:ℝ) := by simp; ring
        _ ≤ ∑ x, (2 * C.support y x u - 1) := sum_le_sum fun x _ => by linarith [hu x]
  have hc : 𝔼 u, (if u ∈ C.witnesses y then (-1:ℝ) else 1/5) ≤ C.agreement y := by
    unfold Consensus.agreement
    rw [expect_comm]
    exact expect_le_expect fun u _ => hseed u
  have hval : 𝔼 u, (if u ∈ C.witnesses y then (-1:ℝ) else 1/5) =
      (-(C.witnesses y).card + (Fintype.card U - (C.witnesses y).card) / 5) /
        Fintype.card U := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (univ.filter fun u => u ∈ C.witnesses y) = C.witnesses y := by ext; simp
    have h2 : (univ.filter fun u => u ∉ C.witnesses y).card =
        Fintype.card U - (C.witnesses y).card := by
      rw [filter_not, h1, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [h1, h2, Nat.cast_sub (card_le_univ _)]
    ring
  rw [hval] at hc
  rw [div_le_div_iff₀ (by norm_num) hU0]
  rw [div_le_iff₀ hU0] at hc
  nlinarith

end Consensus'

end Leak.Vector
