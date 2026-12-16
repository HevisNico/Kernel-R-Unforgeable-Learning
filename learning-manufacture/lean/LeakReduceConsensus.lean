import LeakReduceBase
import Mathlib.Data.Nat.Sqrt

/-! # The consensus problem and the easy direction (consensus.tex, §3 and §15)

Voters `V i x u ∈ 𝔹` for groups `i ∈ [L]`, positions `x` and seeds `u`. A seed `u` *witnesses* a
word `y` if some position `x` has `Pr_i[V_i(x, u) = y_x] ≤ 3/5`; a word is a *valid answer* if
at least `2^{⌊√r⌋}` seeds witness it.

Main results
* `at_most_one_fails`: with `2^r` seeds and `r ≥ 2`, at most one word is not a valid answer.
* `unconditional_range`: with `p` the fraction of witness seeds and
  `c̄ = 𝔼_{x,u,i} (-1)^{y_x + V_i(x,u)}`, `c̄ ≥ (1 - p)/5 - p`.
* `easy_direction`: if a promise algorithm returns a bit `b` that is `1` when the majority is one
  with probability at least `3/4` and `0` when at most `1/4`, prescribing `y_{x₀} = ¬b` makes at
  least a quarter of the seeds witnesses, hence `y` is valid when `r ≥ 3`.
-/

namespace Leak.Reduce
open Finset
open scoped BigOperators

noncomputable section

variable {L : ℕ} {ι U : Type*} [Fintype U]

/-- The fraction of groups whose vote at `x` agrees with the bit `c`. -/
def agreeVotes (V : Fin L → ι → U → Bool) (x : ι) (u : U) (c : Bool) : ℝ :=
  𝔼 i, ind (V i x u = c)

/-- The seed `u` witnesses the word `y`. -/
def Witness (V : Fin L → ι → U → Bool) (y : ι → Bool) (u : U) : Prop :=
  ∃ x, agreeVotes V x u (y x) ≤ 3 / 5

open Classical in
/-- `y` is a valid answer: at least `2^{⌊√r⌋}` seeds witness it. -/
def Valid (V : Fin L → ι → U → Bool) (r : ℕ) (y : ι → Bool) : Prop :=
  2 ^ Nat.sqrt r ≤ (univ.filter fun u => Witness V y u).card

omit [Fintype U] in
theorem agreeVotes_add (V : Fin L → ι → U → Bool) (x : ι) (u : U) (c : Bool) (hL : 0 < L) :
    agreeVotes V x u c + agreeVotes V x u (!c) = 1 := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  unfold agreeVotes
  rw [← Finset.expect_add_distrib]
  have : ∀ i, ind (V i x u = c) + ind (V i x u = !c) = 1 := by
    intro i
    cases h : V i x u <;> cases c <;> simp [ind]
  simp_rw [this]
  exact Fintype.expect_const _

theorem sqrt_lt_self {r : ℕ} (hr : 2 ≤ r) : Nat.sqrt r < r := Nat.sqrt_lt_self (by omega)

/-- **At most one word fails** (§3). -/
theorem at_most_one_fails {r : ℕ} (hr : 2 ≤ r) (hU : Fintype.card U = 2 ^ r) (hL : 0 < L)
    (V : Fin L → ι → U → Bool) {y y' : ι → Bool} (hy : ¬ Valid V r y) (hy' : ¬ Valid V r y') :
    y = y' := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, y x ≠ y' x := by
    by_contra h; push Not at h; exact hne (funext h)
  unfold Valid at hy hy'
  push Not at hy hy'
  have hs : 2 ^ Nat.sqrt r ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by
    have := sqrt_lt_self hr; omega)
  have hhalf : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  -- the non-witness sets are more than half of the seeds, so they meet
  have hA := Finset.card_filter_add_card_filter_not (s := (univ : Finset U)) (fun u => Witness V y u)
  have hB := Finset.card_filter_add_card_filter_not (s := (univ : Finset U)) (fun u => Witness V y' u)
  rw [Finset.card_univ, hU] at hA hB
  have hinter : ((univ.filter fun u => ¬ Witness V y u) ∩
      (univ.filter fun u => ¬ Witness V y' u)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_union_add_card_inter (univ.filter fun u => ¬ Witness V y u)
      (univ.filter fun u => ¬ Witness V y' u)
    have hU' := Finset.card_le_univ ((univ.filter fun u => ¬ Witness V y u) ∪
      (univ.filter fun u => ¬ Witness V y' u))
    rw [hU] at hU'
    omega
  obtain ⟨u, hu⟩ := hinter
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Witness,
    not_exists, not_le] at hu
  have h1 := hu.1 x
  have h2 := hu.2 x
  have hc : y' x = !(y x) := by cases h : y x <;> cases h' : y' x <;> simp_all
  rw [hc] at h2
  have := agreeVotes_add V x u (y x) hL
  linarith

/-- **An unconditional range** (§3). A non-witness seed contributes at least `1/5` to the
correlation `c̄` and any seed at least `-1`, so `c̄ ≥ (1 - p)/5 - p`. -/
theorem unconditional_range [Fintype ι] [Nonempty ι] [Nonempty U] (hL : 0 < L)
    (V : Fin L → ι → U → Bool) (y : ι → Bool) :
    (1 - pr (fun u => Witness V y u)) / 5 - pr (fun u => Witness V y u) ≤
      𝔼 x, 𝔼 u, 𝔼 i, (if y x = V i x u then (1 : ℝ) else -1) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hcorr : ∀ x u, 𝔼 i, (if y x = V i x u then (1 : ℝ) else -1) =
      2 * agreeVotes V x u (y x) - 1 := by
    intro x u
    unfold agreeVotes
    have : ∀ i, (if y x = V i x u then (1 : ℝ) else -1) = 2 * ind (V i x u = y x) - 1 := by
      intro i
      by_cases h : V i x u = y x
      · rw [ind_pos h, ite_eq_left h.symm]; norm_num
      · rw [ind_neg h, ite_eq_right (fun h' => h h'.symm)]; norm_num
    simp_rw [this]
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  have hseed : ∀ u, (1 - ind (Witness V y u)) / 5 - ind (Witness V y u) ≤
      𝔼 x, 𝔼 i, (if y x = V i x u then (1 : ℝ) else -1) := by
    intro u
    by_cases hw : Witness V y u
    · rw [ind_pos hw]
      have : ∀ x, (-1 : ℝ) ≤ 𝔼 i, (if y x = V i x u then (1 : ℝ) else -1) := by
        intro x
        rw [hcorr]
        have : 0 ≤ agreeVotes V x u (y x) :=
          Finset.expect_nonneg fun i _ => ind_nonneg _
        linarith
      calc (1 - 1) / 5 - 1 = (-1 : ℝ) := by norm_num
        _ = 𝔼 _x : ι, (-1 : ℝ) := (Fintype.expect_const _).symm
        _ ≤ _ := Finset.expect_le_expect fun x _ => this x
    · rw [ind_neg hw]
      unfold Witness at hw
      push Not at hw
      have : ∀ x, (1 / 5 : ℝ) ≤ 𝔼 i, (if y x = V i x u then (1 : ℝ) else -1) := by
        intro x
        rw [hcorr]
        linarith [hw x]
      calc (1 - 0) / 5 - 0 = (1 / 5 : ℝ) := by norm_num
        _ = 𝔼 _x : ι, (1 / 5 : ℝ) := (Fintype.expect_const _).symm
        _ ≤ _ := Finset.expect_le_expect fun x _ => this x
  rw [Finset.expect_comm]
  calc (1 - pr (fun u => Witness V y u)) / 5 - pr (fun u => Witness V y u)
      = 𝔼 u, ((1 - ind (Witness V y u)) / 5 - ind (Witness V y u)) := by
        unfold pr
        rw [Finset.expect_sub_distrib, ← Finset.expect_div, Finset.expect_sub_distrib,
          Fintype.expect_const]
    _ ≤ _ := Finset.expect_le_expect fun u _ => hseed u

/-! ### The easy direction -/

/-- The majority vote at `x₀` with the tie rule "zero on ties". -/
def majAt (V : Fin L → ι → U → Bool) (x₀ : ι) (u : U) : Bool :=
  decide (1 / 2 < agreeVotes V x₀ u true)

omit [Fintype U] in
theorem witness_of_maj_ne (hL : 0 < L) (V : Fin L → ι → U → Bool) (y : ι → Bool) (x₀ : ι)
    (u : U) (h : majAt V x₀ u ≠ y x₀) : Witness V y u := by
  refine ⟨x₀, ?_⟩
  have hsum := agreeVotes_add V x₀ u true hL
  unfold majAt at h
  cases hy : y x₀
  · rw [hy] at h
    simp only [ne_eq, decide_eq_false_iff_not, not_not] at h
    simp only [Bool.not_true] at hsum
    linarith
  · rw [hy] at h
    simp only [ne_eq, decide_eq_true_eq, not_lt] at h
    linarith

/-- **The easy direction** (§15). Let `b` be the answer of a promise algorithm for the majority
at `x₀`: `b = 1` if the majority is one with probability at least `3/4`, `b = 0` if at most
`1/4` (anything inside the gap). Prescribing `y_{x₀} = ¬b`, at least a quarter of the seeds
witness `y`; with `2^r` seeds and `r ≥ 3`, `y` is a valid answer. -/
theorem easy_direction [Nonempty U] (hL : 0 < L) (V : Fin L → ι → U → Bool) (x₀ : ι) (b : Bool)
    (hb1 : 3 / 4 ≤ pr (fun u => majAt V x₀ u = true) → b = true)
    (hb0 : pr (fun u => majAt V x₀ u = true) ≤ 1 / 4 → b = false) (y : ι → Bool)
    (hy : y x₀ = !b) :
    1 / 4 ≤ pr (fun u => Witness V y u) ∧
      (∀ r, 3 ≤ r → Fintype.card U = 2 ^ r → Valid V r y) := by
  classical
  have hq : 1 / 4 ≤ pr (fun u => majAt V x₀ u ≠ y x₀) := by
    cases b
    · -- `y x₀ = 1`: the majority is zero with probability above `1/4`
      have : pr (fun u => majAt V x₀ u = true) < 3 / 4 := by
        by_contra h; push Not at h; exact absurd (hb1 h) (by simp)
      rw [hy]
      have : pr (fun u => majAt V x₀ u ≠ !false) = pr (fun u => ¬ majAt V x₀ u = true) :=
        pr_congr fun u => by simp
      rw [this, pr_not]
      linarith
    · have : 1 / 4 < pr (fun u => majAt V x₀ u = true) := by
        by_contra h; push Not at h; exact absurd (hb0 h) (by simp)
      rw [hy]
      have : pr (fun u => majAt V x₀ u ≠ !true) = pr (fun u => majAt V x₀ u = true) :=
        pr_congr fun u => by simp
      rw [this]
      linarith
  have hw : 1 / 4 ≤ pr (fun u => Witness V y u) :=
    hq.trans (pr_mono fun u h => witness_of_maj_ne hL V y x₀ u h)
  refine ⟨hw, fun r hr hU => ?_⟩
  unfold Valid
  have hcard : (Fintype.card U : ℝ) / 4 ≤ (univ.filter fun u => Witness V y u).card := by
    have hpos : (0 : ℝ) < Fintype.card U := by rw [hU]; positivity
    have : pr (fun u => Witness V y u) =
        ((univ.filter fun u => Witness V y u).card : ℝ) / Fintype.card U := by
      unfold pr
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.natCast_card_filter]
      rfl
    rw [this, le_div_iff₀ hpos] at hw
    linarith
  have hsq : Nat.sqrt r ≤ r - 2 := by
    have h1 : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
    rcases Nat.lt_or_ge (Nat.sqrt r) 2 with h | h
    · omega
    · have : Nat.sqrt r + 2 ≤ Nat.sqrt r * Nat.sqrt r := by nlinarith
      omega
  have h2 : (2 : ℝ) ^ Nat.sqrt r ≤ (Fintype.card U : ℝ) / 4 := by
    rw [hU]
    push_cast
    rw [show (2 : ℝ) ^ r = 2 ^ (r - 2) * 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega]
    rw [mul_div_cancel_right₀ _ (by norm_num)]
    exact pow_le_pow_right₀ (by norm_num) hsq
  exact_mod_cast h2.trans hcard

end

end Leak.Reduce
