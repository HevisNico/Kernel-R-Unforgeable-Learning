import IrrevBridgeAchCodeWords

/-! # One level of the superposition decoder

Sections "Decoding in the presence of the mask" and "Packing with a common mask in both tests"
of the bridge paper. With the parent center known, a child center `C` is a candidate for the
observation `y` if some trial mask `w ∈ W` puts both `y ⊕ w` at relative distance `a₀ ± δ` from
`C` and at relative distance `a₁ ± δ` from the parent (`Accepts`); the level is decoded only if
exactly one child is a candidate (`pick`).

`level_bound` is the random coding estimate for one level, relative to the parent: the children
are i.i.d. words with coordinates of rate `γ`, the observation is `D a ⊕ (w₀ ⊕ s) ⊕ n` with
`w₀ ∈ W` (the mask part of the prepared displacement and of the channel), `s` a fixed word (its
weight part) and `n` flips of rate `r` (the lower levels and the channel noise together). Then
the probability that the decision is not `a` is at most

* `4 exp(-2 (δ/2)² N)` for the true child (Hoeffding, with the trial mask `w₀` that cancels the
  masks), provided the two mean weights are within `δN/2` of the targets, plus
* `(|α| - 1) |W| τ` for the false siblings, where `τ` bounds the probability that an independent
  child lands within `a₀ ± δ` of a fixed word of weight `a₁ ± δ` (the union over the trial masks
  and the siblings).
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper

section Tests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The acceptance test** of a candidate center `C` below the parent center `P`: for some trial
mask `w ∈ W`, `|d(y ⊕ w, C) - N a₀| ≤ δN` and `|d(y ⊕ w, P) - N a₁| ≤ δN` (Hamming distances). -/
def Accepts (W : Submodule (ZMod 2) (Word ι)) (δ a₀ a₁ : ℝ) (y P C : Word ι) : Prop :=
  ∃ w ∈ W, |(wt (y + w - C) : ℝ) - Fintype.card ι * a₀| ≤ δ * Fintype.card ι ∧
    |(wt (y + w - P) : ℝ) - Fintype.card ι * a₁| ≤ δ * Fintype.card ι

omit [DecidableEq ι] in
/-- The test only sees the observation relative to the parent. -/
theorem accepts_translate (W : Submodule (ZMod 2) (Word ι)) (δ a₀ a₁ : ℝ) (y P C : Word ι) :
    Accepts W δ a₀ a₁ y P (C + P) ↔ Accepts W δ a₀ a₁ (y - P) 0 C := by
  unfold Accepts
  have e1 : ∀ w, y + w - (C + P) = y - P + w - C := fun w => by abel
  have e2 : ∀ w, y + w - P = y - P + w - 0 := fun w => by abel
  simp only [e1, e2]

end Tests

section Pick

open Classical in
/-- The unique index satisfying `acc`, if there is exactly one. -/
def pick {α : Type*} (acc : α → Prop) : Option α :=
  if h : ∃! a, acc a then some h.exists.choose else none

theorem pick_eq_some {α : Type*} {acc : α → Prop} {a : α} (ha : acc a)
    (hu : ∀ b, acc b → b = a) : pick acc = some a := by
  have h : ∃! a, acc a := ⟨a, ha, hu⟩
  unfold pick
  rw [dite_eq_left h]
  exact congrArg some (hu _ h.exists.choose_spec)

/-- An indicator bounded by a sum of indicators, one of which fires. -/
theorem ind_le_sum {β : Type*} (F : Finset β) (P : Prop) [Decidable P] (g : β → ℝ)
    (hg : ∀ w ∈ F, 0 ≤ g w) (h : P → ∃ w ∈ F, 1 ≤ g w) :
    (if P then (1 : ℝ) else 0) ≤ ∑ w ∈ F, g w := by
  by_cases hP : P
  · obtain ⟨w, hw, h1⟩ := h hP
    rw [ite_eq_left hP]
    exact h1.trans (single_le_sum hg hw)
  · rw [ite_eq_right hP]
    exact sum_nonneg hg

/-- The decision fails only if the true index is rejected or another index is accepted. -/
theorem ind_pick_le {α : Type*} [Fintype α] [DecidableEq α] (acc : α → Prop)
    [DecidablePred acc] (a : α) :
    (if pick acc = some a then 0 else 1 : ℝ) ≤
      (if acc a then 0 else 1) + ∑ b ∈ univ.erase a, (if acc b then 1 else 0) := by
  have hS : 0 ≤ ∑ b ∈ univ.erase a, (if acc b then (1 : ℝ) else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases h : acc a ∧ ∀ b, acc b → b = a
  · rw [pick_eq_some h.1 h.2, ite_eq_left rfl, ite_eq_left h.1]
    linarith
  · have hR : (1 : ℝ) ≤
        (if acc a then 0 else 1) + ∑ b ∈ univ.erase a, (if acc b then 1 else 0) := by
      by_cases ha : acc a
      · push Not at h
        obtain ⟨b, hb, hba⟩ := h ha
        have h1 := ind_le_sum (univ.erase a) (acc b)
          (fun b => if acc b then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num)
          fun hb' => ⟨b, mem_erase.2 ⟨hba, mem_univ _⟩, by rw [ite_eq_left hb']⟩
        rw [ite_eq_left hb] at h1
        rw [ite_eq_left ha]
        linarith
      · rw [ite_eq_right ha]
        linarith
    have hL : (if pick acc = some a then 0 else 1 : ℝ) ≤ 1 := by split_ifs <;> norm_num
    linarith

end Pick

/-! ## The random coding estimate for one level -/

section Level

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **One level of the superposition decoder** (true child by Hoeffding, false siblings by
packing with a common mask in both tests). -/
theorem level_bound (hH : HoeffdingWt) (W : Submodule (ZMod 2) (Word ι)) {α : Type*}
    [Fintype α] [DecidableEq α] (a : α) {r γ δ a₀ a₁ τ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ) (hτ0 : 0 ≤ τ) {w₀ s : Word ι} (hw₀ : w₀ ∈ W)
    (h₀ : |mean (Fintype.card ι) (wt s) r - Fintype.card ι * a₀| ≤ δ * Fintype.card ι / 2)
    (h₁ : |mean (Fintype.card ι) (wt s) (bconv γ r) - Fintype.card ι * a₁| ≤
      δ * Fintype.card ι / 2)
    (hτ : ∀ Z : Word ι, |(wt Z : ℝ) - Fintype.card ι * a₁| ≤ δ * Fintype.card ι →
      ∑ x, bern γ x *
        (if |(wt (Z - x) : ℝ) - Fintype.card ι * a₀| ≤ δ * Fintype.card ι then 1 else 0) ≤ τ) :
    ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
        (if pick (fun b => Accepts W δ a₀ a₁ (D a + (w₀ + s) + n) 0 (D b)) = some a then 0
          else 1) ≤
      4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) +
        (Fintype.card α - 1) * Nat.card W * τ := by
  classical
  set NN : ℝ := (Fintype.card ι : ℝ)
  set Wf : Finset (Word ι) := univ.filter (· ∈ W)
  -- the two Hoeffding events of the true child and the sibling events
  set bad₀ : Word ι → ℝ := fun n =>
    if δ / 2 * NN ≤ |(wt (s + n) : ℝ) - mean (Fintype.card ι) (wt s) r| then 1 else 0
  set bad₁ : Word ι → ℝ := fun n =>
    if δ / 2 * NN ≤ |(wt (s + n) : ℝ) - mean (Fintype.card ι) (wt s) (bconv γ r)| then 1 else 0
  set near₁ : Word ι → ℝ := fun Z => if |(wt Z : ℝ) - NN * a₁| ≤ δ * NN then 1 else 0
  set near₀ : Word ι → ℝ := fun Z => if |(wt Z : ℝ) - NN * a₀| ≤ δ * NN then 1 else 0
  have hb₀ : ∀ n, 0 ≤ bad₀ n := fun n => by simp only [bad₀]; split_ifs <;> norm_num
  have hb₁ : ∀ n, 0 ≤ bad₁ n := fun n => by simp only [bad₁]; split_ifs <;> norm_num
  have hn₁ : ∀ Z, 0 ≤ near₁ Z := fun Z => by simp only [near₁]; split_ifs <;> norm_num
  have hn₀ : ∀ Z, 0 ≤ near₀ Z := fun Z => by simp only [near₀]; split_ifs <;> norm_num
  -- pointwise: the decision error is covered by the Hoeffding events and the sibling events
  have hpt : ∀ (D : α → Word ι) (n : Word ι),
      (if pick (fun b => Accepts W δ a₀ a₁ (D a + (w₀ + s) + n) 0 (D b)) = some a then 0
        else 1 : ℝ) ≤
        (bad₀ n + bad₁ (D a + n)) + ∑ b ∈ univ.erase a, ∑ w ∈ Wf,
          near₁ (D a + (w₀ + s) + n + w) * near₀ (D a + (w₀ + s) + n + w - D b) := by
    intro D n
    refine (ind_pick_le _ a).trans (add_le_add ?_ (sum_le_sum fun b _ => ?_))
    · -- the true child, with the trial mask `w₀`
      have e1 : D a + (w₀ + s) + n + w₀ - D a = s + n := by
        rw [show D a + (w₀ + s) + n + w₀ - D a = s + n + (w₀ + w₀) by abel, word_add_self,
          add_zero]
      have e2 : D a + (w₀ + s) + n + w₀ - 0 = s + (D a + n) := by
        rw [sub_zero, show D a + (w₀ + s) + n + w₀ = s + (D a + n) + (w₀ + w₀) by abel,
          word_add_self, add_zero]
      by_cases hacc : Accepts W δ a₀ a₁ (D a + (w₀ + s) + n) 0 (D a)
      · rw [ite_eq_left hacc]; exact add_nonneg (hb₀ _) (hb₁ _)
      · rw [ite_eq_right hacc]
        by_contra hlt
        push Not at hlt
        have hg₀ : |(wt (s + n) : ℝ) - mean (Fintype.card ι) (wt s) r| < δ / 2 * NN := by
          by_contra hc; push Not at hc
          have : bad₀ n = 1 := by simp only [bad₀]; rw [ite_eq_left hc]
          linarith [hb₁ (D a + n)]
        have hg₁ : |(wt (s + (D a + n)) : ℝ) - mean (Fintype.card ι) (wt s) (bconv γ r)| <
            δ / 2 * NN := by
          by_contra hc; push Not at hc
          have : bad₁ (D a + n) = 1 := by simp only [bad₁]; rw [ite_eq_left hc]
          linarith [hb₀ n]
        refine hacc ⟨w₀, hw₀, ?_, ?_⟩
        · rw [e1]
          calc |(wt (s + n) : ℝ) - NN * a₀|
              ≤ |(wt (s + n) : ℝ) - mean (Fintype.card ι) (wt s) r| +
                  |mean (Fintype.card ι) (wt s) r - NN * a₀| := abs_sub_le _ _ _
            _ ≤ δ * NN := by linarith
        · rw [e2]
          calc |(wt (s + (D a + n)) : ℝ) - NN * a₁|
              ≤ |(wt (s + (D a + n)) : ℝ) - mean (Fintype.card ι) (wt s) (bconv γ r)| +
                  |mean (Fintype.card ι) (wt s) (bconv γ r) - NN * a₁| := abs_sub_le _ _ _
            _ ≤ δ * NN := by linarith
    · -- a sibling, by the union over the trial masks
      refine ind_le_sum Wf _ _ (fun w _ => mul_nonneg (hn₁ _) (hn₀ _)) ?_
      rintro ⟨w, hw, hc₀, hc₁⟩
      refine ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, ?_⟩
      rw [sub_zero] at hc₁
      simp only [near₁, near₀]
      rw [ite_eq_left hc₁, ite_eq_left hc₀, one_mul]
  -- average
  have hlaw : IsLaw fun D : α → Word ι => ∏ b, bern γ (D b) := isLaw_pi (isLaw_bern hγ0 hγ1)
  have hbern := isLaw_bern (ι := ι) hr0 hr1
  have hbernγ := isLaw_bern (ι := ι) hγ0 hγ1
  have hA : ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n * bad₀ n ≤
      2 * exp (-2 * (δ / 2) ^ 2 * NN) := by
    rw [hlaw.sum_mul_const]
    exact hoeffding_shift hH hr0 hr1 s (by linarith)
  have hB : ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n * bad₁ (D a + n) ≤
      2 * exp (-2 * (δ / 2) ^ 2 * NN) := by
    refine (sum_pi_prod_mul_one hbernγ.2 a (fun x => ∑ n, bern r n * bad₁ (x + n))).trans_le ?_
    rw [sum_bern_sum_bern γ r bad₁]
    have hc := bconv_mem ⟨hγ0, hγ1⟩ ⟨hr0, hr1⟩
    exact hoeffding_shift hH hc.1 hc.2 s (by linarith)
  set G : (α → Word ι) → Word ι → α → ℝ := fun D n b => ∑ w ∈ Wf,
    near₁ (D a + (w₀ + s) + n + w) * near₀ (D a + (w₀ + s) + n + w - D b)
  have hC : ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
      ∑ b ∈ univ.erase a, G D n b ≤ ∑ b ∈ univ.erase a, (Nat.card W * τ : ℝ) := by
    have hswap : ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
        ∑ b ∈ univ.erase a, G D n b =
        ∑ b ∈ univ.erase a, ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n * G D n b := by
      rw [sum_comm (s := univ.erase a)]
      refine sum_congr rfl fun D _ => ?_
      rw [← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
    rw [hswap]
    refine sum_le_sum fun b hb => ?_
    refine (sum_pi_prod_mul_two hbernγ.2 (Ne.symm (mem_erase.1 hb).1)
      (fun x x' => ∑ n, bern r n * ∑ w ∈ Wf, near₁ (x + (w₀ + s) + n + w) *
        near₀ (x + (w₀ + s) + n + w - x'))).trans_le ?_
    refine hbernγ.sum_mul_le fun x _ => ?_
    -- for a fixed true child: average the sibling first
    have hsw : ∀ n w, near₁ (x + (w₀ + s) + n + w) *
        ∑ x', bern γ x' * near₀ (x + (w₀ + s) + n + w - x') ≤ τ := by
      intro n w
      by_cases hc : |(wt (x + (w₀ + s) + n + w) : ℝ) - NN * a₁| ≤ δ * NN
      · simp only [near₁]; rw [ite_eq_left hc, one_mul]
        exact hτ _ hc
      · simp only [near₁]; rw [ite_eq_right hc, zero_mul]; exact hτ0
    calc ∑ x', bern γ x' * ∑ n, bern r n * ∑ w ∈ Wf, near₁ (x + (w₀ + s) + n + w) *
          near₀ (x + (w₀ + s) + n + w - x')
        = ∑ n, bern r n * ∑ w ∈ Wf, near₁ (x + (w₀ + s) + n + w) *
            ∑ x', bern γ x' * near₀ (x + (w₀ + s) + n + w - x') := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun n _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          refine sum_congr rfl fun x' _ => ?_
          ring
      _ ≤ ∑ n, bern r n * ∑ w ∈ Wf, τ :=
          sum_mul_le_sum_mul hbern.1 fun n => sum_le_sum fun w _ => hsw n w
      _ = Nat.card W * τ := by
          rw [hbern.sum_mul_const, sum_const, card_filter_mem_sub, nsmul_eq_mul]
  calc ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
        (if pick (fun b => Accepts W δ a₀ a₁ (D a + (w₀ + s) + n) 0 (D b)) = some a then 0
          else 1)
      ≤ ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
          ((bad₀ n + bad₁ (D a + n)) + ∑ b ∈ univ.erase a, G D n b) :=
        sum_mul_le_sum_mul hlaw.1 fun D => sum_mul_le_sum_mul hbern.1 fun n => hpt D n
    _ = ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n * bad₀ n +
          ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n * bad₁ (D a + n) +
          ∑ D : α → Word ι, (∏ b, bern γ (D b)) * ∑ n, bern r n *
            ∑ b ∈ univ.erase a, G D n b := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ 2 * exp (-2 * (δ / 2) ^ 2 * NN) + 2 * exp (-2 * (δ / 2) ^ 2 * NN) +
          ∑ b ∈ univ.erase a, (Nat.card W * τ : ℝ) := add_le_add (add_le_add hA hB) hC
    _ = 4 * exp (-2 * (δ / 2) ^ 2 * NN) + (Fintype.card α - 1) * Nat.card W * τ := by
        rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a⟩)]
        push_cast; ring

end Level

end Irrev.Bridge.Ach
