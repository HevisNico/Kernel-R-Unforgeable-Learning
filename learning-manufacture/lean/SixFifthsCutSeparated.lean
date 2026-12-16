module

public import SixFifthsCutChoice
public import SixFifthsCutCover

/-! The separated case `u ≥ D` of Section `sec:choose`: at precision `p = 2G`
a test succeeds (single word, or test H at `R = 2G` in the exchanged
orientation), there is no hidden `x` digit below `D` and no hidden reflected
`y` digit at or above `u`, and counting succeeds with one of the costs of
Lemma `le:cost`. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

variable {G : ℕ} {U V : Finset ℕ}

theorem cnt_eq_zero {S : Finset ℕ} {t : ℕ} (h : ∀ x ∈ S, t ≤ x) : cnt S t = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx; have := h x hx; omega

theorem cnt_eq_card {S : Finset ℕ} {t : ℕ} (h : ∀ x ∈ S, x < t) : cnt S t = S.card := by
  unfold cnt
  rw [filter_true_of_mem h]

section Sep

variable (hc : Cut20 G U V) (hsep : DOf V ≤ uOf G U)
include hc hsep

/-- Separated case: `a+b ≥ 3G`, i.e. `q ≤ G`. -/
theorem sep_ab : 3 * G ≤ U.card + V.card := by
  have hUD : ∀ x ∈ U, DOf V ≤ x := fun x hx => le_trans hsep (u_le hx)
  have hd2 : dOf G V ≤ 2 * G := min_le_right _ _
  have hdw : dOf G V ≤ wOf G V := min_le_left _ _
  have hD := D_le hc
  have hwD : wOf G V + DOf V = 5 * G := by unfold wOf DOf; unfold DOf at hD; omega
  have hc2 : cOf G U ≤ 2 * G := min_le_right _ _
  have hcu : cOf G U ≤ uOf G U := min_le_left _ _
  have hRD : DOf V ≤ ROf G V := by unfold ROf; omega
  have h3G : 3 * G ≤ ROf G V := by unfold ROf; omega
  have := pack4 (lo := 0) (hi := 5 * G) (A := U) (B := V)
    (C := (Ico (ROf G V) (5 * G)).filter (· ∉ U)) (E := (Ico 0 (cOf G U)).filter (· ∉ V))
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subU hx)⟩)
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subV hx)⟩)
    (fun x hx => by simp only [mem_filter, mem_Ico] at hx ⊢; omega)
    (fun x hx => by simp only [mem_filter, mem_Ico] at hx ⊢; omega)
    (disjoint_left.mpr fun x hx hx' => by have := hUD x hx; have := lt_D hx'; omega)
    (disjoint_left.mpr fun x hx hx' => (mem_filter.mp hx').2 hx)
    (disjoint_left.mpr fun x hx hx' => by
      have := u_le (G := G) hx; simp only [mem_filter, mem_Ico] at hx'; omega)
    (disjoint_left.mpr fun x hx hx' => by
      have := lt_D hx; simp only [mem_filter, mem_Ico] at hx'; omega)
    (disjoint_left.mpr fun x hx hx' => (mem_filter.mp hx').2 hx)
    (disjoint_left.mpr fun x hx hx' => by simp only [mem_filter, mem_Ico] at hx hx'; omega)
  have e1 := firstN_eq (G := G) (V := V) hc.subU
  have e2 := secondN_eq (G := G) (U := U) (V := V)
  have f1 := hc.first
  have f2 := hc.first_le
  unfold firstN at e1
  unfold secondN at e2
  omega

/-- Separated case: no hidden `x` digit below `D` at precision `2G`. -/
theorem sep_noX : ∀ i ∈ Hx (5 * G) (2 * G) U V, DOf V ≤ i := by
  intro i hi
  by_contra hiD
  push Not at hiD
  have hab := sep_ab hc hsep
  have hUD : ∀ x ∈ U, DOf V ≤ x := fun x hx => le_trans hsep (u_le hx)
  have hov : 0 < DOf V := by omega
  have hVne : V.Nonempty := by
    by_contra h; rw [DOf, maxSucc_empty h] at hov; omega
  have hDV := maxSucc_pred_mem hVne
  have hD := D_le hc
  obtain ⟨-, -, hnot⟩ := mem_Hx.mp hi
  have hgap : i + 2 * G < DOf V - 1 := by
    by_contra h; exact hnot _ hDV ⟨by unfold DOf at hiD; omega, by unfold DOf at h; omega⟩
  have := pack3 (lo := 0) (hi := 5 * G) (A := U) (B := V) (C := Ico i (i + 2 * G + 1))
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subU hx)⟩)
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subV hx)⟩)
    (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
    (disjoint_left.mpr fun x hx hx' => by have := hUD x hx; have := lt_D hx'; omega)
    (disjoint_left.mpr fun x hx hx' => by have := hUD x hx; simp only [mem_Ico] at hx'; omega)
    (disjoint_left.mpr fun x hx hx' => hnot x hx (by simp only [mem_Ico] at hx'; omega))
  simp only [Nat.card_Ico] at this
  omega

/-- Separated case: no hidden reflected `y` digit at or above `u` at precision `2G`. -/
theorem sep_noY : ∀ j ∈ Hy (5 * G) (2 * G) U V, j < uOf G U := by
  intro j hj
  by_contra hju
  push Not at hju
  have hab := sep_ab hc hsep
  have hUD : ∀ x ∈ U, DOf V ≤ x := fun x hx => le_trans hsep (u_le hx)
  obtain ⟨hjn, -, hnot⟩ := mem_Hy.mp hj
  have hUne : U.Nonempty := by
    by_contra h; unfold uOf at hju; rw [minD_empty h] at hju; omega
  have hu := minD_mem hUne (5 * G)
  have hgap : uOf G U + 2 * G < j := by
    by_contra h; exact hnot _ hu ⟨by unfold uOf at hju; omega, by unfold uOf at h; omega⟩
  have := pack3 (lo := 0) (hi := 5 * G) (A := U) (B := V) (C := Ico (j - 2 * G) (j + 1))
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subU hx)⟩)
    (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subV hx)⟩)
    (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
    (disjoint_left.mpr fun x hx hx' => by have := hUD x hx; have := lt_D hx'; omega)
    (disjoint_left.mpr fun x hx hx' => hnot x hx (by simp only [mem_Ico] at hx'; omega))
    (disjoint_left.mpr fun x hx hx' => by
      have := lt_D hx; simp only [mem_Ico] at hx'; omega)
  simp only [Nat.card_Ico] at this
  omega

/-- Separated case, the test at `p = 2G`: the single-word test if `max(a,b) ≥ 2G`,
otherwise test H with `R = 2G` in the exchanged orientation. -/
theorem sep_test : SomeTest (5 * G) G (2 * G) U V := by
  have hab := sep_ab hc hsep
  by_cases ha : 2 * G ≤ U.card
  · exact Or.inl (Or.inl ⟨ha, by omega⟩)
  by_cases hb : 2 * G ≤ V.card
  · exact Or.inr (Or.inl ⟨by rw [reflect_card hc.subV]; exact hb, by omega⟩)
  push Not at ha hb
  have hUD : ∀ x ∈ U, DOf V ≤ x := fun x hx => le_trans hsep (u_le hx)
  have hD := D_le hc
  have hwD : wOf G V + DOf V = 5 * G := by unfold wOf DOf; unfold DOf at hD; omega
  have hbD : V.card ≤ DOf V := by
    calc V.card ≤ (range (DOf V)).card := card_le_card fun x hx => mem_range.mpr (lt_D hx)
      _ = DOf V := card_range _
  have f1 := hc.first
  -- `w > 2G`, so `d = 2G` and `R = 3G`
  have hw : 2 * G < wOf G V := by
    by_contra hw
    push Not at hw
    have hd : dOf G V = wOf G V := min_eq_left hw
    have hR : ROf G V = DOf V := by unfold ROf; omega
    rw [hd, hR, cnt_eq_zero hUD] at f1
    omega
  have hd : dOf G V = 2 * G := min_eq_right (le_of_lt hw)
  have hR : ROf G V = 3 * G := by unfold ROf; omega
  rw [hd, hR] at f1
  have hV3 : cnt V (3 * G) = V.card := cnt_eq_card fun x hx => by have := lt_D hx; omega
  have hUG : cnt U G = 0 := cnt_eq_zero fun x hx => by have := hUD x hx; omega
  right; right; left
  refine ⟨2 * G, by omega, by omega, ?_⟩
  rw [show max (2 * G) (2 * (2 * G) - 2 * G) = 2 * G by omega,
    show min (5 * G) (2 * G + 2 * G) = 4 * G by omega]
  have r1 := countIn_top (reflect_sub hc.subV) (show 2 * G ≤ 5 * G by omega)
  rw [reflect_card hc.subV] at r1
  have r2 := cnt_reflect hc.subV (show 3 * G ≤ 5 * G by omega)
  rw [show 5 * G - 3 * G = 2 * G by omega] at r2
  have r3 := countIn_add (S := reflect (5 * G) U) (show 2 * G ≤ 4 * G by omega)
  have r4 := cnt_reflect hc.subU (show G ≤ 5 * G by omega)
  rw [show 5 * G - G = 4 * G by omega] at r4
  have r5 := cnt_reflect hc.subU (show 3 * G ≤ 5 * G by omega)
  rw [show 5 * G - 3 * G = 2 * G by omega] at r5
  omega

/-- Separated case, counting at `p = 2G`: cost `h+2s` if `w ≤ 2G`, cost `h+L_x`
with the cover `[D,3G)` if `w > 2G` and `u ≥ 3G`, and the mixed cost `h+L+2s₀`
with the interval `[D,u)` if `w > 2G` and `u < 3G`. -/
theorem sep_counts : CountsAt G U V (2 * G) := by
  have hab := sep_ab hc hsep
  have hUD : ∀ x ∈ U, DOf V ≤ x := fun x hx => le_trans hsep (u_le hx)
  have hD := D_le hc
  have hwD : wOf G V + DOf V = 5 * G := by unfold wOf DOf; unfold DOf at hD; omega
  have hbD : V.card ≤ DOf V := by
    calc V.card ≤ (range (DOf V)).card := card_le_card fun x hx => mem_range.mpr (lt_D hx)
      _ = DOf V := card_range _
  have hun : uOf G U ≤ 5 * G := by
    unfold uOf
    by_cases h : U.Nonempty
    · exact le_of_lt (mem_range.mp (hc.subU (minD_mem h _)))
    · rw [minD_empty h]
  have haU : U.card ≤ 5 * G - uOf G U := by
    calc U.card ≤ (Ico (uOf G U) (5 * G)).card :=
          card_le_card fun x hx => mem_Ico.mpr ⟨u_le hx, mem_range.mp (hc.subU hx)⟩
      _ = 5 * G - uOf G U := Nat.card_Ico _ _
  -- `h ≤ u - b`
  have hh : (hidY G U V (2 * G)).card ≤ uOf G U - V.card := by
    have hsub : hidY G U V (2 * G) ⊆ (Ico 0 (uOf G U)).filter (· ∉ V) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, sep_noY hc hsep j hj⟩,
        (mem_Hy.mp hj).2.1⟩
    have := card_le_card hsub
    rw [card_Ico_not] at this
    have e := countIn_add (S := V) (Nat.zero_le (uOf G U))
    have h00 : cnt V 0 = 0 := by unfold cnt; simp
    rw [cnt_eq_card (S := V) (t := uOf G U) fun x hx => by have := lt_D hx; omega] at e
    omega
  have f1 := hc.first
  have hnoX := sep_noX hc hsep
  by_cases hw : wOf G V ≤ 2 * G
  · -- case R: no remaining `x` digit
    have hd : dOf G V = wOf G V := min_eq_left hw
    have hR : ROf G V = DOf V := by unfold ROf; omega
    have hempty : remX G U V (2 * G) = ∅ := by
      ext i
      simp only [remX, mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hi; rw [hR]; exact hnoX i hi
    refine ⟨fun i hi => by rw [hempty] at hi; simp at hi, Or.inl ?_⟩
    rw [hempty, card_empty]
    omega
  push Not at hw
  have hd : dOf G V = 2 * G := min_eq_right (le_of_lt hw)
  have hR : ROf G V = 3 * G := by unfold ROf; omega
  rw [hd, hR] at f1
  have hrem : ∀ i ∈ remX G U V (2 * G), DOf V ≤ i ∧ i < 3 * G ∧ i ∉ U := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact ⟨hnoX i h1, by rw [hR] at h2; exact h2, (mem_Hx.mp h1).2.1⟩
  refine ⟨fun i hi => by have := hrem i hi; omega, ?_⟩
  by_cases hu : 3 * G ≤ uOf G U
  · -- cost `h + L_x` with the cover `[D,3G)`
    right; left
    have hU3 : cnt U (3 * G) = 0 := cnt_eq_zero fun x hx => by have := u_le (G := G) hx; omega
    rw [hU3] at f1
    have h21 := (eq21 hc).2.2.2.2
    rcases le_total (DOf V) (2 * G) with hD2 | hD2
    · have : cnt V (2 * G) = V.card := cnt_eq_card fun x hx => by have := lt_D hx; omega
      refine ⟨DOf V, 3 * G, 0, 0, fun i hi => Or.inl ⟨(hrem i hi).1, (hrem i hi).2.1⟩,
        by omega, by omega, by omega⟩
    · have e := countIn_add (S := V) hD2
      rw [cnt_eq_card (S := V) (t := DOf V) fun x hx => lt_D hx] at e
      have := countIn_le V (2 * G) (DOf V)
      refine ⟨DOf V, 3 * G, 0, 0, fun i hi => Or.inl ⟨(hrem i hi).1, (hrem i hi).2.1⟩,
        by omega, by omega, by omega⟩
  · -- mixed cost with the interval `[D,u)`
    push Not at hu
    right; right; right
    refine ⟨DOf V, uOf G U, by omega, ?_⟩
    have hs0 : ((remX G U V (2 * G)).filter fun i => ¬(DOf V ≤ i ∧ i < uOf G U)) ⊆
        (Ico (uOf G U) (3 * G)).filter (· ∉ U) := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have := hrem i h1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, this.2.1⟩, this.2.2⟩
    have := card_le_card hs0
    rw [card_Ico_not] at this
    have e := countIn_add (S := U) (le_of_lt hu)
    rw [cnt_eq_zero (S := U) (t := uOf G U) fun x hx => u_le hx] at e
    have := countIn_le U (uOf G U) (3 * G)
    omega

end Sep

end SixFifths.Cut
