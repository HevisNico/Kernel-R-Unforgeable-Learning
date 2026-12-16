module

public import SixFifthsCutFrame
public import MiddleBitCut

/-! The choice of the cut (20) along an arbitrary reading order, by a discrete
intermediate value argument, and the facts (21). The words are exchanged so that
the first count of (20) realizes the minimum. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

section Counts

variable (G : ℕ) (U V : Finset ℕ)

/-- First count of (20): read positions of the first word in `[n-d,n)`. -/
def firstN : ℕ := ((Ico (ROf G V) (5 * G)).filter (· ∉ U)).card

/-- Second count of (20): read (reflected) positions of the second word in `[0,c)`. -/
def secondN : ℕ := ((Ico 0 (cOf G U)).filter (· ∉ V)).card

/-- Equation (20) at a cut: `q = 4G-a-b = min{d-a+U(n-d), c-V(c)}`. -/
def Choice20 : Prop :=
  0 < G ∧ U ⊆ range (5 * G) ∧ V ⊆ range (5 * G) ∧
    (4 * G : ℤ) - U.card - V.card = min (firstN G U V : ℤ) (secondN G U V)

end Counts

variable {G : ℕ} {U V : Finset ℕ}

theorem wOf_le : wOf G V ≤ 5 * G := by unfold wOf; omega

theorem firstN_eq (hU : U ⊆ range (5 * G)) :
    (firstN G U V : ℤ) = dOf G V - U.card + cnt U (ROf G V) := by
  unfold firstN
  rw [card_Ico_not]
  have hd : dOf G V ≤ 5 * G := le_trans (min_le_left _ _) wOf_le
  have hR : ROf G V ≤ 5 * G := by unfold ROf; omega
  have h1 := countIn_top hU hR
  have h2 := countIn_le U (ROf G V) (5 * G)
  have : 5 * G - ROf G V = dOf G V := by unfold ROf; omega
  omega

theorem secondN_eq : (secondN G U V : ℤ) = cOf G U - cnt V (cOf G U) := by
  unfold secondN
  rw [card_Ico_not]
  have := countIn_add (S := V) (Nat.zero_le (cOf G U))
  have h00 : cnt V 0 = 0 := by unfold cnt; simp
  have := countIn_le V 0 (cOf G U)
  omega

theorem firstN_le : firstN G U V ≤ 2 * G := by
  unfold firstN
  calc _ ≤ (Ico (ROf G V) (5 * G)).card := card_filter_le _ _
    _ ≤ 2 * G := by
      rw [Nat.card_Ico]
      have : dOf G V ≤ 2 * G := min_le_right _ _
      unfold ROf; omega

/-- The integer form of (20) gives the cut of `Cut20` in one of the two orientations. -/
theorem cut20_of_first (hG : 0 < G) (hU : U ⊆ range (5 * G)) (hV : V ⊆ range (5 * G))
    (h1 : (4 * G : ℤ) - U.card - V.card = firstN G U V) (h2 : firstN G U V ≤ secondN G U V) :
    Cut20 G U V := by
  have e1 := firstN_eq (V := V) hU
  have e2 := secondN_eq (G := G) (U := U) (V := V)
  have h2' : (firstN G U V : ℤ) ≤ secondN G U V := by exact_mod_cast h2
  exact ⟨hG, hU, hV, by omega, by omega⟩

/-! ### Exchange of the words -/

theorem reflect_reflect {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) : reflect n (reflect n S) = S := by
  ext i
  rw [mem_reflect (reflect_sub hS), mem_reflect hS]
  constructor
  · rintro ⟨hi, h1, h2⟩
    rwa [show n - 1 - (n - 1 - i) = i by omega] at h2
  · intro hi
    have := mem_range.mp (hS hi)
    exact ⟨this, by omega, by rwa [show n - 1 - (n - 1 - i) = i by omega]⟩

theorem uOf_reflect (hV : V ⊆ range (5 * G)) : uOf G (reflect (5 * G) V) = wOf G V := by
  unfold uOf wOf
  by_cases hne : V.Nonempty
  · have hm := maxSucc_pred_mem hne
    have hlt : ∀ x ∈ V, x < maxSucc V := fun _ hx => lt_maxSucc hx
    have hpos : 0 < maxSucc V := lt_of_le_of_lt (Nat.zero_le _) (hlt _ hm)
    have hmn : maxSucc V ≤ 5 * G := maxSucc_le hV
    apply le_antisymm
    · have := minD_le ((mem_reflect hV).mpr ⟨(by omega : 5 * G - 1 - (maxSucc V - 1) < 5 * G),
        by rwa [show 5 * G - 1 - (5 * G - 1 - (maxSucc V - 1)) = maxSucc V - 1 by omega]⟩) (5 * G)
      omega
    · have hne' : (reflect (5 * G) V).Nonempty := by
        obtain ⟨x, hx⟩ := hne; exact ⟨_, mem_image_of_mem _ hx⟩
      have := minD_mem hne' (5 * G)
      obtain ⟨h1, h2⟩ := (mem_reflect hV).mp this
      have := hlt _ h2
      omega
  · have he : V = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst he
    simp [reflect, minD, maxSucc]

theorem wOf_reflect (hU : U ⊆ range (5 * G)) : wOf G (reflect (5 * G) U) = uOf G U := by
  unfold uOf wOf
  by_cases hne : U.Nonempty
  · have hm := minD_mem hne (5 * G)
    have hle : ∀ x ∈ U, minD U (5 * G) ≤ x := fun _ hx => minD_le hx _
    have hn := mem_range.mp (hU hm)
    have hne' : (reflect (5 * G) U).Nonempty := by
      obtain ⟨x, hx⟩ := hne; exact ⟨_, mem_image_of_mem _ hx⟩
    have h1 := lt_maxSucc ((mem_reflect hU).mpr ⟨(by omega : 5 * G - 1 - minD U (5 * G) < 5 * G),
      by rwa [show 5 * G - 1 - (5 * G - 1 - minD U (5 * G)) = minD U (5 * G) by omega]⟩)
    have h2 := maxSucc_pred_mem hne'
    obtain ⟨h3, h4⟩ := (mem_reflect hU).mp h2
    have := hle _ h4
    have := maxSucc_le (reflect_sub hU)
    omega
  · have he : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst he
    simp [reflect, minD, maxSucc]

theorem cnt_reflect {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) {k : ℕ} (hk : k ≤ n) :
    cnt (reflect n S) (n - k) + cnt S k = S.card := by
  have h := cum_reflect hS ((n - k : ℕ) : ℚ)
  rw [cum_nat, Nat.cast_sub hk, sub_sub_cancel, cum_nat] at h
  have : ((cnt (reflect n S) (n - k) + cnt S k : ℕ) : ℚ) = S.card := by
    push_cast; linarith
  exact_mod_cast this

/-- The exchange swaps the two counts of (20). -/
theorem firstN_reflect (hU : U ⊆ range (5 * G)) (hV : V ⊆ range (5 * G)) :
    firstN G (reflect (5 * G) V) (reflect (5 * G) U) = secondN G U V := by
  have e1 := firstN_eq (G := G) (V := reflect (5 * G) U) (reflect_sub hV)
  have e2 := secondN_eq (G := G) (U := U) (V := V)
  have hd : dOf G (reflect (5 * G) U) = cOf G U := by unfold dOf cOf; rw [wOf_reflect hU]
  have hR : ROf G (reflect (5 * G) U) = 5 * G - cOf G U := by unfold ROf; rw [hd]
  have hc : cOf G U ≤ 5 * G := by have : cOf G U ≤ 2 * G := min_le_right _ _; omega
  have := cnt_reflect hV hc
  rw [hd, hR, reflect_card hV] at e1
  omega

theorem secondN_reflect (hU : U ⊆ range (5 * G)) (hV : V ⊆ range (5 * G)) :
    secondN G (reflect (5 * G) V) (reflect (5 * G) U) = firstN G U V := by
  have e1 := firstN_eq (G := G) (V := V) hU
  have e2 := secondN_eq (G := G) (U := reflect (5 * G) V) (V := reflect (5 * G) U)
  have hc : cOf G (reflect (5 * G) V) = dOf G V := by unfold dOf cOf; rw [uOf_reflect hV]
  have hd : dOf G V ≤ 5 * G := le_trans (min_le_left _ _) wOf_le
  have := cnt_reflect hU (show 5 * G - dOf G V ≤ 5 * G by omega)
  rw [show 5 * G - (5 * G - dOf G V) = dOf G V by omega] at this
  rw [hc] at e2
  unfold ROf at e1
  omega

/-- "Exchange the words so the first count realizes the minimum": (20) gives
`Cut20` for `(U,V)` or for the exchanged pair `(n-1-V, n-1-U)`. -/
theorem cut20_of_choice (h : Choice20 G U V) :
    Cut20 G U V ∨ Cut20 G (reflect (5 * G) V) (reflect (5 * G) U) := by
  obtain ⟨hG, hU, hV, heq⟩ := h
  rcases le_total (firstN G U V) (secondN G U V) with hle | hle
  · left
    exact cut20_of_first hG hU hV (by rw [heq]; exact min_eq_left (by exact_mod_cast hle)) hle
  · right
    refine cut20_of_first hG (reflect_sub hV) (reflect_sub hU) ?_ ?_
    · rw [firstN_reflect hU hV, reflect_card hV, reflect_card hU]
      rw [min_eq_right (by exact_mod_cast hle)] at heq
      linarith
    · rw [firstN_reflect hU hV, secondN_reflect hU hV]; exact hle

/-! ### Monotonicity along the order and the intermediate value argument -/

theorem maxSucc_mono {S T : Finset ℕ} (h : S ⊆ T) : maxSucc S ≤ maxSucc T := by
  by_cases hne : S.Nonempty
  · have := lt_maxSucc (h (maxSucc_pred_mem hne)); omega
  · rw [maxSucc_empty hne]; exact Nat.zero_le _

theorem uOf_mono {S T : Finset ℕ} (hT : T ⊆ range (5 * G)) (h : S ⊆ T) : uOf G T ≤ uOf G S := by
  unfold uOf
  by_cases hne : S.Nonempty
  · exact minD_le (h (minD_mem hne _)) _
  · rw [minD_empty hne]
    by_cases hT' : T.Nonempty
    · exact le_of_lt (mem_range.mp (hT (minD_mem hT' _)))
    · rw [minD_empty hT']

/-- Both counts of (20) are nondecreasing when the unread sets shrink. -/
theorem firstN_mono {U' V' : Finset ℕ} (hU : U' ⊆ U) (hV : V' ⊆ V) :
    firstN G U V ≤ firstN G U' V' := by
  unfold firstN
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_Ico] at hi ⊢
  have := maxSucc_mono hV
  have : ROf G V' ≤ ROf G V := by unfold ROf dOf wOf; omega
  exact ⟨⟨by omega, hi.1.2⟩, fun h => hi.2 (hU h)⟩

theorem secondN_mono {U' V' : Finset ℕ} (hUn : U ⊆ range (5 * G)) (hU : U' ⊆ U) (hV : V' ⊆ V) :
    secondN G U V ≤ secondN G U' V' := by
  unfold secondN
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_Ico] at hi ⊢
  have := uOf_mono hUn hU
  have : cOf G U ≤ cOf G U' := by unfold cOf; omega
  exact ⟨⟨hi.1.1, by omega⟩, fun h => hi.2 (hV h)⟩

/-- Discrete intermediate value theorem for steps of size at most one downwards. -/
theorem discrete_ivt (f : ℕ → ℤ) (N : ℕ) (h0 : 0 ≤ f 0) (hN : f N ≤ 0)
    (hstep : ∀ k < N, f k - 1 ≤ f (k + 1)) : ∃ k ≤ N, f k = 0 := by
  classical
  have hex : ∃ k, f k ≤ 0 := ⟨N, hN⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hN, ?_⟩
  have hk := Nat.find_spec hex
  rcases hm : Nat.find hex with _ | m
  · rw [hm] at hk; omega
  · have hlt : m < Nat.find hex := by omega
    have h1 := Nat.find_min hex hlt
    have hmN : m < N := by have := Nat.find_min' hex hN; omega
    have h2 := hstep m hmN
    rw [hm] at hk
    omega

open MiddleBit in
/-- The unread sets of a reading order `π` after `h` steps, with `y` reflected. -/
def unreadX (π : Order (5 * G)) (h : ℕ) : Finset ℕ := left π h

open MiddleBit in
/-- The reflected unread positions of `y` after `h` steps. -/
def unreadY (π : Order (5 * G)) (h : ℕ) : Finset ℕ := reflect (5 * G) (right π h)

open MiddleBit in
/-- **The choice of cut (20)**: along every reading order of the `2n = 10G`
input bits there is a step `h` at which (20) holds. -/
theorem exists_choice (hG : 0 < G) (π : Order (5 * G)) :
    ∃ h ≤ 2 * (5 * G), Choice20 G (unreadX π h) (unreadY π h) := by
  set N := 2 * (5 * G)
  let f : ℕ → ℤ := fun h =>
    min (firstN G (unreadX π h) (unreadY π h) : ℤ) (secondN G (unreadX π h) (unreadY π h)) -
      ((4 * G : ℤ) - (unreadX π h).card - (unreadY π h).card)
  have hcard : ∀ h, h ≤ N → (unreadX π h).card + (unreadY π h).card = N - h := by
    intro h _
    unfold unreadX unreadY
    rw [reflect_card (right_sub π h)]
    exact unread_card π h
  have hsubX : ∀ h k, h ≤ k → unreadX π k ⊆ unreadX π h := fun h k hk =>
    map_subset_map.mpr (fun _ hi => mem_filter.mpr ⟨mem_univ _, hk.trans (mem_filter.mp hi).2⟩)
  have hsubY : ∀ h k, h ≤ k → unreadY π k ⊆ unreadY π h := fun h k hk =>
    image_subset_image
      (map_subset_map.mpr (fun _ hi => mem_filter.mpr ⟨mem_univ _, hk.trans (mem_filter.mp hi).2⟩))
  obtain ⟨h, hhN, hf⟩ := discrete_ivt f N (by
      have := hcard 0 (Nat.zero_le _)
      simp only [f]
      have : (0 : ℤ) ≤ min (firstN G (unreadX π 0) (unreadY π 0) : ℤ)
          (secondN G (unreadX π 0) (unreadY π 0)) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      omega)
    (by
      have := hcard N le_rfl
      simp only [f]
      have := firstN_le (G := G) (U := unreadX π N) (V := unreadY π N)
      have : min (firstN G (unreadX π N) (unreadY π N) : ℤ) (secondN G (unreadX π N) (unreadY π N))
          ≤ firstN G (unreadX π N) (unreadY π N) := min_le_left _ _
      omega)
    (by
      intro k hk
      have h1 := hcard k (le_of_lt hk)
      have h2 := hcard (k + 1) hk
      have m1 := firstN_mono (G := G) (hsubX k (k + 1) (Nat.le_succ k)) (hsubY k (k + 1) (Nat.le_succ k))
      have m2 := secondN_mono (G := G) (left_sub π k) (hsubX k (k + 1) (Nat.le_succ k))
        (hsubY k (k + 1) (Nat.le_succ k))
      simp only [f]
      have : min (firstN G (unreadX π k) (unreadY π k) : ℤ) (secondN G (unreadX π k) (unreadY π k))
          ≤ min (firstN G (unreadX π (k + 1)) (unreadY π (k + 1)) : ℤ)
            (secondN G (unreadX π (k + 1)) (unreadY π (k + 1))) :=
        min_le_min (by exact_mod_cast m1) (by exact_mod_cast m2)
      omega)
  refine ⟨h, hhN, hG, left_sub π h, reflect_sub (right_sub π h), ?_⟩
  simp only [f] at hf
  omega

open MiddleBit in
/-- **The cut of Section `sec:choose`**: along every reading order there is a
step `h` such that `Cut20` holds for `(U,V)` = (unread `x`, reflected unread `y`)
or, after exchanging the words, for (unread `y`, reflected unread `x`). -/
theorem exists_cut (hG : 0 < G) (π : Order (5 * G)) :
    ∃ h ≤ 2 * (5 * G), Cut20 G (left π h) (reflect (5 * G) (right π h)) ∨
      Cut20 G (right π h) (reflect (5 * G) (left π h)) := by
  obtain ⟨h, hh, hc⟩ := exists_choice hG π
  refine ⟨h, hh, ?_⟩
  rcases cut20_of_choice hc with h1 | h1
  · exact Or.inl h1
  · right
    unfold unreadY unreadX at h1
    rwa [reflect_reflect (right_sub π h)] at h1

/-! ### The facts (21) -/

/-- Equation (21): `0 ≤ q ≤ 2G`, `U(R) = 4G-d-b`, `F ≥ q`, `2G-V(2G) ≥ q`. -/
theorem eq21 (hc : Cut20 G U V) :
    0 ≤ (4 * G : ℤ) - U.card - V.card ∧ (4 * G : ℤ) - U.card - V.card ≤ 2 * G ∧
      (cnt U (ROf G V) : ℤ) = 4 * G - dOf G V - V.card ∧
      (4 * G : ℤ) - U.card - V.card ≤ uOf G U - cnt V (uOf G U) ∧
      (4 * G : ℤ) - U.card - V.card ≤ 2 * G - cnt V (2 * G) := by
  have hd : dOf G V ≤ 5 * G := le_trans (min_le_left _ _) wOf_le
  have hd2 : dOf G V ≤ 2 * G := min_le_right _ _
  have hRn : ROf G V ≤ 5 * G := by unfold ROf; omega
  have htop := countIn_top hc.subU hRn
  have htl := countIn_le U (ROf G V) (5 * G)
  have h5 : 5 * G - ROf G V = dOf G V := by unfold ROf; omega
  have hc1 : cOf G U ≤ uOf G U := min_le_left _ _
  have hc2 : cOf G U ≤ 2 * G := min_le_right _ _
  have hVu := countIn_add (S := V) hc1
  have hVu' := countIn_le V (cOf G U) (uOf G U)
  have hV2 := countIn_add (S := V) hc2
  have hV2' := countIn_le V (cOf G U) (2 * G)
  have := hc.first
  have := hc.first_le
  refine ⟨by omega, by omega, by omega, ?_, by omega⟩
  have : cnt V (uOf G U) ≤ uOf G U := by
    unfold cnt
    calc (V.filter (· < uOf G U)).card ≤ (range (uOf G U)).card :=
          card_le_card fun x hx => mem_range.mpr (mem_filter.mp hx).2
      _ = uOf G U := card_range _
  omega

end SixFifths.Cut
