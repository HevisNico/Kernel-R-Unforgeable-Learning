module

public import SixFifthsCutCount

/-! Hidden digits and long gaps at one precision (Section "Finding a cut in
an arbitrary order", the overlapping case). `U` holds the unread ordinary
positions of `x` and `V` the unread positions of `y` reflected by
`i ↦ n-1-i`, as in (1). -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

/-- `min S`, or `dflt` for the empty set. -/
def minD (S : Finset ℕ) (dflt : ℕ) : ℕ := if h : S.Nonempty then S.min' h else dflt

/-- `1 + max S`, or `0` for the empty set. -/
def maxSucc (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.max' h + 1 else 0

theorem minD_mem {S : Finset ℕ} (h : S.Nonempty) (d : ℕ) : minD S d ∈ S := by
  unfold minD; rw [dite_eq_left h]; exact min'_mem S h

theorem minD_le {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (d : ℕ) : minD S d ≤ x := by
  unfold minD; rw [dite_eq_left ⟨x, hx⟩]; exact min'_le S x hx

theorem minD_empty {S : Finset ℕ} (h : ¬S.Nonempty) (d : ℕ) : minD S d = d := by
  unfold minD; rw [dite_eq_right h]

theorem lt_maxSucc {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x < maxSucc S := by
  unfold maxSucc; rw [dite_eq_left ⟨x, hx⟩]; exact Nat.lt_succ_of_le (le_max' S x hx)

theorem maxSucc_pred_mem {S : Finset ℕ} (h : S.Nonempty) : maxSucc S - 1 ∈ S := by
  unfold maxSucc; rw [dite_eq_left h, Nat.add_sub_cancel]; exact max'_mem S h

theorem maxSucc_empty {S : Finset ℕ} (h : ¬S.Nonempty) : maxSucc S = 0 := by
  unfold maxSucc; rw [dite_eq_right h]

theorem maxSucc_le {S : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) : maxSucc S ≤ n := by
  by_cases h : S.Nonempty
  · have := mem_range.mp (hS (maxSucc_pred_mem h))
    have := lt_maxSucc (maxSucc_pred_mem h)
    omega
  rw [maxSucc_empty h]; exact Nat.zero_le n

/-- The hidden `x` digits `H_x = I \ (U ∪ (V - {0,...,p}))` of (1). -/
def Hx (n p : ℕ) (U V : Finset ℕ) : Finset ℕ :=
  (range n).filter fun i => i ∉ U ∧ ∀ v ∈ V, ¬(i ≤ v ∧ v ≤ i + p)

/-- The hidden reflected `y` digits `H_y = I \ (V ∪ (U + {0,...,p}))` of (1). -/
def Hy (n p : ℕ) (U V : Finset ℕ) : Finset ℕ :=
  (range n).filter fun j => j ∉ V ∧ ∀ x ∈ U, ¬(x ≤ j ∧ j ≤ x + p)

theorem mem_Hx {n p : ℕ} {U V : Finset ℕ} {i : ℕ} :
    i ∈ Hx n p U V ↔ i < n ∧ i ∉ U ∧ ∀ v ∈ V, ¬(i ≤ v ∧ v ≤ i + p) := by
  simp [Hx]

theorem mem_Hy {n p : ℕ} {U V : Finset ℕ} {j : ℕ} :
    j ∈ Hy n p U V ↔ j < n ∧ j ∉ V ∧ ∀ x ∈ U, ¬(x ≤ j ∧ j ≤ x + p) := by
  simp [Hy]

/-! ### Counting helpers -/

theorem countIn_eq_filter (S : Finset ℕ) (lo hi : ℕ) :
    countIn S lo hi = ((Ico lo hi).filter (· ∈ S)).card := by
  unfold countIn
  congr 1
  ext i
  simp only [mem_filter, mem_Ico]
  tauto

theorem card_Ico_not (S : Finset ℕ) {lo hi : ℕ} :
    ((Ico lo hi).filter (· ∉ S)).card = (hi - lo) - countIn S lo hi := by
  rw [countIn_eq_filter]
  have := card_filter_add_card_filter_not (s := Ico lo hi) (fun i => i ∈ S)
  rw [Nat.card_Ico] at this
  omega

theorem countIn_le (S : Finset ℕ) (lo hi : ℕ) : countIn S lo hi ≤ hi - lo := by
  rw [countIn_eq_filter]
  exact (card_filter_le _ _).trans (Nat.card_Ico lo hi).le

/-- Two disjoint sets inside `[lo,hi)`. -/
theorem pack {A B : Finset ℕ} {lo hi : ℕ} (hA : A ⊆ Ico lo hi) (hB : B ⊆ Ico lo hi)
    (hd : Disjoint A B) : A.card + B.card ≤ hi - lo := by
  rw [← card_union_of_disjoint hd, ← Nat.card_Ico]
  exact card_le_card (union_subset hA hB)

/-- Three pairwise disjoint sets inside `[lo,hi)`. -/
theorem pack3 {A B C : Finset ℕ} {lo hi : ℕ} (hA : A ⊆ Ico lo hi) (hB : B ⊆ Ico lo hi)
    (hC : C ⊆ Ico lo hi) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    A.card + B.card + C.card ≤ hi - lo := by
  have := pack (union_subset hA hB) hC (disjoint_union_left.mpr ⟨hAC, hBC⟩)
  rwa [card_union_of_disjoint hAB] at this

/-- Four pairwise disjoint sets inside `[lo,hi)`. -/
theorem pack4 {A B C E : Finset ℕ} {lo hi : ℕ} (hA : A ⊆ Ico lo hi) (hB : B ⊆ Ico lo hi)
    (hC : C ⊆ Ico lo hi) (hE : E ⊆ Ico lo hi) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAE : Disjoint A E) (hBC : Disjoint B C) (hBE : Disjoint B E) (hCE : Disjoint C E) :
    A.card + B.card + C.card + E.card ≤ hi - lo := by
  have := pack3 (union_subset hA hB) hC hE (disjoint_union_left.mpr ⟨hAC, hBC⟩)
    (disjoint_union_left.mpr ⟨hAE, hBE⟩) hCE
  rwa [card_union_of_disjoint hAB] at this

theorem countIn_of_none {S : Finset ℕ} {lo hi : ℕ} (h : ∀ x ∈ S, ¬(lo ≤ x ∧ x < hi)) :
    countIn S lo hi = 0 := by
  unfold countIn
  rw [card_eq_zero, filter_eq_empty_iff]
  exact h

theorem cnt_eq_of_none {S : Finset ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (h : ∀ x ∈ S, ¬(lo ≤ x ∧ x < hi)) : cnt S hi = cnt S lo := by
  have := countIn_add (S := S) hle
  rw [countIn_of_none h] at this
  omega

/-! ### The long gap of `V` below `D` (flag x) -/

section GapX

variable {n p D : ℕ} {U V : Finset ℕ}

/-- Hidden `x` digits below `D`. -/
def xLow (n p D : ℕ) (U V : Finset ℕ) : Finset ℕ := (Hx n p U V).filter (· < D)

/-- The first hidden `x` digit below `D`. -/
def xFirst (n p D : ℕ) (U V : Finset ℕ) : ℕ := minD (xLow n p D U V) 0

/-- `v`: the element of `V` ending the gap of the first hidden `x` digit. -/
def gapV (n p D : ℕ) (U V : Finset ℕ) : ℕ := minD (V.filter (xFirst n p D U V < ·)) n

/-- `r`: one past the element of `V` preceding that gap, or zero. -/
def gapR (n p D : ℕ) (U V : Finset ℕ) : ℕ := maxSucc (V.filter (· < xFirst n p D U V))

structure XGap (n p D : ℕ) (U V : Finset ℕ) (r v i0 : ℕ) : Prop where
  first : i0 ∈ xLow n p D U V
  v_mem : v ∈ V
  r_le : r ≤ i0
  hid : i0 + p < v
  empty : ∀ x ∈ V, ¬(r ≤ x ∧ x < v)
  v_lt : v < D

theorem xGap (hVD : ∀ x ∈ V, x < D) (hDV : D - 1 ∈ V) (hne : (xLow n p D U V).Nonempty) :
    XGap n p D U V (gapR n p D U V) (gapV n p D U V) (xFirst n p D U V) := by
  set i0 := xFirst n p D U V with hi0
  have hmem : i0 ∈ xLow n p D U V := minD_mem hne 0
  obtain ⟨hHx, hiD⟩ := mem_filter.mp hmem
  obtain ⟨-, -, hhid⟩ := mem_Hx.mp hHx
  have hiV : i0 ∉ V := fun h => hhid i0 h ⟨le_rfl, by omega⟩
  have hlt : i0 < D - 1 := by
    rcases Nat.lt_or_ge i0 (D - 1) with h | h
    · exact h
    exact absurd (show i0 = D - 1 by omega ▸ hDV) hiV
  have hne' : (V.filter (i0 < ·)).Nonempty := ⟨D - 1, mem_filter.mpr ⟨hDV, hlt⟩⟩
  have hvmem := minD_mem hne' n
  have hv := (mem_filter.mp hvmem)
  refine ⟨hmem, hv.1, ?_, ?_, ?_, hVD _ hv.1⟩
  · by_cases h : (V.filter (· < i0)).Nonempty
    · have := mem_filter.mp (maxSucc_pred_mem h)
      unfold gapR; rw [← hi0]; omega
    unfold gapR; rw [← hi0, maxSucc_empty h]; exact Nat.zero_le _
  · have := hhid _ hv.1
    unfold gapV; rw [← hi0]
    omega
  · intro x hx ⟨h1, h2⟩
    rcases lt_trichotomy x i0 with h | h | h
    · have := lt_maxSucc (mem_filter.mpr ⟨hx, h⟩ : x ∈ V.filter (· < i0))
      unfold gapR at h1; rw [← hi0] at h1; omega
    · exact hiV (h ▸ hx)
    · have := minD_le (mem_filter.mpr ⟨hx, h⟩ : x ∈ V.filter (i0 < ·)) n
      unfold gapV at h2; rw [← hi0] at h2; omega

/-- At most one long gap: under `D < |V|+2p+2`, all hidden `x` digits below `D`
lie in `[r,v-p)`, and every position of `[r,v-p)` outside `U` is hidden. -/
theorem xLow_eq (hVn : V ⊆ range n) (hVD : ∀ x ∈ V, x < D) (hDV : D - 1 ∈ V)
    (hne : (xLow n p D U V).Nonempty) (hfew : D < V.card + 2 * p + 2) :
    xLow n p D U V = (Ico (gapR n p D U V) (gapV n p D U V - p)).filter (· ∉ U) := by
  obtain ⟨hmem, hvV, hr, hid, hemp, hvD⟩ := xGap hVD hDV hne
  set r := gapR n p D U V
  set v := gapV n p D U V
  set i0 := xFirst n p D U V
  have hvn := mem_range.mp (hVn hvV)
  ext i
  simp only [xLow, mem_filter, mem_Ico]
  constructor
  · rintro ⟨hi, hiD⟩
    obtain ⟨hin, hiU, hhid⟩ := mem_Hx.mp hi
    have hfirst : i0 ≤ i := minD_le (mem_filter.mpr ⟨hi, hiD⟩) 0
    refine ⟨⟨by omega, ?_⟩, hiU⟩
    by_contra hcon
    rcases Nat.lt_or_ge i v with h | h
    · exact hhid v hvV ⟨by omega, by omega⟩
    -- a second long gap: `[r,v)`, `[i,i+p]` and `V` are disjoint in `[0,D)`
    have hiV : i ∉ V := fun h' => hhid i h' ⟨le_rfl, by omega⟩
    have hDV' : i < D - 1 := by
      rcases Nat.lt_or_ge i (D - 1) with h' | h'
      · exact h'
      exact absurd (show i = D - 1 by omega ▸ hDV) hiV
    have hhi : i + p < D - 1 := by
      by_contra h'
      exact hhid (D - 1) hDV ⟨by omega, by omega⟩
    have := pack3 (lo := 0) (hi := D) (A := Ico r v) (B := Icc i (i + p)) (C := V)
      (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
      (fun x hx => by simp only [mem_Ico, mem_Icc] at hx ⊢; omega)
      (fun x hx => by simp only [mem_Ico]; exact ⟨Nat.zero_le _, hVD x hx⟩)
      (disjoint_left.mpr fun x hx hx' => by simp only [mem_Ico, mem_Icc] at hx hx'; omega)
      (disjoint_left.mpr fun x hx hx' => hemp x hx' (by simpa only [mem_Ico] using hx))
      (disjoint_left.mpr fun x hx hx' => hhid x hx' (by simpa only [mem_Icc] using hx))
    simp only [Nat.card_Ico, Nat.card_Icc] at this
    omega
  rintro ⟨⟨h1, h2⟩, hiU⟩
  refine ⟨mem_Hx.mpr ⟨by omega, hiU, fun x hx ⟨h3, h4⟩ => hemp x hx ⟨by omega, by omega⟩⟩, by omega⟩

theorem xLow_card (hVn : V ⊆ range n) (hVD : ∀ x ∈ V, x < D) (hDV : D - 1 ∈ V)
    (hne : (xLow n p D U V).Nonempty) (hfew : D < V.card + 2 * p + 2) :
    (xLow n p D U V).card + (cnt U (gapV n p D U V - p) - cnt U (gapR n p D U V)) =
      gapV n p D U V - p - gapR n p D U V ∧
    cnt U (gapR n p D U V) ≤ cnt U (gapV n p D U V - p) := by
  obtain ⟨-, -, hr, hid, -, -⟩ := xGap hVD hDV hne
  rw [xLow_eq hVn hVD hDV hne hfew, card_Ico_not]
  have h1 := countIn_add (S := U) (show gapR n p D U V ≤ gapV n p D U V - p by omega)
  have h2 := countIn_le U (gapR n p D U V) (gapV n p D U V - p)
  constructor <;> omega

end GapX

/-! ### The long gap of `U` at or above `u` (flag y) -/

section GapY

variable {n p u : ℕ} {U V : Finset ℕ}

/-- Hidden reflected `y` digits at or above `u`. -/
def yHigh (n p u : ℕ) (U V : Finset ℕ) : Finset ℕ := (Hy n p U V).filter (u ≤ ·)

/-- The first hidden `y` digit at or above `u`. -/
def yFirst (n p u : ℕ) (U V : Finset ℕ) : ℕ := minD (yHigh n p u U V) 0

/-- `l`: one past the element of `U` preceding that gap. -/
def gapL (n p u : ℕ) (U V : Finset ℕ) : ℕ := maxSucc (U.filter (· < yFirst n p u U V))

/-- `t`: the element of `U` ending that gap, or `n`. -/
def gapT (n p u : ℕ) (U V : Finset ℕ) : ℕ := minD (U.filter (yFirst n p u U V < ·)) n

structure YGap (n p u : ℕ) (U V : Finset ℕ) (l t j0 : ℕ) : Prop where
  first : j0 ∈ yHigh n p u U V
  l_pred : l - 1 ∈ U
  u_lt_l : u < l
  hid : l + p ≤ j0
  lt_t : j0 < t
  t_le : t ≤ n
  empty : ∀ x ∈ U, ¬(l ≤ x ∧ x < t)

theorem yGap (hUn : U ⊆ range n) (hu : u ∈ U) (hne : (yHigh n p u U V).Nonempty) :
    YGap n p u U V (gapL n p u U V) (gapT n p u U V) (yFirst n p u U V) := by
  set j0 := yFirst n p u U V with hj0
  have hmem : j0 ∈ yHigh n p u U V := minD_mem hne 0
  obtain ⟨hHy, hju⟩ := mem_filter.mp hmem
  obtain ⟨hjn, -, hhid⟩ := mem_Hy.mp hHy
  have hlt : u < j0 := by
    rcases Nat.lt_or_ge u j0 with h | h
    · exact h
    exact absurd ⟨hju, by omega⟩ (hhid u hu)
  have hne' : (U.filter (· < j0)).Nonempty := ⟨u, mem_filter.mpr ⟨hu, hlt⟩⟩
  have hpred := mem_filter.mp (maxSucc_pred_mem hne')
  have hlt' := lt_maxSucc (mem_filter.mpr ⟨hu, hlt⟩ : u ∈ U.filter (· < j0))
  have hpos : 0 < maxSucc (U.filter (· < j0)) := by omega
  have ht : j0 < gapT n p u U V ∧ gapT n p u U V ≤ n := by
    by_cases h : (U.filter (j0 < ·)).Nonempty
    · have := mem_filter.mp (minD_mem h n)
      have := mem_range.mp (hUn this.1)
      unfold gapT; rw [← hj0]; omega
    unfold gapT; rw [← hj0, minD_empty h]; omega
  refine ⟨hmem, ?_, ?_, ?_, ht.1, ht.2, ?_⟩
  · unfold gapL; rw [← hj0]; exact hpred.1
  · unfold gapL; rw [← hj0]; omega
  · have := hhid _ hpred.1
    unfold gapL; rw [← hj0]; omega
  · intro x hx ⟨h1, h2⟩
    rcases lt_trichotomy x j0 with h | h | h
    · have := lt_maxSucc (mem_filter.mpr ⟨hx, h⟩ : x ∈ U.filter (· < j0))
      unfold gapL at h1; rw [← hj0] at h1; omega
    · exact hhid x hx ⟨by omega, by omega⟩
    · have := minD_le (mem_filter.mpr ⟨hx, h⟩ : x ∈ U.filter (j0 < ·)) n
      unfold gapT at h2; rw [← hj0] at h2; omega

/-- At most one long gap: under `n-u < |U|+2p+2` and `U ⊆ [u,n)`, all hidden `y`
digits at or above `u` lie in `[l+p,t)`, and every position of `[l+p,t)` outside
`V` is hidden. -/
theorem yHigh_eq (hUn : U ⊆ range n) (hu : u ∈ U) (huU : ∀ x ∈ U, u ≤ x)
    (hne : (yHigh n p u U V).Nonempty) (hfew : n < U.card + u + 2 * p + 2) :
    yHigh n p u U V = (Ico (gapL n p u U V + p) (gapT n p u U V)).filter (· ∉ V) := by
  obtain ⟨hmem, hl1, hul, hid, hjt, htn, hemp⟩ := yGap hUn hu hne
  set l := gapL n p u U V
  set t := gapT n p u U V
  set j0 := yFirst n p u U V
  ext j
  simp only [yHigh, mem_filter, mem_Ico]
  constructor
  · rintro ⟨hj, hju⟩
    obtain ⟨hjn, hjV, hhid⟩ := mem_Hy.mp hj
    have hfirst : j0 ≤ j := minD_le (mem_filter.mpr ⟨hj, hju⟩) 0
    by_cases hjt' : j < t
    · refine ⟨⟨?_, hjt'⟩, hjV⟩
      by_contra h
      exact hhid (l - 1) hl1 ⟨by omega, by omega⟩
    exfalso
    -- a second long gap: `[l,t)`, `[j-p,j]` and `U` are disjoint in `[u,n)`
    have htU : t ∈ U := by
      by_cases h : (U.filter (j0 < ·)).Nonempty
      · exact (mem_filter.mp (minD_mem h n)).1
      have : t = n := minD_empty h n
      omega
    have hjt2 : t + p < j := by
      by_contra h
      exact hhid t htU ⟨by omega, by omega⟩
    have := pack3 (lo := u) (hi := n) (A := Ico l t) (B := Icc (j - p) j) (C := U)
      (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
      (fun x hx => by simp only [mem_Ico, mem_Icc] at hx ⊢; omega)
      (fun x hx => by simp only [mem_Ico]; exact ⟨huU x hx, mem_range.mp (hUn hx)⟩)
      (disjoint_left.mpr fun x hx hx' => by simp only [mem_Ico, mem_Icc] at hx hx'; omega)
      (disjoint_left.mpr fun x hx hx' => hemp x hx' (by simpa only [mem_Ico] using hx))
      (disjoint_left.mpr fun x hx hx' => by
        simp only [mem_Icc] at hx
        exact hhid x hx' ⟨by omega, by omega⟩)
    simp only [Nat.card_Ico, Nat.card_Icc] at this
    omega
  rintro ⟨⟨h1, h2⟩, hjV⟩
  refine ⟨mem_Hy.mpr ⟨by omega, hjV, fun x hx ⟨h3, h4⟩ => ?_⟩, by omega⟩
  rcases Nat.lt_or_ge x l with h | h
  · have : x ≤ l - 1 := by omega
    by_cases hxl : x = l - 1
    · omega
    have := hemp x hx
    omega
  exact hemp x hx ⟨h, by omega⟩

theorem yHigh_card (hUn : U ⊆ range n) (hu : u ∈ U) (huU : ∀ x ∈ U, u ≤ x)
    (hne : (yHigh n p u U V).Nonempty) (hfew : n < U.card + u + 2 * p + 2) :
    (yHigh n p u U V).card + (cnt V (gapT n p u U V) - cnt V (gapL n p u U V + p)) =
      gapT n p u U V - (gapL n p u U V + p) ∧
    cnt V (gapL n p u U V + p) ≤ cnt V (gapT n p u U V) := by
  obtain ⟨-, -, -, hid, hjt, -, -⟩ := yGap hUn hu hne
  rw [yHigh_eq hUn hu huU hne hfew, card_Ico_not]
  have h1 := countIn_add (S := V) (show gapL n p u U V + p ≤ gapT n p u U V by omega)
  have h2 := countIn_le V (gapL n p u U V + p) (gapT n p u U V)
  constructor <;> omega

end GapY

end SixFifths.Cut
