module

public import SixFifthsCutFrame

/-! The counts `s,h`, the flags and the covers (22), (23) in the overlapping
case of the six-fifths paper, and the counting condition (24). -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

section Defs

variable (G : ℕ) (U V : Finset ℕ) (p : ℕ)

/-- `s`: hidden `x` digits other than the `q` described ones in `[R,n)`. -/
def sOf : ℕ := ((Hx (5 * G) p U V).filter (· < ROf G V)).card

/-- `h`: all hidden `y` digits. -/
def hOf : ℕ := (Hy (5 * G) p U V).card

/-- Flag x: a hidden `x` digit below `D`. -/
def FlagXAt : Prop := (xLow (5 * G) p (DOf V) U V).Nonempty

/-- Flag y: a hidden reflected `y` digit at or above `u`. -/
def FlagYAt : Prop := (yHigh (5 * G) p (uOf G U) U V).Nonempty

/-- `r` of (22). -/
def rOf : ℕ := gapR (5 * G) p (DOf V) U V
/-- `v` of (22). -/
def vOf : ℕ := gapV (5 * G) p (DOf V) U V
/-- `l` of (22). -/
def lOf : ℕ := gapL (5 * G) p (uOf G U) U V
/-- `t` of (22). -/
def tOf : ℕ := gapT (5 * G) p (uOf G U) U V

open scoped Classical in
/-- `i = z - r = v - p - r` of (22), zero without flag x. -/
def iOf : ℕ := if FlagXAt G U V p then vOf G U V p - p - rOf G U V p else 0

open scoped Classical in
/-- `j = t - m = t - (l + p)` of (22), zero without flag y. -/
def jOf : ℕ := if FlagYAt G U V p then tOf G U V p - (lOf G U V p + p) else 0

/-- The counting condition (24): `min{h+2s, h+i+w-d, s+u+j} ≤ p`. -/
def CountOK (p s h i j u w d : ℕ) : Prop :=
  min (h + 2 * s) (min (h + i + (w - d)) (s + u + j)) ≤ p

/-- (24) at precision `p` for the cut `(U,V)`. -/
def CountAt : Prop :=
  CountOK p (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p) (uOf G U) (wOf G V) (dOf G V)

end Defs

section Facts

variable {G : ℕ} {U V : Finset ℕ} {p : ℕ}

/-- At most one long gap of `V` below `D`. -/
theorem fewX (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hpG : G ≤ p)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) : DOf V < V.card + 2 * p + 2 := by
  have I := intFacts hc hov
  have := I.top; have := I.top_le; have := I.first; have := I.wD; have := I.d_le_w
  unfold capOf at hp0
  split_ifs at hp0 with hR
  · rcases hp0 with h | h
    · have := le_max_left U.card V.card; have := le_max_right U.card V.card; omega
    omega
  rcases hp0 with h | h
  · have := le_max_left U.card V.card; have := le_max_right U.card V.card; omega
  omega

/-- At most one long gap of `U` at or above `u`. -/
theorem fewY (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hpG : G ≤ p)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) : 5 * G < U.card + uOf G U + 2 * p + 2 := by
  have I := intFacts hc hov
  have := I.top; have := I.top_le; have := I.first; have := I.first_le; have := I.Vu
  have := I.c_le_u; have := I.wD; have := I.d_le_w; have := I.d_cases
  unfold capOf at hp0
  split_ifs at hp0 with hR
  · rcases hp0 with h | h
    · have := le_max_left U.card V.card; have := le_max_right U.card V.card; omega
    omega
  rcases hp0 with h | h
  · have := le_max_left U.card V.card; have := le_max_right U.card V.card; omega
  have : dOf G V = 2 * G := min_eq_right (by omega)
  omega

/-- Flag x: steps 3 and 4 for the gap `[r,v)`. -/
theorem flagX (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfx : FlagXAt G U V p)
    (hfew : DOf V < V.card + 2 * p + 2) :
    FlagX G V.card (wOf G V) p (rOf G U V p) (vOf G U V p) (cum U) (cum V) := by
  obtain ⟨-, hvV, hr, hid, hemp, hvD⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
  obtain ⟨hcard, hle⟩ := xLow_card hc.subV (fun _ hx => lt_D hx) (D_pred_mem hov) hfx hfew
  have hpos := hfx.card_pos
  have eD := cast_D hc
  unfold rOf vOf
  set r := gapR (5 * G) p (DOf V) U V
  set v := gapV (5 * G) p (DOf V) U V
  set i0 := xFirst (5 * G) p (DOf V) U V
  have hvp : ((v - p : ℕ) : ℚ) = v - p := Nat.cast_sub (by omega)
  have hrv : (r : ℚ) + p < v := by exact_mod_cast (show r + p < v by omega)
  have hz : ((v : ℤ) - p - r - cnt U (v - p) + cnt U r) = (xLow (5 * G) p (DOf V) U V).card := by
    omega
  have hzq := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hzq
  have hgap : (v - r) + V.card ≤ DOf V := by
    have := pack (lo := 0) (hi := DOf V) (A := Ico r v) (B := V)
      (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
      (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, lt_D hx⟩)
      (disjoint_left.mpr fun x hx hx' => hemp x hx' (mem_Ico.mp hx))
    simpa using this
  have htail := countIn_add (S := V) (show v ≤ DOf V by omega)
  rw [cnt_D] at htail
  have htail' := countIn_le V v (DOf V)
  refine ⟨Nat.cast_nonneg _, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (v : ℚ) ≤ DOf V := by exact_mod_cast (show v ≤ DOf V by omega)
    linarith
  · rw [← hvp, cum_nat, cum_nat, hvp]
    have : (1 : ℚ) ≤ (xLow (5 * G) p (DOf V) U V).card := by exact_mod_cast hpos
    linarith
  · rw [cum_nat, cum_nat, cnt_eq_of_none (by omega) hemp]
  · rw [← hvp]; exact cum_mono U (by rw [hvp]; linarith)
  · have : ((v - r + V.card : ℕ) : ℚ) ≤ DOf V := by exact_mod_cast hgap
    rw [Nat.cast_add, Nat.cast_sub (by omega)] at this
    linarith
  · rw [cum_nat]
    have : ((V.card - cnt V v : ℕ) : ℚ) ≤ ((DOf V - v : ℕ) : ℚ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (cnt_le V v), Nat.cast_sub (by omega)] at this
    linarith

/-- Flag y: steps 3 and 4 for the gap `[l,t)`. -/
theorem flagY (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfy : FlagYAt G U V p)
    (hfew : 5 * G < U.card + uOf G U + 2 * p + 2) :
    FlagY G U.card (uOf G U) p (lOf G U V p) (tOf G U V p) (hOf G U V p) (cum U) (cum V) := by
  have huU := u_mem hc hov
  have hule : ∀ x ∈ U, uOf G U ≤ x := fun _ hx => u_le hx
  obtain ⟨hmem, hl1, hul, hid, hjt, htn, hemp⟩ := yGap hc.subU huU hfy
  obtain ⟨hcard, hle⟩ := yHigh_card hc.subU huU hule hfy hfew
  have hpos := hfy.card_pos
  unfold lOf tOf
  set l := gapL (5 * G) p (uOf G U) U V
  set t := gapT (5 * G) p (uOf G U) U V
  set j0 := yFirst (5 * G) p (uOf G U) U V
  set u := uOf G U
  have hj0n : j0 < 5 * G := (mem_Hy.mp (mem_filter.mp hmem).1).1
  have hz : ((t : ℤ) - (l + p) - cnt V t + cnt V (l + p)) = (yHigh (5 * G) p u U V).card := by
    omega
  have hzq := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hzq
  have hlp : cum V ((l : ℚ) + p) = cnt V (l + p) := by rw [← cum_nat]; push_cast; ring_nf
  have hgap : (t - l) + U.card ≤ 5 * G - u := by
    have := pack (lo := u) (hi := 5 * G) (A := Ico l t) (B := U)
      (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
      (fun x hx => mem_Ico.mpr ⟨hule x hx, mem_range.mp (hc.subU hx)⟩)
      (disjoint_left.mpr fun x hx hx' => hemp x hx' (mem_Ico.mp hx))
    simpa using this
  have hpack : U.card + p + cnt V u + hOf G U V p ≤ 5 * G := by
    have := pack4 (lo := 0) (hi := 5 * G) (A := U) (B := Ico l (l + p))
      (C := V.filter (· < u)) (E := Hy (5 * G) p U V)
      (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, mem_range.mp (hc.subU hx)⟩)
      (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
      (fun x hx => by
        have := (mem_filter.mp hx).2
        exact mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)
      (fun x hx => mem_Ico.mpr ⟨Nat.zero_le _, (mem_Hy.mp hx).1⟩)
      (disjoint_left.mpr fun x hx hx' => hemp x hx (by simp only [mem_Ico] at hx'; omega))
      (disjoint_left.mpr fun x hx hx' => by have := hule x hx; have := (mem_filter.mp hx').2; omega)
      (disjoint_left.mpr fun x hx hx' => (mem_Hy.mp hx').2.2 x hx ⟨le_rfl, by omega⟩)
      (disjoint_left.mpr fun x hx hx' => by simp only [mem_Ico] at hx; have := (mem_filter.mp hx').2; omega)
      (disjoint_left.mpr fun x hx hx' => by
        simp only [mem_Ico] at hx
        exact (mem_Hy.mp hx').2.2 (l - 1) hl1 ⟨by omega, by omega⟩)
      (disjoint_left.mpr fun x hx hx' => (mem_Hy.mp hx').2.1 (mem_filter.mp hx).1)
    simp only [Nat.card_Ico] at this
    unfold hOf cnt
    omega
  refine ⟨by exact_mod_cast le_of_lt hul, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (l : ℚ) + p < t := by exact_mod_cast (show l + p < t by omega)
    linarith
  · have : (t : ℚ) ≤ ((5 * G : ℕ) : ℚ) := by exact_mod_cast htn
    push_cast at this; exact this
  · rw [hlp, cum_nat]
    have : (1 : ℚ) ≤ (yHigh (5 * G) p u U V).card := by exact_mod_cast hpos
    linarith
  · rw [cum_nat, cum_nat, cnt_eq_of_none (by omega) hemp]
  · exact cum_mono V (by
      have : (l : ℚ) + p < t := by exact_mod_cast (show l + p < t by omega)
      linarith)
  · have : ((t - l + U.card : ℕ) : ℚ) ≤ ((5 * G - u : ℕ) : ℚ) := by exact_mod_cast hgap
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  · rw [cum_nat]
    have : ((U.card + p + cnt V u + hOf G U V p : ℕ) : ℚ) ≤ ((5 * G : ℕ) : ℚ) := by
      exact_mod_cast hpack
    push_cast at this
    linarith

/-- (23) for `s`, with `|xLow|` the hidden `x` digits below `D`. -/
theorem s_formula (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    (sOf G U V p : ℚ) = (xLow (5 * G) p (DOf V) U V).card + (((ROf G V : ℕ) : ℚ) - DOf V) -
      cum U (ROf G V) + cum U (DOf V) := by
  have I := intFacts hc hov
  have hDR : DOf V ≤ ROf G V := by have := I.wD; have := I.Rd; have := I.d_le_w; omega
  have hRn : ROf G V ≤ 5 * G := by have := I.Rd; omega
  have hsplit := card_filter_add_card_filter_not (s := (Hx (5 * G) p U V).filter (· < ROf G V))
    (fun i => i < DOf V)
  have e1 : ((Hx (5 * G) p U V).filter (· < ROf G V)).filter (fun i => i < DOf V) =
      xLow (5 * G) p (DOf V) U V := by
    ext i; simp only [xLow, mem_filter]; constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have e2 : ((Hx (5 * G) p U V).filter (· < ROf G V)).filter (fun i => ¬i < DOf V) =
      (Ico (DOf V) (ROf G V)).filter (· ∉ U) := by
    ext i; simp only [mem_filter, mem_Ico, mem_Hx]; constructor
    · rintro ⟨⟨⟨-, h2, -⟩, h4⟩, h5⟩; exact ⟨⟨by omega, h4⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by omega, h3, fun x hx ⟨h4, _⟩ => by have := lt_D hx; omega⟩, h2⟩, by omega⟩
  rw [e1, e2, card_Ico_not] at hsplit
  have h3 := countIn_add (S := U) hDR
  have h4 := countIn_le U (DOf V) (ROf G V)
  rw [cum_nat, cum_nat]
  unfold sOf
  have : ((Hx (5 * G) p U V).filter (· < ROf G V)).card + cnt U (ROf G V) =
      (xLow (5 * G) p (DOf V) U V).card + (ROf G V - DOf V) + cnt U (DOf V) := by omega
  have := congrArg (Nat.cast : ℕ → ℚ) this
  push_cast [Nat.cast_sub hDR] at this
  linarith

/-- (23) for `h`. -/
theorem h_formula (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    (hOf G U V p : ℚ) = (yHigh (5 * G) p (uOf G U) U V).card +
      ((uOf G U : ℚ) - cum V (uOf G U)) := by
  have I := intFacts hc hov
  have hsplit := card_filter_add_card_filter_not (s := Hy (5 * G) p U V) (fun j => uOf G U ≤ j)
  have e2 : (Hy (5 * G) p U V).filter (fun j => ¬uOf G U ≤ j) = (Ico 0 (uOf G U)).filter (· ∉ V) := by
    ext j; simp only [mem_filter, mem_Ico, mem_Hy]; constructor
    · rintro ⟨⟨-, h2, -⟩, h4⟩; exact ⟨⟨Nat.zero_le _, by omega⟩, h2⟩
    · rintro ⟨⟨-, h1⟩, h2⟩
      refine ⟨⟨by have := I.u_le_n; omega, h2, fun x hx ⟨h3, _⟩ => ?_⟩, by omega⟩
      have := u_le (G := G) hx; omega
  rw [e2, card_Ico_not] at hsplit
  have h0 : countIn V 0 (uOf G U) = cnt V (uOf G U) := by
    have := countIn_add (S := V) (Nat.zero_le (uOf G U))
    have h00 : cnt V 0 = 0 := by unfold cnt; simp
    omega
  have hle := countIn_le V 0 (uOf G U)
  rw [cum_nat]
  unfold hOf
  unfold yHigh
  have : (Hy (5 * G) p U V).card + cnt V (uOf G U) =
      ((Hy (5 * G) p U V).filter (fun j => uOf G U ≤ j)).card + uOf G U := by omega
  have := congrArg (Nat.cast : ℕ → ℚ) this
  push_cast at this
  linarith

theorem i_flag (hov : uOf G U < DOf V) (hfx : FlagXAt G U V p) :
    (iOf G U V p : ℚ) = vOf G U V p - p - rOf G U V p := by
  obtain ⟨-, -, hr, hid, -, -⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
  unfold iOf; rw [ite_eq_left hfx]
  unfold vOf rOf
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

theorem i_noflag (hfx : ¬FlagXAt G U V p) : (iOf G U V p : ℚ) = 0 := by
  unfold iOf; rw [ite_eq_right hfx]; simp

theorem j_flag (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfy : FlagYAt G U V p) :
    (jOf G U V p : ℚ) = tOf G U V p - (lOf G U V p + p) := by
  obtain ⟨-, -, -, hid, hjt, -, -⟩ := yGap hc.subU (u_mem hc hov) hfy
  unfold jOf; rw [ite_eq_left hfy]
  unfold tOf lOf
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem j_noflag (hfy : ¬FlagYAt G U V p) : (jOf G U V p : ℚ) = 0 := by
  unfold jOf; rw [ite_eq_right hfy]; simp

theorem xLow_card_noflag (hfx : ¬FlagXAt G U V p) : ((xLow (5 * G) p (DOf V) U V).card : ℚ) = 0 := by
  unfold FlagXAt at hfx
  rw [not_nonempty_iff_eq_empty.mp hfx]; simp

theorem yHigh_card_noflag (hfy : ¬FlagYAt G U V p) :
    ((yHigh (5 * G) p (uOf G U) U V).card : ℚ) = 0 := by
  unfold FlagYAt at hfy
  rw [not_nonempty_iff_eq_empty.mp hfy]; simp

theorem xLow_card_flag (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfx : FlagXAt G U V p)
    (hfew : DOf V < V.card + 2 * p + 2) :
    ((xLow (5 * G) p (DOf V) U V).card : ℚ) =
      vOf G U V p - p - rOf G U V p - cum U (vOf G U V p - p) + cum U (rOf G U V p) := by
  obtain ⟨-, -, hr, hid, -, -⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
  obtain ⟨hcard, hle⟩ := xLow_card hc.subV (fun _ hx => lt_D hx) (D_pred_mem hov) hfx hfew
  unfold vOf rOf
  have hvp : ((gapV (5 * G) p (DOf V) U V - p : ℕ) : ℚ) = gapV (5 * G) p (DOf V) U V - p :=
    Nat.cast_sub (by omega)
  rw [← hvp, cum_nat, cum_nat, hvp]
  have hz : ((gapV (5 * G) p (DOf V) U V : ℤ) - p - gapR (5 * G) p (DOf V) U V -
      cnt U (gapV (5 * G) p (DOf V) U V - p) + cnt U (gapR (5 * G) p (DOf V) U V)) =
      (xLow (5 * G) p (DOf V) U V).card := by omega
  have hzq := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hzq
  linarith

theorem yHigh_card_flag (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfy : FlagYAt G U V p)
    (hfew : 5 * G < U.card + uOf G U + 2 * p + 2) :
    ((yHigh (5 * G) p (uOf G U) U V).card : ℚ) =
      tOf G U V p - (lOf G U V p + p) - cum V (tOf G U V p) + cum V (lOf G U V p + p) := by
  have huU := u_mem hc hov
  obtain ⟨-, -, -, hid, hjt, -, -⟩ := yGap hc.subU huU hfy
  obtain ⟨hcard, hle⟩ := yHigh_card hc.subU huU (fun _ hx => u_le hx) hfy hfew
  unfold tOf lOf
  have hlp : cum V ((gapL (5 * G) p (uOf G U) U V : ℚ) + p) =
      cnt V (gapL (5 * G) p (uOf G U) U V + p) := by rw [← cum_nat]; push_cast; ring_nf
  rw [hlp, cum_nat]
  have hz : ((gapT (5 * G) p (uOf G U) U V : ℤ) - (gapL (5 * G) p (uOf G U) U V + p) -
      cnt V (gapT (5 * G) p (uOf G U) U V) + cnt V (gapL (5 * G) p (uOf G U) U V + p)) =
      (yHigh (5 * G) p (uOf G U) U V).card := by omega
  have hzq := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hzq
  linarith

/-- Failure of (24), with `s,h ≥ 0`. -/
theorem countFail (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hn : ¬CountAt G U V p) :
    CountFail p (uOf G U) (wOf G V) (dOf G V) (sOf G U V p) (hOf G U V p) (iOf G U V p)
      (jOf G U V p) := by
  have I := intFacts hc hov
  unfold CountAt CountOK at hn
  simp only [not_le, lt_min_iff] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  have hwd : ((wOf G V - dOf G V : ℕ) : ℚ) = wOf G V - dOf G V := Nat.cast_sub I.d_le_w
  refine ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · exact_mod_cast h1
  · have : (p : ℚ) < ((hOf G U V p + iOf G U V p + (wOf G V - dOf G V) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast [hwd] at this
    linarith
  · exact_mod_cast h3

end Facts

end SixFifths.Cut
