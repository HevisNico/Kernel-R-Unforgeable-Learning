module

public import SixFifthsCutFlags
public import SixFifthsCutCertR
public import SixFifthsCutCertC
public import SixFifthsCutCertRxy

/-! The finite cut lemma (Lemma `le:cut`) of the six-fifths paper for a cut
`(U,V)` with overlapping ranges `u < D`: at every precision `p` between `p₀`
and `P`, either the counting condition (24) holds or one of the tests of
Proposition `pr:tests` succeeds in one orientation, and (24) holds at `p = P`.
The test failures and all rows of the integer certificate are derived here
from the set-level definitions; the certificate itself is checked in
`SixFifthsCutCert*`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset

variable {G : ℕ} {U V : Finset ℕ} {p : ℕ}

/-! ### Small facts about the cut -/

theorem cast5 : ((5 * G : ℕ) : ℚ) = 5 * (G : ℚ) := by push_cast; ring

theorem cnt_le_self (S : Finset ℕ) (t : ℕ) : cnt S t ≤ t := by
  unfold cnt
  calc (S.filter (· < t)).card ≤ (range t).card :=
        card_le_card fun x hx => mem_range.mpr (mem_filter.mp hx).2
    _ = t := card_range t

/-- `2G ≤ a+b ≤ 4G`, from `0 ≤ q ≤ 2G` in (21). -/
theorem ab_bounds (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    2 * G ≤ U.card + V.card ∧ U.card + V.card ≤ 4 * G := by
  have I := intFacts hc hov
  have := I.top; have := I.top_le; have := I.first; have := I.d_le
  omega

/-- `p₀ ≥ G`, as stated after the definition of `(p₀,P)`. -/
theorem G_le_p (hc : Cut20 G U V) (hov : uOf G U < DOf V)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) : G ≤ p := by
  have := ab_bounds hc hov
  have := le_max_left U.card V.card; have := le_max_right U.card V.card
  unfold capOf at hp0
  split_ifs at hp0 <;> omega

/-- In the original orientation the top `w` positions contain the `q` described
positions outside `U` (the hypothesis `Q = q` of test E). -/
theorem q_le_top (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    4 * G - U.card - V.card ≤ ((Ico (5 * G - wOf G V) (5 * G)).filter (· ∉ U)).card := by
  have I := intFacts hc hov
  rw [card_Ico_not]
  have hDR : 5 * G - wOf G V ≤ ROf G V := by have := I.wD; have := I.Rd; have := I.d_le_w; omega
  have h1 := countIn_top hc.subU (show 5 * G - wOf G V ≤ 5 * G by omega)
  have h2 := countIn_add (S := U) hDR
  have h3 := countIn_le U (5 * G - wOf G V) (ROf G V)
  have := I.top; have := I.top_le; have := I.first; have := I.wD; have := I.Rd; have := I.d_le_w
  omega

/-- In the exchanged orientation the top `u` positions have `F` positions
outside the first word `reflect V` (the hypothesis `Q = F` of test E). -/
theorem F_le_top (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    FOf G U V ≤ ((Ico (5 * G - uOf G U) (5 * G)).filter (· ∉ reflect (5 * G) V)).card := by
  have I := intFacts hc hov
  have hD := D_le hc
  have hcount : ((Ico 0 (uOf G U)).filter (· ∉ V)).card = FOf G U V := by
    rw [card_Ico_not]
    have := countIn_add (S := V) (Nat.zero_le (uOf G U))
    have h00 : cnt V 0 = 0 := by unfold cnt; simp
    unfold FOf
    omega
  rw [← hcount]
  refine card_le_card_of_injOn (fun i => 5 * G - 1 - i) (fun i hi => ?_) (fun i hi j hj h => ?_)
  · simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hi
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, fun h => hi.2 ?_⟩
    have := ((mem_reflect hc.subV).mp h).2
    rwa [show 5 * G - 1 - (5 * G - 1 - i) = i by omega] at this
  · simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hi hj
    simp only at h
    omega

/-- In the exchanged orientation the first minimum is `w`. -/
theorem w_le_reflect (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    ∀ x ∈ reflect (5 * G) V, wOf G V ≤ x := by
  have I := intFacts hc hov
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_reflect hc.subV).mp hx
  have := lt_D h2
  have := I.wD
  omega

/-- In the exchanged orientation the second word lies below `n-u`. -/
theorem reflect_add_u (hc : Cut20 G U V) :
    ∀ x ∈ reflect (5 * G) U, x + uOf G U < 5 * G := by
  intro x hx
  obtain ⟨h1, h2⟩ := (mem_reflect hc.subU).mp hx
  have := u_le (G := G) h2
  omega

/-! ### Failure of the tests -/

theorem nH {n : ℕ} {U V : Finset ℕ} (h : ¬AnyTest n G p U V) (R : ℕ) : ¬TestH n p R U V :=
  fun h' => h (Or.inr (Or.inl ⟨R, h'⟩))

theorem nE {n : ℕ} {U V : Finset ℕ} (h : ¬AnyTest n G p U V) (L w Q : ℕ) :
    ¬TestE n G p L w Q U V :=
  fun h' => h (Or.inr (Or.inr (Or.inl ⟨L, w, Q, h'⟩)))

theorem nL {n : ℕ} {U V : Finset ℕ} (h : ¬AnyTest n G p U V) (z u : ℕ) : ¬TestL n G p z u U V :=
  fun h' => h (Or.inr (Or.inr (Or.inr ⟨z, u, h'⟩)))

section Tests

variable (hc : Cut20 G U V)
include hc

/-- Code `P`, original orientation. -/
theorem tPo (hpn : p ≤ 5 * G) (ho : ¬AnyTest (5 * G) G p U V) :
    FailH p (U.card - cum U p - cum V p + cum V (2 * p)) :=
  failP hc.subU hc.subV hpn (nH ho p)

/-- Code `T`, original orientation. -/
theorem tTo (hpn : p ≤ 5 * G) (ho : ¬AnyTest (5 * G) G p U V) : FailH p (U.card - cum U ((p : ℚ) / 2)) :=
  failT hc.subU hpn (nH ho _)

/-- Code `U`, original orientation. -/
theorem tUo (hov : uOf G U < DOf V) (ho : ¬AnyTest (5 * G) G p U V) :
    FailU p U.card (uOf G U) (cum V ((uOf G U : ℚ) + p)) (cum V (2 * (p : ℚ) - uOf G U))
      (cum V (uOf G U)) :=
  failU hc.subU hc.subV (intFacts hc hov).u_le_n (fun _ hx => u_le hx) (nH ho)

/-- Code `P`, exchanged orientation. -/
theorem tPe (hpn : p ≤ 5 * G) (he : ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U)) :
    FailH p (cum U (5 * (G : ℚ) - p) - cum U (5 * (G : ℚ) - 2 * p) + cum V (5 * (G : ℚ) - p)) := by
  have h := failP (reflect_sub hc.subV) (reflect_sub hc.subU) hpn (nH he p)
  simp only [reflect_card hc.subV, cum_reflect hc.subV, cum_reflect hc.subU, cast5] at h
  unfold FailH at h ⊢
  linarith

/-- Code `T`, exchanged orientation. -/
theorem tTe (hpn : p ≤ 5 * G) (he : ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U)) :
    FailH p (cum V (5 * (G : ℚ) - (p : ℚ) / 2)) := by
  have h := failT (reflect_sub hc.subV) hpn (nH he _)
  simp only [reflect_card hc.subV, cum_reflect hc.subV, cast5] at h
  unfold FailH at h ⊢
  linarith

/-- Code `U`, exchanged orientation: the first minimum is `w`. -/
theorem tUe (hov : uOf G U < DOf V)
    (he : ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U)) :
    FailU p V.card (wOf G V) (U.card - cum U (5 * (G : ℚ) - (wOf G V + p)))
      (U.card - cum U (5 * (G : ℚ) - (2 * p - wOf G V))) (U.card - cum U (5 * (G : ℚ) - wOf G V)) := by
  have hw : wOf G V ≤ 5 * G := by have := (intFacts hc hov).wD; omega
  have h := failU (reflect_sub hc.subV) (reflect_sub hc.subU) hw (w_le_reflect hc hov) (nH he)
  simp only [reflect_card hc.subV, cum_reflect hc.subU, cast5] at h
  exact h

end Tests

/-- Code `E` in the original orientation with endpoint `v` and `Q = q`. -/
theorem tEo (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfx : FlagXAt G U V p)
    (ho : ¬AnyTest (5 * G) G p U V) :
    FailE (5 * (G : ℚ)) G p (vOf G U V p) (wOf G V) (4 * (G : ℚ) - U.card - V.card)
      (U.card - cum U p) (V.card - cum V (vOf G U V p)) := by
  obtain ⟨-, -, hr, hid, -, hvD⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
  have I := intFacts hc hov
  have hab := ab_bounds hc hov
  have h := failE (L := vOf G U V p) (w := wOf G V) (Q := 4 * G - U.card - V.card) hc.subU hc.subV
    (by unfold vOf; omega) (by unfold vOf; have := I.wD; omega)
    (fun x hx => by have := lt_D hx; have := I.wD; omega) (q_le_top hc hov)
    (nE ho _ _ _)
  have hq : ((4 * G - U.card - V.card : ℕ) : ℚ) = 4 * (G : ℚ) - U.card - V.card := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  simp only [cast5, hq] at h
  exact h

/-- Code `X` in the original orientation with endpoint `v` and minimum `u`. -/
theorem tXo (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfx : FlagXAt G U V p)
    (ho : ¬AnyTest (5 * G) G p U V) :
    FailL G p (vOf G U V p) (uOf G U) (cum U (vOf G U V p)) (V.card - cum V (vOf G U V p)) := by
  obtain ⟨-, -, hr, hid, -, hvD⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
  have hD := D_le hc
  exact failL hc.subV (by unfold vOf; omega) (by unfold vOf; omega) (fun _ hx => u_le hx)
    (nL ho _ _)

/-- Code `E` in the exchanged orientation with endpoint `n-l` and `Q = F`. -/
theorem tEe (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfy : FlagYAt G U V p)
    (he : ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U)) :
    FailE (5 * (G : ℚ)) G p (5 * (G : ℚ) - lOf G U V p) (uOf G U)
      (uOf G U - cum V (uOf G U)) (cum V (5 * (G : ℚ) - p)) (cum U (lOf G U V p)) := by
  obtain ⟨-, -, hul, hid, hjt, htn, -⟩ := yGap hc.subU (u_mem hc hov) hfy
  have hF : ((FOf G U V : ℕ) : ℚ) = (uOf G U : ℚ) - cum V (uOf G U) := by
    unfold FOf
    rw [Nat.cast_sub (cnt_le_self V _), cum_nat]
  have hl : ((5 * G - lOf G U V p : ℕ) : ℚ) = 5 * (G : ℚ) - lOf G U V p := by
    unfold lOf
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h := failE (L := 5 * G - lOf G U V p) (w := uOf G U) (Q := FOf G U V)
    (reflect_sub hc.subV) (reflect_sub hc.subU) (by unfold lOf; omega) (by unfold lOf; omega)
    (reflect_add_u hc) (F_le_top hc hov) (nE he _ _ _)
  simp only [hl, hF, reflect_card hc.subV, reflect_card hc.subU, cum_reflect hc.subV,
    cum_reflect hc.subU, cast5, sub_sub_cancel] at h
  exact h

/-- Code `X` in the exchanged orientation with endpoint `n-l` and minimum `w`. -/
theorem tXe (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hfy : FlagYAt G U V p)
    (he : ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U)) :
    FailL G p (5 * (G : ℚ) - lOf G U V p) (wOf G V) (V.card - cum V (lOf G U V p))
      (cum U (lOf G U V p)) := by
  obtain ⟨-, -, hul, hid, hjt, htn, -⟩ := yGap hc.subU (u_mem hc hov) hfy
  have hl : ((5 * G - lOf G U V p : ℕ) : ℚ) = 5 * (G : ℚ) - lOf G U V p := by
    unfold lOf
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h := failL (U := reflect (5 * G) V) (L := 5 * G - lOf G U V p) (u0 := wOf G V)
    (reflect_sub hc.subU) (by unfold lOf; omega) (by omega) (w_le_reflect hc hov) (nL he _ _)
  simp only [hl, reflect_card hc.subU, cum_reflect hc.subV, cum_reflect hc.subU, cast5,
    sub_sub_cancel] at h
  exact h

/-! ### The eight rows of Table 1 -/

theorem flags_exch (hnt : ¬SomeTest (5 * G) G p U V) :
    ¬AnyTest (5 * G) G p U V ∧ ¬AnyTest (5 * G) G p (reflect (5 * G) V) (reflect (5 * G) U) :=
  ⟨fun h => hnt (Or.inl h), fun h => hnt (Or.inr h)⟩

theorem prange (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) :
    PRange p U.card V.card (capOf G V) := by
  have := le_max_left U.card V.card; have := le_max_right U.card V.card
  unfold PRange
  rcases hp0 with h | h
  · left
    constructor
    · have : (U.card : ℚ) ≤ p := by exact_mod_cast (by omega : U.card ≤ p)
      linarith
    · have : (V.card : ℚ) ≤ p := by exact_mod_cast (by omega : V.card ≤ p)
      linarith
  · right
    have : ((capOf G V : ℕ) : ℚ) ≤ ((2 * p : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    linarith

section Cases

variable (hc : Cut20 G U V) (hov : uOf G U < DOf V)
include hc hov

/-- Case R (`w ≤ 2G`): rows `PU`, `UTE`, `UE`, `PXE` of Table 1. -/
theorem caseR (hR : wOf G V ≤ 2 * G) (hp4 : p ≤ 4 * G)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) (hnc : ¬CountAt G U V p)
    (hnt : ¬SomeTest (5 * G) G p U V) : False := by
  have I := intFacts hc hov
  have hpG := G_le_p hc hov hp0
  have hpn : p ≤ 5 * G := by omega
  obtain ⟨ho, he⟩ := flags_exch hnt
  have hX := cumFn5 hc.subU
  have hY := cumFn5 hc.subV
  have hF := frameR hc hov hR
  have hcase : (wOf G V : ℚ) ≤ 2 * G := by exact_mod_cast hR
  have hpGq : (G : ℚ) ≤ p := by exact_mod_cast hpG
  have hp4q : (p : ℚ) ≤ 4 * G := by exact_mod_cast hp4
  have hpr : PRange p U.card V.card (5 * (G : ℚ)) := by
    have := prange hp0
    unfold capOf at this
    rw [ite_eq_left hR] at this
    push_cast at this
    exact this
  have hd : dOf G V = wOf G V := min_eq_left hR
  have hcf := countFail hc hov hnc
  rw [hd] at hcf
  have hRq : (ROf G V : ℚ) = 5 * G - wOf G V := by
    unfold ROf; rw [hd, Nat.cast_sub (by have := I.wD; omega)]; push_cast; ring
  have hDq := cast_D hc
  by_cases hfx : FlagXAt G U V p <;> by_cases hfy : FlagYAt G U V p
  · have hfewx := fewX hc hov hpG hp0
    have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysRxy G U.card V.card (uOf G U) (wOf G V) p (rOf G U V p) (vOf G U V p)
      (lOf G U V p) (tOf G U V p) (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hpr (flagX hc hov hfx hfewx)
      (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf (tPo hc hpn ho) (tXo hc hov hfx ho) (tEo hc hov hfx ho)
      (tPe hc hpn he) (tXe hc hov hfy he) (tEe hc hov hfy he)
  · have hfewx := fewX hc hov hpG hp0
    exact CutCert.sysRx G U.card V.card (uOf G U) (wOf G V) p (rOf G U V p) (vOf G U V p)
      ((p : ℚ) / 2) (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hpr (flagX hc hov hfx hfewx)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf (by ring) (tTo hc hpn ho) (tUo hc hov ho) (tEo hc hov hfx ho)
      (tTe hc hpn he) (tUe hc hov he)
  · have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysRy G U.card V.card (uOf G U) (wOf G V) p
      (lOf G U V p) (tOf G U V p) (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hpr (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf (tUo hc hov ho) (tUe hc hov he) (tEe hc hov hfy he)
  · exact CutCert.sysR0 G U.card V.card (uOf G U) (wOf G V) p
      (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hpr
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf (tPo hc hpn ho) (tUo hc hov ho) (tPe hc hpn he) (tUe hc hov he)

/-- Case R at the endpoint `p = P = 4G`. -/
theorem caseR_end (hR : wOf G V ≤ 2 * G) (hnc : ¬CountAt G U V (4 * G)) : False := by
  have I := intFacts hc hov
  have hp0 : max U.card V.card ≤ 4 * G ∨ capOf G V ≤ 2 * (4 * G) := by
    right; unfold capOf; split_ifs; omega
  have hpG := G_le_p hc hov hp0
  have hX := cumFn5 hc.subU
  have hY := cumFn5 hc.subV
  have hF := frameR hc hov hR
  have hcase : (wOf G V : ℚ) ≤ 2 * G := by exact_mod_cast hR
  have hpGq : (G : ℚ) ≤ ((4 * G : ℕ) : ℚ) := by exact_mod_cast hpG
  have hp4q : ((4 * G : ℕ) : ℚ) ≤ 4 * G := by push_cast; rfl
  have hend : ((4 * G : ℕ) : ℚ) = 4 * G := by push_cast; rfl
  have hd : dOf G V = wOf G V := min_eq_left hR
  have hcf := countFail hc hov hnc
  rw [hd] at hcf
  have hRq : (ROf G V : ℚ) = 5 * G - wOf G V := by
    unfold ROf; rw [hd, Nat.cast_sub (by have := I.wD; omega)]; push_cast; ring
  have hDq := cast_D hc
  by_cases hfx : FlagXAt G U V (4 * G) <;> by_cases hfy : FlagYAt G U V (4 * G)
  · have hfewx := fewX hc hov hpG hp0
    have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysRxy_end G U.card V.card (uOf G U) (wOf G V) (4 * G : ℕ)
      (rOf G U V (4 * G)) (vOf G U V (4 * G)) (lOf G U V (4 * G)) (tOf G U V (4 * G))
      (sOf G U V (4 * G)) (hOf G U V (4 * G)) (iOf G U V (4 * G)) (jOf G U V (4 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hend (flagX hc hov hfx hfewx)
      (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf
  · have hfewx := fewX hc hov hpG hp0
    exact CutCert.sysRx_end G U.card V.card (uOf G U) (wOf G V) (4 * G : ℕ)
      (rOf G U V (4 * G)) (vOf G U V (4 * G))
      (sOf G U V (4 * G)) (hOf G U V (4 * G)) (iOf G U V (4 * G)) (jOf G U V (4 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hend (flagX hc hov hfx hfewx)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf
  · have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysRy_end G U.card V.card (uOf G U) (wOf G V) (4 * G : ℕ)
      (lOf G U V (4 * G)) (tOf G U V (4 * G))
      (sOf G U V (4 * G)) (hOf G U V (4 * G)) (iOf G U V (4 * G)) (jOf G U V (4 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hend (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf
  · exact CutCert.sysR0_end G U.card V.card (uOf G U) (wOf G V) (4 * G : ℕ)
      (sOf G U V (4 * G)) (hOf G U V (4 * G)) (iOf G U V (4 * G)) (jOf G U V (4 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hend
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf

/-- Case C (`w > 2G`): rows `PU`, `P`, `PE`, `P` of Table 1. -/
theorem caseC (hC : 2 * G < wOf G V) (hp2 : p ≤ 2 * G)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) (hnc : ¬CountAt G U V p)
    (hnt : ¬SomeTest (5 * G) G p U V) : False := by
  have hpG := G_le_p hc hov hp0
  have hpn : p ≤ 5 * G := by omega
  obtain ⟨ho, he⟩ := flags_exch hnt
  have hX := cumFn5 hc.subU
  have hY := cumFn5 hc.subV
  have hF := frameC hc hov hC
  have hcase : 2 * (G : ℚ) ≤ wOf G V := by exact_mod_cast le_of_lt hC
  have hpGq : (G : ℚ) ≤ p := by exact_mod_cast hpG
  have hp4q : (p : ℚ) ≤ 4 * G := by exact_mod_cast (by omega : p ≤ 4 * G)
  have hp2q : (p : ℚ) ≤ 2 * G := by exact_mod_cast hp2
  have hpr : PRange p U.card V.card (4 * (G : ℚ)) := by
    have := prange hp0
    unfold capOf at this
    rw [ite_eq_right (by omega)] at this
    push_cast at this
    exact this
  have hd : dOf G V = 2 * G := min_eq_right (le_of_lt hC)
  have hcf := countFail hc hov hnc
  rw [hd] at hcf
  push_cast at hcf
  have hRq : (ROf G V : ℚ) = 3 * G := by
    unfold ROf; rw [hd, Nat.cast_sub (by omega)]; push_cast; ring
  have hDq := cast_D hc
  by_cases hfx : FlagXAt G U V p <;> by_cases hfy : FlagYAt G U V p
  · have hfewx := fewX hc hov hpG hp0
    have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysCxy G U.card V.card (uOf G U) (wOf G V) p (rOf G U V p) (vOf G U V p)
      (lOf G U V p) (tOf G U V p) (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hpr (flagX hc hov hfx hfewx)
      (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf (tPo hc hpn ho) (tPe hc hpn he)
  · have hfewx := fewX hc hov hpG hp0
    exact CutCert.sysCx G U.card V.card (uOf G U) (wOf G V) p (rOf G U V p) (vOf G U V p)
      (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hpr (flagX hc hov hfx hfewx)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf (tPo hc hpn ho) (tPe hc hpn he)
  · have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysCy G U.card V.card (uOf G U) (wOf G V) p
      (lOf G U V p) (tOf G U V p) (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hpr (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf (tPo hc hpn ho) (tPe hc hpn he) (tEe hc hov hfy he)
  · exact CutCert.sysC0 G U.card V.card (uOf G U) (wOf G V) p
      (sOf G U V p) (hOf G U V p) (iOf G U V p) (jOf G U V p)
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hpr
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf (tPo hc hpn ho) (tUo hc hov ho) (tPe hc hpn he) (tUe hc hov he)

/-- Case C at the endpoint `p = P = 2G`. -/
theorem caseC_end (hC : 2 * G < wOf G V) (hnc : ¬CountAt G U V (2 * G)) : False := by
  have hp0 : max U.card V.card ≤ 2 * G ∨ capOf G V ≤ 2 * (2 * G) := by
    right; unfold capOf; split_ifs <;> omega
  have hpG := G_le_p hc hov hp0
  have hX := cumFn5 hc.subU
  have hY := cumFn5 hc.subV
  have hF := frameC hc hov hC
  have hcase : 2 * (G : ℚ) ≤ wOf G V := by exact_mod_cast le_of_lt hC
  have hpGq : (G : ℚ) ≤ ((2 * G : ℕ) : ℚ) := by exact_mod_cast hpG
  have hp4q : ((2 * G : ℕ) : ℚ) ≤ 4 * G := by push_cast; linarith [(Nat.cast_nonneg G : (0 : ℚ) ≤ G)]
  have hp2q : ((2 * G : ℕ) : ℚ) ≤ 2 * G := by push_cast; rfl
  have hend : ((2 * G : ℕ) : ℚ) = 2 * G := by push_cast; rfl
  have hd : dOf G V = 2 * G := min_eq_right (le_of_lt hC)
  have hd' : ((dOf G V : ℕ) : ℚ) = 2 * G := by rw [hd]; push_cast; rfl
  have hcf := countFail hc hov hnc
  rw [hd'] at hcf
  have hRq : (ROf G V : ℚ) = 3 * G := by
    unfold ROf; rw [hd, Nat.cast_sub (by omega)]; push_cast; ring
  have hDq := cast_D hc
  by_cases hfx : FlagXAt G U V (2 * G) <;> by_cases hfy : FlagYAt G U V (2 * G)
  · have hfewx := fewX hc hov hpG hp0
    have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysCxy_end G U.card V.card (uOf G U) (wOf G V) (2 * G : ℕ)
      (rOf G U V (2 * G)) (vOf G U V (2 * G)) (lOf G U V (2 * G)) (tOf G U V (2 * G))
      (sOf G U V (2 * G)) (hOf G U V (2 * G)) (iOf G U V (2 * G)) (jOf G U V (2 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hend (flagX hc hov hfx hfewx)
      (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf
  · have hfewx := fewX hc hov hpG hp0
    exact CutCert.sysCx_end G U.card V.card (uOf G U) (wOf G V) (2 * G : ℕ)
      (rOf G U V (2 * G)) (vOf G U V (2 * G))
      (sOf G U V (2 * G)) (hOf G U V (2 * G)) (iOf G U V (2 * G)) (jOf G U V (2 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hend (flagX hc hov hfx hfewx)
      (by rw [s_formula hc hov, xLow_card_flag hc hov hfx hfewx, hRq, hDq])
      (i_flag hov hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf
  · have hfewy := fewY hc hov hpG hp0
    exact CutCert.sysCy_end G U.card V.card (uOf G U) (wOf G V) (2 * G : ℕ)
      (lOf G U V (2 * G)) (tOf G U V (2 * G))
      (sOf G U V (2 * G)) (hOf G U V (2 * G)) (iOf G U V (2 * G)) (jOf G U V (2 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hend (flagY hc hov hfy hfewy)
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_flag hc hov hfy hfewy])
      (j_flag hc hov hfy) hcf
  · exact CutCert.sysC0_end G U.card V.card (uOf G U) (wOf G V) (2 * G : ℕ)
      (sOf G U V (2 * G)) (hOf G U V (2 * G)) (iOf G U V (2 * G)) (jOf G U V (2 * G))
      (cum U) (cum V) hX hY hF hcase hpGq hp4q hp2q hend
      (by rw [s_formula hc hov, xLow_card_noflag hfx, hRq, hDq])
      (i_noflag hfx)
      (by rw [h_formula hc hov, yHigh_card_noflag hfy])
      (j_noflag hfy) hcf

end Cases

/-! ### The finite cut lemma -/

/-- **Lemma `le:cut`**, main part. Let `(U,V)` be a cut chosen as in (20) with
overlapping ranges `u < D`, and `p` an integer precision with `p₀ ≤ p ≤ P`, where
`p ≥ p₀` means `max(a,b) ≤ p` or `p` is at least half the cap (`5G` in case R,
`4G` in case C). Then the counting condition (24) holds, or one of the tests
of Proposition `pr:tests` succeeds in the original or exchanged orientation. -/
theorem finite_cut_lemma (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hpP : p ≤ POf G V)
    (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p) :
    CountAt G U V p ∨ SomeTest (5 * G) G p U V := by
  by_contra hcon
  rw [not_or] at hcon
  unfold POf at hpP
  by_cases hR : wOf G V ≤ 2 * G
  · rw [ite_eq_left hR] at hpP
    exact caseR hc hov hR hpP hp0 hcon.1 hcon.2
  · rw [ite_eq_right hR] at hpP
    exact caseC hc hov (by omega) hpP hp0 hcon.1 hcon.2

/-- **Lemma `le:cut`**, endpoint: at `p = P` counting succeeds. -/
theorem finite_cut_endpoint (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    CountAt G U V (POf G V) := by
  by_contra hnc
  unfold POf at hnc
  by_cases hR : wOf G V ≤ 2 * G
  · rw [ite_eq_left hR] at hnc
    exact caseR_end hc hov hR hnc
  · rw [ite_eq_right hR] at hnc
    exact caseC_end hc hov (by omega) hnc

end SixFifths
