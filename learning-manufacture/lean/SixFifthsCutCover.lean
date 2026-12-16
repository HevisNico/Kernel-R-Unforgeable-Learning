module

public import SixFifthsCutLemma

/-! The interface between the cut and Lemma `le:cost` (cost of hidden digits):
the interval covers behind the counting condition (24), and the conclusion of
the overlapping case (last precision at which (24) fails). -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

/-- A cover of `S` by the two intervals `[a₁,b₁)` and `[a₂,b₂)`. -/
def Cover2 (S : Finset ℕ) (a1 b1 a2 b2 : ℕ) : Prop :=
  ∀ i ∈ S, (a1 ≤ i ∧ i < b1) ∨ (a2 ≤ i ∧ i < b2)

/-- The hypotheses of Lemma `le:cost` for some cost `λ ≤ p` in its table, at
precision `p`, for the remaining hidden positions `Sx` of the first word
(ordinary coordinates, all strictly below `n-p`) and `Sy` of the second word.
The four alternatives are the costs `h+2s`, `h+L_x` (cover below `n-p`),
`s+L_y`, and `h+L+2s₀` (one interval below `n-p` missing `s₀` positions). -/
def CostAt (n p : ℕ) (Sx Sy : Finset ℕ) : Prop :=
  (∀ i ∈ Sx, i + p < n) ∧
    (Sy.card + 2 * Sx.card ≤ p ∨
      (∃ a1 b1 a2 b2, Cover2 Sx a1 b1 a2 b2 ∧ b1 + p ≤ n ∧ b2 + p ≤ n ∧
        Sy.card + ((b1 - a1) + (b2 - a2)) ≤ p) ∨
      (∃ a1 b1 a2 b2, Cover2 Sy a1 b1 a2 b2 ∧ Sx.card + ((b1 - a1) + (b2 - a2)) ≤ p) ∨
      (∃ a b, b + p ≤ n ∧ Sy.card + (b - a) + 2 * (Sx.filter fun i => ¬(a ≤ i ∧ i < b)).card ≤ p))

section Defs

variable (G : ℕ) (U V : Finset ℕ) (p : ℕ)

/-- The remaining hidden `x` digits: those other than the `q` described ones in `[R,n)`. -/
def remX : Finset ℕ := (Hx (5 * G) p U V).filter (· < ROf G V)

/-- All hidden (reflected) `y` digits. -/
def hidY : Finset ℕ := Hy (5 * G) p U V

/-- Counting succeeds at precision `p` (Lemma `le:cost` applies with some cost `≤ p`). -/
def CountsAt : Prop := CostAt (5 * G) p (remX G U V p) (hidY G U V p)

end Defs

variable {G : ℕ} {U V : Finset ℕ} {p : ℕ}

theorem remX_card : (remX G U V p).card = sOf G U V p := rfl

theorem hidY_card : (hidY G U V p).card = hOf G U V p := rfl

section Overlap

variable (hc : Cut20 G U V) (hov : uOf G U < DOf V)
  (hpP : p ≤ POf G V) (hp0 : max U.card V.card ≤ p ∨ capOf G V ≤ 2 * p)
include hc hov hp0

/-- Cover of the remaining `x` digits by `[r,v-p)` and `[D,R)`. -/
theorem remX_cover :
    ∀ i ∈ remX G U V p, (FlagXAt G U V p ∧ rOf G U V p ≤ i ∧ i + p < vOf G U V p) ∨
      (DOf V ≤ i ∧ i < ROf G V) := by
  intro i hi
  obtain ⟨hiH, hiR⟩ := mem_filter.mp hi
  by_cases hiD : i < DOf V
  · left
    have hx : i ∈ xLow (5 * G) p (DOf V) U V := mem_filter.mpr ⟨hiH, hiD⟩
    have hfx : FlagXAt G U V p := ⟨i, hx⟩
    have hfew := fewX hc hov (G_le_p hc hov hp0) hp0
    rw [xLow_eq hc.subV (fun _ hx => lt_D hx) (D_pred_mem hov) hfx hfew] at hx
    obtain ⟨hx1, -⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_Ico.mp hx1
    exact ⟨hfx, h1, by unfold vOf; omega⟩
  · right; exact ⟨by omega, hiR⟩

/-- Cover of the hidden `y` digits by `[0,u)` and `[l+p,t)`. -/
theorem hidY_cover :
    ∀ j ∈ hidY G U V p, j < uOf G U ∨
      (FlagYAt G U V p ∧ lOf G U V p + p ≤ j ∧ j < tOf G U V p) := by
  intro j hj
  by_cases hju : j < uOf G U
  · exact Or.inl hju
  right
  have hy : j ∈ yHigh (5 * G) p (uOf G U) U V := mem_filter.mpr ⟨hj, by omega⟩
  have hfy : FlagYAt G U V p := ⟨j, hy⟩
  have hfew := fewY hc hov (G_le_p hc hov hp0) hp0
  rw [yHigh_eq hc.subU (u_mem hc hov) (fun _ hx => u_le hx) hfy hfew] at hy
  obtain ⟨hy1, -⟩ := mem_filter.mp hy
  obtain ⟨h1, h2⟩ := mem_Ico.mp hy1
  exact ⟨hfy, h1, h2⟩

include hpP in
/-- Every remaining `x` digit is below `n-p`. -/
theorem remX_below : ∀ i ∈ remX G U V p, i + p < 5 * G := by
  have I := intFacts hc hov
  intro i hi
  rcases remX_cover hc hov hp0 i hi with ⟨hfx, -, h⟩ | ⟨h1, h2⟩
  · obtain ⟨-, -, -, -, -, hvD⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
    have := D_le hc
    unfold vOf at h
    omega
  · have := I.wD; have := I.Rd; have := I.d_cases
    unfold POf at hpP
    split_ifs at hpP with hR
    · have : dOf G V = wOf G V := min_eq_left hR
      omega
    · have : dOf G V = 2 * G := min_eq_right (by omega)
      omega

include hpP in
/-- **(24) suffices for counting** ("By Lemma `le:cost` counting succeeds whenever
(24)"): the three terms of (24) are the costs `h+2s`, `h+L_x` with the cover
`[r,v-p) ∪ [D,R)` and `s+L_y` with the cover `[0,u) ∪ [l+p,t)`. -/
theorem counts_of_count (hcount : CountAt G U V p) : CountsAt G U V p := by
  have I := intFacts hc hov
  have hp5 : p ≤ 5 * G := by unfold POf at hpP; split_ifs at hpP <;> omega
  refine ⟨remX_below hc hov hpP hp0, ?_⟩
  unfold CountAt CountOK at hcount
  rw [remX_card, hidY_card]
  rcases le_total (hOf G U V p + 2 * sOf G U V p)
      (min (hOf G U V p + iOf G U V p + (wOf G V - dOf G V))
        (sOf G U V p + uOf G U + jOf G U V p)) with h1 | h1
  · left; rw [min_eq_left h1] at hcount; exact hcount
  rw [min_eq_right h1] at hcount
  rcases le_total (hOf G U V p + iOf G U V p + (wOf G V - dOf G V))
      (sOf G U V p + uOf G U + jOf G U V p) with h2 | h2
  · rw [min_eq_left h2] at hcount
    right; left
    -- the cover `[r,v-p) ∪ [D,R)` of length `i + (w-d)`, both pieces below `n-p`
    have hRD : ROf G V - DOf V = wOf G V - dOf G V := by
      have := I.wD; have := I.Rd; unfold ROf; omega
    have hRp : DOf V = ROf G V ∨ ROf G V + p ≤ 5 * G := by
      have := I.wD; have := I.Rd; have := I.d_cases
      unfold POf at hpP
      split_ifs at hpP with hR
      · left; have : dOf G V = wOf G V := min_eq_left hR; omega
      · right; have : dOf G V = 2 * G := min_eq_right (by omega); omega
    by_cases hfx : FlagXAt G U V p
    · obtain ⟨-, -, hr, hid, -, hvD⟩ := xGap (fun _ hx => lt_D hx) (D_pred_mem hov) hfx
      have hD := D_le hc
      have hi : iOf G U V p = vOf G U V p - p - rOf G U V p := by
        unfold iOf; rw [ite_eq_left hfx]
      rcases hRp with hRp | hRp
      · refine ⟨rOf G U V p, vOf G U V p - p, 0, 0, fun i hi' => ?_, by unfold vOf; omega,
          by omega, by rw [hi] at hcount; omega⟩
        rcases remX_cover hc hov hp0 i hi' with ⟨-, h3, h4⟩ | ⟨h3, h4⟩
        · left; exact ⟨h3, by omega⟩
        · omega
      · refine ⟨rOf G U V p, vOf G U V p - p, DOf V, ROf G V, fun i hi' => ?_,
          by unfold vOf; omega, hRp, by rw [hi] at hcount; rw [hRD]; omega⟩
        rcases remX_cover hc hov hp0 i hi' with ⟨-, h3, h4⟩ | ⟨h3, h4⟩
        · left; exact ⟨h3, by omega⟩
        · right; exact ⟨h3, h4⟩
    · have hi : iOf G U V p = 0 := by unfold iOf; rw [ite_eq_right hfx]
      rcases hRp with hRp | hRp
      · refine ⟨0, 0, 0, 0, fun i hi' => ?_, by omega, by omega, by rw [hi] at hcount; omega⟩
        rcases remX_cover hc hov hp0 i hi' with ⟨h3, -⟩ | ⟨h3, h4⟩
        · exact absurd h3 hfx
        · omega
      · refine ⟨0, 0, DOf V, ROf G V, fun i hi' => ?_, by omega, hRp,
          by rw [hi] at hcount; rw [hRD]; omega⟩
        rcases remX_cover hc hov hp0 i hi' with ⟨h3, -⟩ | ⟨h3, h4⟩
        · exact absurd h3 hfx
        · right; exact ⟨h3, h4⟩
  · rw [min_eq_right h2] at hcount
    right; right; left
    -- the cover `[0,u) ∪ [l+p,t)` of length `u + j`
    by_cases hfy : FlagYAt G U V p
    · obtain ⟨-, -, -, hid, hjt, -, -⟩ := yGap hc.subU (u_mem hc hov) hfy
      have hj : jOf G U V p = tOf G U V p - (lOf G U V p + p) := by
        unfold jOf; rw [ite_eq_left hfy]
      refine ⟨0, uOf G U, lOf G U V p + p, tOf G U V p, fun j hj' => ?_, by rw [hj] at hcount; omega⟩
      rcases hidY_cover hc hov hp0 j hj' with h3 | ⟨-, h3, h4⟩
      · left; exact ⟨Nat.zero_le _, h3⟩
      · right; exact ⟨h3, h4⟩
    · have hj : jOf G U V p = 0 := by unfold jOf; rw [ite_eq_right hfy]
      refine ⟨0, uOf G U, 0, 0, fun j hj' => ?_, by rw [hj] at hcount; omega⟩
      rcases hidY_cover hc hov hp0 j hj' with h3 | ⟨h3, -⟩
      · left; exact ⟨Nat.zero_le _, h3⟩
      · exact absurd h3 hfy

end Overlap

/-- The starting precision `p₀` rounded up: `min(max(a,b), ⌈cap/2⌉)` with the cap
`5G` in case R and `4G` in case C. -/
def p0Of (G : ℕ) (U V : Finset ℕ) : ℕ := min (max U.card V.card) ((capOf G V + 1) / 2)

theorem p0_ok : max U.card V.card ≤ p0Of G U V ∨ capOf G V ≤ 2 * p0Of G U V := by
  unfold p0Of
  rcases le_total (max U.card V.card) ((capOf G V + 1) / 2) with h | h
  · left; rw [min_eq_left h]
  · right; rw [min_eq_right h]; omega

theorem p0_le_P : p0Of G U V ≤ POf G V := by
  have : p0Of G U V ≤ (capOf G V + 1) / 2 := min_le_right _ _
  unfold POf; unfold capOf at this
  split_ifs at this ⊢ <;> omega

/-- The single-word test is available at `p₀` (for `G` even). -/
theorem oneWord_p0 (hc : Cut20 G U V) (hGe : Even G) :
    SomeTest (5 * G) G (p0Of G U V) U V := by
  obtain ⟨k, hk⟩ := hGe
  have hp : p0Of G U V ≤ max U.card V.card := min_le_left _ _
  have hp' : p0Of G U V ≤ (capOf G V + 1) / 2 := min_le_right _ _
  have h2 : 2 * p0Of G U V ≤ 5 * G := by
    unfold capOf at hp'; split_ifs at hp' <;> omega
  rcases le_total U.card V.card with h | h
  · right; left
    rw [max_eq_right h] at hp
    exact ⟨by rw [reflect_card hc.subV]; exact hp, h2⟩
  · left; left
    rw [max_eq_left h] at hp
    exact ⟨hp, h2⟩

/-- **Conclusion of the overlapping case.** Either (24) holds at `p₀`, where the
single-word test succeeds, or at the last precision `k` at which (24) fails we
have `p₀ ≤ k < P`, a test succeeds at `k` and (24) holds at `k+1`. -/
theorem overlap_last (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    CountAt G U V (p0Of G U V) ∨
      ∃ k, p0Of G U V ≤ k ∧ k < POf G V ∧ SomeTest (5 * G) G k U V ∧ CountAt G U V (k + 1) := by
  classical
  by_cases h0 : CountAt G U V (p0Of G U V)
  · exact Or.inl h0
  right
  have hP := p0_le_P (G := G) (U := U) (V := V)
  set S := (Icc (p0Of G U V) (POf G V)).filter fun k => ¬CountAt G U V k
  have hne : S.Nonempty := ⟨p0Of G U V, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hP⟩, h0⟩⟩
  have hk := S.max'_mem hne
  have hle : ∀ m ∈ S, m ≤ S.max' hne := fun m hm => S.le_max' m hm
  generalize S.max' hne = k at hk hle
  obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
  obtain ⟨hk3, hk4⟩ := mem_Icc.mp hk1
  have hkP : k < POf G V := by
    rcases Nat.lt_or_ge k (POf G V) with h | h
    · exact h
    · have hkeq : k = POf G V := by omega
      rw [hkeq] at hk2
      exact absurd (finite_cut_endpoint hc hov) hk2
  have hp0k : max U.card V.card ≤ k ∨ capOf G V ≤ 2 * k := by
    rcases p0_ok (G := G) (U := U) (V := V) with h | h
    · left; omega
    · right; omega
  refine ⟨k, hk3, hkP, (finite_cut_lemma hc hov hk4 hp0k).resolve_left hk2, ?_⟩
  by_contra hn
  have : k + 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩
  have := hle _ this
  omega

end SixFifths.Cut
