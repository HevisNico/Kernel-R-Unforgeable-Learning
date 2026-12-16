module

public import SixFifthsCutSeparated

/-! Section `sec:choose` of the six-fifths paper, assembled: for every reading
order there is a cut satisfying (20), in one of the two orientations, and a
precision at which a test of Proposition `pr:tests` succeeds while counting
(Lemma `le:cost`) succeeds at the same precision or one digit later. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

variable {G : ℕ} {U V : Finset ℕ}

/-- The outcome at a cut: a precision `G ≤ p ≤ 4G` at which a test succeeds in
some orientation, with counting at `p` or at `p+1` ("one digit of slack"). -/
def CutOutcome (G : ℕ) (U V : Finset ℕ) : Prop :=
  ∃ p, G ≤ p ∧ p ≤ 4 * G ∧ SomeTest (5 * G) G p U V ∧
    (CountsAt G U V p ∨ CountsAt G U V (p + 1))

/-- The separated and overlapping cases together, at a cut satisfying (20). -/
theorem cut_outcome (hc : Cut20 G U V) (hGe : Even G) : CutOutcome G U V := by
  by_cases hov : uOf G U < DOf V
  · have hP4 : POf G V ≤ 4 * G := by unfold POf; split_ifs <;> omega
    have hp0 := p0_ok (G := G) (U := U) (V := V)
    have hP := p0_le_P (G := G) (U := U) (V := V)
    rcases overlap_last hc hov with h0 | ⟨k, hk0, hkP, ht, hk1⟩
    · exact ⟨p0Of G U V, G_le_p hc hov hp0, by omega, oneWord_p0 hc hGe,
        Or.inl (counts_of_count hc hov hP hp0 h0)⟩
    · have hpk : ∀ m, p0Of G U V ≤ m → max U.card V.card ≤ m ∨ capOf G V ≤ 2 * m := by
        intro m hm
        rcases hp0 with h | h
        · left; omega
        · right; omega
      exact ⟨k, G_le_p hc hov (hpk k hk0), by omega, ht,
        Or.inr (counts_of_count hc hov (by omega) (hpk (k + 1) (by omega)) hk1)⟩
  · push Not at hov
    exact ⟨2 * G, by omega, by omega, sep_test hc hov, Or.inl (sep_counts hc hov)⟩

open MiddleBit in
/-- **Section `sec:choose`.** For `n = 5G` with `G` even and positive, and every
reading order `π` of the `2n` input bits, there is a step `h` at which the cut
`(U,V)` (unread `x`, reflected unread `y`) or its exchange (unread `y`,
reflected unread `x`) satisfies (20) with the first count realizing the minimum,
and has a precision at which a target test succeeds while counting succeeds
at that precision or one digit later. -/
theorem choose_cut (hG : 0 < G) (hGe : Even G) (π : Order (5 * G)) :
    ∃ h ≤ 2 * (5 * G),
      (Cut20 G (left π h) (reflect (5 * G) (right π h)) ∧
          CutOutcome G (left π h) (reflect (5 * G) (right π h))) ∨
        (Cut20 G (right π h) (reflect (5 * G) (left π h)) ∧
          CutOutcome G (right π h) (reflect (5 * G) (left π h))) := by
  obtain ⟨h, hh, hc | hc⟩ := exists_cut hG π
  · exact ⟨h, hh, Or.inl ⟨hc, cut_outcome hc hGe⟩⟩
  · exact ⟨h, hh, Or.inr ⟨hc, cut_outcome hc hGe⟩⟩

open MiddleBit in
/-- At step `h` the cut has `a+b = 2n-h`, so `q = 4G-a-b = h-6G` and the exponent
`2n-a-b-q` of (4) equals `6G`, in both orientations. -/
theorem cut_q (π : Order (5 * G)) {h : ℕ} (hh : h ≤ 2 * (5 * G)) :
    (4 * G : ℤ) - (left π h).card - (reflect (5 * G) (right π h)).card = h - 6 * G ∧
      (4 * G : ℤ) - (right π h).card - (reflect (5 * G) (left π h)).card = h - 6 * G := by
  rw [reflect_card (right_sub π h), reflect_card (left_sub π h)]
  have := unread_card π h
  omega

end SixFifths.Cut
