module

public import SixFifthsCutGaps

/-! The numerical hypotheses of the four tests of Proposition `pr:tests`
("Four ways to reach both targets") of the six-fifths paper, and the
inequalities that their failure gives for the cumulative counts. `U` holds
the unread ordinary positions of `x` and `V` the unread positions of `y`
reflected by `i ↦ n-1-i`. The exchanged orientation is
`(reflect n V, reflect n U)`. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

/-- The one-word test: `p ≤ min(a, n/2)`. -/
def OneWord (n p : ℕ) (U : Finset ℕ) : Prop := p ≤ U.card ∧ 2 * p ≤ n

/-- Test H (5): for `p/2 ≤ R ≤ n`, the sets `U ∩ [R,n)` and
`V ∩ [max(R,2p-R), min(n,R+p))` have total count at least `p`. -/
def TestH (n p R : ℕ) (U V : Finset ℕ) : Prop :=
  p ≤ 2 * R ∧ R ≤ n ∧ p ≤ countIn U R n + countIn V (max R (2 * p - R)) (min n (R + p))

/-- Test E (6): `p ≤ L ≤ n-w`, `V ⊆ [0,n-w)`, `Q` is at most the number of
positions outside `U` in `[n-w,n)`, and with `A = |U ∩ [p,n)|`,
`B = |V ∩ [L,n)|`, `S = A+B`: `S ≥ p`, `S+L+Q ≥ n+G/1000`, and
`A+Q ≥ p` or `S+Q+p ≥ n-w`. -/
def TestE (n G p L w Q : ℕ) (U V : Finset ℕ) : Prop :=
  p ≤ L ∧ L + w ≤ n ∧ (∀ x ∈ V, x + w < n) ∧ Q ≤ ((Ico (n - w) n).filter (· ∉ U)).card ∧
  p ≤ countIn U p n + countIn V L n ∧
  1000 * n + G ≤ 1000 * (countIn U p n + countIn V L n + L + Q) ∧
  (p ≤ countIn U p n + Q ∨ n ≤ countIn U p n + countIn V L n + Q + p + w)

/-- Test L (7): `p ≤ z ≤ n`, `U ⊆ [u,n)`, and with `A = |U ∩ [0,z)|`,
`B = |V ∩ [z,n)|`: `z+B ≥ 2p`, `A+B ≥ p+G/1000`, `A+2B+u ≥ 2p`. -/
def TestL (n G p z u : ℕ) (U V : Finset ℕ) : Prop :=
  p ≤ z ∧ z ≤ n ∧ (∀ x ∈ U, u ≤ x) ∧
  2 * p ≤ z + countIn V z n ∧
  1000 * p + G ≤ 1000 * (countIn U 0 z + countIn V z n) ∧
  2 * p ≤ countIn U 0 z + 2 * countIn V z n + u

/-- One of the four tests in the orientation `(U,V)`. -/
def AnyTest (n G p : ℕ) (U V : Finset ℕ) : Prop :=
  OneWord n p U ∨ (∃ R, TestH n p R U V) ∨ (∃ L w Q, TestE n G p L w Q U V) ∨
    ∃ z u, TestL n G p z u U V

/-- One of the four tests of Proposition `pr:tests` in either orientation. -/
def SomeTest (n G p : ℕ) (U V : Finset ℕ) : Prop :=
  AnyTest n G p U V ∨ AnyTest n G p (reflect n V) (reflect n U)

/-! ### Failure of a test, in terms of cumulative counts -/

section Fail

variable {n G p : ℕ} {U V : Finset ℕ}

theorem cast_countIn_top (hU : U ⊆ range n) {lo : ℕ} (h : lo ≤ n) :
    (countIn U lo n : ℚ) = U.card - cum U lo := by
  rw [cum_nat]
  have := countIn_top hU h
  have : (countIn U lo n : ℚ) + cnt U lo = U.card := by exact_mod_cast this
  linarith

/-- Failure of test H at `R` bounds the cumulative counts. -/
theorem failH {R : ℕ} (hU : U ⊆ range n) (hR2 : p ≤ 2 * R) (hRn : R ≤ n)
    (h : ¬TestH n p R U V) :
    (U.card : ℚ) - cum U R + (cum V (min n (R + p) : ℕ) - cum V (max R (2 * p - R) : ℕ)) < p := by
  by_contra hc
  apply h
  refine ⟨hR2, hRn, ?_⟩
  have h1 := cast_countIn_top hU hRn
  have h2 := countIn_ge V (max R (2 * p - R)) (min n (R + p))
  have : (p : ℚ) ≤ countIn U R n + countIn V (max R (2 * p - R)) (min n (R + p)) := by
    linarith
  exact_mod_cast this

/-- The count of test H at `R` is at least that of its first range. -/
theorem failH_first {R : ℕ} (hU : U ⊆ range n) (hR2 : p ≤ 2 * R) (hRn : R ≤ n)
    (h : ¬TestH n p R U V) : (U.card : ℚ) - cnt U R + 1 ≤ p := by
  have : countIn U R n < p := by
    by_contra hc
    exact h ⟨hR2, hRn, by omega⟩
  have h1 := countIn_top hU hRn
  have : U.card - cnt U R + 1 ≤ p := by omega
  have h2 := cnt_le U R
  have : ((U.card - cnt U R : ℕ) : ℚ) + 1 ≤ p := by exact_mod_cast this
  rwa [Nat.cast_sub h2] at this

theorem cum_min (hV : V ⊆ range n) (k : ℕ) : cum V (min n k : ℕ) = cum V k :=
  cum_eq_of_le hV k

/-- Code `P`: test H at `R = p`. -/
theorem failP (hU : U ⊆ range n) (hV : V ⊆ range n) (hpn : p ≤ n) (h : ¬TestH n p p U V) :
    FailH p (U.card - cum U p - cum V p + cum V (2 * p)) := by
  have := failH (V := V) hU (by omega) hpn h
  rw [cum_min hV, show max p (2 * p - p) = p by omega, show p + p = 2 * p by ring] at this
  unfold FailH; push_cast at this; linarith

/-- Code `T`: test H at `⌈p/2⌉`, in terms of the interpolated count at `p/2`. -/
theorem failT (hU : U ⊆ range n) (hpn : p ≤ n) (h : ¬TestH n p ((p + 1) / 2) U V) :
    FailH p (U.card - cum U ((p : ℚ) / 2)) := by
  have h1 := failH_first (V := V) hU (by omega) (by omega) h
  have hle : (p : ℚ) / 2 ≤ (((p + 1) / 2 : ℕ) : ℚ) := by
    have : p ≤ 2 * ((p + 1) / 2) := by omega
    have : (p : ℚ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast this
    linarith
  have h2 := cum_lip U hle
  have h3 : (((p + 1) / 2 : ℕ) : ℚ) - p / 2 ≤ 1 / 2 := by
    have : 2 * ((p + 1) / 2) ≤ p + 1 := by omega
    have : 2 * (((p + 1) / 2 : ℕ) : ℚ) ≤ p + 1 := by exact_mod_cast this
    linarith
  rw [cum_nat] at h2
  unfold FailH; linarith

/-- Code `U`: test H at the first minimum `u0 = min U`, skipped if `2u0 < p`. -/
theorem failU {u0 : ℕ} (hU : U ⊆ range n) (hV : V ⊆ range n) (hu0 : u0 ≤ n)
    (hmin : ∀ x ∈ U, u0 ≤ x) (h : ¬TestH n p u0 U V) :
    FailU p U.card u0 (cum V (u0 + p)) (cum V (2 * p - u0)) (cum V u0) := by
  unfold FailU
  rcases Nat.lt_or_ge (2 * u0) p with h2 | h2
  · left
    have : ((2 * u0 : ℕ) : ℚ) < p := by exact_mod_cast h2
    push_cast at this; linarith
  right
  have h0 : cnt U u0 = 0 := by
    unfold cnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx; have := hmin x hx; omega
  have := failH (V := V) hU h2 hu0 h
  rw [cum_nat U, h0, cum_min hV] at this
  rcases le_total u0 p with h3 | h3
  · left
    rw [show max u0 (2 * p - u0) = 2 * p - u0 by omega, Nat.cast_sub (by omega)] at this
    push_cast at this
    exact ⟨by have : (u0 : ℚ) ≤ p := by exact_mod_cast h3
              linarith, by linarith⟩
  right
  rw [show max u0 (2 * p - u0) = u0 by omega] at this
  push_cast at this
  exact ⟨by have : (p : ℚ) ≤ u0 := by exact_mod_cast h3
            linarith, by linarith⟩

/-- Code `X`: failure of test L at `z = L`. -/
theorem failL {L u0 : ℕ} (hV : V ⊆ range n) (hpL : p ≤ L) (hLn : L ≤ n)
    (hmin : ∀ x ∈ U, u0 ≤ x) (h : ¬TestL n G p L u0 U V) :
    FailL G p L u0 (cum U L) (V.card - cum V L) := by
  have hA : (countIn U 0 L : ℚ) = cum U L := by
    rw [cum_nat]
    have := countIn_add (S := U) (Nat.zero_le L)
    have h0 : cnt U 0 = 0 := by unfold cnt; simp
    rw [h0] at this
    exact_mod_cast (by omega : countIn U 0 L = cnt U L)
  have hB := cast_countIn_top (U := V) hV hLn
  unfold FailL
  by_contra hc
  simp only [not_or, not_lt] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply h
  refine ⟨hpL, hLn, hmin, ?_, ?_, ?_⟩
  · have : ((2 * p : ℕ) : ℚ) ≤ ((L + countIn V L n : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((1000 * p + G : ℕ) : ℚ) ≤ ((1000 * (countIn U 0 L + countIn V L n) : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((2 * p : ℕ) : ℚ) ≤ ((countIn U 0 L + 2 * countIn V L n + u0 : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this

/-- Code `E`: failure of test E. -/
theorem failE {L w Q : ℕ} (hU : U ⊆ range n) (hV : V ⊆ range n) (hpL : p ≤ L) (hLw : L + w ≤ n)
    (hVw : ∀ x ∈ V, x + w < n) (hQ : Q ≤ ((Ico (n - w) n).filter (· ∉ U)).card)
    (h : ¬TestE n G p L w Q U V) :
    FailE n G p L w Q (U.card - cum U p) (V.card - cum V L) := by
  have hA := cast_countIn_top hU (show p ≤ n by omega)
  have hB := cast_countIn_top hV (show L ≤ n by omega)
  unfold FailE
  by_contra hc
  simp only [not_or, not_lt, not_and_or] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply h
  refine ⟨hpL, hLw, hVw, hQ, ?_, ?_, ?_⟩
  · have : ((p : ℕ) : ℚ) ≤ ((countIn U p n + countIn V L n : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((1000 * n + G : ℕ) : ℚ) ≤
        ((1000 * (countIn U p n + countIn V L n + L + Q) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · rcases c3 with c3 | c3
    · left
      have : ((p : ℕ) : ℚ) ≤ ((countIn U p n + Q : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · right
      have hw : (w : ℚ) ≤ n := by exact_mod_cast (show w ≤ n by omega)
      have : ((n : ℕ) : ℚ) ≤ ((countIn U p n + countIn V L n + Q + p + w : ℕ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this

end Fail

end SixFifths.Cut
