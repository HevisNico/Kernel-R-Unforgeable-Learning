module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Linear facts for the finite cut lemma of the six-fifths paper
(Section "An integer certificate for the cut lemma"). Everything here is
rational arithmetic. The clause shapes mirror the constructors of
`check_cut.py`. The functions `X`, `Y` stand for the cumulative counts
`U(t)`, `V(t)` of the paper, extended constantly outside `[0,n]` and
interpolated linearly. -/
@[expose] public section
namespace SixFifths.CutCert

/-- The two alternatives of `check_cut.py` for a pair of knots: values `y,y'`
at points `x,x'` are nondecreasing and 1-Lipschitz in one direction. -/
def PairClause (y y' x x' : ℚ) : Prop :=
  (0 ≤ y' - y ∧ 0 ≤ (x' - x) - (y' - y)) ∨ (0 ≤ y - y' ∧ 0 ≤ (y' - y) - (x' - x))

/-- Step 1: `a,b ≤ p` or `p` is at least the cap in the definition of `p_0`
(`c = 5G` in case R and `c = 4G` in case C, so that `2p ≥ c`). -/
def PRange (p a b c : ℚ) : Prop := (0 ≤ p - a ∧ 0 ≤ p - b) ∨ 0 ≤ 2 * p - c

/-- Failure of test H with total count `cnt`: the count is below `p`. -/
def FailH (p cnt : ℚ) : Prop := 0 < p - cnt

/-- Failure of test H at the first minimum `u0` (code U). Either the test is
skipped since `2u0 < p`, or it fails with lower endpoint `2p-u0` or `u0` of the
second range. Here `y1,y2,y3` are the cumulative counts of the second word at
`u0+p`, `2p-u0` and `u0`, and the first range has all `ax` digits. -/
def FailU (p ax u0 y1 y2 y3 : ℚ) : Prop :=
  0 < p - 2 * u0 ∨ (0 ≤ p - u0 ∧ 0 < p - ax - y1 + y2) ∨ (0 ≤ u0 - p ∧ 0 < p - ax - y1 + y3)

/-- Negation of (7) for test L at `z = L` with counts `A`, `B`. -/
def FailL (G p L u0 A B : ℚ) : Prop :=
  0 < 2 * p - L - B ∨ 0 < 1000 * (p - A - B) + G ∨ 0 < 2 * p - A - 2 * B - u0

/-- Negation of (6) for test E with counts `A`, `B`, endpoint `L`, the
parameter `w0` and the lower bound `miss` on missing positions. -/
def FailE (n G p L w0 miss A B : ℚ) : Prop :=
  0 < p - (A + B) ∨ 0 < 1000 * (n - (A + B) - L - miss) + G ∨
    (0 < p - A - miss ∧ 0 < n - w0 - (A + B) - miss - p)

/-- A cumulative count on the rationals: values in `[0,tot]`, zero at `0`,
`tot` at `n`, nondecreasing and 1-Lipschitz. -/
structure CumFn (X : ℚ → ℚ) (n tot : ℚ) : Prop where
  zero : X 0 = 0
  top : X n = tot
  nonneg : ∀ x, 0 ≤ X x
  le_tot : ∀ x, X x ≤ tot
  mono : ∀ x y, x ≤ y → X x ≤ X y
  lip : ∀ x y, x ≤ y → X y - X x ≤ y - x

namespace CumFn

variable {X : ℚ → ℚ} {n tot : ℚ}

theorem pairClause (hX : CumFn X n tot) (x x' e e' : ℚ) (he : x = e) (he' : x' = e') :
    PairClause (X x) (X x') e e' := by
  subst he he'
  rcases le_total x x' with h | h
  · exact Or.inl ⟨by linarith [hX.mono x x' h], by linarith [hX.lip x x' h]⟩
  · exact Or.inr ⟨by linarith [hX.mono x' x h], by linarith [hX.lip x' x h]⟩

theorem le_self (hX : CumFn X n tot) (x : ℚ) (h : 0 ≤ x) : X x ≤ x := by
  have := hX.lip 0 x h
  rw [hX.zero] at this
  linarith

theorem tail (hX : CumFn X n tot) (x : ℚ) (h : x ≤ n) : tot - X x ≤ n - x := by
  have := hX.lip x n h
  rw [hX.top] at this
  linarith

end CumFn

/-- Steps 1, 2 and 4 of the reduction that do not involve the flags.
`d` is `w` in case R and `2G` in case C, and `R = n-d`. -/
structure Frame (G a b u w d R : ℚ) (X Y : ℚ → ℚ) : Prop where
  G_pos : 0 < G
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  q_nonneg : 0 ≤ 4 * G - a - b
  u_nonneg : 0 ≤ u
  w_nonneg : 0 ≤ w
  u_le_D : u ≤ 5 * G - w
  q_le_d : 4 * G - a - b ≤ d
  q_le_u : 4 * G - a - b ≤ u
  R_eq : R = 5 * G - d
  X_u : X u = 0
  Y_D : Y (5 * G - w) = b
  X_R : X R = 4 * G - d - b
  F_ge : 4 * G - a - b ≤ u - Y u
  twoG_ge : 4 * G - a - b ≤ 2 * G - Y (2 * G)
  FbD : u - Y u + b ≤ 5 * G - w
  db : d + b ≤ 4 * G
  ubG : u ≤ b + G
  q_le_2G : 4 * G - a - b ≤ 2 * G

/-- Flag x: the gap `[r,v)` of `V`, with `z = v-p`, `i = z-r` and
`s_i = i-U(z)+U(r)` (steps 3 and 4). -/
structure FlagX (G b w p r v : ℚ) (X Y : ℚ → ℚ) : Prop where
  r_nonneg : 0 ≤ r
  i_pos : 0 < v - p - r
  v_le_D : v ≤ 5 * G - w
  si_pos : 0 < v - p - r - X (v - p) + X r
  Y_gap : Y v = Y r
  si_le_i : X r ≤ X (v - p)
  gap_len : v - r ≤ 5 * G - w - b
  tail : b - Y v ≤ 5 * G - w - v

/-- Flag y: the gap `[l,t)` of `U`, with `m = l+p`, `j = t-m` and
`h_j = j-V(t)+V(m)` (steps 3 and 4). `h` is the number of hidden `y` digits. -/
structure FlagY (G a u p l t h : ℚ) (X Y : ℚ → ℚ) : Prop where
  u_le_l : u ≤ l
  j_pos : 0 < t - (l + p)
  t_le_n : t ≤ 5 * G
  hj_pos : 0 < t - (l + p) - Y t + Y (l + p)
  X_gap : X t = X l
  hj_le_j : Y (l + p) ≤ Y t
  gap_len : t - l ≤ 5 * G - u - a
  pack : h + p + a + Y u ≤ 5 * G

/-- Failure of the counting condition (24), with `s,h ≥ 0`. -/
structure CountFail (p u w d s h i j : ℚ) : Prop where
  s_nonneg : 0 ≤ s
  h_nonneg : 0 ≤ h
  fail_1 : p < h + 2 * s
  fail_2 : p < h + i + w - d
  fail_3 : p < s + u + j

theorem leaf (h : (0 : ℚ) < 0) : False := lt_irrefl 0 h

end SixFifths.CutCert
