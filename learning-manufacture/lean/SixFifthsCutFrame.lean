module

public import SixFifthsCutTests

/-! The cut chosen by (20) and the facts (21) of the six-fifths paper, and
the reduction of the overlapping case to the linear facts used by the integer
certificate (steps 1 to 4 of the proof of Lemma `le:cut`). Throughout `n = 5G`,
`U` holds the unread ordinary positions of `x` and `V` the unread positions of
`y` reflected by `i ↦ n-1-i`. -/
@[expose] public section
noncomputable section
namespace SixFifths.Cut
open Finset SixFifths.CutCert

section Defs

variable (G : ℕ) (U V : Finset ℕ)

/-- `u = min U`, the minimum unread ordinary position of `x` (`n` if none). -/
def uOf : ℕ := minD U (5 * G)

/-- `D = n - w = 1 + max V`, where `w = n-1-max V` (`D = 0` if `V` is empty). -/
def DOf : ℕ := maxSucc V

/-- `w`, the minimum unread ordinary position of `y` (`n` if none). -/
def wOf : ℕ := 5 * G - maxSucc V

/-- `d = min(w,2G)`. -/
def dOf : ℕ := min (wOf G V) (2 * G)

/-- `c = min(u,2G)`. -/
def cOf : ℕ := min (uOf G U) (2 * G)

/-- `R = n-d`. -/
def ROf : ℕ := 5 * G - dOf G V

/-- `F = u - V(u)`. -/
def FOf : ℕ := uOf G U - cnt V (uOf G U)

/-- The last precision `P`: `4G` in case R (`w ≤ 2G`) and `2G` in case C. -/
def POf : ℕ := if wOf G V ≤ 2 * G then 4 * G else 2 * G

/-- Twice the cap in the definition of `p_0`: `5G` in case R and `4G` in case C. -/
def capOf : ℕ := if wOf G V ≤ 2 * G then 5 * G else 4 * G

/-- Equation (20) at a cut, after exchanging the words so that the first count
realizes the minimum: `q = 4G-a-b = d-a+U(n-d) ≤ c-V(c)`. -/
structure Cut20 : Prop where
  G_pos : 0 < G
  subU : U ⊆ range (5 * G)
  subV : V ⊆ range (5 * G)
  first : (4 * G : ℤ) - U.card - V.card = dOf G V - U.card + cnt U (ROf G V)
  first_le : (dOf G V : ℤ) - U.card + cnt U (ROf G V) ≤ cOf G U - cnt V (cOf G U)

end Defs

section Facts

variable {G : ℕ} {U V : Finset ℕ}

theorem D_le (hc : Cut20 G U V) : DOf V ≤ 5 * G := maxSucc_le hc.subV

theorem lt_D {x : ℕ} (hx : x ∈ V) : x < DOf V := lt_maxSucc hx

theorem V_ne (hov : uOf G U < DOf V) : V.Nonempty := by
  by_contra h
  unfold DOf at hov
  rw [maxSucc_empty h] at hov
  omega

theorem D_pred_mem (hov : uOf G U < DOf V) : DOf V - 1 ∈ V := maxSucc_pred_mem (V_ne hov)

theorem U_ne (hc : Cut20 G U V) (hov : uOf G U < DOf V) : U.Nonempty := by
  by_contra h
  unfold uOf at hov
  rw [minD_empty h] at hov
  have := D_le hc
  omega

theorem u_mem (hc : Cut20 G U V) (hov : uOf G U < DOf V) : uOf G U ∈ U :=
  minD_mem (U_ne hc hov) _

theorem u_le {x : ℕ} (hx : x ∈ U) : uOf G U ≤ x := minD_le hx _

theorem cnt_u : cnt U (uOf G U) = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  have := u_le (G := G) hx
  omega

theorem cnt_D : cnt V (DOf V) = V.card := by
  unfold cnt
  congr 1
  exact filter_true_of_mem fun x hx => lt_D hx

/-- The integer facts behind (21) and steps 1, 2 and 4 of the reduction. -/
structure IntFacts (G : ℕ) (U V : Finset ℕ) : Prop where
  wD : wOf G V + DOf V = 5 * G
  u_lt_D : uOf G U < DOf V
  d_le_w : dOf G V ≤ wOf G V
  d_le : dOf G V ≤ 2 * G
  d_cases : dOf G V = wOf G V ∨ dOf G V = 2 * G
  Rd : ROf G V + dOf G V = 5 * G
  c_le_u : cOf G U ≤ uOf G U
  c_le : cOf G U ≤ 2 * G
  top : countIn U (ROf G V) (5 * G) + cnt U (ROf G V) = U.card
  top_le : countIn U (ROf G V) (5 * G) ≤ dOf G V
  first : (4 * G : ℤ) - U.card - V.card = dOf G V - U.card + cnt U (ROf G V)
  first_le : (dOf G V : ℤ) - U.card + cnt U (ROf G V) ≤ cOf G U - cnt V (cOf G U)
  Vu : cnt V (uOf G U) ≤ cnt V (cOf G U) + (uOf G U - cOf G U)
  V2G : cnt V (2 * G) ≤ cnt V (cOf G U) + (2 * G - cOf G U)
  Vc_le : cnt V (cOf G U) ≤ cnt V (2 * G)
  VuD : cnt V (uOf G U) + countIn V (uOf G U) (DOf V) = V.card
  VuD_le : countIn V (uOf G U) (DOf V) ≤ DOf V - uOf G U
  UR : cnt U (ROf G V) ≤ ROf G V - uOf G U
  G_pos : 0 < G
  u_le_n : uOf G U ≤ 5 * G

theorem intFacts (hc : Cut20 G U V) (hov : uOf G U < DOf V) : IntFacts G U V := by
  have hD := D_le hc
  have hwD : wOf G V + DOf V = 5 * G := by unfold wOf DOf; unfold DOf at hD; omega
  have hd1 : dOf G V ≤ wOf G V := min_le_left _ _
  have hd2 : dOf G V ≤ 2 * G := min_le_right _ _
  have hc1 : cOf G U ≤ uOf G U := min_le_left _ _
  have hc2 : cOf G U ≤ 2 * G := min_le_right _ _
  have hRd : ROf G V + dOf G V = 5 * G := by unfold ROf; omega
  have hRn : ROf G V ≤ 5 * G := by omega
  have htop := countIn_top hc.subU hRn
  have htl : countIn U (ROf G V) (5 * G) ≤ dOf G V := by
    have := countIn_le U (ROf G V) (5 * G); omega
  have hVu := countIn_add (S := V) hc1
  have hVu' := countIn_le V (cOf G U) (uOf G U)
  have hV2 := countIn_add (S := V) hc2
  have hV2' := countIn_le V (cOf G U) (2 * G)
  have huD := countIn_add (S := V) (le_of_lt hov)
  rw [cnt_D] at huD
  have huD' := countIn_le V (uOf G U) (DOf V)
  have hu0 := cnt_u (G := G) (U := U)
  have hUR : cnt U (ROf G V) ≤ ROf G V - uOf G U := by
    have hle : uOf G U ≤ ROf G V := by omega
    have := countIn_add (S := U) hle
    have := countIn_le U (uOf G U) (ROf G V)
    omega
  exact ⟨hwD, hov, hd1, hd2, by unfold dOf; omega, hRd, hc1, hc2, htop, htl, hc.first,
    hc.first_le, by omega, by omega, by omega, by omega, huD', hUR, hc.G_pos, by omega⟩

theorem cumFn5 {S : Finset ℕ} (hS : S ⊆ range (5 * G)) : CumFn (cum S) (5 * (G : ℚ)) S.card := by
  have := cumFn hS
  push_cast at this
  exact this

theorem cast_D (hc : Cut20 G U V) : (DOf V : ℚ) = 5 * G - wOf G V := by
  have := D_le hc
  unfold wOf; unfold DOf at this ⊢
  rw [Nat.cast_sub this]; push_cast; ring

/-- Steps 1, 2 and 4 of the reduction and (21), with `d` and `R` as integers. -/
theorem frame (hc : Cut20 G U V) (hov : uOf G U < DOf V) :
    Frame G U.card V.card (uOf G U) (wOf G V) (dOf G V) (ROf G V) (cum U) (cum V) := by
  have I := intFacts hc hov
  have e := I.first
  have el := I.first_le
  have hR : (ROf G V : ℚ) = 5 * G - dOf G V := by
    have := I.Rd
    have : ((ROf G V + dOf G V : ℕ) : ℚ) = ((5 * G : ℕ) : ℚ) := by rw [this]
    push_cast at this; linarith
  have hw : (wOf G V : ℚ) + DOf V = 5 * G := by exact_mod_cast I.wD
  -- integer consequences
  have q0 : (0 : ℤ) ≤ 4 * G - U.card - V.card := by
    have := I.top; have := I.top_le; omega
  have qd : (4 * G : ℤ) - U.card - V.card ≤ dOf G V := by
    have := I.top; have := I.top_le; omega
  have qF : (4 * G : ℤ) - U.card - V.card ≤ uOf G U - cnt V (uOf G U) := by
    have := I.Vu; have := I.c_le_u; omega
  have q2 : (4 * G : ℤ) - U.card - V.card ≤ 2 * G - cnt V (2 * G) := by
    have := I.V2G; have := I.c_le; omega
  have FbD : (uOf G U : ℤ) - cnt V (uOf G U) + V.card ≤ DOf V := by
    have := I.VuD; have := I.VuD_le; have := I.u_lt_D; omega
  have db : (dOf G V : ℤ) + V.card ≤ 4 * G := by omega
  have ub : (uOf G U : ℤ) ≤ V.card + G := by
    have := I.UR; have := I.Rd; have := I.u_lt_D; have := I.wD; have := I.d_le_w; omega
  have c1 : ((4 * G - U.card - V.card : ℤ) : ℚ) = 4 * G - U.card - V.card := by push_cast; ring
  refine ⟨by exact_mod_cast I.G_pos, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, Nat.cast_nonneg _,
    Nat.cast_nonneg _, ?_, ?_, ?_, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((0 : ℤ) : ℚ) ≤ ((4 * G - U.card - V.card : ℤ) : ℚ) := by exact_mod_cast q0
    push_cast at this; linarith
  · have : (uOf G U : ℚ) ≤ DOf V := by exact_mod_cast le_of_lt I.u_lt_D
    linarith
  · have : ((4 * G - U.card - V.card : ℤ) : ℚ) ≤ ((dOf G V : ℤ) : ℚ) := by exact_mod_cast qd
    push_cast at this; linarith
  · have : ((4 * G - U.card - V.card : ℤ) : ℚ) ≤ ((uOf G U - cnt V (uOf G U) : ℤ) : ℚ) := by
      exact_mod_cast qF
    have h0 : (0 : ℚ) ≤ cnt V (uOf G U) := Nat.cast_nonneg _
    push_cast at this; linarith
  · rw [cum_nat, cnt_u]; simp
  · have : (5 * G - wOf G V : ℚ) = (DOf V : ℕ) := by linarith
    rw [this, cum_nat, cnt_D]
  · rw [cum_nat]
    have : ((cnt U (ROf G V) : ℤ) : ℚ) = ((4 * G - dOf G V - V.card : ℤ) : ℚ) := by
      congr 1; omega
    push_cast at this; linarith
  · rw [cum_nat]
    have : ((4 * G - U.card - V.card : ℤ) : ℚ) ≤ ((uOf G U - cnt V (uOf G U) : ℤ) : ℚ) := by
      exact_mod_cast qF
    push_cast at this; linarith
  · have : cum V (2 * (G : ℚ)) = cnt V (2 * G) := by rw [← cum_nat]; push_cast; ring_nf
    rw [this]
    have : ((4 * G - U.card - V.card : ℤ) : ℚ) ≤ ((2 * G - cnt V (2 * G) : ℤ) : ℚ) := by
      exact_mod_cast q2
    push_cast at this; linarith
  · rw [cum_nat]
    have : (((uOf G U : ℤ) - cnt V (uOf G U) + V.card : ℤ) : ℚ) ≤ ((DOf V : ℤ) : ℚ) := by
      exact_mod_cast FbD
    push_cast at this; linarith
  · have : (((dOf G V : ℤ) + V.card : ℤ) : ℚ) ≤ ((4 * G : ℤ) : ℚ) := by exact_mod_cast db
    push_cast at this; linarith
  · have : ((uOf G U : ℤ) : ℚ) ≤ ((V.card + G : ℤ) : ℚ) := by exact_mod_cast ub
    push_cast at this; linarith
  · have : ((4 * G - U.card - V.card : ℤ) : ℚ) ≤ ((dOf G V : ℤ) : ℚ) := by exact_mod_cast qd
    have : (dOf G V : ℚ) ≤ 2 * G := by exact_mod_cast I.d_le
    push_cast at *; linarith

/-- The frame in case R (`w ≤ 2G`, so `d = w` and `R = D`). -/
theorem frameR (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hR : wOf G V ≤ 2 * G) :
    Frame G U.card V.card (uOf G U) (wOf G V) (wOf G V) (5 * G - wOf G V) (cum U) (cum V) := by
  have h := frame hc hov
  have hd : dOf G V = wOf G V := min_eq_left hR
  have hRR : (ROf G V : ℚ) = 5 * G - wOf G V := by rw [h.R_eq, hd]
  rw [hRR, hd] at h
  exact h

/-- The frame in case C (`w > 2G`, so `d = 2G` and `R = 3G`). -/
theorem frameC (hc : Cut20 G U V) (hov : uOf G U < DOf V) (hC : 2 * G < wOf G V) :
    Frame G U.card V.card (uOf G U) (wOf G V) (2 * G) (3 * G) (cum U) (cum V) := by
  have h := frame hc hov
  have hd : dOf G V = 2 * G := min_eq_right (le_of_lt hC)
  have hd' : (dOf G V : ℚ) = 2 * G := by rw [hd]; push_cast; ring
  have hRR : (ROf G V : ℚ) = 3 * G := by rw [h.R_eq, hd']; ring
  rw [hRR, hd'] at h
  exact h

end Facts

end SixFifths.Cut
