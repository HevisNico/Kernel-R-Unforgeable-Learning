module

public import TimeCost

/-! Binary success under uniform inputs and arbitrary independent finite tape laws.
Both seed words may be used for free in every transition and at output. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic
open scoped BigOperators Classical

abbrev Words (N c : ℕ) := Seed Bit (width (index N c))
abbrev Input (N c : ℕ) := Fin (data N c) → Bit

structure Strategy (N c : ℕ) (Q : Type) where
  machine : Words N c → Program (Fin (data N c)) Bit Q
  label : Words N c → Q → Bit

variable {N c C D S T : ℕ} {Q Ω : Type}

def Strategy.answer (P : Strategy N c Q) (T : ℕ) (s : Words N c) (x : Input N c) :=
  P.label s ((P.machine s).state x T)

def Strategy.hit (P : Strategy N c Q) (T : ℕ) (s : Words N c) :=
  𝔼 x, if P.answer T s x = evaluate N c x s then (1:ℝ) else 0

def Strategy.success (P : Strategy N c Q) (T : ℕ) := 𝔼 s, P.hit T s

theorem sign (a b : Bit) :
    character a * character b = 2 * (↑(if a = b then (1:ℝ) else 0) : ℂ) - 1 := by
  have two : (1:Bit) + 1 = 0 := by decide
  have one : character 1 = -1 := by
    have e : character 1 * character 1 = 1 := by
      rw [← AddChar.map_add_eq_mul,two,AddChar.map_zero_eq_one]
    exact (mul_self_eq_one_iff.mp e).resolve_left fun h =>
      one_ne_zero (ZMod.injective_stdAddChar (h.trans character.map_zero_eq_one.symm))
  have cases' : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases cases' a with rfl|rfl <;> rcases cases' b with rfl|rfl <;>
    simp [one,AddChar.map_zero_eq_one] <;> norm_num

theorem advantage (P : Strategy N c Q) (s : Words N c) (T : ℕ) :
    2 * P.hit T s - 1 ≤ ‖𝔼 x, character (P.answer T s x) * character (evaluate N c x s)‖ := by
  simp_rw [sign]
  rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect,← cast_avg]
  have e : (↑(2 * P.hit T s - 1) : ℂ) = 2 * (P.hit T s:ℂ) - 1 := by push_cast; rfl
  change _ ≤ ‖(2 * (P.hit T s:ℂ) - 1)‖
  rw [← e,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

variable [Fintype Q]

theorem fixed_tape (P : Strategy N c Q) (hc : 4 ≤ c) (enough : 2*c ≤ N)
    (pc : 0 < C) (cd : C ≤ D) (den : denominator (3*c) ≤ D) (hd : 8 ≤ D)
    (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S) (len : 2^(96*D)*S ≤ N)
    (cap : 4*T*C ≤ D*N) : P.success T ≤ 1/2 + 4 / C := by
  have dn := (data_length hc enough).2
  have small : 2*T*C ≤ D*data N c := by
    have g := cap.trans (Nat.mul_le_mul_left _ dn)
    rw [show D*(2*data N c) = 2*(D*data N c) by ring,show 4*T*C = 2*(2*T*C) by ring] at g
    omega
  have sc := choose_scale hd hs len dn
  have aux (s : Words N c) : 2 * P.hit T s - 1 ≤
      6 / (C:ℝ) + (if ¬controls N c s then (1:ℝ) else 0) := by
    by_cases h : controls N c s
    · simp only [h,not_true_eq_false,ite_false,add_zero]
      exact (advantage P s T).trans (deterministic (P.machine s) (P.label s)
        h sc den pc cd hw small)
    rw [ite_eq_left h]
    have u : P.hit T s ≤ 1 := Finset.expect_le Finset.univ_nonempty fun _ _ => by
      split <;> norm_num
    linarith [show (0:ℝ) ≤ 6/C by positivity]
  have av := Finset.expect_le_expect (s := Finset.univ) fun s _ => aux s
  rw [Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const,
    Finset.expect_add_distrib,Fintype.expect_const] at av
  have cn : C ≤ N := cd.trans ((show D ≤ 2^(96*D) from Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))).trans ((Nat.le_mul_of_pos_right _ hs).trans len))
  have error := (simultaneous_trees hc enough).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity : 0 < (C:ℝ)) (by exact_mod_cast cn))
  unfold Strategy.success
  rw [Sampling.indicator] at error
  have err : (𝔼 s : Words N c, if ¬controls N c s then (1:ℝ) else 0) ≤ 2/C := by
    refine le_trans ?_ error
    refine Finset.expect_le_expect fun s _ => ?_
    by_cases h : controls N c s <;> simp [h]
  have t := av.trans (add_le_add_right err _)
  rw [show (6:ℝ)/C + 2/C = 2*(4/C) by ring] at t
  linarith

structure Law (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  pos : ∀ w, 0 ≤ weight w
  total : ∑ w, weight w = 1

variable [Fintype Ω]

def success (μ : Law Ω) (P : Ω → Strategy N c Q) (T : ℕ) :=
  ∑ w, μ.weight w * (P w).success T

theorem randomized (μ : Law Ω) (P : Ω → Strategy N c Q) (hc : 4 ≤ c)
    (enough : 2*c ≤ N) (pc : 0 < C) (cd : C ≤ D) (den : denominator (3*c) ≤ D)
    (hd : 8 ≤ D) (hs : 1 ≤ S) (hw : Fintype.card Q ≤ 2^S)
    (len : 2^(96*D)*S ≤ N) (cap : 4*T*C ≤ D*N) :
    success μ P T ≤ 1/2 + 4 / C := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (fixed_tape (P w) hc enough pc cd den hd hs hw len cap) (μ.pos w)
  rwa [← Finset.sum_mul,μ.total,one_mul] at t

end ProbeBounds.Time
