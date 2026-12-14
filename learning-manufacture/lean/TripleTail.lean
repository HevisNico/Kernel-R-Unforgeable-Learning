module

public import TripleRisk
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Explicit linear window and inverse-linear failure probability for regular matchings. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Expansion
open TriSum (flag flag_nonneg)
open scoped Classical BigOperators

variable {n m s r : ℕ}

private theorem factorial_bound (s : ℕ) : s^s ≤ 4^s * s.factorial := by
  have he := Nat.pow_sub_le_descFactorial (2*s) s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  refine (Nat.pow_le_pow_left (by omega : s ≤ 2*s+1-s) s).trans (he.trans ?_)
  rw [mul_comm _ s.factorial, show 4^s = 2^(2*s) by rw [pow_mul]; rfl]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

private theorem choose_bound (n t : ℕ) (hs : 0 < s) (h : s ≤ t) :
    (n.choose t : ℝ) ≤ (4*n/(s:ℝ))^t := by
  rw [div_pow,le_div_iff₀ (by positivity), mul_pow]
  have b : n.choose t * s^t ≤ 4^t * n^t := by
    refine (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h t).trans (factorial_bound t))).trans ?_
    rw [mul_left_comm,mul_comm (n.choose t),← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n t)
  exact_mod_cast b

private theorem padded (hn : 10 ≤ n) (hs : 0 < s) :
    (n.choose (ceiling s) : ℝ) ≤ (4*n/(s:ℝ))^(2*s) * ((s:ℝ)/n)^(s/2) := by
  have e : ceiling s + s/2 = 2*s := by unfold ceiling; omega
  have h := choose_bound n (ceiling s) hs (by unfold ceiling; omega)
  have hn' : 0 < n := by omega
  rw [← e, pow_add, mul_assoc, ← mul_pow]
  have eq : 4*(n:ℝ)/s * (s/n) = 4 := by field_simp
  rw [eq]
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))


theorem risk_bound (hn : 432 ≤ n) (hm : 3*m = 4*n) (hs : 0 < s) (h : 2*s ≤ n) :
    risk n m s ≤ 65536^s * ((s:ℝ)/n)^(s/2) := by
  refine (unordered_bound (by omega) (by unfold ceiling; omega) (by omega)).trans ?_
  have h1 : (m.choose s : ℝ) ≤ (4*(2*(n:ℝ))/s)^s := by
    refine (choose_bound m s hs le_rfl).trans ?_
    have e : (m : ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
    gcongr
  have hn' : 0 < n := by omega
  have h2 : (↑(ceiling s * 4) : ℝ) ≤ 8*s := by
    exact_mod_cast (show ceiling s * 4 ≤ 8*s by unfold ceiling; omega)
  refine le_trans (mul_le_mul h1
    (mul_le_mul (padded (by omega : 10 ≤ n) hs)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2
        (by positivity : 0 ≤ (n:ℝ))) (s*3)) (by positivity) (by positivity))
      (by positivity) (by positivity)) ?_
  rw [pow_mul _ 2 s, Nat.mul_comm s 3, pow_mul _ 3 s]
  let a := 4 * (2*(n:ℝ))/s
  let b := (4*(n:ℝ)/s)^2
  let c := (8*(s:ℝ)/n)^3
  have eq : a * (b*c) = 65536 := by
    unfold a b c
    field_simp
    ring
  change a^s * (b^s * _ * c^s) ≤ _
  rw [← eq, mul_pow (a := a), mul_pow (a := b)]
  exact le_of_eq (by ring)

def scale : ℕ := 131072

private theorem decay (x K : ℝ) (hx : 0 ≤ x) (hk : 1 ≤ K) (small : K^2*x ≤ 1)
    (hs : 2 ≤ s) :
    (K/2)^s * x^(s/2) ≤ K^3 * x * (1/2)^s := by
  let t := s/2-1
  have he : s/2 = t+1 := by unfold t; omega
  have hl : s ≤ 3+2*t := by unfold t; omega
  have hp := pow_le_pow_right₀ hk hl
  have hq := pow_le_one₀ (n := t) (mul_nonneg (sq_nonneg K) hx) small
  rw [he, div_pow]
  calc
    _ ≤ K^(3+2*t) / 2^s * x^(t+1) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by positivity)) (by positivity)
    _ = K^3 * x * (1/2)^s * (K^2*x)^t := by
      rw [pow_add, pow_mul, mul_pow, pow_succ x t, div_pow, one_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hq

theorem geometric_risk (hn : 432 ≤ n) (hm : 3*m = 4*n) (hs : 2 ≤ s) (h : scale^2*s ≤ n) :
    risk n m s ≤ (scale:ℝ)^3 * (s/n) * (1/2)^s := by
  have hn' : 0 < n := by omega
  have hs' : 2*s ≤ n :=
    (Nat.mul_le_mul_right s (show 2 ≤ scale^2 by unfold scale; norm_num)).trans h
  have sm : (scale:ℝ)^2 * (s/n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast h
  have hd := decay _ _ (by positivity) (by unfold scale; norm_num) sm hs
  rw [show (scale:ℝ)/2 = 65536 by unfold scale; norm_num] at hd
  exact (risk_bound hn hm (by omega) hs').trans hd


private theorem weighted_sum (r : ℕ) :
    (∑ s ∈ Finset.range r, (s:ℝ)*(1/2)^s) = 2 - 2*(r+1 : ℝ)*(1/2)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private theorem combine (n m r : ℕ) :
    (𝔼 H : Config n m, flag (¬ Clear H.H r)) ≤
      ∑ s ∈ Finset.Icc 2 r, risk n m s := by
  let f (H : Config n m) (s : ℕ) :=
    flag (∃ C : Finset (Fin m), C.card = s ∧ Dense (fun j : C => H.H j))
  refine le_trans (b := 𝔼 H, ∑ s ∈ Finset.Icc 2 r, f H s) (Finset.expect_le_expect ?_) ?_
  · intro H _
    have nn (s) (_ : s ∈ Finset.Icc 2 r) : 0 ≤ f H s := flag_nonneg _
    by_cases h : Clear H.H r
    · rw [show flag (¬ Clear H.H r) = 0 by simp [flag,h]]
      exact Finset.sum_nonneg nn
    have e := h
    unfold Clear at e
    push Not at e
    obtain ⟨C,h2,hc,hd⟩ := e
    refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_Icc.mpr ⟨h2,hc⟩))
    have h' : ∃ D : Finset (Fin m), D.card = C.card ∧ Dense (fun j : D => H.H j) :=
      ⟨C,rfl,hd⟩
    simp [flag,f,h,h']
  rw [Finset.expect_sum_comm]
  exact le_rfl

theorem clear_risk (hn : 432 ≤ n) (hm : 3*m = 4*n) (hr : scale^2*r ≤ n) :
    (𝔼 H : Config n m, flag (¬ Clear H.H r)) ≤ 2*(scale:ℝ)^3/n := by
  refine (combine _ _ _).trans ?_
  have hn' : 0 < n := by omega
  calc
    _ ≤ ∑ s ∈ Finset.Icc 2 r, (scale:ℝ)^3/n * (s*(1/2)^s) := by
      refine Finset.sum_le_sum ?_
      intro s hs
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hs
      refine (geometric_risk hn hm lo ((Nat.mul_le_mul_left _ hi).trans hr)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ ∑ s ∈ Finset.range (r+1), (scale:ℝ)^3/n * (s*(1/2)^s) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      exact fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp h).2)
    _ ≤ _ := by
      rw [← Finset.mul_sum, weighted_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
        (by positivity)) ?_
      exact le_of_eq (by ring)

end GrowingDegree.Triple.Expansion
