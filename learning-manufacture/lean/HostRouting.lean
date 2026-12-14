module

public import RowCoins
public import GeometryLimit

/-! No plans are supplied as hypotheses. Build a plan at every clean
root and charge all roots to the same marked-row experiment. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Marked
open scoped Classical BigOperators

variable {n m R d : ℕ} {H : Host n m} {j : Fin m}

def blank (v : Fin n) : Plan n where
  origin := fun _ => .idle
  level := fun _ => 0
  order := fun _ => 0
  height := 0
  start := v
  tree := fun _ => ⟨fun _ _ => False,fun _ _ => False⟩
  reserved := by intros; rfl
  roots := by simp
  linear := by simp
  product := by simp

def plans (H : Host n m) (R : ℕ) (j : Fin m) :=
  if c : Clean H j R then plan c else blank (H j 0)

def nearby (H : Host n m) (R : ℕ) : Pin n → Finset (Fin m)
  | none => ∅
  | some (v,_) => close H R v

theorem away (pin : Pin n) (h : j ∉ nearby H R pin) (v : Fin n)
    (u : Near H j ∅ (R+1) v) : free pin v := by
  intro b eq
  subst pin
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)

theorem covered (pin : Pin n) :
    exceptions H (plans H R) pin ⊆ broken H R ∪ nearby H R pin := by
  intro j hj
  by_contra g
  have a : Clean H j R := by
    by_contra ha
    exact g (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
  have b : j ∉ nearby H R pin := fun u => g (Finset.mem_union_right _ u)
  apply (Finset.mem_filter.mp hj).2
  rw [plans,dite_eq_left a]
  exact fits a pin (away pin b)

theorem few_plans (sound : Sound H R) : Few H (plans H R) := by
  intro pin
  have h : 2*scale^2*(nearby H R pin).card ≤ n := by
    cases pin with
    | none => simp [nearby]
    | some p => exact sound.2 p.1
  have u := (Finset.card_le_card (covered (H := H) (R := R) pin)).trans
    (Finset.card_union_le _ _)
  apply (Nat.le_div_iff_mul_le (by unfold scale; decide : 0 < scale^2)).mpr
  rw [mul_comm]
  have g := Nat.mul_le_mul_left (scale^2) u
  rw [Nat.mul_add] at g
  have b := sound.1
  rw [Nat.mul_assoc] at b h
  omega

theorem root_bound (inj : Function.Injective H) (R d : ℕ) (j : Fin m) :
    charge H (plans H R j) d j ≤ cost H R (needed d) := by
  unfold charge
  split
  · next fit =>
      by_cases c : Clean H j R
      · rw [plans,dite_eq_left c]
        exact fail_bound c inj d
      have t := fit.root
      rw [plans,dite_eq_right c] at t
      contradiction
  exact cost_nn _ _ _

def budget (H : Host n (2*n)) (R d : ℕ) := 2*(n:ℝ)*cost H R (needed d)

theorem good_host {H : Host n (2*n)} (sound : Sound H R)
    (clear : Clear H (n / scale^2)) (hk : 2 ≤ n / scale^2) (hd : 2 ≤ d) :
    Fools H d (2*n*(1/2:ℝ)^d + budget H R d) := by
  have b : total H (plans H R) d ≤ budget H R d := by
    refine (Finset.sum_le_sum (fun j _ => root_bound (no_repeat clear hk) R d j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,budget]
    push_cast; rfl
  have f := finite_A correlation_proved hd clear (build_routes (few_plans sound) (by omega : 1 ≤ d))
  exact fun pin T ht => (f pin T ht).trans (add_le_add le_rfl b)

theorem budget_mean (hn : 5 ≤ n) (R d : ℕ) :
    (𝔼 H : Host n (2*n), budget H R d) ≤ 12*(n:ℝ)^3*failure R (needed d) := by
  unfold budget
  rw [← Finset.mul_expect]
  exact (mul_le_mul_of_nonneg_left (cost_bound hn R (needed d))
    (by positivity : 0 ≤ 2*(n:ℝ))).trans_eq (by ring)

end GrowingDegree.TriSum.Oriented
