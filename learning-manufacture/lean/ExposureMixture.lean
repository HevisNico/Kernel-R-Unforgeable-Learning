module

public import ExposureInverse

/-! Convex mixtures of signed sparse Walsh characters. Multiplication adds
the support budgets even if a point is used repeatedly. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
open scoped ProbeBounds.Sampling

variable {V J X : Type} [AddCommGroup V] [Module F V] [DecidableEq J] [Fintype J]
  {m n : ℕ} {a : ℝ}

inductive Mixture (n : ℕ) : ((J → V) → ℝ) → Prop
  | atom (L : Mask (J → V)) (c : ℝ) (hc : |c| ≤ 1) (hs : (support L).card ≤ n) :
      Mixture n (fun v => c * sign (L v))
  | avg {A : Type} [Fintype A] [Nonempty A] (g : A → (J → V) → ℝ)
      (hg : ∀ i, Mixture n (g i)) : Mixture n (fun v => 𝔼 i, g i v)

theorem support_add (L M : Mask (J → V)) :
    (support (L+M)).card ≤ (support L).card + (support M).card := by
  refine le_trans (card_le_card ?_) (card_union_le (support L) (support M))
  intro i hi
  by_contra hn
  simp [support] at hn
  apply (mem_filter.mp hi).2
  apply LinearMap.ext
  intro x
  rw [part_apply,LinearMap.add_apply,← part_apply,← part_apply,hn.1,hn.2]
  simp

private theorem left_atom (L : Mask (J → V)) (c : ℝ) (hc : |c| ≤ 1)
    (hs : (support L).card ≤ n) {g : (J → V) → ℝ} (hg : Mixture m g) :
    Mixture (n+m) (fun v => c * sign (L v) * g v) := by
  induction hg with
  | atom M d hd hm =>
    have h := Mixture.atom (n := n+m) (L+M) (c*d)
      (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hd)
      ((support_add _ _).trans (Nat.add_le_add hs hm))
    convert h using 1
    funext v
    rw [LinearMap.add_apply,sign_add]; ring
  | avg g _ ih =>
    simp only [mul_expect]
    exact .avg (fun i v => c * sign (L v) * g i v) ih

theorem Mixture.mul {f g : (J → V) → ℝ} (hf : Mixture n f) (hg : Mixture m g) :
    Mixture (n+m) (fun v => f v * g v) := by
  induction hf with
  | atom L c hc hs => exact left_atom L c hc hs hg
  | avg w _ ih =>
    simp only [expect_mul]
    exact .avg (fun i v => w i v * g v) ih

theorem Mixture.prod {A : Type} (s : Finset A) (f : A → (J → V) → ℝ)
    (h : ∀ i, Mixture n (f i)) : Mixture (s.card*n) (fun v => ∏ i ∈ s, f i v) := by
  induction s using Finset.induction_on with
  | empty =>
    have hs : (support (0 : Mask (J → V))).card = 0 := by
      simp [support,part]
    simpa [sign_zero] using Mixture.atom (n := 0) _ 1 (by norm_num) hs.le
  | insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi,add_mul,one_mul,add_comm (s.card*n)]
    exact (h i).mul ih

theorem avg_abs_le [Fintype X] (g : X → ℝ) : |𝔼 x, g x| ≤ 𝔼 x, |g x| := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

variable [Fintype V] [Fintype X] [Nonempty X]

def Sparse (T : X → J → V) (m : ℕ) (a : ℝ) :=
  ∀ L : Mask (J → V), L ≠ 0 → (support L).card ≤ m → |𝔼 x, sign (L (T x))| ≤ a

theorem Mixture.compare {g : (J → V) → ℝ} (hg : Mixture n g)
    {T : X → J → V} (h : Sparse T n a) (ha : 0 ≤ a) :
    |(𝔼 x, g (T x)) - 𝔼 v, g v| ≤ a := by
  induction hg with
  | atom L c hc hs =>
    by_cases hn : L = 0
    · simpa only [hn,LinearMap.zero_apply,sign_zero,mul_one,Fintype.expect_const,sub_self,abs_zero]
        using ha
    rw [← mul_expect,← mul_expect,cancel_mask hn,mul_zero,sub_zero,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h L hn hs)
  | avg g _ ih =>
    rw [expect_comm,expect_comm (f := fun v i => g i v),← expect_sub_distrib]
    exact (avg_abs_le _).trans (expect_le univ_nonempty fun i _ => ih i)

end Exposure
