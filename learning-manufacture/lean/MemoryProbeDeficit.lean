import MemoryProbeMain
import Mathlib.Tactic.Linarith

/-!
# Comparing a sensor with a saturated reference

A passing law has constant density on its support. A second channel with
the same marginals and smaller support therefore has at least as much total
correlation. This gives the upper bound on the deficit used on page 23.
-/

namespace MemoryProbe

open Finset
open Real (log logb)

variable {V X Y : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    {E t : Finset (V × V)} {π : X → ℝ} {μ : Y → ℝ} {L R : X → X → Y → ℝ}

theorem Balanced.density_nonneg (B : Balanced π μ L) (E : Finset (V × V)) (w : V × V → Y) :
    0 ≤ frameDensity E π L w :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => (B.prior _).le)
    (B.likelihood_nonneg E w x)

theorem Balanced.density_mass (B : Balanced π μ L) (E : Finset (V × V)) :
    ∑ w : V × V → Y, (∏ e, μ (w e)) * frameDensity E π L w = 1 := by
  simp only [frameDensity, likelihood, mul_sum, ← mul_assoc]
  exact frame_sum E π μ L B.mass B.norm B.row

/-- At equality every supported word has likelihood ratio κ to the
power of the cycle rank, even with arbitrary disjoint refinements. -/
theorem Saturated.constant_density {κ : ℝ} (h : Saturated E R κ)
    (B : Balanced π μ R) (ht : Tree E univ t)
    {w : V × V → Y} {x : V → X} (hx : Feasible R E w x) :
    frameDensity E π R w = κ ^ rank E := by
  have hc : (E \ t).card = rank E := by
    rw [card_sdiff_of_subset ht.subset, rank, ← card_univ, ← ht.card]
    omega
  have term (y : V → X) :
      likelihood R E w y = likelihood R t w y * κ ^ rank E := by
    have split : likelihood R E w y = likelihood R t w y * likelihood R (E \ t) w y := by
      rw [mul_comm]
      exact (prod_sdiff ht.subset).symm
    rw [split]
    rcases (B.likelihood_nonneg t w y).eq_or_lt with hz | hy
    · simp [← hz]
    have eq (e) (he : e ∈ E \ t) : R (y e.1) (y e.2) (w e) = κ :=
      h t ht w x hx y ((B.likelihood_pos_iff t w y).mp hy) e
        (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
    congr 1
    unfold likelihood
    rw [prod_congr rfl eq, prod_const, hc]
  simp only [frameDensity, term, ← mul_assoc, ← sum_mul, ht.normalized B w, one_mul]

private theorem tangent {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    d - r ≤ d * log d - d * log r := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr hd)
  rw [Real.log_div hr.ne' hd.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_sub d (r / d), mul_div_cancel₀ _ hd.ne'] at hh
  linarith

/-- A support inclusion is sufficient when the reference is saturated.
Only the new law's entropy appears in the conclusion. -/
theorem tcBits_lower [Nonempty V] (B : Balanced π μ L) (C : Balanced π μ R)
    (conn : Connected fun i j => (i,j) ∈ E)
    {κ : ℝ} (hk : 0 < κ) (sat : Saturated E R κ)
    (sub : ∀ a b l, 0 < L a b l → 0 < R a b l) :
    rank E * logb 2 κ ≤ tcBits E π μ L := by
  obtain ⟨t, ht⟩ := spanning_tree E conn (Classical.arbitrary V)
  let d := frameDensity E π L
  let r := frameDensity E π R
  let q := fun w : V × V → Y => ∏ e, μ (w e)
  have bound (w : V × V → Y) :
      q w * d w - q w * r w ≤ q w * d w * log (d w) - q w * d w * (rank E * log κ) := by
    have hq : 0 < q w := prod_pos fun e _ => B.letter _
    rcases (B.density_nonneg E w).eq_or_lt with hz | hd
    · change 0 = d w at hz
      rw [← hz]
      simp only [mul_zero, zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact mul_nonneg hq.le (C.density_nonneg E w)
    have ex : ∃ x, Feasible L E w x := by
      by_contra! h
      have zero (x) : likelihood L E w x = 0 := le_antisymm
        (not_lt.mp fun pos => h x ((B.likelihood_pos_iff E w x).mp pos))
        (B.likelihood_nonneg E w x)
      simp [frameDensity, zero] at hd
    obtain ⟨x, hx⟩ := ex
    have hr : r w = κ ^ rank E :=
      sat.constant_density C ht (x := x) (w := w) fun e he => sub _ _ _ (hx e he)
    rw [hr, ← Real.log_pow, ← mul_sub, mul_assoc (q w), mul_assoc (q w), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (tangent hd (pow_pos hk _)) hq.le
  have mass : ∑ w, q w * d w = 1 := B.density_mass E
  have ref : ∑ w, q w * r w = 1 := C.density_mass E
  have le := sum_le_sum (s := univ) (fun w _ => bound w)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul (a := rank E * log κ),
    mass, ref, sub_self, one_mul, sub_nonneg] at le
  rw [tcBits, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right le (Real.log_pos one_lt_two).le

end MemoryProbe
