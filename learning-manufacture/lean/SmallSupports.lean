module

public import Sublinear

/-! # The short-parity step of Theorem C, §5

No label assumption. The slots are split into two summands only to
parameterize the locality k+d and the resilience requirement τ ≥ k.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical
variable {k d m n s : ℕ}

def supportCost (k d n m r : ℕ) :=
  ((2:ℝ)*(k+d)*r)^(k+d) * (m / Real.sqrt ((n:ℝ)^k))

lemma support_bound (hn : 2*(k+d)+1 ≤ n) {r : ℕ} (hs : s ≤ r) :
    event k d n m s ≤ supportCost k d n m r ^ s := by
  refine (event_bound (by omega : k+d ≤ n) (by omega) m s).trans ?_
  rw [mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (powers_bound (k := k) (d := d) hn s) (by positivity)) (by positivity)) ?_
  have h1 : (k+2*d)*s/2 ≤ (k+d)*r := by
    have hu := Nat.mul_le_mul_left (k+d) hs
    have he : (k+2*d)*s ≤ 2*((k+d)*s) := by nlinarith
    omega
  have h2 : (((k+2*d)*s/2 : ℕ) : ℝ) ≤ (k+d:ℝ)*r := by exact_mod_cast h1
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h2 ((k+d)*s)) (by positivity)) (by positivity)) ?_
  rw [pow_mul, ← mul_pow, ← mul_pow]
  unfold supportCost
  refine le_of_eq (congrArg (fun x : ℝ => x^s) ?_)
  simp only [mul_pow]
  ring

def failure (P : PredBits k d) (n m r : ℕ) :=
  avg fun H : Host k d n m => flag (¬ UniformUpTo (generator P H) r)

theorem growing_supports (P : PredBits k d) (hp : Level P) (M R : ℕ → ℕ)
    (ht : Tendsto (fun n => supportCost k d n (M n) (R n)) atTop (𝓝 0)) :
    Tendsto (fun n => failure P n (M n) (R n)) atTop (𝓝 0) := by
  have hu := ht.const_mul 2
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop (2*(k+d)+1),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hs
  have hz : 0 ≤ supportCost k d n (M n) (R n) := by unfold supportCost; positivity
  have h := clear_growth (m := M n) (n := n) (k := k) (d := d) (R n) _ hz hs.le
    (fun s _ he => support_bound (m := M n) (k := k) (d := d) hn he)
  refine le_trans ?_ (h.trans (sub_le_self _ (by positivity)))
  apply mono
  intro H
  have himp : Clear H (R n) → UniformUpTo (generator P H) (R n) := by
    intro hc s hle e q
    have eq := level_uniform P hp H hc hle e (fun y => sign (q y))
    change |avg (fun x => sign (q (generator P (H ∘ e) x))) - _| / 2 = 0
    rw [eq,sub_self,abs_zero,zero_div]
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

lemma log_estimate {D L : ℕ} (hD : 2 ≤ D) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hm : (m:ℝ) ≤ (n:ℝ)^D / (L:ℝ)^(100*(2*D+d))) :
    supportCost (2*D) d n m (L^21) ≤
      ((2:ℝ)*(2*D+d))^(2*D+d) * (1 / (L:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl : (0:ℝ) < L := by linarith
  unfold supportCost
  rw [show (n:ℝ)^(2*D) = ((n:ℝ)^D)^2 by rw [← pow_mul,mul_comm D],
    Real.sqrt_sq (by positivity), Nat.cast_pow, mul_pow, ← pow_mul]
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (m:ℝ)/(n:ℝ)^D ≤ 1 / (L:ℝ)^(100*(2*D+d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (le_div_iff₀ (by positivity)).mp hm
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_succ]
  apply pow_le_pow_right₀ hL'
  omega

/-- Theorem C, short-support step: arbitrary tests on up to L^21 outputs
simultaneously have zero gap with high probability. Any diverging L works,
in particular the ceiling of the natural logarithm. -/
theorem short_C {D : ℕ} (hD : 2 ≤ D) (P : PredBits (2*D) d) (hp : Level P)
    (M L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hm : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^D / (L n:ℝ)^(100*(2*D+d))) :
    Tendsto (fun n => failure P n (M n) (L n ^ 21)) atTop (𝓝 0) := by
  apply growing_supports P hp M (fun n => L n ^ 21)
  have he := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hL
  have hu := he.const_mul (((2:ℝ)*(2*D+d))^(2*D+d))
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => by unfold supportCost; positivity
  filter_upwards [hm,hL.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with n h l hn
  exact log_estimate hD l hn h

end BooleanQuadratic
