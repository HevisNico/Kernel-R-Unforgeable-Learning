module

public import AndreevSieveAverage

/-! # The short and long interval estimates

In the lower portion use the larger set at the previous threshold.
Above the splitting point remove the possible least prime factors
one at a time. The two estimates share the same initial discrepancy.
-/

@[expose] public section
namespace Andreev.Tower.Sieve
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k y z u v t : ℕ} {B D : K} {w : ℕ → K}

def reciprocal (K : Type) [Field K] (y z : ℕ) :=
  ∑ p ∈ Ioc y z, if p.Prime then (p : K)⁻¹ else 0

def RemovedBound (k y z u v : ℕ) (w : ℕ → K) (D : K) : Prop :=
  ∀ p : ℕ, y < p → p ≤ z → p.Prime → ∀ a b : GroupAt k,
    |mass (p-1) a (fun i => w (p*i)) (u/p) (v/p) -
      mass (p-1) b (fun i => w (p*i)) (u/p) (v/p)| ≤ 2 * D * (p : K)⁻¹

theorem long_interval (init : Osc k y w B) (dp : 0 ≤ D)
    (lo : step k ≤ u) (hi : u ≤ v) (le : y ≤ z)
    (removed_bound : RemovedBound k y z u v w D) (a b : GroupAt k) :
    |mass z a w u v - mass z b w u v| ≤ B + 2 * D * reciprocal K y z := by
  induction z,le using Nat.le_induction with
  | base => simpa [reciprocal] using init u v lo hi a b
  | succ z hz ih =>
    have prev := ih fun p hy hp => removed_bound p hy (Nat.le_succ_of_le hp)
    unfold reciprocal at prev
    rw [reciprocal, sum_Ioc_succ_top hz, mul_add,
      ← add_assoc]
    by_cases active : (z+1).Prime ∧ IsUnit ((z+1 : ℕ) : ZMod (step k))
    · obtain ⟨prime,x,hx⟩ := active
      rw [ite_eq_left prime]
      have f := removed prime x hx.symm w a u v
      have g := removed prime x hx.symm w b u v
      have d := removed_bound (z+1) (Nat.lt_succ_of_le hz) le_rfl prime (a/x) (b/x)
      rw [Nat.add_sub_cancel, ← f, ← g] at d
      rw [abs_le] at d prev ⊢
      constructor <;> linarith only [d.1,d.2,prev.1,prev.2]
    · rw [← passive w u v active a, ← passive w u v active b]
      apply prev.trans
      apply le_add_of_nonneg_right
      exact mul_nonneg (mul_nonneg (by norm_num) dp)
        (by split; exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl)

theorem short_interval (init : Osc k y w B) (lo : step k ≤ u) (hi : u ≤ v) (le : y ≤ z)
    (pos : ∀ i ∈ Ioc u v, 0 ≤ w i) (sum : ∑ m ∈ sparse y u v, w m ≤ D) (a b : GroupAt k) :
    |mass z a w u v - mass z b w u v| ≤ B + D := by
  have cap (c : GroupAt k) := (mass_le le pos c).trans
    ((single_mass init lo hi pos c).trans (add_le_add_right sum B))
  rw [abs_le]
  constructor <;> linarith only [cap a,cap b,mass_pos (z := z) pos a,mass_pos (z := z) pos b]

theorem combine (bp : 0 ≤ B) (dp : 0 ≤ D)
    (early : ∀ u v, step k ≤ u → u ≤ v → v ≤ t → ∀ a b : GroupAt k,
      |mass z a w u v - mass z b w u v| ≤ B)
    (late : ∀ u v, t ≤ u → u ≤ v → ∀ a b : GroupAt k,
      |mass z a w u v - mass z b w u v| ≤ D) :
    Osc k z w (B+D) := by
  intro u v hu hv a b
  by_cases small : v ≤ t
  · exact (early u v hu hv small a b).trans (le_add_of_nonneg_right dp)
  by_cases big : t ≤ u
  · exact (late u v big hv a b).trans (le_add_of_nonneg_left bp)
  have ut : u ≤ t := by omega
  have tv : t ≤ v := by omega
  have top := early u t hu ut le_rfl a b
  have bot := late t v le_rfl tv a b
  have split (c : GroupAt k) : mass z c w u v = mass z c w u t + mass z c w t v :=
    split_sum _ ut tv
  rw [split,split]
  rw [abs_le] at top bot ⊢
  constructor <;> linarith only [top.1,top.2,bot.1,bot.2]

end Andreev.Tower.Sieve
