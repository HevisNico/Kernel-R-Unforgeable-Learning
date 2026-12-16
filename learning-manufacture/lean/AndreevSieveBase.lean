module

public import AndreevSieveSplit

/-! # The initial discrepancy before sieving

Each complete block of consecutive integers contributes once to every
residue. The two endpoints of an interval contribute at most one
additional count each to the difference.
-/

@[expose] public section
namespace Andreev.Tower.Sieve
open Finset

variable {k u v : ℕ}

def before (a : GroupAt k) (v : ℕ) :=
  (range v).filter fun m : ℕ => (m : ZMod (step k)) = a.val

def withinClass (a : GroupAt k) (u v : ℕ) :=
  (Ioc u v).filter fun m : ℕ => (m : ZMod (step k)) = a.val

theorem before_bounds (a : GroupAt k) (v : ℕ) :
    v / step k ≤ (before a v).card ∧ (before a v).card ≤ v / step k + 1 := by
  let q := step k
  have pos : 0 < q := Nat.zero_lt_of_lt (step_large k)
  constructor
  · rw [← card_range (v / step k)]
    apply card_le_card_of_injOn (fun i => a.val.val + q*i)
    · intro i hi
      have lim : q*(i+1) ≤ v := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le pos).mp (mem_range.mp hi)
      rw [mul_add,mul_one] at lim
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · change a.val.val + q*i < v
        have : a.val.val < q := ZMod.val_lt _
        omega
      · simp [q]
    · intro i _ j _ eq
      exact Nat.mul_left_cancel pos (Nat.add_left_cancel eq)
  · rw [← card_range (v / step k + 1)]
    apply card_le_card_of_injOn (fun i => i/q)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj eq
      have cong := (ZMod.natCast_eq_natCast_iff i j (step k)).mp
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have e : i % q = j % q := cong
      change i/q = j/q at eq
      rw [← Nat.mod_add_div i q, e, eq, Nat.mod_add_div]

theorem within_card (a : GroupAt k) (le : u ≤ v) :
    (withinClass a u v).card + (before a (u+1)).card = (before a (v+1)).card := by
  have eq : withinClass a u v = before a (v+1) \ before a (u+1) := by
    ext x
    simp only [before, withinClass, mem_filter, mem_sdiff, mem_range, mem_Ioc]
    grind
  have sub : before a (u+1) ⊆ before a (v+1) :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ le))
  rw [eq,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

theorem within_diff (a b : GroupAt k) (le : u ≤ v) :
    (withinClass a u v).card ≤ (withinClass b u v).card + 2 := by
  have := within_card a le
  have := within_card b le
  have := before_bounds a (u+1)
  have := before_bounds b (u+1)
  have := before_bounds a (v+1)
  have := before_bounds b (v+1)
  omega

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unsieved (a : GroupAt k) (w : ℕ → K) (u v : ℕ) :
    mass 1 a w u v = (Fintype.card (GroupAt k) : K) * ∑ m ∈ withinClass a u v, w m := by
  unfold mass term keep withinClass
  rw [mul_sum, sum_filter]
  simp

theorem initial_osc (k : ℕ) :
    Osc k 1 (fun _ => (1:K)) (2 * Fintype.card (GroupAt k)) := by
  intro u v _ le a b
  rw [unsieved, unsieved, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (2:K)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have f : ((withinClass a u v).card : K) ≤ (withinClass b u v).card + 2 := by
    exact_mod_cast within_diff a b le
  have g : ((withinClass b u v).card : K) ≤ (withinClass a u v).card + 2 := by
    exact_mod_cast within_diff b a le
  rw [abs_le]
  constructor <;> linarith only [f,g]

end Andreev.Tower.Sieve
