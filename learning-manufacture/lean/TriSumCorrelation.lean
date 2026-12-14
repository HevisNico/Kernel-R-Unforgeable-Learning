module

public import MajorityCorrelation
public import TriSumReduction
public import Mathlib.Algebra.BigOperators.Fin

/-! Discharge the correlation input to the random-host reduction of A.
The block width is 64d² + 1 and there are exactly d non-overlapping blocks. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Window Filter
open scoped BigOperators Topology

private theorem xor_sum (k : ℕ) (b : Fin k → Bool) :
    (∑ i, val (b i)) = val ((List.ofFn b).foldr Bool.xor false) := by
  induction k with
  | zero => simp [val]
  | succ k ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.foldr_cons,val_add,ih]

abbrev Rows (d : ℕ) := Option (Fin (d-1))
abbrev Cols (d : ℕ) := Fin (2*width d+1)

def entry (d : ℕ) (i : Rows d) (j : Cols d) := read d (i,j)

private theorem separate_bits (d : ℕ) (x y : Bits d)
    (h : ∀ i j, entry d i j x = entry d i j y) : x = y :=
  Prod.ext (funext fun j => h none j) (funext fun i => funext fun j => h (some i) j)

private theorem total_xor (d : ℕ) :
    (∑ i, factor (entry d) (width d) i) = val ∘ hard d := by
  funext x
  rw [Finset.sum_apply,Fintype.sum_option]
  change val (majority x.1) + (∑ i, val (majority (x.2 i))) =
    val (majority x.1 ^^ (List.ofFn fun i => majority (x.2 i)).foldr Bool.xor false)
  rw [xor_sum (d-1) (fun i => majority (x.2 i)),val_add]

theorem correlation_proved : Correlation := by
  intro d hd P hp
  have blocks : Fintype.card (Rows d) = d := by
    simp [Rows]
    omega
  have count : Fintype.card (Bits d) = (2^(2*width d+1))^Fintype.card (Rows d) := by
    unfold Bits Input Block Rows
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_option,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    rw [pow_succ (2^(2*width d+1)),mul_comm]
  have gap := Window.correlation (entry d) (Fintype.card_fin _) (by omega : 1 ≤ d)
    (le_refl (32*d^2)) (separate_bits d) (hard d) (total_xor d) count (P := P) hp
  rw [blocks] at gap
  exact gap

theorem random_of_routes {η : ℝ} (pos : 0 < η) (small : η ≤ 1/4096000) (R : Routing η) :
    Tendsto (miss η) atTop (𝓝 0) :=
  random_of_routing pos small correlation_proved R

end GrowingDegree.TriSum
