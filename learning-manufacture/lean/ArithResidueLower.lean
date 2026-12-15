module

public import ArithResidueBound

/-! Select a common prefix-block length for every admissible prime.
The resulting time lower bound is uniform over the ordinary binary residue encodings. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {n p S T : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem residue_lower (hw : MixedBound p) (hp : 2^n < p) (hp' : p < 2^(n+1))
    (P : Ω → Program (Fin (n+1)) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 130 ≤ multiplier n S) (hS : 0 < S) (hd : Fintype.card Q ≤ 2^S)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 38/((multiplier n S - 1 : ℕ):ℝ) <
      |(∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ)|) :
    n * Nat.log 2 (n/S) < 280*T := by
  let k := multiplier n S - 1
  let d := n/17 + 1
  have he : 129 ≤ k := by unfold k; omega
  have hs : 2*(2^(70*k)*S) ≤ n := by
    refine le_trans ?_ (multiplier_scale (by omega : 129 ≤ multiplier n S) hS)
    rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have hl := Nat.le_mul_of_pos_right (2^(70*k)) hS
  have hn := Nat.lt_two_pow_self (n := 70*k)
  have hlo : n ≤ 2*(16*d) := by unfold d; omega
  have hhi : 16*d+k ≤ n := by unfold d; omega
  have hq : 2^(16*d) < p := (Nat.pow_le_pow_right (by decide) (by omega : 16*d ≤ n)).trans_lt hp
  have hupp : p ≤ 2^(17*d) :=
    hp'.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have hlow : k*2^(16*d) ≤ p := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := k)).le).trans ?_
    rw [mul_comm,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hhi).trans hp.le
  have ht : k*(16*d) < T := by
    by_contra! h
    exact ha.not_ge (residue_bound hw hq hupp hlow P out unit he hS (by omega) hd h μ hu hμ)
  have hd' : Nat.log 2 (n/S) ≤ 140*k := by
    unfold k multiplier
    unfold multiplier at hk
    omega
  refine (Nat.mul_le_mul hlo hd').trans_lt ?_
  rw [show 2*(16*d)*(140*k) = 280*(k*(16*d)) by ring]
  exact Nat.mul_lt_mul_of_pos_left ht (by decide)

end Arithmetic
