module

public import ArithTrialInterval
public import ArithDigitSaving

/-! Sixteen-bit digit blocks absorb the cost of the independent
character estimate and of the interleaved reply log. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Interleaved
variable {n d p a S T k : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem residue_bound (hw : MixedBound p) (hp : 2^(16*d) < p)
    (hupp : p ≤ 2^(17*d)) (hlow : k*2^(16*d) ≤ p)
    (P : Ω → Interleaved (Fin n) Q) (out : Ω → Q × Tape Q T a → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < budget (16*d) S a)
    (hn : 2^(70*k)*(2*budget (16*d) S a) ≤ 16*d)
    (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*(16*d))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |(∑ i ∈ (range p).erase 0, score P out p μ i)/(p-1:ℝ)| ≤ 38/k := by
  let b := 16*d/2^shiftBits k
  have hb : b = 16*d/2^shiftBits k := rfl
  have hh : 0 < 16*d := lt_of_lt_of_le (by positivity) hn
  obtain ⟨_,hb',hs⟩ := program_scale hk (by positivity) hn rfl hb
  have he : 2^shiftBits k*b ≤ 16*d := by rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hx : k ≤ b := by
    have := Nat.le_mul_of_pos_left (2^(4*k)) (by positivity : 0 < 2*budget (16*d) S a)
    have := Nat.lt_two_pow_self (n := 4*k)
    omega
  have hc : DigitBudget p (16*d) b (digitLimit b d) := by
    unfold digitLimit
    simpa only [Nat.cast_ofNat] using (sparse_budget (b := b) hp)
  have ht' := nonzero hw hh hp (by unfold digitLimit; positivity) hc
    P out unit hk hS hn hd ht hb (digit_saving hupp (Fact.out : p.Prime).pos hb' he) μ hu hμ
  refine ht'.trans ?_
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ha := (le_div_iff₀ hkp).mp (error_rate (by omega : 4 ≤ k) hx)
  have ht₁ : (k:ℝ)*2^(16*d) ≤ p := by exact_mod_cast hlow
  have ht₂ : (k:ℝ) ≤ p := by
    exact (le_mul_of_one_le_right hkp.le (one_le_pow₀ (by norm_num))).trans ht₁
  rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hkp]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p),ht₁,ht₂,hpp]


end Interleaved

end Arithmetic
