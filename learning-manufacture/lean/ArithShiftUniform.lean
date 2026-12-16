module

public import ArithShiftTwisted
public import ArithTrialScore

/-! Pass from full binary blocks to all nonzero residues, with
the short tail, the omitted zero and the paid time accounted for. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure hiding budget
open Polynomial
namespace CharacterSum
open Interleaved
variable {n d p a S T k : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem uniform (hp : 2^(64*d) < p)
    (hupp : p ≤ 2^(65*d)) (hlow : k*2^(64*d) ≤ p)
    (P : Ω → Interleaved (Fin n) Q) (out : Ω → Q × Tape Q T a → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < budget (64*d) S a)
    (hn : 2^(70*k)*(2*budget (64*d) S a) ≤ 64*d)
    (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*(64*d))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |(∑ i ∈ (range p).erase 0, score P out p μ i)/(p-1:ℝ)| ≤ 38/k := by
  let b := 64*d/2^shiftBits k
  have hb : b = 64*d/2^shiftBits k := rfl
  have hj : 0 < 64*d := lt_of_lt_of_le (by positivity) hn
  obtain ⟨_,hb',hs⟩ := program_scale hk (by positivity) hn rfl hb
  have he : 2^shiftBits k*b ≤ 64*d := by rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hx : k ≤ b := by
    have := Nat.le_mul_of_pos_left (2^(4*k)) (by positivity : 0 < 2*budget (64*d) S a)
    have := Nat.lt_two_pow_self (n := 4*k)
    omega
  have hres : |(∑ i ∈ (range p).erase 0, score P out p μ i)/(p-1:ℝ)| ≤
      (p*error k b + 2^(64*d)+1)/(p-1:ℝ) := by
    have hwords (z : ℕ) :
        |∑ i ∈ range (2^(64*d)), score P out p μ (2^(64*d)*z+i)| ≤ (↑(2^(64*d):ℕ):ℝ)*error k b := by
      rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^(64*d)),← div_le_iff₀ (by positivity),
        ← abs_of_pos (by positivity : 0 < (2:ℝ)^(64*d)),← abs_div,Interleaved.score_block P out μ hj z]
      refine random (fun c => (P c).restrictWord hj z a) out unit
        (fun x => by simp [residueBit,residue_abs]) hk (by rw [Fintype.card_fin]; exact hS)
        (by rw [Fintype.card_fin]; exact hn) hd (by rw [Fintype.card_fin]; exact ht)
        (by rw [Fintype.card_fin]) ?_ μ hu hμ
      exact twisted hp hupp hb' he _
    have hunit := Interleaved.score_bound (p := p) P out unit μ hu hμ
    have ht' := initial_interval _ hunit (show 0 ≤ error k b by unfold error; positivity)
      (by positivity : 0 < 2^(64*d)) hwords p
    rw [Nat.cast_pow,Nat.cast_ofNat] at ht'
    exact drop_zero _ hunit (Fact.out : p.Prime).one_lt ht'
  refine hres.trans ?_
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ha := (le_div_iff₀ hkp).mp (error_rate (by omega : 4 ≤ k) hx)
  have ht₁ : (k:ℝ)*2^(64*d) ≤ p := by exact_mod_cast hlow
  have ht₂ : (k:ℝ) ≤ p := by
    exact (le_mul_of_one_le_right hkp.le (one_le_pow₀ (by norm_num))).trans ht₁
  rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hkp]
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) p),ht₁,ht₂,hpp]

end CharacterSum

end Arithmetic
