module

public import ArithNondeterministic

/-! Test the constant prediction to obtain positive density. Apply the
averaged four-direction estimate to the actual block masks. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I : Type} [Fintype I] [DecidableEq I] {m b k : ℕ} {f : (I → F) → ℝ}

theorem density_of_tests (hf : ∀ x, f x = 1 ∨ f x = -1)
    (ht : Tests m f (1/2^b)) (hm : m ≤ Fintype.card I) (hb : 0 < b) :
    1/4 ≤ Exposure.prob (fun x => f x = 1) := by
  let T : Tree I F := .leaf 1
  have hu : T.bounded := by intro x; simp [T,Tree.run]
  have hl : T.misses m := by intro x _; simpa [T,Tree.unread] using hm
  have hh := ht T T hu hl hu hl
  simp only [T,Tree.run,Complex.one_re,mul_one] at hh
  have he (x) : 2*ind (f x = 1) = f x+1 := by rcases hf x with h|h <;> norm_num [ind,h]
  have hd : 2*Exposure.prob (fun x => f x = 1) = (𝔼 x, f x)+1 := by
    simp only [Exposure.prob,mul_expect,he,expect_add_distrib,Fintype.expect_const]
  have hp : (1:ℝ)/2^b ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hb.ne')
  linarith [(abs_le.mp (hh.trans hp)).1]

theorem power_price (hf : Average (Panel I b) f (263/(Fintype.card (Panel I b):ℝ)))
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) :
    CubePrice m b f := by
  refine le_trans (expect_le_expect (fun _ _ => expect_le_expect (fun _ _ => le_abs_self _))) ?_
  refine (hf (fun _ => incidence) (fun _ => incidence_injective)).trans ?_
  obtain ⟨hl,hu,hr,hc,_⟩ := lengths hb hs hm
  have ht := price_lower (by omega : b ≤ m) hu hr
  simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (panel_count hc)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 4) (by positivity)) 16)
  rw [div_pow,one_pow,div_mul_div_comm,one_mul,div_pow,one_pow,← pow_mul,
    ← pow_add,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (show (263:ℝ) ≤ 2^9 by norm_num) (by positivity)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold saving
  ring_nf
  omega

end Arithmetic
