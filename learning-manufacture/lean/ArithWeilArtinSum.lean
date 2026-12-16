module

public import ArithWeilArtinSchreier

/-! Apply the quadratic estimate in the splitting field of a single factor, retaining the original field of summation. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K J : Type} [Field K] [Fintype J] {p : ℕ} [Fact p.Prime]
variable [Fintype K] [DecidableEq K] [CharP K p] [Nonempty J]

theorem artin_sum (ho : p ≠ 2) {d : J → K} (hd : Function.Injective d) :
    ‖∑ x : K, (quadraticChar K (∏ j, (x^p-x+d j)) : ℂ)‖ ≤
      68*((↑(Fintype.card J*p):ℝ)+1)*Real.sqrt (Fintype.card K) := by
  let i := Classical.arbitrary J
  let g := artin p (d i)
  let M := g.SplittingField
  let : Fintype M := Fintype.ofFinite _
  let : CharP M p := (Algebra.charP_iff K M p).mp inferInstance
  have hn : (g.map (algebraMap K M)).degree ≠ 0 := by
    refine ne_of_gt (natDegree_pos_iff_degree_pos.mp ?_)
    rw [natDegree_map,artin_degree]
    exact (Fact.out : p.Prime).pos
  obtain ⟨a,ha⟩ := (SplittingField.splits g).exists_eval_eq_zero hn
  obtain ⟨he,hu⟩ := artin_simple hd i ha
  have hr : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact ho
  have hb := quadratic_rough hr (artin_product_degree (p := p) d) he hu
  simpa only [eval_prod,artin,eval_add,eval_sub,eval_pow,eval_X,eval_C] using hb

end Arithmetic.Weil
