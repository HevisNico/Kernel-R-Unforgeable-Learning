module

public import ArithRadical

/-! Outside the bounded radical the last translation reverses the sign
of the entire cube. No estimate for character sums is used for the power phase. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {E I : Type} [Field E] [Fintype E] [Algebra F E] [DecidableEq I] [Fintype I]

def power (χ : Mask E) (d : ℕ) (x : E) := sign (χ (x^(2^(d+1)-1)))

theorem power_cover {χ : Mask E} (hχ : χ ≠ 0) (i : I) (h : I → E)
    (hd : disc (univ.erase i) h ≠ 0) :
    ∃ bad : Finset E, bad.card ≤ 2^(2*Fintype.card I) ∧ ∀ g : I → E,
      (∀ j, j ≠ i → g j = h j) → g i ∉ bad →
      cube (power χ (Fintype.card I)) g = 0 := by
  let s := (univ : Finset I).erase i
  have hi : i ∉ s := notMem_erase i _
  have hu : insert i s = univ := insert_erase (mem_univ i)
  have hc : s.card+1 = Fintype.card I := by rw [← card_insert_of_notMem hi,hu,card_univ]
  have hn : scale χ (disc s h) ≠ 0 := by
    intro he
    apply hχ
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun he (x/disc s h)
    simpa [scale,mul_div_cancel₀ _ (show disc s h ≠ 0 from hd)] using hh
  obtain ⟨bad,hb,hg⟩ := radical_cover hn s h
  rw [hc] at hb
  refine ⟨bad,hb,?_⟩
  intro g eg hv
  obtain ⟨z,hz⟩ := hg (g i) hv
  have he (t : Finset I) (ht : t ∈ s.powerset) :
      ∑ j ∈ t, g j = ∑ j ∈ t, h j :=
    sum_congr rfl fun j hj => eg j (mem_erase.mp (mem_powerset.mp ht hj)).1
  have hD : disc s g = disc s h := prod_congr rfl fun t ht => by rw [he t ht]
  have hL (x) : roots s g x = roots s h x := prod_congr rfl fun t ht => by rw [he t ht]
  have hχz : χ (disc univ g * roots univ g z) ≠ 0 := by
    rw [← hu,disc_insert hi,roots_insert hi,roots_add,hD,hL,hL]
    change χ (disc s h * (roots s h (g i) * roots s h z * (roots s h z + roots s h (g i)))) ≠ 0 at hz
    simpa only [mul_assoc] using hz
  have hp : disc univ g * roots univ g z ≠ 0 := fun e => hχz (by rw [e,map_zero])
  have heq : cube (power χ (Fintype.card I)) g = 𝔼 x, sign (χ (powerSum univ g x)) := by
    simp only [cube,power,powerSum,card_univ,map_sum,Exposure.sign_sum]
  rw [heq]
  apply cancel_sign z
  intro x
  have hh := final_difference univ g x z hp
  have ht := congrArg χ hh
  rw [map_add,(cases_bit _).resolve_left hχz] at ht
  rw [← ht,← add_assoc,double_zero,zero_add]

end Arithmetic
