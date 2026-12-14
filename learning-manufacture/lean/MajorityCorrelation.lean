module

public import MajoritySpan
public import Mathlib.Tactic.FieldSimp

/-! The characteristic-two correlation bound on a cube of disjoint blocks.
Both agreement and disagreement are controlled by interpolation. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window
open scoped BigOperators Classical
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (v : I → J → X → Bool) {m d : ℕ}
  (size : Fintype.card J = 2*m+1) (hd : 1 ≤ d) (hm : 32*d^2 ≤ m)
  (sep : ∀ x y, (∀ i j, v i j x = v i j y) → x = y)
  (f : X → Bool) (hf : (∑ i, factor v m i) = val ∘ f)
include size hd hm sep hf

theorem agree {P : X → Bool} (hp : Poly (inputs v) d P) :
    2*(Finset.univ.filter fun x => f x = P x).card ≤
      (2^(2*m+1))^Fintype.card I + (4^m)^Fintype.card I := by
  let E := Finset.univ.filter fun x => f x = P x
  let u := fun i j (x : E) => v i j x.val
  have p : Poly (inputs u) d (P ∘ Subtype.val) :=
    hp.substitute Subtype.val (fun i => .coord i)
  have he : (∑ i, factor u m i) = val ∘ (P ∘ Subtype.val) := by
    funext x
    have e := congrFun hf x.val
    rw [Finset.sum_apply,Function.comp_apply,(Finset.mem_filter.mp x.property).2] at e
    rw [Finset.sum_apply]
    exact e
  have s : ∀ x y : E, (∀ i j, u i j x = u i j y) → x = y :=
    fun x y h => Subtype.ext (sep x y h)
  have h := agreement_card u size hd p he s
  rw [Fintype.card_coe] at h
  exact (Nat.mul_le_mul_left 2 h).trans (family_count size hm)

theorem correlation (card : Fintype.card X = (2^(2*m+1))^Fintype.card I)
    {P : X → Bool} (hp : Poly (inputs v) d P) :
    |𝔼 x, phase (f x) (P x)| ≤ (1/2:ℝ)^Fintype.card I := by
  let E := Finset.univ.filter fun x => f x = P x
  let N := Fintype.card X
  let B := (4^m)^Fintype.card I
  have up : 2*E.card ≤ N+B := by
    unfold N
    rw [card]
    exact agree v size hd hm sep f hf hp
  have neg : Poly (inputs v) d (fun x => !(P x)) := by
    have a := Poly.add hp (Poly.weaken (Nat.zero_le d) (.const true))
    simpa using a
  have low := agree v size hd hm sep f hf neg
  have eq : (Finset.univ.filter fun x => f x = !(P x)) =
      (Finset.univ.filter fun x => ¬f x = P x) := by
    ext x
    cases a : f x <;> cases b : P x <;> simp [a,b]
  rw [eq,← card] at low
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x => f x = P x)
  rw [Finset.card_univ] at total
  have down : N ≤ 2*E.card + B := by unfold E N B; omega
  have sign (x : X) : phase (f x) (P x) = (if f x = P x then (2:ℝ) else 0) - 1 := by
    cases f x <;> cases P x <;> norm_num [phase,bit]
  rw [Finset.expect_eq_sum_div_card]
  simp_rw [sign]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]
  change |(E.card:ℝ)*2 - N| / (N:ℝ) ≤ _
  refine (div_le_div_of_nonneg_right (b := (B:ℝ)) ?_ (by positivity)).trans ?_
  · have u : 2*(E.card:ℝ) ≤ N+B := by exact_mod_cast up
    have l : (N:ℝ) ≤ 2*E.card + B := by exact_mod_cast down
    rw [abs_le]
    constructor <;> linarith
  unfold B N
  rw [card]
  push_cast
  rw [← div_pow]
  have e : (4:ℝ)^m / 2^(2*m+1) = 1/2 := by
    rw [pow_succ 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    field_simp
  rw [e]

end GrowingDegree.Window
