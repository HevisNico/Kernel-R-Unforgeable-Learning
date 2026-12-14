module

public import BooleanQuadratic
public import Mathlib.Tactic.FinCases

/-! # The five-row separation in PR #72 -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
namespace Five

/-- Ten seed positions, numbered from zero in this file. -/
def host (x : Bits 10) : Bits 5 :=
  ![x 5 ^^ x 1 ^^ x 8 ^^ (x 2 && x 6),
    x 2 ^^ x 0 ^^ x 8 ^^ (x 3 && x 4),
    x 4 ^^ x 5 ^^ x 0 ^^ (x 1 && x 9),
    x 3 ^^ x 7 ^^ x 1 ^^ (x 8 && x 9),
    x 5 ^^ x 6 ^^ x 3 ^^ (x 7 && x 0)]

def u (y : Bits 5) := y 0 ^^ y 1 ^^ y 2
def v (y : Bits 5) := y 0 ^^ y 3 ^^ y 4
def w (y : Bits 5) := y 0 ^^ y 1 ^^ y 3 ^^ y 4
def quad (y : Bits 5) := w y ^^ (y 1 && (y 2 ^^ y 3 ^^ y 4))

def cubeSum : (r : ℕ) → (Bits r → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | r+1, f => cubeSum r (fun x => f (Fin.cons true x)) +
              cubeSum r (fun x => f (Fin.cons false x))

lemma cube_eq (r : ℕ) (f : Bits r → ℕ) : cubeSum r f = ∑ x, f x := by
  induction r with
  | zero =>
    rw [cubeSum, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ r ih =>
    rw [cubeSum, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (n := r) (fun _ => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

def count (y : Bits 5) := cubeSum 10 fun x =>
  if host x 0 == y 0 && host x 1 == y 1 && host x 2 == y 2 &&
     host x 3 == y 3 && host x 4 == y 4 then 1 else 0

/-- The density expansion, scaled by the number of seeds. -/
def table (y : Bits 5) : ℕ :=
  22 + (if u y then 0 else 8) + (if v y then 0 else 8) + (if w y then 0 else 4)

private theorem cell00000 : count ![false, false, false, false, false] = table ![false, false, false, false, false] := by decide +kernel
private theorem cell00001 : count ![false, false, false, false, true] = table ![false, false, false, false, true] := by decide +kernel
private theorem cell00010 : count ![false, false, false, true, false] = table ![false, false, false, true, false] := by decide +kernel
private theorem cell00011 : count ![false, false, false, true, true] = table ![false, false, false, true, true] := by decide +kernel
private theorem cell00100 : count ![false, false, true, false, false] = table ![false, false, true, false, false] := by decide +kernel
private theorem cell00101 : count ![false, false, true, false, true] = table ![false, false, true, false, true] := by decide +kernel
private theorem cell00110 : count ![false, false, true, true, false] = table ![false, false, true, true, false] := by decide +kernel
private theorem cell00111 : count ![false, false, true, true, true] = table ![false, false, true, true, true] := by decide +kernel
private theorem cell01000 : count ![false, true, false, false, false] = table ![false, true, false, false, false] := by decide +kernel
private theorem cell01001 : count ![false, true, false, false, true] = table ![false, true, false, false, true] := by decide +kernel
private theorem cell01010 : count ![false, true, false, true, false] = table ![false, true, false, true, false] := by decide +kernel
private theorem cell01011 : count ![false, true, false, true, true] = table ![false, true, false, true, true] := by decide +kernel
private theorem cell01100 : count ![false, true, true, false, false] = table ![false, true, true, false, false] := by decide +kernel
private theorem cell01101 : count ![false, true, true, false, true] = table ![false, true, true, false, true] := by decide +kernel
private theorem cell01110 : count ![false, true, true, true, false] = table ![false, true, true, true, false] := by decide +kernel
private theorem cell01111 : count ![false, true, true, true, true] = table ![false, true, true, true, true] := by decide +kernel
private theorem cell10000 : count ![true, false, false, false, false] = table ![true, false, false, false, false] := by decide +kernel
private theorem cell10001 : count ![true, false, false, false, true] = table ![true, false, false, false, true] := by decide +kernel
private theorem cell10010 : count ![true, false, false, true, false] = table ![true, false, false, true, false] := by decide +kernel
private theorem cell10011 : count ![true, false, false, true, true] = table ![true, false, false, true, true] := by decide +kernel
private theorem cell10100 : count ![true, false, true, false, false] = table ![true, false, true, false, false] := by decide +kernel
private theorem cell10101 : count ![true, false, true, false, true] = table ![true, false, true, false, true] := by decide +kernel
private theorem cell10110 : count ![true, false, true, true, false] = table ![true, false, true, true, false] := by decide +kernel
private theorem cell10111 : count ![true, false, true, true, true] = table ![true, false, true, true, true] := by decide +kernel
private theorem cell11000 : count ![true, true, false, false, false] = table ![true, true, false, false, false] := by decide +kernel
private theorem cell11001 : count ![true, true, false, false, true] = table ![true, true, false, false, true] := by decide +kernel
private theorem cell11010 : count ![true, true, false, true, false] = table ![true, true, false, true, false] := by decide +kernel
private theorem cell11011 : count ![true, true, false, true, true] = table ![true, true, false, true, true] := by decide +kernel
private theorem cell11100 : count ![true, true, true, false, false] = table ![true, true, true, false, false] := by decide +kernel
private theorem cell11101 : count ![true, true, true, false, true] = table ![true, true, true, false, true] := by decide +kernel
private theorem cell11110 : count ![true, true, true, true, false] = table ![true, true, true, true, false] := by decide +kernel
private theorem cell11111 : count ![true, true, true, true, true] = table ![true, true, true, true, true] := by decide +kernel

lemma density (y : Bits 5) : count y = table y := by
  have he : y = ![y 0, y 1, y 2, y 3, y 4] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  generalize y 0 = a, y 1 = b, y 2 = c, y 3 = d, y 4 = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact cell00000
  · exact cell00001
  · exact cell00010
  · exact cell00011
  · exact cell00100
  · exact cell00101
  · exact cell00110
  · exact cell00111
  · exact cell01000
  · exact cell01001
  · exact cell01010
  · exact cell01011
  · exact cell01100
  · exact cell01101
  · exact cell01110
  · exact cell01111
  · exact cell10000
  · exact cell10001
  · exact cell10010
  · exact cell10011
  · exact cell10100
  · exact cell10101
  · exact cell10110
  · exact cell10111
  · exact cell11000
  · exact cell11001
  · exact cell11010
  · exact cell11011
  · exact cell11100
  · exact cell11101
  · exact cell11110
  · exact cell11111


lemma weight (y : Bits 5) :
    (∑ x : Bits 10, if host x = y then (1:ℝ) else 0) =
      32 + 4 * sign (u y) + 4 * sign (v y) + 2 * sign (w y) := by
  have eq : ∀ x, (host x 0 == y 0 && host x 1 == y 1 && host x 2 == y 2 &&
      host x 3 == y 3 && host x 4 == y 4) = true ↔ host x = y := by
    intro x
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
      funext i
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact d
      · exact e
    · intro h
      simp [h]
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (density y)
  simp only [count, cube_eq, eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [h]
  unfold table sign
  split_ifs <;> norm_num

def score (y : Bits 5) := 2 * sign (u y) + 2 * sign (v y) + sign (w y)

lemma formula (q : Bits 5 → Bool) :
    gap host q = |avg (fun y => sign (q y) * score y)| / 32 := by
  have push : (∑ x, sign (q (host x))) =
      ∑ y, sign (q y) * (32 + 4 * sign (u y) + 4 * sign (v y) + 2 * sign (w y)) := by
    simp_rw [← weight, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp
  unfold gap avg
  rw [push]
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  have eq : ∀ y, sign (q y) * (32 + 4 * sign (u y) + 4 * sign (v y) + 2 * sign (w y)) =
      32 * sign (q y) + 2 * (sign (q y) * score y) := by intro y; unfold score; ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∀ a b : ℝ, (32*a+2*b)/2^10 - a/2^5 = b/2^5 / 16 by intros; ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  ring

lemma uv : avg (fun y => sign (u y) * sign (v y)) = 0 := by
  simp_rw [← sign_xor]
  apply balanced _ (unitBit 2)
  intro y
  simp [u, v, shift, unitBit]

lemma uw : avg (fun y => sign (u y) * sign (w y)) = 0 := by
  simp_rw [← sign_xor]
  apply balanced _ (unitBit 2)
  intro y
  simp [u, w, shift, unitBit]

lemma vw : avg (fun y => sign (v y) * sign (w y)) = 0 := by
  simp_rw [← sign_xor]
  apply balanced _ (unitBit 1)
  intro y
  simp [v, w, shift, unitBit]

lemma totalVariation : avg (fun y => |score y|) = 5/2 := by
  have he : ∀ y, |score y| = 5/2 + 3/2 * (sign (u y) * sign (v y)) +
      1/2 * (sign (u y) * sign (w y)) + 1/2 * (sign (v y) * sign (w y)) := by
    intro y
    unfold score
    cases u y <;> cases v y <;> cases w y <;> norm_num [sign]
  simp only [he, addAvg, scale, constAvg, uv, uw, vw]
  norm_num

theorem upper (q : Bits 5 → Bool) : gap host q ≤ 5/64 := by
  have h : |avg (fun y => sign (q y) * score y)| ≤ avg (fun y => |score y|) := by
    rw [abs_le]
    constructor
    · rw [← neg_one_mul, ← scale]
      apply mono
      intro y
      cases q y <;> simp [sign, neg_abs_le, le_abs_self]
    · apply mono
      intro y
      cases q y <;> simp [sign, le_abs_self, neg_le_abs]
  rw [formula]
  rw [totalVariation] at h
  linarith

theorem quadratic : Test 2 quad ∧ gap host quad = 5/64 := by
  constructor
  · exact .xor (.lift (by decide : 1 ≤ 2) (.xor (.xor (.xor (.bit 0) (.bit 1))
      (.bit 3)) (.bit 4))) (.mul (.bit 1) (.xor (.xor (.bit 2) (.bit 3)) (.bit 4)))
  have he : ∀ y, sign (quad y) * score y = |score y| := by
    intro y
    unfold quad score u v w
    cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> cases y 4 <;> norm_num [sign]
  rw [formula]
  simp_rw [he, totalVariation]
  norm_num

def corr (q p : Bits 5 → Bool) := avg (fun y => sign (q y) * sign (p y))

lemma rigidity {q p : Bits 5 → Bool} (hq : Test 1 q) (hp : Test 1 p)
    (h : corr q p ≠ 0) : ∃ c : Bool, ∀ y, sign (q y) = sign c * sign (p y) := by
  let f := fun y => q y ^^ p y
  have ha : Affine f := (linear_affine (.xor hq hp)).2 le_rfl
  have hf : ∀ i x, f (shift (unitBit i) x) = f x := by
    intro i
    obtain ⟨a,he⟩ := ha (unitBit i)
    cases a
    · exact fun x => (he x).trans (Bool.xor_false _)
    · exfalso
      apply h
      unfold corr
      simp_rw [← sign_xor]
      exact balanced f (unitBit i) (fun x => (he x).trans (Bool.xor_true _))
  let o : Bits 5 := fun _ => false
  refine ⟨f o, fun y => ?_⟩
  rw [← constant_of_flips f hf y o]
  unfold f
  rw [sign_xor, mul_assoc, ← sq, sign_sq, mul_one]

lemma tu : Test 1 u := .xor (.xor (.bit 0) (.bit 1)) (.bit 2)
lemma tv : Test 1 v := .xor (.xor (.bit 0) (.bit 3)) (.bit 4)
lemma tw : Test 1 w := .xor (.xor (.xor (.bit 0) (.bit 1)) (.bit 3)) (.bit 4)

lemma linear_formula (q : Bits 5 → Bool) :
    gap host q = |2 * corr q u + 2 * corr q v + corr q w| / 32 := by
  rw [formula]
  have h : ∀ y, sign (q y) * score y = 2 * (sign (q y) * sign (u y)) +
      2 * (sign (q y) * sign (v y)) + sign (q y) * sign (w y) := by
    intro y
    unfold score
    ring
  simp only [h, addAvg, scale, corr]

lemma sameGap {q p : Bits 5 → Bool} (hq : Test 1 q) (hp : Test 1 p)
    (h : corr q p ≠ 0) : gap host q = gap host p := by
  obtain ⟨c,hc⟩ := rigidity hq hp h
  rw [formula, formula]
  simp only [hc, mul_assoc, scale, abs_mul]
  cases c <;> norm_num [sign]

lemma selfCorr (p : Bits 5 → Bool) : corr p p = 1 := by
  simp only [corr, ← sq, sign_sq, constAvg]

lemma symmCorr (p q : Bits 5 → Bool) : corr p q = corr q p := by
  unfold corr
  simp only [mul_comm]

theorem parity : gap host u = 1/16 ∧ gap host v = 1/16 ∧ gap host w = 1/32 := by
  have a : corr u v = 0 := uv
  have b : corr u w = 0 := uw
  have c : corr v w = 0 := vw
  simp only [linear_formula, selfCorr, symmCorr v u, symmCorr w u, symmCorr w v, a, b, c]
  norm_num

theorem linear_upper {q : Bits 5 → Bool} (hq : Test 1 q) : gap host q ≤ 1/16 := by
  by_cases a : corr q u = 0
  · by_cases b : corr q v = 0
    · by_cases c : corr q w = 0
      · rw [linear_formula, a, b, c]
        norm_num
      rw [sameGap hq tw c, parity.2.2]
      norm_num
    exact (sameGap hq tv b).trans_le parity.2.1.le
  exact (sameGap hq tu a).trans_le parity.1.le

lemma outside_zero {p : Bits 5 → Bool} (hp : Test 1 p)
    (hz : p (fun _ => false) = false) (i j : Fin 5)
    (ho : ∃ l, l ≠ i ∧ l ≠ j ∧ p (unitBit l) = true) (q : Bool → Bool → Bool) :
    corr (fun y => q (y i) (y j)) p = 0 := by
  obtain ⟨l,hi,hj,hl⟩ := ho
  obtain ⟨c,hc⟩ := (linear_affine hp).2 le_rfl (unitBit l)
  have he := hc (fun _ => false)
  simp only [Bool.false_xor, hz, hl] at he
  subst c
  unfold corr
  simp_rw [← sign_xor]
  apply balanced _ (unitBit l)
  intro y
  have ha : p (shift (unitBit l) y) = !(p y) := (hc y).trans (Bool.xor_true _)
  rw [ha]
  simp [shift,unitBit,Ne.symm hi,Ne.symm hj]

/-- Every test of two coordinates has precisely the uniform expectation. -/
theorem pairwise_uniform (i j : Fin 5) (q : Bool → Bool → Bool) :
    gap host (fun y => q (y i) (y j)) = 0 := by
  have a : ∀ i j : Fin 5, ∃ l, l ≠ i ∧ l ≠ j ∧ u (unitBit l) = true := by decide
  have b : ∀ i j : Fin 5, ∃ l, l ≠ i ∧ l ≠ j ∧ v (unitBit l) = true := by decide
  have c : ∀ i j : Fin 5, ∃ l, l ≠ i ∧ l ≠ j ∧ w (unitBit l) = true := by decide
  rw [linear_formula, outside_zero tu rfl i j (a i j), outside_zero tv rfl i j (b i j),
    outside_zero tw rfl i j (c i j)]
  norm_num

end Five
end BooleanQuadratic
