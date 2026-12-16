module

public import ArithEnvelope

/-! Assign an integer frequency to a binary prefix of its normalized
value. Children refine the parent exactly, including incomplete bins. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p i l r : ℕ}

def bin (p i r : ℕ) := 2^i*r/p
def subBin (p i l r : ℕ) := 2^l * ((2^i*r)%p) / p

theorem subBin_lt (hp : 0 < p) (i l r : ℕ) : subBin p i l r < 2^l := by
  rw [subBin,Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by positivity)

theorem refine_bin (hp : 0 < p) (i l r : ℕ) :
    bin p (i+l) r = 2^l * bin p i r + subBin p i l r := by
  rw [bin,pow_add,mul_comm (2^i),mul_assoc]
  have he : 2^l*(2^i*r) = (2^l*(2^i*r/p))*p + 2^l*((2^i*r)%p) := by
    rw [mul_assoc _ _ p,← mul_add,Nat.div_add_mod']
  rw [he,add_comm,Nat.add_mul_div_right _ _ hp,add_comm]
  rfl

theorem subBin_bounds (hp : 0 < p) (i l r : ℕ) :
    (subBin p i l r:ℝ) ≤ (↑(2^l:ℕ):ℝ)*((↑((2^i*r)%p):ℝ)/p) ∧
    (↑(2^l:ℕ):ℝ)*((↑((2^i*r)%p):ℝ)/p) ≤ (subBin p i l r:ℝ)+1 := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (2^l*((2^i*r)%p)) p
  have he := Nat.lt_div_mul_add (a := 2^l*((2^i*r)%p)) hp
  rw [add_mul,one_mul]
  exact_mod_cast he.le

def bucket (p i y : ℕ) := (range p).filter fun r => bin p i r = y

theorem bucket_size (hp : 0 < p) (hi : 2^i ≤ p) (y : ℕ) :
    ((bucket p i y).card:ℝ) ≤ 3*p/2^i := by
  let L := p / 2^i + 2
  have he : bucket p i y ⊆ Ico (y*p/2^i) (y*p/2^i+L) := by
    intro r hr
    have hh := (mem_filter.mp hr).2
    have ha := Nat.div_mul_le_self (2^i*r) p
    have hb := Nat.lt_div_mul_add (a := 2^i*r) hp
    change 2^i*r/p = y at hh
    rw [← hh]
    apply mem_Ico.mpr
    constructor
    · exact Nat.div_le_of_le_mul ha
    have h₁ := Nat.lt_div_mul_add (a := 2^i*r/p*p) (by positivity : 0 < 2^i)
    have h₂ := Nat.lt_div_mul_add (a := p) (by positivity : 0 < 2^i)
    apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    unfold L
    rw [mul_add,mul_add,mul_comm (2^i) 2,mul_comm (2^i) (_ / _),mul_comm (2^i) (p / _)]
    omega
  have hh := card_le_card he
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hh
  rw [le_div_iff₀ (by positivity)]
  have he' : (bucket p i y).card * 2^i ≤ 3*p := by
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    unfold L
    rw [add_mul]
    have := Nat.div_mul_le_self p (2^i)
    omega
  exact_mod_cast he'

end Arithmetic
