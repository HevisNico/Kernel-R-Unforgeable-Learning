module

public import ArithMixed
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pigeonhole

/-! Auxiliary polynomials for a quadratic character. The two ranges
of initial exponents are disjoint modulo the characteristic. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p B : ℕ} [Fact p.Prime]

abbrev Key (p B : ℕ) := Bool × Fin B × Fin (p/2)

def exponent (a : Key p B) := if a.1 then p/2 else 0
def initial (a : Key p B) := a.2.2.val + exponent a + p*a.2.1.val

theorem initial_injective : Function.Injective (initial (p := p) (B := B)) := by
  rintro ⟨s,j,i⟩ ⟨t,l,k⟩ h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlo (a : Key p B) : a.2.2.val + exponent a < p := by
    unfold exponent
    split <;> omega
  have he (a : Key p B) : initial a % p = a.2.2.val + exponent a := by
    rw [initial,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hlo a)]
  have hu := congrArg (· % p) h
  rw [he,he] at hu
  unfold initial at h
  rw [hu] at h
  have hj : j = l := Fin.ext (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h))
  subst l
  cases s <;> cases t <;> simp [exponent] at hu ⊢ <;> omega

def term (f : (ZMod p)[X]) (a : Key p B) :=
  X^a.2.2.val * (X^p)^a.2.1.val * f^exponent a

def auxiliary (f : (ZMod p)[X]) (w : Key p B → ZMod p) :=
  ∑ a, C (w a) * term f a

theorem term_eq (g : (ZMod p)[X]) (a : Key p B) :
    term (X*g) a = X^initial a * g^exponent a := by
  rw [term,mul_pow,initial,pow_add,pow_add,pow_mul]
  ring

end CharacterSum

end Arithmetic
