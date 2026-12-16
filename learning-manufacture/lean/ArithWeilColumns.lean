module

public import ArithWeilFrozen

/-! Two bands of initial coefficients separated by half the field order distinguish the auxiliary columns. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
open CharacterSum (Key initial)
variable {K : Type} [Field K] {q B m : ℕ}

theorem initial_injective (hq : 0 < q) : Function.Injective (initial (p := q) (B := B)) := by
  rintro ⟨s,j,i⟩ ⟨t,l,k⟩ h
  have hlo (a : Key q B) : a.2.2.val + CharacterSum.exponent a < q := by
    unfold CharacterSum.exponent
    split <;> omega
  have he (a : Key q B) : initial a % q = a.2.2.val + CharacterSum.exponent a := by
    rw [initial,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hlo a)]
  have hu := congrArg (· % q) h
  rw [he,he] at hu
  unfold initial at h
  rw [hu] at h
  have hj : j = l := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h))
  subst l
  cases s <;> cases t <;> simp [CharacterSum.exponent] at hu ⊢ <;> omega

def column (f : K[X]) (a : Key q B) :=
  (X^a.2.1.val)^q * (f^CharacterSum.exponent a * X^a.2.2.val)

def auxiliary (f : K[X]) (w : Key q B → K) :=
  ∑ a, C (w a) * column f a

theorem column_eq (g : K[X]) (a : Key q B) :
    column (X*g) a = X^initial a * g^CharacterSum.exponent a := by
  rw [column,mul_pow,initial,pow_add,pow_add,mul_comm q,pow_mul]
  ring

end Arithmetic.Weil
