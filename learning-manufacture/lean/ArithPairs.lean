module

public import ArithCube

/-! Two independent tests per family. Their product is stable when both
shifts are supported in the same cylinder. Each factor omits its partner. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {S V A : Type} [Fintype S] [DecidableEq S] [AddCommGroup V]
  [Fintype A] [Nonempty A] {π₀ : ℝ}

structure Pairing (V A : Type) [AddCommGroup V] [Fintype A] (π₀ : ℝ) where
  u : A → V
  inj : Function.Injective u
  value : V → ℝ
  test : Bool → V → A → ℝ
  unit : ∀ b x a, |test b x a| ≤ 1
  mean : ∀ x, (∏ b, 𝔼 a, test b x a) = π₀^2 * value x
  stable : ∀ x (z : Bool → A), (∏ b, test b (x+∑ j, u (z j)) (z b)) =
    ∏ b, test b x (z b)

variable (D : S → Pairing V A π₀)

def slots (i : S × Bool) := (D i.1).u

def others (i : S) (z : S × Bool → A) :=
  ∑ j ∈ univ.erase i, ∑ b, (D j).u (z (j,b))

def factor (x : V) (i : S × Bool) (z : S × Bool → A) :=
  (D i.1).test (!i.2) (x + others D i.1 z) (z (i.1,!i.2))

omit [Nonempty A] in
theorem factor_omits (x : V) : Omits univ (factor D x) := by
  rintro ⟨i,b⟩ _
  refine ⟨fun _ => (D i).unit _ _ _,?_⟩
  intro z a
  have he : others D i (Function.update z (i,b) a) = others D i z := by
    apply sum_congr rfl
    intro j hj
    exact sum_congr rfl fun c _ => by simp [(mem_erase.mp hj).1]
  have hn : (!b) ≠ b := by cases b <;> decide
  simp [factor,he,hn]

omit [Nonempty A] in
theorem factor_eq (x : V) (z : S × Bool → A) :
    ∏ j, factor D x j z =
      ∏ j : S × Bool, (D j.1).test j.2 (x+offset (slots D) z) (z j) := by
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  have he : x+offset (slots D) z =
      x+others D i z + ∑ b, (D i).u (z (i,b)) := by
    rw [offset,Fintype.sum_prod_type,← sum_erase_add _ _ (mem_univ i),add_assoc]
    rfl
  rw [he,(D i).stable _ (fun b => z (i,b))]
  simp [factor,mul_comm]

end Arithmetic
