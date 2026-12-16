module

public import ArithDiagonal

/-! Average one shared random seed per pair. Translation stability is
needed only after averaging, allowing simultaneous overlapping certificates. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {S V A Z : Type} [Fintype S] [DecidableEq S] [AddCommGroup V]
  [Fintype A] [Fintype Z] {π₀ : ℝ}

structure RandomPair (V A Z : Type) [AddCommGroup V] [Fintype A] [Fintype Z] (π₀ : ℝ) where
  u : A → V
  inj : Function.Injective u
  value : V → ℝ
  test : Z → Bool → V → A → ℝ
  unit : ∀ r b x a, |test r b x a| ≤ 1
  mean : ∀ x, (𝔼 r, ∏ b, 𝔼 a, test r b x a) = π₀^2 * value x
  stable : ∀ x (z : Bool → A), (𝔼 r, ∏ b, test r b (x+∑ j, u (z j)) (z b)) =
    𝔼 r, ∏ b, test r b x (z b)

variable (D : S → RandomPair V A Z π₀)

def shifts (i : S × Bool) := (D i.1).u

def otherShifts (i : S) (z : S × Bool → A) :=
  ∑ j ∈ univ.erase i, ∑ b, (D j).u (z (j,b))

def paired (r : S → Z) (x : V) (i : S × Bool) (z : S × Bool → A) :=
  (D i.1).test (r i.1) (!i.2) (x + otherShifts D i.1 z) (z (i.1,!i.2))

theorem paired_omits (r : S → Z) (x : V) : Omits univ (paired D r x) := by
  rintro ⟨i,b⟩ _
  refine ⟨fun _ => (D i).unit _ _ _ _,?_⟩
  intro z a
  have he : otherShifts D i (Function.update z (i,b) a) = otherShifts D i z := by
    apply sum_congr rfl
    intro j hj
    exact sum_congr rfl fun c _ => by simp [(mem_erase.mp hj).1]
  have hn : (!b) ≠ b := by cases b <;> decide
  simp [paired,he,hn]

theorem average_prod (w : S → Z → ℝ) :
    (𝔼 r : S → Z, ∏ i, w i (r i)) = ∏ i, 𝔼 t, w i t := by
  convert independent_product w using 2
  congr 1
  exact Subsingleton.elim _ _

theorem paired_eq (x : V) (z : S × Bool → A) :
    (𝔼 r : S → Z, ∏ j, paired D r x j z) =
      𝔼 r : S → Z, ∏ j : S × Bool, (D j.1).test (r j.1) j.2 (x+offset (shifts D) z) (z j) := by
  let L := fun i r => ∏ b, (D i).test r (!b) (x+otherShifts D i z) (z (i,!b))
  let R := fun i r => ∏ b, (D i).test r b (x+offset (shifts D) z) (z (i,b))
  simp_rw [Fintype.prod_prod_type]
  change (𝔼 r : S → Z, ∏ i, L i (r i)) = 𝔼 r : S → Z, ∏ i, R i (r i)
  rw [average_prod L,average_prod R]
  apply prod_congr rfl
  intro i _
  have he : x+offset (shifts D) z =
      x+otherShifts D i z + ∑ b, (D i).u (z (i,b)) := by
    rw [offset,Fintype.sum_prod_type,← sum_erase_add _ _ (mem_univ i),add_assoc]
    rfl
  unfold R
  rw [he,(D i).stable _ (fun b => z (i,b))]
  simp [L,mul_comm]

end Arithmetic
