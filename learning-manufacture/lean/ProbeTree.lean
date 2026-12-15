module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Adaptive probes, with repetitions allowed. The set of untouched
coordinates is computed on the actual path, including the last probe. -/
@[expose] public section
namespace ProbeBounds
open scoped BigOperators

inductive Tree (I A : Type) where
  | leaf (value : ℂ)
  | ask (i : I) (next : A → Tree I A)

variable {I A : Type} [DecidableEq I] [Fintype I]

def Tree.run : Tree I A → (I → A) → ℂ
  | .leaf c, _ => c
  | .ask i next, x => (next (x i)).run x

def Tree.unread : Tree I A → (I → A) → Finset I
  | .leaf _, _ => Finset.univ
  | .ask i next, x => ((next (x i)).unread x).erase i

theorem Tree.stable (T : Tree I A) {x y : I → A}
    (h : ∀ i ∉ T.unread x, y i = x i) :
    T.run y = T.run x ∧ T.unread y = T.unread x := by
  induction T with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i next ih =>
    have e := h i (by simp [unread])
    simp only [run,unread,e]
    obtain ⟨u,v⟩ := ih (x i) fun j hj => h j (by simp [unread,hj])
    exact ⟨u,congrArg (fun s : Finset I => s.erase i) v⟩

def replace (S : Finset I) (x y : I → A) (i : I) := if i ∈ S then y i else x i

omit [Fintype I] in
theorem exchange (S : (I → A) → Finset I)
    (stable : ∀ x y, S (replace (S x) x y) = S x) :
    Function.Involutive (fun p : (I → A) × (I → A) =>
      (replace (S p.1) p.1 p.2, replace (S p.1) p.2 p.1)) := by
  rintro ⟨x,y⟩
  dsimp only
  rw [stable]
  apply Prod.ext <;> funext i <;> by_cases e : i ∈ S x <;> simp [replace,e]

variable [Fintype A] [Nonempty A]

theorem resample (S : (I → A) → Finset I)
    (stable : ∀ x y, S (replace (S x) x y) = S x) (f : (I → A) → ℂ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (replace (S x) x y) := by
  have eq := Fintype.expect_equiv (exchange S stable).toPerm
    (fun p => f (replace (S p.1) p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at eq
  simpa using eq.symm

def fill (D : Finset I) (x : I → A) (z : ↥D → A) (i : I) :=
  if h : i ∈ D then z ⟨i,h⟩ else x i

theorem fill_average (D : Finset I) (f : (I → A) → ℂ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 z : ↥D → A, f (fill D x z) := by
  let e : Equiv.Perm ((I → A) × (↥D → A)) := Function.Involutive.toPerm
    (fun p => (fill D p.1 p.2,fun i => p.1 i.val)) (by
      rintro ⟨x,z⟩
      apply Prod.ext
      · funext i; by_cases h : i ∈ D <;> simp [fill,h]
      funext i; simp [fill])
  have eq := Fintype.expect_equiv e (fun p => f (fill D p.1 p.2)) (fun p => f p.1)
    (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at eq
  simpa using eq.symm

end ProbeBounds
