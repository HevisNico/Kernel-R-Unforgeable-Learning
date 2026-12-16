module

public import ExposureVandermonde

/-! An averaging argument for exact table laws. The translation used to
move a table can depend on the input through its evaluation points. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {X U Y : Type} [Fintype X] [Nonempty X] [AddCommGroup U] [Fintype U]
  [AddCommGroup Y] [Fintype Y]

theorem uniform_shift (T : U → Y) (g : U → Y) (hg : Function.Surjective g)
    (ht : ∀ a b, T (a+b) = T a + g b) (p : Y → ℝ) :
    (𝔼 u, p (T u)) = 𝔼 y, p y := by
  have he (y : Y) : (𝔼 u, p (T u + y)) = 𝔼 u, p (T u) := by
    obtain ⟨b,rfl⟩ := hg y
    exact Fintype.expect_equiv (Equiv.addRight b) _ _ fun u => congrArg p (ht _ _).symm
  have hf (u : U) : (𝔼 y, p (T u + y)) = 𝔼 y, p y :=
    Fintype.expect_equiv (Equiv.addLeft (T u)) _ _ fun _ => rfl
  calc
    _ = 𝔼 y, 𝔼 u, p (T u + y) := by simp_rw [he,Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp_rw [hf,Fintype.expect_const]

theorem uniform_action (T : X → Y) (e : U → Equiv.Perm X) (p : Y → ℝ)
    (h : ∀ x, ∃ g : U → Y, Function.Surjective g ∧
      ∀ a b, T (e (a+b) x) = T (e a x) + g b) :
    (𝔼 x, p (T x)) = 𝔼 y, p y := by
  have he (u) : (𝔼 x, p (T (e u x))) = 𝔼 x, p (T x) :=
    Fintype.expect_equiv (e u) _ _ fun _ => rfl
  calc
    _ = 𝔼 u, 𝔼 x, p (T (e u x)) := by simp_rw [he,Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans ?_ (Fintype.expect_const (ι := X) _)
      apply expect_congr rfl
      intro x _
      obtain ⟨g,hg,ht⟩ := h x
      exact uniform_shift _ g hg ht p

variable {E V : Type} [Field E] [Fintype E] [Module F E] [AddCommGroup V] [Module F V]
  {M : ℕ}

variable [Module F Y]

def output (Z : V →ₗ[F] E) (A : V →ₗ[F] (Fin M → E)) (P : E →ₗ[F] Y)
    (x : V) := P (evaluate (A x) (Z x))

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype Y] in
theorem output_action (Z : V →ₗ[F] E) (A : V →ₗ[F] (Fin M → E))
    (P : E →ₗ[F] Y) (hp : Function.Surjective P) (j : (Fin M → E) →ₗ[F] V)
    (hj : ∀ u, A (j u) = u) (hz : ∀ u, Z (j u) = 0)
    (w : J → V) (hw : Function.Injective (fun i => Z (w i))) (hc : Fintype.card J = M)
    (x : V) :
    ∃ g : (Fin M → E) → J → Y, Function.Surjective g ∧
      ∀ a b, (fun i => output Z A P (x + j (a+b) + w i)) =
        (fun i => output Z A P (x + j a + w i)) + g b := by
  let z := fun i => Z x + Z (w i)
  have he : Function.Injective z := fun _ _ h => hw (add_left_cancel h)
  let g := fun b : Fin M → E => fun i => P (evaluate b (z i))
  refine ⟨g,?_,?_⟩
  · intro y
    choose v hv using fun i => hp (y i)
    obtain ⟨u,hu⟩ := interpolate he hc v
    exact ⟨u,funext fun i => (congrArg P (congrFun hu i)).trans (hv i)⟩
  intro a b
  funext i
  simp only [Pi.add_apply,output,g,z,map_add,hj,hz,add_zero,eval_add]
  abel

end Exposure
