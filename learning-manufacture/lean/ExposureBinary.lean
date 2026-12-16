module

public import ExposureCandidate
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod

/-! Binary coordinates and complementary linear maps. The coefficient space
is embedded in the kernel of the evaluation point map. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Module
abbrev F := ZMod 2

def bit : Bool ≃ F :=
  Equiv.ofBijective (fun b => if b then 1 else 0) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [Fintype.card_bool,ZMod.card]⟩
    intro b c; cases b <;> cases c <;> simp)

theorem bit_xor (b c : Bool) : bit (xor b c) = bit b + bit c := by
  cases b <;> cases c <;> decide

def coords (I : Type) : Bits I ≃ (I → F) := Equiv.arrowCongr (Equiv.refl _) bit

variable {I : Type} [DecidableEq I]

def vector (s : Finset I) (z : Bits ↥s) : I → F :=
  fun i => if h : i ∈ s then bit (z ⟨i,h⟩) else 0

theorem coords_shift (s : Finset I) (x : Bits I) (z : Bits ↥s) :
    coords I (shift s x z) = coords I x + vector s z := by
  funext i
  change bit (shift s x z i) = bit (x i) + vector s z i
  by_cases hi : i ∈ s <;> simp [shift,vector,hi,bit_xor]

theorem vector_inj (s : Finset I) : Function.Injective (vector s) := by
  intro z w he
  funext i
  apply bit.injective
  simpa only [vector,dite_eq_left i.property] using congrFun he i.val

variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module F V] [Module F W] [Module F U]
  [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F U]

theorem embed (h : finrank F V ≤ finrank F W) :
    ∃ f : V →ₗ[F] W, Function.Injective f := by
  rcases h.eq_or_lt with he|hl
  · obtain ⟨f⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
    exact ⟨f.toLinearMap,f.injective⟩
  apply Module.Free.exists_linearMap_injective_of_rank_lt
  rw [← finrank_eq_rank,← finrank_eq_rank]
  exact_mod_cast hl

theorem complement (Z : V →ₗ[F] W) (h : finrank F W + finrank F U ≤ finrank F V) :
    ∃ (A : V →ₗ[F] U) (j : U →ₗ[F] V), (∀ u, A (j u) = u) ∧ ∀ u, Z (j u) = 0 := by
  have hc := Z.finrank_range_add_finrank_ker
  have hb := Z.range.finrank_le
  obtain ⟨j,hj⟩ := embed (show finrank F U ≤ finrank F Z.ker by omega)
  let g := Z.ker.subtype.comp j
  have hi : Function.Injective g := fun _ _ he => hj (Subtype.ext he)
  obtain ⟨A,hA⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨A,g,fun u => DFunLike.congr_fun hA u,fun u => (j u).property⟩

theorem projection (h : finrank F W ≤ finrank F V) :
    ∃ P : V →ₗ[F] W, Function.Surjective P := by
  obtain ⟨j,hj⟩ := embed h
  obtain ⟨P,hP⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  exact ⟨P,fun y => ⟨j y,DFunLike.congr_fun hP y⟩⟩

end Exposure
