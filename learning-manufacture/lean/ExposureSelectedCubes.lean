module

public import ExposureCubeTail

/-! Fourth differences on a uniformly translated inverse face. The union
bound ranges over all residual directions before the adaptive choice. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {X V : Type} [Fintype X] [Nonempty X] [AddCommGroup V] [Fintype V]
  [DecidableEq V] {T : X → V → F} {a ε : ℝ} {t : ℕ}

def fourthCost (N t : ℕ) (a ε : ℝ) :=
  (N:ℝ)^4 * (((4 * Real.exp 1 * t * (128*N))^t + (N:ℝ)^(2*t)*a) /
    (ε*N)^(2*t))

theorem all_cubes (hs : Sparse T (32*t) a) (ha : 0 ≤ a)
    (ht : 0 < t) (he : 0 < ε) :
    prob (fun x => ¬ Cancels Four (fun v => sign (T x v)) ε) ≤
      fourthCost (Fintype.card V) t a ε := by
  let s := univ.filter (fun h : Four → V => Free h)
  have hc : s.card ≤ Fintype.card V ^ 4 :=
    (card_le_univ _).trans_eq (by rw [Fintype.card_fun,show Fintype.card Four = 4 by decide])
  have hu := union_bound s (fun h x => ε < |cube (fun v => sign (T x v)) h|)
    (q := fun x => ¬ Cancels Four (fun v => sign (T x v)) ε) (by
      intro x hx
      by_contra! h
      exact hx ⟨fun _ => (abs_sign _).le,fun d hd => h d (mem_filter.mpr ⟨mem_univ _,hd⟩)⟩)
    (fun h hh => cube_tail hs ha (mem_filter.mp hh).2 ht he)
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E] {k : ℕ}

def live (f : Bits I → F) (s : Finset I) (x : Bits I) (v : ↥s → F) :=
  table f s x ((coords ↥s).symm v)

theorem sparse_live (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (s : Finset I) (j : ℕ) :
    Sparse (live (inverse B χ) s) j (beta (Fintype.card E) j) := by
  have hp : Function.Surjective χ := by
    have hu : ∃ v, χ v ≠ 0 := by
      by_contra! h
      exact hχ (LinearMap.ext h)
    obtain ⟨v,hv⟩ := hu
    intro b
    exact ⟨b • v,by rw [map_smul,(cases_bit _).resolve_left hv,smul_eq_mul,mul_one]⟩
  intro L hn hc
  let v := fun z => shifts B s ((coords ↥s).symm z)
  have hv : Function.Injective v := (shifts_injective B s).comp (coords ↥s).symm.injective
  refine le_trans (le_of_eq ?_) ((sparse_parity hw hp hv L hn).trans (beta_mono hc))
  apply congrArg abs
  apply Fintype.expect_equiv ((coords I).trans B.toEquiv)
  intro x
  have he : live (inverse B χ) s x =
      fun z => χ (B (coords I x)+v z)⁻¹ := by
    funext z
    rw [live,inverse_table]
  rw [he]; rfl

theorem selected_cubes (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (S : Bits I → Finset I) (hS : ∀ x, (S x).card = k)
    (ht : 0 < t) (he : 0 < ε) :
    prob (fun x => ¬ Cancels Four (fun v => sign (live (inverse B χ) (S x) x v)) ε) ≤
      (Fintype.card I).choose k *
        fourthCost (2^k) t (beta (Fintype.card E) (32*t)) ε := by
  refine selected S hS (fun s x => ¬ Cancels Four
    (fun v => sign (live (inverse B χ) s x v)) ε) ?_
  intro s hs
  have hu := all_cubes (sparse_live hw B hχ s (32*t))
    (beta_pos Fintype.card_pos (by omega)) ht he
  rwa [Fintype.card_fun,Fintype.card_coe,hs,ZMod.card] at hu

end Exposure
