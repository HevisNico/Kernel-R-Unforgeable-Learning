module

public import LeakDefs
public import LeakSquare

/-! # The square lemma of §square in the shared model

The part `square` proves the square lemma (`Leak.Square.square_lemma`) for real tables with
values in `[-1, 1]`, shift homomorphisms `U →+ X` of arbitrary finite abelian groups and a real
index function `g`. This file translates the shared model of `LeakDefs` (bit tables
`T_j : X → F₂`, binary linear shifts, bit-valued `g`) into that encoding:

* the tables become the real signs `(-1)^{T_j}` and the shifts their additive maps;
* the two rank promises agree (`rankPromise_square`);
* `η` of a bit-valued `g` is `η` of its sign (`eta_eq_square`);
* the product-law norm `‖P‖_{2,ρ}` is the average of `P` over independent uniform addresses
  (`sum_prodLaw_mul`, `norm2_sq`).

This discharges `SquareLemma` (`squareLemma`) and hence (eq:top) (`topBound`). -/
@[expose] public section
noncomputable section
namespace Leak.Bridge
open Finset Exposure
open scoped BigOperators Classical

section Model
variable {ι X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]

/-- The shift maps as additive homomorphisms. -/
def shiftHom (S : System ι X U) : ι → U →+ X := fun j => (S.shift j).toAddMonoidHom

/-- The sign tables `(-1)^{T_j}` as real tables. -/
def signTable (S : System ι X U) : ι → X → ℝ := fun j y => sign (S.table j y)

theorem signTable_abs_le (S : System ι X U) (j : ι) (y : X) : |signTable S j y| ≤ 1 :=
  (abs_sign _).le

/-- The rank promise of the shared model gives the rank promise of part `square`. -/
theorem rankPromise_square {S : System ι X U} {t : ℕ} (h : RankPromise S.shift t) :
    Leak.Square.RankPromise (shiftHom S) t := by
  intro s hs y
  obtain ⟨u, hu⟩ := h s hs (fun j => y j)
  exact ⟨u, fun j hj => congrFun hu ⟨j, hj⟩⟩

omit [Module F X] in
/-- `η` of a bit-valued function is `η` of its real sign. -/
theorem eta_eq_square [Fintype X] (g : X → F) :
    Leak.eta g = Leak.Square.eta (fun x => sign (g x)) := by
  unfold Leak.eta Leak.Square.eta
  simp only [sign_add]

/-- Integrating against the product law `ρ` of the individual read laws is averaging over
independent uniform addresses. -/
theorem sum_prodLaw_mul [Fintype ι] [Fintype X] [Fintype U] (S : System ι X U)
    (G : (ι → F) → ℝ) :
    ∑ z, S.prodLaw z * G z = 𝔼 y : ι → X, G (fun j => S.table j (y j)) := by
  have h1 : ∀ y : ι → X, G (fun j => S.table j (y j)) =
      ∑ z, (∏ j, if S.table j (y j) = z j then (1 : ℝ) else 0) * G z := by
    intro y
    simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (fun j => S.table j (y j))]
    · simp
    · intro z _ hz
      have hz' : ¬ ∀ j, S.table j (y j) = z j := fun h => hz (funext h).symm
      simp [hz']
    · simp
  simp only [h1]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.expect_mul,
    Leak.Square.expect_pi_prod (fun j x => if S.table j x = z j then (1 : ℝ) else 0)]
  rfl

/-- `‖P‖²_{2,ρ}` is the average of `P²` over independent uniform addresses. -/
theorem norm2_sq [Fintype ι] [Fintype X] [Fintype U] (S : System ι X U)
    (P : (ι → F) → ℝ) :
    S.norm2 P ^ 2 = 𝔼 y : ι → X, P (fun j => S.table j (y j)) ^ 2 := by
  rw [System.norm2, Real.sq_sqrt, sum_prodLaw_mul]
  rw [sum_prodLaw_mul]
  exact Finset.expect_nonneg (fun _ _ => sq_nonneg _)

end Model

/-- **Square lemma** (§square) in the shared model: for `4M ≤ t` and `|H| ≤ 3t - 8M`, every
polynomial `P` of real degree at most `M` satisfies `|E g(x) χ_H(Z) P(Z)|⁴ ≤ η(g) ‖P‖_{2,ρ}⁴`. -/
theorem squareLemma : SquareLemma := by
  intro ι X U _ _ _ _ _ _ _ S t M H g P hS hM hH hP
  obtain ⟨c, hc, hPc⟩ := hP
  have key := Leak.Square.square_lemma (shiftHom S) (rankPromise_square hS) hM (signTable S)
    (signTable_abs_le S) (fun x => sign (g x)) H hH c hc
  have hE : 𝔼 x, 𝔼 u, sign (g x) * chi H (S.read x u) * P (S.read x u) =
      𝔼 w : X × U, sign (g w.1) *
        Leak.Square.chi H (Leak.Square.reads (signTable S) (Leak.Square.addr (shiftHom S) w)) *
        Leak.Square.poly c
          (Leak.Square.reads (signTable S) (Leak.Square.addr (shiftHom S) w)) := by
    rw [Leak.Square.expect_prod_type]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun u _ => ?_))
    rw [hPc]
    rfl
  have hN : S.norm2 P ^ 4 = Leak.Square.normSq (signTable S) c ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm2_sq]
    congr 1
    refine Finset.expect_congr rfl (fun y _ => ?_)
    rw [hPc]
    rfl
  rw [hE, hN, eta_eq_square, Even.pow_abs ⟨2, rfl⟩]
  exact key

/-- (eq:top) with the abstract `η(g)`. -/
theorem topBound : TopBound := squareLemma.top

end Leak.Bridge
