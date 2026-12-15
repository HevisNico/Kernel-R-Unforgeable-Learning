module

public import ExposureMixture

/-! Even moments of weighted counts and centred collisions. The independent
table uses the same value at repeated points of each tuple. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
open scoped ProbeBounds.Sampling
variable {V J X A : Type} [AddCommGroup V] [Module F V] [Fintype V]
  [DecidableEq J] [Fintype J] [Fintype X] [Nonempty X] [Fintype A]
  {m n : ℕ} {a : ℝ}

theorem moment_compare (u : A → (J → V) → ℝ) (hu : ∀ i, Mixture m (u i))
    {T : X → J → V} (h : Sparse T (n*m) a) (ha : 0 ≤ a) :
    (𝔼 x, (∑ i, u i (T x))^n) ≤
      (𝔼 v, (∑ i, u i v)^n) + (Fintype.card A:ℝ)^n * a := by
  let g := fun (p : Fin n → A) v => ∏ i, u (p i) v
  have hp (p) : Mixture (n*m) (g p) := by
    simpa only [card_univ,Fintype.card_fin] using
      Mixture.prod (univ : Finset (Fin n)) (fun i => u (p i)) (fun i => hu _)
  have he (v) : (∑ i, u i v)^n = ∑ p, g p v := Fintype.sum_pow (fun i => u i v) n
  simp only [he,← sum_avg]
  have hw (p) : (𝔼 x, g p (T x)) ≤ (𝔼 v, g p v) + a := by
    linarith [(abs_le.mp ((hp p).compare h ha)).2]
  refine le_trans (sum_le_sum (s := univ) (fun p _ => hw p)) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow]

theorem symbol_expansion (y z : V) (b : Bool) :
    symbol y b z = 𝔼 l : Mask V, (if b ∧ l ≠ 0 then sign (l (-y)) else 0) * sign (l z) := by
  cases b
  · simp [symbol]
  have he (l : Mask V) : (if True ∧ l ≠ 0 then sign (l (-y)) else 0) * sign (l z)
      = sign (l (z-y)) - (if l = 0 then 1 else 0) := by
    by_cases hl : l = 0
    · simp [hl,sign_zero]
    simp [hl,sub_eq_add_neg,sign_add,mul_comm]
  simp only [he,expect_sub_distrib,orthogonal,single_mean,mask_count,sub_eq_zero,symbol,ite_true]

theorem linear_mixture (p : (J → V) →ₗ[F] V) (s : Finset J)
    (hs : s.card ≤ m) (hp : ∀ j ∉ s, ∀ v, p (Pi.single j v) = 0)
    (y : V) (b : Bool) : Mixture m (fun z => symbol y b (p z)) := by
  simp only [symbol_expansion y]
  refine .avg (fun (l : Mask V) z => (if b ∧ l ≠ 0 then sign (l (-y)) else 0) * sign (l (p z))) ?_
  intro l
  have hw : support (l.comp p) ⊆ s := by
    intro j hj
    by_contra hn
    apply (mem_filter.mp hj).2
    exact LinearMap.ext fun v => by rw [part_apply,LinearMap.comp_apply,hp _ hn,map_zero]; rfl
  exact Mixture.atom (l.comp p) _ (by split; exact (abs_sign _).le; simp)
    ((card_le_card hw).trans hs)

theorem symbol_mixture (y : V) (b : Bool) (j : J) :
    Mixture 1 (fun z : J → V => symbol y b (z j)) := by
  apply linear_mixture (LinearMap.proj j) {j} (by simp) _ y b
  intro i hi v
  simp only [mem_singleton] at hi
  simp [Ne.symm hi]

theorem collision_mixture (i j : J) :
    Mixture 2 (fun z : J → V => symbol 0 true (z i - z j)) := by
  refine linear_mixture (V := V) (m := 2) ((LinearMap.proj i : (J → V) →ₗ[F] V) - LinearMap.proj j) {i,j}
    (card_insert_le _ _ |>.trans (by simp)) ?_ 0 true
  intro p hp v
  simp at hp
  simp [Ne.symm hp.1,Ne.symm hp.2]

end Exposure
