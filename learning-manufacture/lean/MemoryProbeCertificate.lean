import MemoryProbeSupport
import MemoryProbeQuotient
import MemoryProbeMoments

/-!
# Recognizing group differences on a single probe

The algebraic and support part of Theorem 1 of *When can one network certify
a memory law for all networks?* (30 December 2026), pp. 6–8. Combining the
overlap and lifting arguments removes all assumptions on the quotient.
-/

namespace MemoryProbe

open Finset

variable {V X Y : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    {E : Finset (V × V)} {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

/-- The group, its uniform quotient, and the disjoint refinements are
conclusions. There is no bound on the number of hidden states or letters. -/
theorem difference_of_saturated [Nonempty X] (B : Balanced π μ L)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j)
    (sat : Saturated E L (scale π μ L)) :
    DifferenceModel π (fun x z y => μ y * L x z y) := by
  obtain ⟨hl, hr⟩ := sat.overlaps B asym conn hχ
  obtain ⟨Q, fin, ne, f, perm, surj, supp, flat, uniform, cover⟩ :=
    permutation_quotient π μ L B.prior B.mass B.letter B.nonneg B.row B.src B.tgt hl hr
  have lift := sat.lifts B (scale_pos π μ L B.mass B.prior B.letter B.row) conn f perm surj supp
  apply difference_of_regular π μ L B.letter B.nonneg B.row f perm surj supp flat uniform
  apply regular_of_lifts asym conn hχ _ lift
  intro a b
  obtain ⟨l, hl⟩ := cover a b
  exact ⟨perm l, Set.mem_range_self l, hl⟩

/-- Two quotient configurations agreeing in their tree differences must
agree in all differences. Multiplication order matters for nonabelian groups. -/
theorem Tree.differences {t : Finset (V × V)} (ht : Tree E univ t)
    {H : Type} [Group H] (x y : V → H)
    (h : ∀ a b, (a,b) ∈ t → x b * (x a)⁻¹ = y b * (y a)⁻¹)
    (i j : V) : x j * (x i)⁻¹ = y j * (y i)⁻¹ := by
  let g := (x i)⁻¹ * y i
  have pair (a b) (hab : (a,b) ∈ t) : y a = x a * g ↔ y b = x b * g := by
    have e : y b = (x b * (x a)⁻¹) * y a := by rw [h a b hab]; simp
    rw [e, ← mul_left_cancel_iff (a := x b * (x a)⁻¹) (b := y a)]
    simp [mul_assoc]
  have h₀ : y i = x i * g := by simp [g]
  have hj := (ht.propagate (fun a => y a = x a * g) pair i (mem_univ _) j (mem_univ _)).mp h₀
  rw [hj, h₀]
  simp [mul_assoc]

/-- Conversely a quotient difference channel saturates on every spanning tree.
The graph need not have high chromatic number for this direction. -/
theorem saturated_of_difference (B : Balanced π μ L)
    (hm : DifferenceModel π (fun x z y => μ y * L x z y)) :
    Saturated E L (scale π μ L) := by
  obtain ⟨H, grp, fin, f, ν, _, _, _, disj, factor, flat⟩ :=
    DifferenceModel.scale π μ L B.letter B.src hm
  rw [scale_of_flat π μ L B.mass B.row B.nonneg _ flat]
  intro t ht w x hx y hy e he _
  have tree (a b) (hab : (a,b) ∈ t) :
      f (x b) * (f (x a))⁻¹ = f (y b) * (f (y a))⁻¹ := by
    apply disj _ _ (w (a,b))
    · rw [← factor]
      exact mul_pos (B.letter _) (hx _ (ht.subset hab))
    rw [← factor]
    exact mul_pos (B.letter _) (hy _ hab)
  have diff := ht.differences (f ∘ x) (f ∘ y) tree e.1 e.2
  simp only [Function.comp_apply] at diff
  apply flat
  have pos := mul_pos (B.letter (w e)) (hx e he)
  rw [factor, diff, ← factor] at pos
  exact pos_of_mul_pos_right pos (B.letter _).le

end MemoryProbe
