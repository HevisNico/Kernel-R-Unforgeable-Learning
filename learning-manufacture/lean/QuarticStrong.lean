module

public import QuarticOnto
public import KernelTail

/-! Simultaneous mixed rank for one random tensor, with an explicit finite
failure bound. Neither the directions nor the blocks must be fixed in advance. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Sampling
open scoped BigOperators Classical

variable {Ω : Type} [Fintype Ω]

theorem union_bound {X : Type} [Fintype X] (bad : Ω → Prop) (event : X → Ω → Prop)
    (cover : ∀ s, bad s → ∃ x, event x s) :
    prob bad ≤ ∑ x, prob (event x) := by
  simp_rw [indicator]
  have eq (g : X → Ω → ℝ) : (∑ x, 𝔼 s, g x s) = 𝔼 s, ∑ x, g x s := by
    simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [eq]
  refine Finset.expect_le_expect fun s _ => ?_
  split
  next h =>
    obtain ⟨x,hx⟩ := cover s h
    exact (le_of_eq (ite_eq_left hx).symm).trans
      (Finset.single_le_sum (f := fun i => if event i s then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_univ x))
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

end ProbeBounds.Sampling

namespace ProbeBounds.Quartic
open Cubic (support)
open Sampling
open scoped BigOperators Classical
variable {I F Ω : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F]
  [Fintype Ω] [Nonempty Ω] {k t : ℕ} {χ : AddChar F ℂ} {ε : ℝ} {C : Ω → Tensor I F}

def valid (k : ℕ) (q : (I → F) × (I → F) × Finset I × Finset I) :=
  let v := q.1
  let w := q.2.1
  let U := q.2.2.1
  let W := q.2.2.2
  (support v).Nonempty ∧ (support w).Nonempty ∧ support v ≠ support w ∧
  (support v).card ≤ 4*k ∧ (support w).card ≤ 4*k ∧ U.card = 4*k ∧ W.card = 4*k ∧
  Disjoint U W ∧ Disjoint U (support v ∪ support w) ∧ Disjoint W (support v ∪ support w)

abbrev Restriction (I F : Type) [Fintype I] [DecidableEq I] [Field F] (k : ℕ) :=
  {q : (I → F) × (I → F) × Finset I × Finset I // valid k q}

def fails (q : Restriction I F k) (C : Tensor I F) :=
  Module.finrank F (block q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 C).range < 2*k

omit [Fintype F] in
theorem cover (C : Tensor I F) (h : ¬ Strong C k) : ∃ q : Restriction I F k, fails q C := by
  by_contra! hno
  apply h
  intro v w hv hw ne sv sw U W u z dis hu hw'
  let q : Restriction I F k := ⟨(v,w,U,W),hv,hw,ne,sv,sw,u,z,dis,hu,hw'⟩
  exact (le_of_not_gt (hno q)).trans (block_rank v w U W C)

theorem fixed_failure (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (ht : t ≤ 2*k) (tiny : ε ≤ ((Fintype.card F:ℝ)^(4*k*t))⁻¹)
    (q : Restriction I F k) :
    prob (fun s => fails q (C s)) ≤ 4 / (Fintype.card F:ℝ)^(2*k*t) := by
  obtain ⟨⟨v,w,U,W⟩,hv,hw,ne,_,_,u,z,dis,hu,hw'⟩ := q
  exact rank_tail hχ bias pos (block_onto hv hw ne dis hu hw')
    (by rw [Module.finrank_pi,Fintype.card_coe,u]; omega)
    (by rw [Module.finrank_pi,Fintype.card_coe,z]; omega) ht
    (by rwa [show 2*(2*k) = 4*k by omega])

theorem strong_failure (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (ht : t ≤ 2*k) (tiny : ε ≤ ((Fintype.card F:ℝ)^(4*k*t))⁻¹) :
    prob (fun s => ¬ Strong (C s) k) ≤
      (Fintype.card (Restriction I F k):ℝ) * (4 / (Fintype.card F:ℝ)^(2*k*t)) := by
  refine (union_bound _ (fun q s => fails q (C s)) (fun s => cover (C s))).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun q _ => fixed_failure hχ bias pos ht tiny q)

end ProbeBounds.Quartic
