module

public import RankArbitrary

/-! Simultaneous half-rank for all legal pairs of directions and panels of any fixed size. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic.AllSizes
open Sampling
open Cubic (support)
open scoped BigOperators Classical

variable {I F Ω : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F]
  [Fintype Ω] [Nonempty Ω] {h t : ℕ} {χ : AddChar F ℂ} {ε : ℝ} {C : Ω → Tensor I F}

abbrev Test (I F : Type) [Fintype I] [Field F] (h : ℕ) :=
  SparseWord I F h × SparseWord I F h × Panel I h × Panel I h

def Legal (v w : I → F) (U W : Finset I) :=
  (support v).Nonempty ∧ (support w).Nonempty ∧ support v ≠ support w ∧
  Disjoint U W ∧ Disjoint U (support v ∪ support w) ∧ Disjoint W (support v ∪ support w)

def Miss (x : Test I F h) (A : Tensor I F) :=
  let v := x.1.val
  let w := x.2.1.val
  let U := x.2.2.1.val
  let W := x.2.2.2.val
  Legal v w U W ∧ 2 * Module.finrank F (block v w U W A).range < h

def Full (A : Tensor I F) (h : ℕ) := ∀ x : Test I F h, ¬ Miss x A

omit [Fintype F] in
theorem Full.half {A : Tensor I F} (ok : Full A h) {v w : I → F} {U W : Finset I}
    (sv : (support v).card ≤ h) (sw : (support w).card ≤ h) (u : U.card = h) (z : W.card = h)
    (legal : Legal v w U W) : h ≤ 2 * Module.finrank F (mixed A v w U W).range := by
  let x : Test I F h := (⟨v,sv⟩,⟨w,sw⟩,⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,u⟩⟩,
    ⟨W,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,z⟩⟩)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (block_rank v w U W A))
  exact le_of_not_gt fun bad => ok x ⟨legal,bad⟩

theorem fixed (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (ht : 2*t ≤ h) (tiny : ε ≤ ((Fintype.card F:ℝ)^(h*t))⁻¹) (x : Test I F h) :
    prob (fun s => Miss x (C s)) ≤ 4 / (Fintype.card F:ℝ)^(h*t/2) := by
  obtain ⟨v,w,U,W⟩ := x
  by_cases a : Legal v.val w.val U.val W.val
  · obtain ⟨hv,hw,ne,dis,hu,hw'⟩ := a
    have r := rank_tail hχ bias pos (block_onto hv hw ne dis hu hw')
      (by rw [Module.finrank_pi,Fintype.card_coe,Panel.size])
      (by rw [Module.finrank_pi,Fintype.card_coe,Panel.size]) ht tiny
    simpa only [Miss,show Legal v.val w.val U.val W.val from ⟨hv,hw,ne,dis,hu,hw'⟩,
      true_and] using r
  rw [indicator]
  simp [Miss,a]
  positivity

theorem failure (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (hn : h ≤ Fintype.card I) (ht : 2*t ≤ h) (tiny : ε ≤ ((Fintype.card F:ℝ)^(h*t))⁻¹) :
    prob (fun s => ¬ Full (C s) h) ≤
      (((Fintype.card I).choose h ^ 4 * Fintype.card F ^ (2*h) : ℕ) : ℝ) *
        (4 / (Fintype.card F:ℝ)^(h*t/2)) := by
  have count : Fintype.card (Test I F h) ≤
      (Fintype.card I).choose h ^ 4 * Fintype.card F ^ (2*h) := by
    simp only [Test,Fintype.card_prod,Panel,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
    have s := sparse_count (F := F) hn
    refine (Nat.mul_le_mul s (Nat.mul_le_mul_right _ s)).trans_eq ?_
    rw [mul_comm 2 h,pow_mul]
    ring
  have cover' (s : Ω) (a : ¬ Full (C s) h) : ∃ x : Test I F h, Miss x (C s) := by
    unfold Full at a
    push Not at a
    exact a
  refine (union_bound _ _ cover').trans ?_
  refine (Finset.sum_le_sum fun x _ => fixed hχ bias pos ht tiny x).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)

end ProbeBounds.Quartic.AllSizes
