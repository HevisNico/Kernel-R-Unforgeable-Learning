module

public import CubicCollision
public import CubicFlat

/-! The degree-three obstruction to the uniform subcube condition for four translations. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Obstruction
open Quartic
open scoped BigOperators Classical

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [Fintype F] {b : ℕ}

def Flat (P : Polynomial I F) (q : Quad I b) :=
  ¬ exceptional q ∧ ∃ S : Finset I, Fintype.card I ≤ 2 * Fintype.card F * S.card ∧
    ∀ x y, difference P.eval q (replace S x y) = difference P.eval q x

/-- Fix the first distinct pair. Among two independent uniform remaining
panels, the probability of a nonexceptional flat subcube is at least
1/(2p) - 2/M, where p is the field size and M is the number of panels. -/
theorem degree_three [Nonempty I] (P : Polynomial I F) (i k : Panel I b) (ne : i ≠ k) :
    1 / (2 * Fintype.card F : ℝ) - 2 / (Fintype.card (Panel I b) : ℝ) ≤
      prob (fun u : Panel I b × Panel I b => Flat P (i,k,u.1,u.2)) := by
  let _ : Nonempty (Panel I b) := ⟨i⟩
  let Z (u : Panel I b × Panel I b) :=
    𝔼 l, mark (P.color i k l u.1 = P.color i k l u.2)
  have lower : 1 / (Fintype.card F : ℝ) ≤ 𝔼 u, Z u := by
    unfold Z
    rw [Finset.expect_comm]
    exact (Fintype.expect_const _).symm.trans_le
      (Finset.expect_le_expect fun l _ => collision (P.color i k l))
  let a := 1 / (2 * Fintype.card F : ℝ)
  let bad (u : Panel I b × Panel I b) := exceptional (i,k,u.1,u.2)
  let ok (u : Panel I b × Panel I b) := Flat P (i,k,u.1,u.2)
  have bound (u) : Z u ≤ a + mark (ok u) + mark (bad u) := by
    have le : Z u ≤ 1 := by
      refine le_trans (Finset.expect_le_expect (g := fun _ => (1:ℝ)) ?_) (Fintype.expect_const _).le
      intro l _
      unfold mark
      split <;> norm_num
    have pa : 0 ≤ a := by unfold a; positivity
    by_cases h : bad u
    · have pm : 0 ≤ mark (ok u) := by unfold mark; split <;> norm_num
      rw [show mark (bad u) = 1 by simp [mark,h]]
      linarith
    by_cases g : ok u
    · simp [mark,h,g]
      linarith
    simp only [mark,ite_eq_right h,ite_eq_right g,add_zero]
    by_contra! high
    apply g
    refine ⟨h,P.free i k u.1 u.2,?_,P.flat i k u.1 u.2⟩
    have frac : Z u = ((P.free i k u.1 u.2).card : ℝ) / Fintype.card I := by
      unfold Z mark
      rw [Finset.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
        nsmul_eq_mul,mul_one,Finset.card_univ]
      rfl
    rw [frac] at high
    unfold a at high
    have pf := Fintype.card_pos (α := F)
    have pi := Fintype.card_pos (α := I)
    have v := (div_lt_div_iff₀ (by positivity) (by positivity)).mp high
    rw [one_mul,mul_comm] at v
    exact_mod_cast v.le
  have t := lower.trans (Finset.expect_le_expect fun u _ => bound u)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const] at t
  have err : prob bad ≤ 2 / (Fintype.card (Panel I b) : ℝ) := exceptional_pair i k ne
  change _ ≤ prob ok
  rw [Sampling.indicator] at err ⊢
  unfold mark a at t
  have e : 1 / (Fintype.card F : ℝ) = 2 * (1 / (2 * Fintype.card F : ℝ)) := by ring
  linarith

/-- For M > 4p and 2pa ≤ n the hypothesis of the four-translation
estimate forces the proposed uniform bias bound to be at least one. -/
theorem bias_barrier [Nonempty I] (P : Polynomial I F) (χ : AddChar F ℂ)
    {a : ℕ} {β : ℝ} (many : 4 * Fintype.card F < Fintype.card (Panel I b))
    (small : 2 * Fintype.card F * a ≤ Fintype.card I)
    (bound : ∀ q : Quad I b, ¬ exceptional q → ∀ S : Finset I, a ≤ S.card → ∀ x,
      ‖𝔼 y, χ (difference P.eval q (replace S x y))‖ ≤ β) : 1 ≤ β := by
  have pf := Fintype.card_pos (α := F)
  have pm : 1 < Fintype.card (Panel I b) := by omega
  obtain ⟨i,k,ne⟩ := Fintype.one_lt_card_iff.mp pm
  have pos : 0 < 1 / (2 * Fintype.card F : ℝ) - 2 / (Fintype.card (Panel I b) : ℝ) := by
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    have t : 4 * (Fintype.card F : ℝ) < Fintype.card (Panel I b) := by exact_mod_cast many
    linarith
  have hit := pos.trans_le (degree_three P i k ne)
  have ex : ∃ u : Panel I b × Panel I b, Flat P (i,k,u.1,u.2) := by
    by_contra! h
    rw [Sampling.indicator] at hit
    simp [h] at hit
  obtain ⟨u,h,S,size,flat⟩ := ex
  have big := Nat.le_of_mul_le_mul_left (small.trans size) (by positivity)
  have t := bound _ h S big 0
  simp_rw [flat] at t
  rwa [Fintype.expect_const,χ.norm_apply] at t

end ProbeBounds.Obstruction
