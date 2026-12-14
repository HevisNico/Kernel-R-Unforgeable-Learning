module

public import ProbeMoments

/-! Fair block colours with inverse probability weights. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical
variable {J I : Type} [Fintype J] [DecidableEq J]

def agrees (S : Finset J) (a c : J → Bool) := ∀ j ∈ S, c j = a j

theorem color_mean (S : Finset J) (a : J → Bool) :
    (𝔼 c, if agrees S a c then (2:ℝ)^S.card else 0) = 1 := by
  let e : {c // agrees S a c} ≃ (↥Sᶜ → Bool) := {
    toFun c j := c.val j.val
    invFun g := ⟨fun j => if h : j ∈ S then a j else g ⟨j,Finset.mem_compl.mpr h⟩,
      by intro j h; simp [h]⟩
    left_inv c := by
      apply Subtype.ext
      funext j
      by_cases h : j ∈ S
      · simp [h,c.property j h]
      simp [h]
    right_inv g := by
      funext j
      simp [Finset.mem_compl.mp j.property] }
  rw [real_gate,prob,Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_bool,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    div_mul_eq_mul_div,← pow_add,Finset.card_compl_add_card,div_self (by positivity)]

def mono (S : Finset J) (b : Bool) (c : J → Bool) := ∀ j ∈ S, c j = b

def tilt (D : ℕ) (S : Finset J) (b : Bool) (c : J → Bool) : ℝ :=
  if S.card ≤ D ∧ mono S b c then 2^S.card else 0

def ok (D : ℕ) (S T : Finset J) := S.card ≤ D ∧ T.card ≤ D ∧ Disjoint S T

variable (D : ℕ) (S T : Finset J)

omit [Fintype J] [DecidableEq J] in
theorem tilt_pos (b : Bool) (c : J → Bool) : 0 ≤ tilt D S b c := by
  unfold tilt; split <;> positivity

omit [Fintype J] [DecidableEq J] in
theorem tilt_bound (b : Bool) (c : J → Bool) : tilt D S b c ≤ 2^D := by
  unfold tilt
  split
  next h => exact pow_le_pow_right₀ (by norm_num) h.1
  positivity

theorem tilt_mean (b : Bool) : (𝔼 c, tilt D S b c) ≤ 1 := by
  by_cases h : S.card ≤ D
  · rw [← color_mean S (fun _ => b)]
    refine Finset.expect_le_expect fun c _ => ?_
    by_cases u : mono S b c
    · rw [tilt,ite_eq_left ⟨h,u⟩,ite_eq_left (show agrees S (fun _ => b) c from u)]
    rw [tilt,ite_eq_right (fun g => u g.2),ite_eq_right (show ¬agrees S (fun _ => b) c from u)]
  simp [tilt,h]

theorem pair_mean :
    (𝔼 c, tilt D S true c * tilt D T false c) = if ok D S T then 1 else 0 := by
  by_cases h : ok D S T
  · rw [ite_eq_left h,← color_mean (S ∪ T) (fun j => decide (j ∈ S))]
    refine Finset.expect_congr rfl fun c _ => ?_
    have e : agrees (S ∪ T) (fun j => decide (j ∈ S)) c ↔
        mono S true c ∧ mono T false c := by
      constructor
      · intro a
        exact ⟨fun j hj => by simpa [hj] using a j (Finset.mem_union_left _ hj),
          fun j hj => by simpa [Finset.disjoint_right.mp h.2.2 hj] using a j (Finset.mem_union_right _ hj)⟩
      rintro ⟨u,v⟩ j hj
      rcases Finset.mem_union.mp hj with k|k
      · simp [k,u j k]
      simp [Finset.disjoint_right.mp h.2.2 k,v j k]
    simp only [tilt,h.1,h.2.1,true_and,e,Finset.card_union_of_disjoint h.2.2,pow_add]
    split_ifs <;> simp_all
  rw [ite_eq_right h,← Fintype.expect_const (ι := J → Bool) (0:ℝ)]
  refine Finset.expect_congr rfl fun c _ => ?_
  unfold tilt
  split_ifs with a b <;> try simp
  exact (h ⟨a.1,b.1,Finset.disjoint_left.mpr fun j u v =>
    (by decide : true ≠ false) ((a.2 j u).symm.trans (b.2 j v))⟩).elim

end ProbeBounds.Time
