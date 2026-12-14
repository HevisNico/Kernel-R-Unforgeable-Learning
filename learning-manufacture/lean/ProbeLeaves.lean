module

public import ProbeSecond

/-! Trim the unread set deterministically on each leaf. A zero leaf
needs no size hypothesis. Outside coordinates can be sampled as a full
word because the positions in D are overwritten in both executions. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators

variable {I A : Type} [DecidableEq I] [Fintype I]

def trim (k : ℕ) (S : Finset I) : Finset I :=
  if h : k ≤ S.card then Classical.choose (Finset.exists_subset_card_eq h) else ∅

omit [Fintype I] [DecidableEq I] in
theorem trim_sub (k : ℕ) (S : Finset I) : trim k S ⊆ S := by
  unfold trim
  split
  · next h => exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).1
  exact Finset.empty_subset _

omit [Fintype I] [DecidableEq I] in
theorem trim_card {k : ℕ} {S : Finset I} (h : k ≤ S.card) : (trim k S).card = k := by
  rw [trim,dite_eq_left h]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq h)).2

def Tree.bounded (T : Tree I A) := ∀ x, ‖T.run x‖ ≤ 1
def Tree.misses (T : Tree I A) (m : ℕ) := ∀ x, T.run x ≠ 0 → m ≤ (T.unread x).card

def rate (n m b : ℕ) : ℝ := ((m-b : ℕ) : ℝ) / (n-b : ℕ)

variable {m b d a : ℕ} {β : ℝ} {D : Finset I} {T : Tree I A}

def profile (hd : D.card = b) (bt : T.bounded) (miss : T.misses m) (d : ℕ) :
    Profile Dᶜ A (↥D → A) d (rate (Fintype.card I) m b ^ d) where
  B x z := T.run (fill D x z)
  H x z := trim (m-b) (T.unread (fill D x z) \ D)
  le _ _ := bt _
  sub x z := by
    intro i hi
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (trim_sub _ _ hi)).2
  mass x z ne := by
    have low := miss (fill D x z) ne
    have inter : (T.unread (fill D x z) ∩ D).card ≤ D.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h := Finset.card_sdiff_add_card_inter (T.unread (fill D x z)) D
    rw [density,trim_card (by omega),Finset.card_compl,hd,rate]
  stable x y z h := by
    have eq := T.stable (x := fill D x z) (y := fill D y z) (by
      intro i hi
      have u := h i (fun g => hi (Finset.mem_sdiff.mp (trim_sub _ _ g)).1)
      simp [fill,u])
    exact ⟨eq.1,by rw [eq.2]⟩

variable [Fintype A] [Nonempty A]

def derivative (D : Finset I) (a : ℕ) (β : ℝ) (f : (I → A) → ℂ) :=
  Bias Dᶜ a β (fun x z => f (fill D x z))

def cost (n p m b a d : ℕ) (β : ℝ) : ℝ :=
  let r := rate n m b ^ d
  (r^2)⁻¹ * ((↑(p^b) : ℝ)⁻¹ * r + (((a:ℝ)/(n-b : ℕ))^d + β))

theorem second_tree (hd : D.card = b) (bt : T.bounded) (miss : T.misses m)
    (bm : b < m) (bn : b < Fintype.card I) (f : (I → A) → ℂ)
    (unit : ∀ x, ‖f x‖ ≤ 1) (hb : 0 ≤ β) (bias : derivative D a β f) (d : ℕ) :
    (𝔼 x, ‖𝔼 z, T.run (fill D x z) * f (fill D x z)‖^2) ≤
      cost (Fintype.card I) (Fintype.card A) m b a d β := by
  have pos : 0 < rate (Fintype.card I) m b := by
    unfold rate
    have := Nat.sub_pos_of_lt bm
    have := Nat.sub_pos_of_lt bn
    positivity
  have hu : Dᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl,hd]; omega)
  have e := (profile hd bt miss d).second (fun x z => f (fill D x z))
    (fun _ _ => unit _) (by positivity) hu hb bias
  rw [Fintype.card_fun,Fintype.card_coe,hd,Finset.card_compl,hd] at e
  exact e

end ProbeBounds
