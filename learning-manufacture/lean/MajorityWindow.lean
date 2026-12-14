module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Counting the exceptional shapes in the characteristic-two proof
of the XOR-of-majorities estimate, arXiv:2609.28839, §3. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window

theorem central (m : ℕ) : (3*m+1)*m.centralBinom^2 ≤ (4^m)^2 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = (3*(m+1)+1)*((m+1)*(m+1).centralBinom)^2 := by ring
      _ = (3*(m+1)+1)*(2*(2*m+1))^2*m.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ ((m+1)^2*16*(3*m+1))*m.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (m+1)^2*16*((3*m+1)*m.centralBinom^2) := by ring
      _ ≤ (m+1)^2*16*(4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 4]; ring

variable {J : Type} [Fintype J] [DecidableEq J]

def small (J : Type) [Fintype J] [DecidableEq J] (m : ℕ) :=
  Finset.univ.filter (fun t : Finset J => t.card ≤ m)

def band (J : Type) [Fintype J] [DecidableEq J] (m d : ℕ) :=
  (small J m).filter fun t => m < t.card + 2*d

theorem half {m : ℕ} (size : Fintype.card J = 2*m+1) :
    (small J m).card = 4^m := by
  have e : (small J m).card =
      (Finset.univ.filter fun t : Finset J => ¬ t.card ≤ m).card := by
    refine Finset.card_bij (fun t _ => tᶜ) ?_ ?_ ?_
    · intro t h
      simp only [small,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
      rw [Finset.card_compl,size]
      omega
    · intro t _ u _ h
      simpa using congrArg (fun s : Finset J => sᶜ) h
    · intro t h
      refine ⟨tᶜ,?_,compl_compl t⟩
      simp only [small,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
      rw [Finset.card_compl,size]
      omega
  have a := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t : Finset J => t.card ≤ m)
  rw [← e, Finset.card_univ,Fintype.card_finset,size,pow_succ,pow_mul] at a
  change (small J m).card + (small J m).card = 4^m*2 at a
  omega

theorem band_bound {m d : ℕ} (size : Fintype.card J = 2*m+1)
    (hm : 32*d^2 ≤ m) : 2*(band J m d).card ≤ 4^m := by
  let L := Finset.range (2*d)
  let F := fun i => Finset.powersetCard (m-i) (Finset.univ : Finset J)
  have sub : band J m d ⊆ L.biUnion F := by
    intro t ht
    simp only [band,small,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    refine Finset.mem_biUnion.mpr ⟨m-t.card,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by omega⟩
  have h : (band J m d).card ≤ 2*d*(2*m.centralBinom) := by
    refine (Finset.card_le_card sub).trans ?_
    rw [show 2*d = L.card from (Finset.card_range _).symm]
    apply Finset.card_biUnion_le_card_mul
    intro i _
    unfold F
    rw [Finset.card_powersetCard, Finset.card_univ, size]
    cases m-i with
    | zero => simp; have := Nat.centralBinom_pos m; omega
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h₁ := Nat.choose_le_centralBinom k m
      have h₂ := Nat.choose_le_centralBinom k.succ m
      omega
  have q : (8*d*m.centralBinom)^2 ≤ (4^m)^2 := by
    rw [mul_pow]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (central m)
    nlinarith
  have le : 8*d*m.centralBinom ≤ 4^m := by
    by_contra! hgt
    exact (not_lt_of_ge q) (Nat.pow_lt_pow_left hgt (by decide))
  nlinarith

end GrowingDegree.Window
