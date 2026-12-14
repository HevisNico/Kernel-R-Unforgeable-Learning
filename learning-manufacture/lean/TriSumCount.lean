module

public import TriSumHost
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Positivity

/-! Theorem A. Union bound over unordered row sets and seed sets. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped Classical BigOperators

variable {m n s : ℕ}

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def risk (n m s : ℕ) :=
  𝔼 H : Host n m, flag (∃ C : Finset (Fin m), C.card = s ∧ Dense (fun j : C => H j))

abbrev boxes (n s : ℕ) := Finset.powersetCard s (Finset.univ : Finset (Fin n))

lemma box_card (n s : ℕ) : Fintype.card ↥(boxes n s) = n.choose s := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

section
variable {J : Type} [Fintype J]

private theorem pack (hn : ceiling (Fintype.card J) ≤ n) (H : J → Row n) (h : Dense H) :
    ∃ p : ↥(boxes n (ceiling (Fintype.card J))) × (J × Fin 5 → Fin (ceiling (Fintype.card J))),
      ∀ i, ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (Finset.mem_powersetCard.mp p.1.property).2)
        (α := ↥p.1.val)).symm (p.2 i)).val = labels H i := by
  obtain ⟨T,ht,_,hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.image (labels H))) h (by simpa using hn)
  let S : ↥(boxes n (ceiling (Fintype.card J))) :=
    ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩
  let f := fun i => (⟨labels H i,ht (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : T)
  let e := Fintype.equivFinOfCardEq (α := ↥T) ((Fintype.card_coe T).trans hc)
  refine ⟨(S,fun i => e (f i)),fun i => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply (f i))

theorem dense_count [DecidableEq J] (hn : ceiling (Fintype.card J) ≤ n) :
    Fintype.card {H : J → Row n // Dense H} ≤
      n.choose (ceiling (Fintype.card J)) * ceiling (Fintype.card J)^(5*Fintype.card J) := by
  choose p hp using fun H : {H : J → Row n // Dense H} => pack hn H.val H.property
  have he : Function.Injective p := by
    intro H G h
    apply Subtype.ext
    funext i
    apply DFunLike.ext
    intro j
    have e := hp H (i,j)
    rw [h] at e
    exact e.symm.trans (hp G (i,j))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,box_card,
    mul_comm (Fintype.card J) 5] using Fintype.card_le_of_injective p he

end

private theorem restrict_law (hn : 5 ≤ n) (C : Finset (Fin m))
    (f : (↥C → Row n) → ℝ) :
    (𝔼 H : Host n m, f (fun j : C => H j)) = 𝔼 G, f G := by
  have : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let u : ↥C ⊕ ↥(C : Set (Fin m))ᶜ ≃ Fin m := Equiv.Set.sumCompl (C : Set (Fin m))
  let v := (Equiv.arrowCongr u.symm (Equiv.refl (Row n))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  have he := Fintype.expect_equiv v (fun H => f (fun j : C => H j))
    (fun p => f p.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product] at he
  simpa only [Fintype.expect_const] using he

lemma flag_prob {X : Type} [Fintype X] (P : X → Prop) :
    (𝔼 x, flag (P x)) = (Fintype.card {x // P x} : ℝ) / Fintype.card X := by
  simp only [flag]
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_subtype]

lemma union_bound {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : X → Y → Prop)
    (imp : ∀ x, P x → ∃ y, Q x y) (b : ℝ)
    (each : ∀ y, (𝔼 x, flag (Q x y)) ≤ b) :
    (𝔼 x, flag (P x)) ≤ Fintype.card Y * b := by
  refine le_trans (b := 𝔼 x, ∑ y, flag (Q x y)) (Finset.expect_le_expect ?_) ?_
  · intro x _
    have nn (y) (_ : y ∈ Finset.univ) : 0 ≤ flag (Q x y) := flag_nonneg _
    by_cases h : P x
    · obtain ⟨y,hy⟩ := imp x h
      refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ y))
      simp [flag,h,hy]
    · rw [show flag (P x) = 0 by simp [flag,h]]
      exact Finset.sum_nonneg nn
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum (fun y _ => each y)).trans (by simp)

private theorem fixed {J : Type} [Fintype J] [DecidableEq J] (hs : ceiling s ≤ n)
    (e : Fintype.card J = s) :
    (𝔼 G : J → Row n, flag (Dense G)) ≤
      n.choose (ceiling s) * (ceiling s : ℝ)^(5*s) / (n.descFactorial 5 : ℝ)^s := by
  subst s
  rw [flag_prob]
  have hc : Fintype.card (J → Row n) = (n.descFactorial 5)^Fintype.card J := by
    rw [Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin,Fintype.card_fin]
  rw [hc,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bd := dense_count (J := J) hs
  have realbd := Nat.cast_le (α := ℝ) |>.mpr bd
  rw [Nat.cast_mul,Nat.cast_pow] at realbd
  exact realbd

private theorem fixed_subset (hn : 5 ≤ n) (hs : ceiling s ≤ n) (C : Finset (Fin m))
    (e : C.card = s) :
    (𝔼 H : Host n m, flag (Dense (fun j : C => H j))) ≤
      n.choose (ceiling s) * (ceiling s : ℝ)^(5*s) / (n.descFactorial 5 : ℝ)^s :=
  (restrict_law hn C (fun G => flag (Dense G))).le.trans
    (fixed hs ((Fintype.card_coe C).trans e))

theorem unordered_bound (hn : 5 ≤ n) (hs : ceiling s ≤ n) :
    risk n m s ≤ (m.choose s : ℝ) *
      (n.choose (ceiling s) * (ceiling s : ℝ)^(5*s) / (n.descFactorial 5 : ℝ)^s) := by
  unfold risk
  rw [← box_card m s]
  refine union_bound _ (fun (H : Host n m) (C : ↥(boxes m s)) =>
    Dense (fun j : C.val => H j)) ?_ _ ?_
  · rintro H ⟨C,e,h⟩
    exact ⟨⟨C,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,e⟩⟩,h⟩
  intro C
  exact fixed_subset hn hs C.val (Finset.mem_powersetCard.mp C.property).2

end GrowingDegree.TriSum
