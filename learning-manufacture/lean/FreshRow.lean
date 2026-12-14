module

public import RowDistance
public import TriSumCount
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact single-slot and two-slot bounds for an independent replacement row. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped BigOperators Classical
open Function
variable {n m : ℕ}

theorem refresh (hn : 5 ≤ n) (k : Fin m) (f : Host n m → ℝ) :
    (𝔼 H, f H) = 𝔼 H, 𝔼 w, f (update H k w) := by
  let : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let sw := fun z : Host n m × Row n => (update z.1 k z.2,z.1 k)
  have inv : Involutive sw := by rintro ⟨H,w⟩; simp [sw]
  have h := Fintype.expect_equiv inv.toPerm (fun z => f (update z.1 k z.2))
    (fun z => f z.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa using h.symm

private theorem slot_law (hn : 5 ≤ n) (a : Fin 5) (x : Fin n) :
    (𝔼 w : Row n, flag (w a = x)) = 1/n := by
  let : Nonempty (Row n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have h (y : Fin n) : (𝔼 w : Row n, flag (w a = y)) = 𝔼 w : Row n, flag (w a = x) := by
    refine Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl _) (Equiv.swap y x)) _ _ ?_
    intro w
    change flag (w a = y) = flag (Equiv.swap y x (w a) = x)
    rw [← (Equiv.swap y x).injective.eq_iff (a := w a) (b := y),Equiv.swap_apply_left]
  have e : (∑ y : Fin n, 𝔼 w : Row n, flag (w a = y)) = 1 := by
    rw [← Finset.expect_sum_comm]
    simp [flag,eq_comm]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (by rwa [mul_comm])

private theorem pair_law (hn : 5 ≤ n) {a b : Fin 5} (ne : a ≠ b) (x y : Fin n) :
    (𝔼 w : Row n, flag (w a = x ∧ w b = y)) ≤ 2/(n:ℝ)^2 := by
  by_cases eq : y = x
  · have h (w : Row n) : ¬ (w a = x ∧ w b = y) :=
      fun g => ne (w.injective (g.1.trans (eq.symm.trans g.2.symm)))
    simp [flag,h]
    positivity
  let p := fun z : Fin n => 𝔼 w : Row n, flag (w a = x ∧ w b = z)
  have h (z : Fin n) (nz : z ≠ x) : p z = p y := by
    refine Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl _) (Equiv.swap z y)) _ _ ?_
    intro w
    change flag (w a = x ∧ w b = z) =
      flag (Equiv.swap z y (w a) = x ∧ Equiv.swap z y (w b) = y)
    have fx : Equiv.swap z y x = x := Equiv.swap_apply_of_ne_of_ne nz.symm (Ne.symm eq)
    rw [← (Equiv.swap z y).injective.eq_iff (a := w a) (b := x),
      ← (Equiv.swap z y).injective.eq_iff (a := w b) (b := z),fx,Equiv.swap_apply_left]
  have u : (∑ z ∈ Finset.univ.erase x, p z) ≤ 1/n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun z _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)).trans ?_
    rw [← Finset.expect_sum_comm,← slot_law hn a x]
    refine Finset.expect_le_expect fun w _ => ?_
    by_cases hw : w a = x <;> simp [flag,hw,eq_comm]
  rw [Finset.sum_congr rfl (fun z hz => h z (Finset.mem_erase.mp hz).1),
    Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at u
  have v : (5:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [le_div_iff₀ pos] at u
  change p y * _ ≤ _
  have nn : 0 ≤ p y := Finset.expect_nonneg fun _ _ => flag_nonneg _
  nlinarith [mul_nonneg (mul_nonneg nn pos.le) (show (0:ℝ) ≤ n-2 by linarith)]

theorem touch_one (hn : 5 ≤ n) (a : Fin 5) (B : Finset (Fin n)) :
    (𝔼 w : Row n, flag (w a ∈ B)) ≤ B.card * (1/(n:ℝ)) := by
  simpa only [Fintype.card_coe] using union_bound (fun w : Row n => w a ∈ B)
    (fun w (x : B) => w a = x.val) (fun w h => ⟨⟨w a,h⟩,rfl⟩) (1/(n:ℝ))
    (fun x => (slot_law hn a x).le)

theorem touch_two (hn : 5 ≤ n) {a b : Fin 5} (ne : a ≠ b) (B : Finset (Fin n)) :
    (𝔼 w : Row n, flag (w a ∈ B ∧ w b ∈ B)) ≤ (B.card:ℝ)^2 * (2/(n:ℝ)^2) := by
  simpa only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,sq] using
    union_bound (fun w : Row n => w a ∈ B ∧ w b ∈ B)
      (fun w (z : B × B) => w a = z.1.val ∧ w b = z.2.val)
      (fun w h => ⟨(⟨w a,h.1⟩,⟨w b,h.2⟩),rfl,rfl⟩) (2/(n:ℝ)^2)
      (fun z => pair_law hn ne z.1 z.2)

end GrowingDegree.TriSum
