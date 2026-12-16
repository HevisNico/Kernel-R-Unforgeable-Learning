module

public import AndreevBinary
public import AndreevOrbit

/-! # Counting the excluded cubes in the auxiliary search

The substitution u = 1 - z³ enforces the cube condition on 1 - u.
For every nonzero cube u there are three choices of y in z³ + y³ = 1.
The coordinates 1/(z+y) and 3(z-y)/(z+y) embed these pairs in a
quadratic cover of the line with a cubic right hand side.
-/

@[expose] public section
noncomputable section
namespace Andreev.Fermat
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K]

def cubic (K : Type) [Field K] : K[X] := C 3 * (C 4 * X ^ 3 - C 1)

theorem degree (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) : (cubic K).natDegree = 3 := by
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h₂ h₂
  rw [cubic, natDegree_C_mul h₃, natDegree_sub_C, natDegree_C_mul h₄, natDegree_X_pow]

theorem nonsquare (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) : ¬ScalarSquare (cubic K) := by
  have hd := degree h₂ h₃
  rintro ⟨a, g, e⟩
  rw [e] at hd
  by_cases hn : a = 0
  · simp [hn] at hd
  rw [natDegree_C_mul hn, natDegree_pow] at hd
  omega

variable {x y : K}

theorem sum_ne (h : x ^ 3 + y ^ 3 = 1) : x + y ≠ 0 := by
  intro e
  rw [eq_neg_of_add_eq_zero_left e, show (-y)^3 + y^3 = 0 by ring] at h
  exact zero_ne_one h

theorem curve (h : x ^ 3 + y ^ 3 = 1) :
    (cubic K).eval (x+y)⁻¹ = (3 * (x-y) * (x+y)⁻¹) ^ 2 := by
  have hn := sum_ne h
  simp only [cubic, eval_mul, eval_C, eval_pow, eval_X, eval_sub, mul_pow, inv_pow]
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  calc
    _ = 3 * (4 - (x+y) ^ 3) := by
      rw [mul_assoc, sub_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hn), mul_one, one_mul]
    _ = 3 ^ 2 * (x-y) ^ 2 * (x+y) := by
      calc
        _ = 3 * (4 * (x^3 + y^3) - (x+y)^3) := by rw [h, mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [mul_assoc _ ((x+y)^2)⁻¹, pow_succ (x+y) 2, ← mul_assoc ((x+y)^2)⁻¹,
        inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]

variable [Fintype K]

def pairs (K : Type) [Field K] [Fintype K] :=
  univ.filter fun p : K × K => p.1 ^ 3 + p.2 ^ 3 = 1

def covered (K : Type) [Field K] [Fintype K] :=
  univ.filter fun a : K => Sq ((cubic K).eval a)

theorem upper_pairs (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) :
    (pairs K).card ≤ (covered K).card * 2 := by
  let f (p : K × K) := (p.1 + p.2)⁻¹
  have maps : Set.MapsTo f (pairs K : Set (K × K)) (covered K : Set K) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, ⟨_, curve (mem_filter.mp hp).2⟩⟩
  rw [card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  have small : (Andreev.rootsOf ((cubic K).eval a)).card ≤ 2 := by
    rw [roots_count h₂ (mem_filter.mp ha).2]
    split <;> decide
  apply le_trans _ small
  apply card_le_card_of_injOn (fun p => 3 * (p.1 - p.2) * a)
  · intro p hp
    obtain ⟨h, rfl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, (curve (mem_filter.mp h).2).symm⟩
  intro p hp q hq e
  have hs : p.1 + p.2 = q.1 + q.2 :=
    inv_injective ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hn : a ≠ 0 := by
    rw [← (mem_filter.mp hp).2]
    exact inv_ne_zero (sum_ne (mem_filter.mp (mem_filter.mp hp).1).2)
  have hd := mul_left_cancel₀ h₃ (mul_right_cancel₀ hn e)
  have hf : p.1 = q.1 := by
    apply mul_left_cancel₀ h₂
    calc
      _ = p.1 + p.2 + (p.1 - p.2) := by ring
      _ = _ := by rw [hs, hd]; ring
  rw [hf] at hs
  exact Prod.ext hf (add_left_cancel hs)

theorem upper (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0) (bound : QuadraticBound K) :
    (pairs K).card ≤ Fintype.card K + 136 * 3 * ((Fintype.card K).sqrt + 1) + 3 := by
  have h := upper_pairs h₂ h₃
  have err := Binary.error bound (nonsquare h₂ h₃) (degree h₂ h₃).le
  have hn : cubic K ≠ 0 := by intro e; simpa [e] using degree h₂ h₃
  have hz := (zeros_le hn).trans (degree h₂ h₃).le
  have split : (covered K).card + (bad (cubic K)).card = Fintype.card K :=
    (card_filter_add_card_filter_not _).trans card_univ
  unfold deviation at err
  dsimp only at err
  omega

def reject (K : Type) [Field K] [Fintype K] :=
  univ.filter fun z : K => 1 - z ^ 3 ≠ 0 ∧ Cube (1 - z ^ 3)

theorem lower_pairs {ζ : K} (hz : IsPrimitiveRoot ζ 3) :
    (reject K).card * 3 ≤ (pairs K).card := by
  have maps : Set.MapsTo Prod.fst (pairs K : Set (K × K)) ↑(univ : Finset K) :=
    fun p _ => mem_univ p.1
  rw [card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (reject K))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro z h
  obtain ⟨nz, y, he⟩ := (mem_filter.mp h).2
  have hy : y ≠ 0 := by intro e; simp [he, e] at nz
  rw [← Fintype.card_fin 3, ← card_univ]
  apply card_le_card_of_injOn (fun i => (z, y * Orbit.phase ζ i))
  · intro i _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    change z ^ 3 + (y * Orbit.phase ζ i) ^ 3 = 1
    rw [mul_pow, Orbit.phase_pow hz, mul_one, ← he, add_sub_cancel]
  exact fun _ _ _ _ eq => Orbit.scaled_inj hz hy (congrArg Prod.snd eq)

theorem preimage (S : Finset K) :
    (univ.filter fun z : K => 1 - z ^ 3 ∈ S).card ≤ S.card * 3 := by
  let f (z : K) := 1 - z ^ 3
  have maps : Set.MapsTo f ((univ.filter fun z => f z ∈ S) : Set K) (S : Set K) :=
    fun _ h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a _
  have sub : ((univ.filter fun z => f z ∈ S).filter fun z => f z = a) ⊆
      zeros (X ^ 3 - C (1 - a)) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.mp hz).2, eval_sub, eval_pow, eval_X, eval_C]
    simp [f]
  exact (card_le_card sub).trans
    ((zeros_le (X_pow_sub_C_ne_zero (by decide : 0 < 3) _)).trans natDegree_X_pow_sub_C.le)

end Andreev.Fermat
