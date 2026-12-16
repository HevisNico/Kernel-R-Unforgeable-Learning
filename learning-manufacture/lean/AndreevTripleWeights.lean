module

public import AndreevTripleMixing

/-! # A weighted three-product bound

Scale the mean weight to at least 100. A cap of 201 and a lower
bound in each square class imply a strictly positive lower bound
for the third convolution at one.
-/

@[expose] public section
namespace Andreev.Mixing
open Finset

variable {G K : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable (w : G → K)

def heavy := univ.filter fun a => 1 ≤ w a

def third := ∑ a, ∑ b, w a * w b * w (a*b)⁻¹

omit [DecidableEq G] [Fintype G] [CommGroup G] in
theorem cap_sum (cap : ∀ a, w a ≤ 201) (U : Finset G) :
    ∑ a ∈ U, w a ≤ (U.card : K) + 200 * (U.filter fun a => 1 ≤ w a).card := by
  calc
    _ ≤ ∑ a ∈ U, ((1 : K) + if 1 ≤ w a then 200 else 0) := by
      apply sum_le_sum
      intro a _
      have h := cap a
      split <;> linarith
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one, mul_comm _ (200 : K)]

variable (nonneg : ∀ a, 0 ≤ w a)
include nonneg

theorem hits_bound (a : G) (ha : a ∈ heavy w) :
    (hits (heavy w) ((heavy w).map (Equiv.inv G).toEmbedding) a : K) ≤
      ∑ b, w a * w b * w (a*b)⁻¹ := by
  let V := (heavy w).filter fun b => 1 ≤ w (a*b)⁻¹
  have eq : shift a (heavy w) ∩ (heavy w).map (Equiv.inv G).toEmbedding =
      shift a V := by
    ext x
    rw [mem_inter, mem_shift, mem_shift]
    have inv : x ∈ (heavy w).map (Equiv.inv G).toEmbedding ↔ 1 ≤ w x⁻¹ := by
      simp [heavy]
    rw [inv]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, mem_filter.mpr ⟨hb, h⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, (mem_filter.mp hb).1, rfl⟩, (mem_filter.mp hb).2⟩
  rw [hits, eq, shift_card]
  calc
    _ = ∑ _b ∈ V, (1:K) := by simp
    _ ≤ ∑ b ∈ V, w a * w b * w (a*b)⁻¹ := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hb', h⟩ := mem_filter.mp hb
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (mem_filter.mp ha).2 (mem_filter.mp hb').2) h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun b _ _ => mul_nonneg (mul_nonneg (nonneg a) (nonneg b)) (nonneg _))

theorem third_lower (total : 100 * (Fintype.card G : K) ≤ ∑ a, w a)
    (cap : ∀ a, w a ≤ 201)
    (spread : ∀ g : G, ∃ U : Finset G, 3 * (Fintype.card G : K) ≤ ∑ a ∈ U, w a ∧
      ∀ a ∈ U, ∃ x : G, g/a = x^2) :
    (Fintype.card G : K)^2 < 20000 * third w := by
  let S := heavy w
  let T := S.map (Equiv.inv G).toEmbedding
  have d := total.trans (cap_sum w cap univ)
  rw [card_univ] at d
  have dense : 99 * Fintype.card G ≤ 200 * S.card := by
    have e : 99 * (Fintype.card G : K) ≤ 200 * (S.card : K) := by
      unfold S heavy
      linarith only [d]
    exact_mod_cast e
  have classes (g : G) : ∃ U ⊆ S, Fintype.card G < 200 * U.card ∧
      ∀ a ∈ U, ∃ x : G, g/a = x^2 := by
    obtain ⟨U, h, sq⟩ := spread g
    refine ⟨U.filter fun a => 1 ≤ w a, fun a ha =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, ?_, fun a ha => sq a (mem_filter.mp ha).1⟩
    have low := h.trans (cap_sum w cap U)
    have hi : (U.card : K) ≤ Fintype.card G := by exact_mod_cast card_le_univ U
    have pos : (0:K) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have : (Fintype.card G : K) < 200 * ((U.filter fun a => 1 ≤ w a).card : K) := by
      linarith only [hi, pos, low]
    exact_mod_cast this
  have key := triples S T dense (by simp [T]) classes
  have sum : (∑ a ∈ S, (hits S T a : K)) ≤ third w := by
    apply (sum_le_sum (s := S) (fun a h => hits_bound w nonneg a h)).trans
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro a _ _
    exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (nonneg a) (nonneg b)) (nonneg _)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left sum (by norm_num : (0:K) ≤ 20000))
  exact_mod_cast key

end Andreev.Mixing
