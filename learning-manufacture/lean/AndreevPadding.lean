module

public import AndreevPowers
public import AndreevProduct

/-! # Exact padding at a larger dimension, Section 10

Reserve all special rows and all q-th powers. Multiplication by the monic
vanishing polynomial of the padding set is a bijection on witnesses.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {Z : Finset K} {A : Rows K} {t q : ℕ}

def vanish (Z : Finset K) := ∏ x ∈ Z, (X - C x)

def pad (Z : Finset K) (A : Rows K) : Rows K := fun x =>
  if x ∈ Z then {0} else (A x).image fun y => (vanish Z).eval x * y

theorem vanish_ne (Z : Finset K) : vanish Z ≠ 0 :=
  prod_ne_zero_iff.mpr fun x _ => X_sub_C_ne_zero x

theorem vanish_degree (Z : Finset K) : (vanish Z).natDegree = Z.card := by
  rw [vanish, natDegree_prod _ _ (fun x _ => X_sub_C_ne_zero x)]
  simp

theorem vanish_eval (Z : Finset K) (x : K) : (vanish Z).eval x = 0 ↔ x ∈ Z := by
  simp [vanish, eval_prod, prod_eq_zero_iff, sub_eq_zero]

theorem vanish_dvd {g : K[X]} (h : Meets (pad Z A) g) : vanish Z ∣ g := by
  by_cases hg : g = 0
  · rw [hg]; exact dvd_zero _
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hg Z.val).mpr
  apply (Multiset.le_iff_subset Z.nodup).mpr
  intro x hx
  have hm : x ∈ Z := hx
  apply (mem_roots hg).mpr
  simpa [pad, hm, IsRoot.def] using h x

theorem pad_forward {f : K[X]} (h : Meets A f) (Z : Finset K) :
    Meets (pad Z A) (vanish Z * f) := by
  intro x
  rw [pad, eval_mul]
  split
  · next hx => simp [(vanish_eval Z x).mpr hx]
  · exact mem_image_of_mem _ (h x)

theorem pad_reverse {f : K[X]} (h : Meets (pad Z A) (vanish Z * f)) {x : K} (hx : x ∉ Z) :
    f.eval x ∈ A x := by
  have he := h x
  rw [pad, ite_eq_right hx, eval_mul] at he
  obtain ⟨y, hy, eq⟩ := mem_image.mp he
  exact mul_left_cancel₀ (mt (vanish_eval Z x).mp hx) eq ▸ hy

theorem padding_equiv (ht : 0 < t)
    (recover : ∀ f : K[X], f.natDegree < t → (∀ x ∉ Z, f.eval x ∈ A x) → Meets A f) :
    Nonempty (Witness t A ≃ Witness (t + Z.card) (pad Z A)) := by
  let g : Witness t A → Witness (t + Z.card) (pad Z A) := fun f =>
    ⟨vanish Z * f.val, by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [vanish_degree, add_comm]
      exact Nat.add_lt_add_right f.property.1 _, pad_forward f.property.2 Z⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      exact Subtype.ext (mul_left_cancel₀ (vanish_ne Z) (congrArg Subtype.val he))
    · intro w
      obtain ⟨f, he⟩ := vanish_dvd w.property.2
      have hw := w.property
      rw [he] at hw
      have hd : f.natDegree < t := by
        by_cases hf : f = 0
        · simpa [hf] using ht
        have h := hw.1
        rw [natDegree_mul (vanish_ne Z) hf, vanish_degree] at h
        omega
      exact ⟨⟨f, hd, recover f hd (fun _ hx => pad_reverse hw.2 hx)⟩, Subtype.ext he.symm⟩
  exact ⟨Equiv.ofBijective g hg⟩

variable [Fintype K] {P : K[X]} {ζ : K} {S : Finset K}

theorem recover_reserved (bound : QuadraticBound K) (hq : Odd q) (hz : IsPrimitiveRoot ζ q)
    (size : (3 * (136 * (t * q))) ^ 2 < Fintype.card K) (hd : P.natDegree < t)
    (layout : Layout P A S) (reserve : ∀ x ∈ Z, x ∉ S ∪ powers K q)
    (f : K[X]) (hf : f.natDegree < t) (h : ∀ x ∉ Z, f.eval x ∈ A x) : Meets A f := by
  have tests (x : K) (hx : x ∈ powers K q) : Both (P.eval x) (f.eval x) := by
    have hn : x ∉ Z := fun he => reserve x he (mem_union_right _ hx)
    exact mem_simultaneous.mp (layout.tests x (h x hn))
  obtain ⟨a, ha⟩ := square_on_powers bound hq hz size hf (fun x hx => (tests x hx).1)
  have plus := (natDegree_add_le f P).trans_lt (max_lt hf hd)
  obtain ⟨b, hb⟩ := square_on_powers bound hq hz size plus
    (fun x hx => by rw [eval_add]; exact (tests x hx).2)
  intro x
  by_cases hx : x ∈ Z
  · have hs : x ∉ S := fun he => reserve x hx (mem_union_left _ he)
    rw [(layout.ordinary x hs).2, mem_simultaneous]
    exact ⟨⟨a.eval x, by rw [ha, eval_pow]⟩, ⟨b.eval x, by rw [← eval_add, hb, eval_pow]⟩⟩
  exact h x hx

/-- The padding set is independent of the contents of the special rows. -/
theorem padding_set {k : ℕ} (hq : Odd q) (hz : IsPrimitiveRoot ζ q)
    (limit : S.card + 1 ≤ t) (lo : t ≤ k)
    (hi : k + (Fintype.card K - 1) / q ≤ Fintype.card K) :
    ∃ Z : Finset K, t + Z.card = k ∧ ∀ x ∈ Z, x ∉ S ∪ powers K q := by
  have pos : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have count := powers_bound pos hz
  have room : k - t ≤ (univ \ (S ∪ powers K q)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_union_le S (powers K q)
    omega
  obtain ⟨Z, sub, hz'⟩ := le_card_iff_exists_subset_card.mp room
  have reserve : ∀ x ∈ Z, x ∉ S ∪ powers K q := fun _ hx => (mem_sdiff.mp (sub hx)).2
  exact ⟨Z, by omega, reserve⟩

theorem pad_dimension {k : ℕ} (bound : QuadraticBound K) (hq : Odd q)
    (div : q ∣ Fintype.card K - 1) (size : (3 * (136 * (t * q))) ^ 2 < Fintype.card K)
    (hd : P.natDegree < t) (layout : Layout P A S) (limit : S.card + 1 ≤ t)
    (lo : t ≤ k) (hi : k + (Fintype.card K - 1) / q ≤ Fintype.card K) :
    ∃ Y : Rows K, Nonempty (Witness t A ≃ Witness k Y) := by
  obtain ⟨z, hz⟩ := primitive div
  obtain ⟨Z, hz', reserve⟩ := padding_set hq hz limit lo hi
  have e := padding_equiv (show 0 < t by omega)
    (recover_reserved bound hq hz size hd layout reserve)
  rw [hz'] at e
  exact ⟨_, e⟩

omit [Field K] in
theorem padding_room {v D : ℕ} (hv : 1 ≤ v) (hd : 3 ≤ D)
    (size : modulus v D < Fintype.card K) (le : q ≤ D) :
    (3 * (136 * (dim v D * q))) ^ 2 < Fintype.card K := by
  apply lt_of_le_of_lt _ size
  apply Nat.pow_le_pow_left
  apply le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 136 (Nat.mul_le_mul_left _ le)))
  unfold dim
  have h : D ≤ v * D ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (Nat.le_mul_of_pos_left _ hv)
  nlinarith

theorem Realization.larger_dimension {v D k : ℕ} [NeZero D] {F : List (Triple v)}
    (o : Realization F D K) (h₂ : (2 : K) ≠ 0) (bound : QuadraticBound K)
    (params : Parameters (v+1) F.length D (dim (v+1) D) (Fintype.card K))
    (hq : Odd q) (div : q ∣ D) (lo : dim (v+1) D ≤ k)
    (hi : k + (Fintype.card K - 1) / q ≤ Fintype.card K) :
    ∃ Y : Rows K, Nonempty (Solutions F ≃ Witness k Y) := by
  let data := o.data (le_refl (dim (v+1) D))
  obtain ⟨e⟩ := witness_equiv h₂ bound params.upper data.atZero data.degree data.layout
    data.anchor data.ranks data.factors
  have limit : o.S.card + 1 ≤ dim (v+1) D := by
    exact Nat.add_le_add_right (o.small.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 4 ≤ 14)))) 1
  have divides := dvd_trans div (dvd_trans (dvd_mul_left D 4) params.divides)
  have size := padding_room params.positive params.three params.large
    (Nat.le_of_dvd (NeZero.pos D) div)
  have hp : o.family.poly.natDegree < dim (v+1) D := by
    have h : 2 * o.family.poly.natDegree < dim (v+1) D := data.degree
    omega
  obtain ⟨Y, ⟨f⟩⟩ := pad_dimension bound hq divides size hp o.layout limit lo hi
  exact ⟨Y, ⟨e.trans f⟩⟩

end Andreev
