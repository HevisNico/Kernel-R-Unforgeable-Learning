module

public import AndreevPairs

/-! # Exact counts of the square tests, Section 9

Count points of the hyperbola b² - a² = c in two ways. This avoids
choosing a generator or computing character sums for the row counts.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

def single (c : K) : Finset K := univ.filter fun y => Sq (y + c)
def simultaneous (c : K) : Finset K := univ.filter (Both c)
def rootsOf (y : K) : Finset K := univ.filter fun x => x ^ 2 = y

@[simp] theorem mem_single {c y : K} : y ∈ single c ↔ Sq (y + c) := by simp [single]
@[simp] theorem mem_simultaneous {c y : K} : y ∈ simultaneous c ↔ Both c y := by
  simp [simultaneous]

omit [Fintype K] in
theorem sq_zero : Sq (0 : K) := ⟨0, by simp⟩

omit [Fintype K] in
theorem sq_neg (hm : Sq (-1 : K)) {y : K} (h : Sq y) : Sq (-y) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := h
  exact ⟨a * b, by rw [mul_pow, ← ha, ← hb, neg_one_mul]⟩

omit [Fintype K] in
theorem ne_neg (h₂ : (2 : K) ≠ 0) {a : K} (ha : a ≠ 0) : a ≠ -a := by
  intro e
  have h := eq_neg_iff_add_eq_zero.mp e
  rw [← two_mul] at h
  exact (mul_ne_zero h₂ ha) h

theorem roots_count (h₂ : (2 : K) ≠ 0) {y : K} (hy : Sq y) :
    (rootsOf y).card = if y = 0 then 1 else 2 := by
  obtain ⟨a, rfl⟩ := hy
  have e : rootsOf (a ^ 2) = {a, -a} := by
    ext x
    simp only [rootsOf, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨eq_or_eq_neg_of_sq_eq_sq _ _, by rintro (rfl | rfl) <;> simp⟩
  rw [e]
  by_cases ha : a = 0
  · simp [ha]
  rw [card_pair (ne_neg h₂ ha), ite_eq_right (pow_ne_zero _ ha)]

theorem single_count (h₂ : (2 : K) ≠ 0) (c : K) :
    2 * (single c).card = Fintype.card K + 1 := by
  have maps : Set.MapsTo (fun a : K => a ^ 2 - c) ↑(univ : Finset K) ↑(single c) := by
    intro a _
    exact mem_single.mpr ⟨a, sub_add_cancel _ _⟩
  have fiber (y : K) (hy : y ∈ single c) :
      (univ.filter fun a : K => a ^ 2 - c = y).card + (if y = -c then 1 else 0) = 2 := by
    have e : (univ.filter fun a : K => a ^ 2 - c = y) = rootsOf (y + c) := by
      ext a
      simp [rootsOf, sub_eq_iff_eq_add]
    rw [e, roots_count h₂ (mem_single.mp hy), ← eq_neg_iff_add_eq_zero]
    split <;> rfl
  have h0 : -c ∈ single c := mem_single.mpr (by rw [neg_add_cancel]; exact sq_zero)
  have e := sum_const_nat fiber
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise maps, card_univ, sum_ite_eq',
    ite_eq_left h0] at e
  omega

def hyperbola (c : K) : Finset (K × K) := univ.filter fun z => z.2 ^ 2 - z.1 ^ 2 = c

theorem hyperbola_count (h₂ : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) :
    (hyperbola c).card = Fintype.card K - 1 := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : K))]
  apply card_bij (fun z _ => z.2 - z.1)
  · rintro ⟨a, b⟩ h
    have e : b ^ 2 - a ^ 2 = c := (mem_filter.mp h).2
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (fun (f : b = a) => hc (by rw [← e, f, sub_self])), mem_univ _⟩
  · rintro ⟨a,b⟩ h ⟨d,e⟩ h' he
    have h₁ : b ^ 2 - a ^ 2 = c := (mem_filter.mp h).2
    have h₂' : e ^ 2 - d ^ 2 = c := (mem_filter.mp h').2
    change b - a = e - d at he
    have hn : b - a ≠ 0 := sub_ne_zero.mpr (fun f => hc (by rw [← h₁, f, sub_self]))
    have hs : b + a = e + d := by
      apply mul_left_cancel₀ hn
      calc
        _ = c := by rw [mul_comm, ← sq_sub_sq, h₁]
        _ = _ := by rw [he, mul_comm, ← sq_sub_sq, h₂']
    have hb : b = e := by
      apply mul_left_cancel₀ h₂
      calc
        _ = (b + a) + (b - a) := by ring
        _ = _ := by rw [he, hs]; ring
    rw [hb] at hs
    exact Prod.ext (add_left_cancel hs) hb
  · intro u hu
    have hn := (mem_erase.mp hu).1
    let a := (c / u - u) / 2
    have he : 2 * a = c / u - u := mul_div_cancel₀ _ h₂
    refine ⟨(a, u + a), mem_filter.mpr ⟨mem_univ _, ?_⟩, add_sub_cancel_right _ _⟩
    change (u + a) ^ 2 - a ^ 2 = c
    calc
      _ = (2 * a + u) * u := by ring
      _ = c := by rw [he, sub_add_cancel, div_mul_cancel₀ _ hn]

theorem simultaneous_raw (h₂ : (2 : K) ≠ 0) {c : K} (hc : c ≠ 0) :
    4 * (simultaneous c).card = Fintype.card K - 1 +
      (if Sq c then 2 else 0) + (if Sq (-c) then 2 else 0) := by
  have maps : Set.MapsTo (fun z : K × K => z.1 ^ 2) ↑(hyperbola c) ↑(simultaneous c) := by
    intro z hz
    have e : z.2 ^ 2 - z.1 ^ 2 = c := (mem_filter.mp hz).2
    exact mem_simultaneous.mpr ⟨⟨_, rfl⟩, ⟨z.2, by rw [← e]; ring⟩⟩
  have fiber (y : K) (hy : y ∈ simultaneous c) :
      ((hyperbola c).filter fun z => z.1 ^ 2 = y).card +
        (if y = 0 then 2 else 0) + (if y = -c then 2 else 0) = 4 := by
    have e : ((hyperbola c).filter fun z => z.1 ^ 2 = y) =
        rootsOf y ×ˢ rootsOf (y + c) := by
      ext ⟨a,b⟩
      simp only [hyperbola, rootsOf, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨hb, rfl⟩
        exact ⟨rfl, by rw [← hb]; ring⟩
      · rintro ⟨rfl, hb⟩
        exact ⟨by rw [hb]; ring, rfl⟩
    obtain ⟨ha, hb⟩ := mem_simultaneous.mp hy
    rw [e, card_product, roots_count h₂ ha, roots_count h₂ hb, ← eq_neg_iff_add_eq_zero]
    by_cases hz : y = 0
    · simp [hz, hc]
    by_cases hn : y = -c
    · simp [hn, hc]
    · simp [hz, hn]
  have zero : (0 : K) ∈ simultaneous c ↔ Sq c := by simp [Both, sq_zero]
  have neg : -c ∈ simultaneous c ↔ Sq (-c) := by simp [Both, sq_zero]
  have e := sum_const_nat fiber
  rw [sum_add_distrib, sum_add_distrib, ← card_eq_sum_card_fiberwise maps,
    hyperbola_count h₂ hc, sum_ite_eq', sum_ite_eq'] at e
  simpa only [zero, neg, mul_comm 4] using e.symm

theorem minus_one_square (h₂ : (2 : K) ≠ 0) (hp : Fintype.card K % 4 = 1) :
    Sq (-1 : K) := by
  have h := simultaneous_raw h₂ (one_ne_zero : (1 : K) ≠ 0)
  have ho : Sq (1 : K) := ⟨1, by simp⟩
  by_contra hn
  rw [ite_eq_left ho, ite_eq_right hn] at h
  omega

theorem simultaneous_count (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) {c : K} (hc : c ≠ 0) :
    4 * (simultaneous c).card = Fintype.card K - 1 + (if Sq c then 4 else 0) := by
  have hn : Sq (-c) ↔ Sq c := ⟨fun h => by simpa using sq_neg hm h, sq_neg hm⟩
  rw [simultaneous_raw h₂ hc]
  simp only [hn]
  split <;> omega

end Andreev
