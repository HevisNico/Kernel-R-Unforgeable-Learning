module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Binary cubes and their projections onto low digits. A word is the set
of positions of its one bits. All averages are finite and rational. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical BigOperators

abbrev G (n : ℕ) := ZMod (2^n)
abbrev Word := Finset ℕ
variable {n r : ℕ} {d x y : Word}

def num (x : Word) : ℕ := ∑ i ∈ x, 2^i

theorem num_union (h : Disjoint x y) : num (x ∪ y) = num x + num y :=
  sum_union h

theorem num_lt (hx : x ⊆ range n) : num x < 2^n := by
  have hh : num (range n) + 1 = 2^n := by
    clear hx
    unfold num
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  unfold num at hh
  exact lt_of_le_of_lt (sum_le_sum_of_subset hx) (by omega)

theorem low_num (x : Word) (r : ℕ) : num x % 2^r = num (x ∩ range r) := by
  have sub : x ∩ range r ⊆ x := inter_subset_left
  have h : 2^r ∣ num (x \ (x ∩ range r)) := by
    apply dvd_sum
    intro i hi
    simp at hi
    exact pow_dvd_pow _ (by omega)
  have he : num (x \ (x ∩ range r)) + num (x ∩ range r) = num x := sum_sdiff sub
  rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,zero_add,Nat.mod_mod,
    Nat.mod_eq_of_lt (num_lt inter_subset_right)]

theorem num_bit (x : Word) (i : ℕ) : (num x).testBit i = true ↔ i ∈ x := by
  have he : (num x % 2^(i+1)).testBit i = (num x).testBit i := by
    simp [Nat.testBit_mod_two_pow]
  rw [← he,low_num,range_add_one]
  have lt : num (x ∩ range i) < 2^i := num_lt inter_subset_right
  by_cases hi : i ∈ x
  · have eq : x ∩ insert i (range i) = insert i (x ∩ range i) := by
      ext k
      by_cases h : k = i <;> simp [h,hi]
    rw [eq,show num (insert i (x ∩ range i)) = 2^i + num (x ∩ range i) from
      sum_insert (by simp),Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]
    simp [hi]
  have eq : x ∩ insert i (range i) = x ∩ range i := by
    ext k
    by_cases h : k = i <;> simp [h,hi]
  rw [eq,Nat.testBit_lt_two_pow lt]
  simp [hi]

theorem num_inj : Function.Injective num := by
  intro a b h
  ext i
  rw [← num_bit,← num_bit,h]

theorem scaled_eq (a b e n : ℕ) :
    (2^e : G n) * a = 2^e * (b : G n) ↔ a % 2^(n-e) = b % 2^(n-e) := by
  rw [← Nat.cast_ofNat (R := G n) (n := 2),← Nat.cast_pow,← Nat.cast_mul,
    ← Nat.cast_mul,ZMod.natCast_eq_natCast_iff']
  by_cases he : e ≤ n
  · conv_lhs => rw [show (2:ℕ)^n = 2^e * 2^(n-e) by rw [← pow_add,Nat.add_sub_of_le he]]
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,mul_right_inj' (by positivity)]
  have hd : 2^n ∣ (2:ℕ)^e := pow_dvd_pow _ (by omega)
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),Nat.sub_eq_zero_of_le (by omega)]
  simp [Nat.mod_one]

/-- A fibre of a low-bit projection is freely parametrised by the upper bits. -/
theorem fibre_card (hx : x ⊆ d) (r : ℕ) :
    (d.powerset.filter fun y => num x % 2^r = num y % 2^r).card =
      2^(d.card - (d ∩ range r).card) := by
  rw [← card_sdiff_of_subset (show d ∩ range r ⊆ d from inter_subset_left),← card_powerset]
  symm
  apply card_bij (fun z _ => (x ∩ range r) ∪ z)
  · intro z hz
    have hz' := mem_powerset.mp hz
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (inter_subset_left.trans hx)
      (hz'.trans sdiff_subset)),?_⟩
    rw [low_num,low_num,num_inj.eq_iff]
    ext i
    have he : i ∈ z → i ∉ range r := by
      intro hi
      obtain ⟨hd,h⟩ := mem_sdiff.mp (hz' hi)
      exact fun hr => h (mem_inter.mpr ⟨hd,hr⟩)
    simp only [mem_inter,mem_union]
    grind
  · intro z hz z' hz' h
    ext i
    have he (w : Word) (hw : w ∈ (d \ (d ∩ range r)).powerset) :
        i ∈ w ↔ i ∈ (x ∩ range r) ∪ w ∧ i ∉ range r := by
      have hh : i ∈ w → i ∉ range r := by
        intro hi
        obtain ⟨hd,hn⟩ := mem_sdiff.mp (mem_powerset.mp hw hi)
        exact fun hr => hn (mem_inter.mpr ⟨hd,hr⟩)
      simp only [mem_union,mem_inter]
      grind
    rw [he z hz,he z' hz',h]
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  rw [low_num,low_num,num_inj.eq_iff] at h
  refine ⟨y \ range r,mem_powerset.mpr ?_,?_⟩
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_powerset.mp hy hi, fun ht => hr (mem_inter.mp ht).2⟩
  rw [h]
  ext i
  simp only [mem_union,mem_inter,mem_sdiff]
  grind

def flag (P : Prop) : ℚ := if P then 1 else 0

theorem flag_avg {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (𝔼 i ∈ s, flag (P i)) = (s.filter P).card / (s.card : ℚ) := by
  rw [expect_eq_sum_div_card]
  congr 1
  calc
    _ = ∑ _i ∈ s.filter P, (1 : ℚ) := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : P i <;> simp [flag,h]
    _ = _ := by simp

theorem agree (hx : x ⊆ d) (r : ℕ) :
    (𝔼 y ∈ d.powerset, flag (num x % 2^r = num y % 2^r)) =
      1 / 2^(d ∩ range r).card := by
  rw [flag_avg,fibre_card hx,card_powerset]
  push_cast
  have h : (d ∩ range r).card ≤ d.card := card_le_card inter_subset_left
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel h,one_mul]

end MiddleBit
