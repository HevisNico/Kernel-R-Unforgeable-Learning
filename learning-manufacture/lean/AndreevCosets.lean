module

public import AndreevCorrelation
public import AndreevOrdered

/-! # Choosing the variable cosets without a Weil estimate

Let H be the set of nonzero D-th powers. If only a few q in H
have 1 - q⁻¹ outside the cubes, almost every difference of two
elements of H is a cube. The second moment rules this out.
-/

@[expose] public section
noncomputable section
namespace Andreev.Cubic
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {D v : ℕ} {x y : K}

def subgroup (K : Type) [Field K] [Fintype K] (D : ℕ) : Finset K :=
  (univ.erase (0 : K)).image (fun a => a ^ D)

theorem mem_subgroup :
    x ∈ subgroup K D ↔ ∃ a : K, a ≠ 0 ∧ a ^ D = x := by simp [subgroup]

theorem nz (hx : x ∈ subgroup K D) : x ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_subgroup.mp hx
  exact pow_ne_zero _ ha

theorem closed (hx : x ∈ subgroup K D) (hy : y ∈ subgroup K D) : x / y ∈ subgroup K D := by
  obtain ⟨a, ha, rfl⟩ := mem_subgroup.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_subgroup.mp hy
  exact mem_subgroup.mpr ⟨a/b, div_ne_zero ha hb, div_pow a b D⟩

theorem subgroup_size (hd : 0 < D) :
    Fintype.card K - 1 ≤ (subgroup K D).card * D := by
  let S := univ.erase (0 : K)
  have maps : Set.MapsTo (fun a : K => a ^ D) (S : Set K) (subgroup K D : Set K) := by
    intro a ha
    exact mem_subgroup.mpr ⟨a, (mem_erase.mp ha).1, rfl⟩
  have he : S.card = Fintype.card K - 1 := by
    rw [show S = _ from rfl, card_erase_of_mem (mem_univ _), card_univ]
  rw [← he, card_eq_sum_card_fiberwise maps, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b _
  have sub : (S.filter fun a => a ^ D = b) ⊆ zeros (X ^ D - C b) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by simp [(mem_filter.mp ha).2]⟩
  exact (card_le_card sub).trans
    ((zeros_le (X_pow_sub_C_ne_zero hd b)).trans natDegree_X_pow_sub_C.le)

variable (t : Coord K 3)

def good (t : Coord K 3) (D : ℕ) :=
  (subgroup K D).filter fun q => q ≠ 1 ∧ t.val (1 - q⁻¹) ≠ 0

theorem misses (hx : x ∈ subgroup K D) :
    ((subgroup K D).filter fun y => x / y ∈ good t D).card ≤ (good t D).card := by
  apply card_le_card_of_injOn (fun y => x/y)
  · exact fun _ hy => (mem_filter.mp hy).2
  intro a ha b hb he
  have e := (div_eq_div_iff (nz (mem_filter.mp ha).1) (nz (mem_filter.mp hb).1)).mp he
  exact (mul_left_cancel₀ (nz hx) e).symm

theorem lower (three : 3 ∣ D) (hx : x ∈ subgroup K D) (hy : y ∈ subgroup K D) :
    (2 : ℤ) - 3 * (if x/y ∈ good t D then 1 else 0) - 2 * (if y = x then 1 else 0) ≤
      tag t (x-y) 0 := by
  by_cases h : y = x
  · rw [ite_eq_left h, h, tag, sub_self, ite_eq_left rfl]
    split <;> decide
  have hn := sub_ne_zero.mpr (Ne.symm h)
  rw [ite_eq_right h, tag, ite_eq_right hn, score]
  by_cases he : x/y ∈ good t D
  · rw [ite_eq_left he]
    split <;> decide
  have hx0 := nz hx
  have hv : t.val (1 - (x/y)⁻¹) = 0 := by
    by_contra hv
    exact he (mem_filter.mpr ⟨closed hx hy, fun h' => h
      ((div_eq_one_iff_eq (nz hy)).mp h').symm, hv⟩)
  have eq : x - y = x * (1 - (x/y)⁻¹) := by
    rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hx0]
  have hx3 : t.val x = 0 := by
    obtain ⟨a, _, ha⟩ := mem_subgroup.mp hx
    obtain ⟨k, hk⟩ := three
    exact (t.kernel hx0).mpr ⟨a ^ k, by rw [← pow_mul, mul_comm k, ← hk, ha]⟩
  have hne : 1 - (x/y)⁻¹ ≠ 0 := right_ne_zero_of_mul (eq ▸ hn : x * (1 - (x/y)⁻¹) ≠ 0)
  rw [ite_eq_right he, eq, t.mul hx0 hne, hv, hx3, zero_add, ite_eq_left rfl]
  decide

theorem many (three : 3 ∣ D) (hx : x ∈ subgroup K D)
    (small : 3 * (good t D).card + 2 ≤ (subgroup K D).card) :
    ((subgroup K D).card : ℤ) ≤ ∑ y ∈ subgroup K D, tag t (x-y) 0 := by
  apply le_trans _ (sum_le_sum (s := subgroup K D) fun _ hy => lower t three hx hy)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole,
    sum_const, nsmul_eq_mul]
  have he : ((subgroup K D).filter fun y => y = x) = {x} := by
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hx, h⟩⟩
  rw [he, card_singleton]
  have := misses t hx
  omega

theorem room {p n : ℕ} (hd : 0 < D) (size : modulus (v+1) D < p) (index : p-1 ≤ n * D) :
    3*v + 2 ≤ n ∧ 18*p < n^2 := by
  have h : 6528 * (v+1) * D ^ 2 ≤ n * D := by
    have le : 6528 * (v+1) * D ^ 2 ≤ modulus (v+1) D :=
      Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  rw [sq, ← mul_assoc] at h
  have lo := Nat.le_of_mul_le_mul_right h hd
  have lo' := (Nat.mul_le_mul_right D (show 6528 ≤ 6528 * (v+1) by omega)).trans lo
  have lo'' := (Nat.le_mul_of_pos_right _ hd).trans lo
  refine ⟨by omega, ?_⟩
  have heavy := Nat.mul_le_mul_left n lo'
  have hb : p ≤ n * D + 1 := by omega
  nlinarith [Nat.le_mul_of_pos_right n hd]

theorem enough (three : 3 ∣ D) (div : D ∣ Fintype.card K - 1)
    (size : modulus (v+1) D < Fintype.card K) : v + 1 ≤ (good t D).card := by
  have hd : 0 < D := Nat.pos_of_dvd_of_pos div (Nat.sub_pos_of_lt Fintype.one_lt_card)
  obtain ⟨lo, hi⟩ := room hd size (subgroup_size hd)
  obtain ⟨ζ, hz⟩ := primitive (dvd_trans three div)
  by_contra! h
  exact (not_le_of_gt hi) (sparse t hz _ (by omega)
    (fun _ hx => many t three hx (by omega)))

theorem good_spec {y : K} (hy : y ∈ good t D) :
    y ∈ subgroup K D ∧ y ≠ 1 ∧ t.val (1 - y⁻¹) ≠ 0 :=
  mem_filter.mp hy

variable [DecidableEq K]

def admissible (χ : K → ZMod 3) (D : ℕ) (a : K) : Bool :=
  decide (a ≠ 0 ∧ a^D ≠ 1 ∧ χ (1 - (a⁻¹)^D) ≠ 0)

def scan (xs : List K) (χ : K → ZMod 3) (D n : ℕ) :=
  Ordered.take xs (admissible χ D) (fun a => a^D) n

theorem scan_spec {xs : List K} (cover : ∀ x, x ∈ xs)
    (size : v + 1 ≤ (good t D).card) :
    let r := scan xs t.val D (v+1)
    r.1.length = v+1 ∧ (r.1.map fun a => a^D).Nodup ∧
      (∀ a ∈ r.1, admissible t.val D a = true) ∧ r.2 ≤ (v+1) * xs.length := by
  apply Ordered.take_spec _ _ _ _ size
  intro y hy
  obtain ⟨mem, ne, mass⟩ := good_spec t hy
  obtain ⟨x, nz, rfl⟩ := mem_subgroup.mp mem
  exact ⟨x, cover x, decide_eq_true ⟨nz, ne, by rw [inv_pow]; exact mass⟩, rfl⟩

def bases (v D : ℕ) (xs : List K) (χ : K → ZMod 3) : Var v → K :=
  Ordered.lookup (finSuccEquiv v).symm (scan xs χ D (v+1)).1

/-- Representatives have distinct D-th powers. Each supplies a nonzero
convolution mass, and none lies on the orbit used for clause tests. -/
theorem representatives {xs : List K} (cover : ∀ x, x ∈ xs)
    (three : 3 ∣ D) (div : D ∣ Fintype.card K - 1)
    (size : modulus (v+1) D < Fintype.card K) :
    let a := bases v D xs t.val
    (∀ i, a i ≠ 0) ∧ Function.Injective (fun i => a i ^ D) ∧
      (∀ i, a i ^ D ≠ 1) ∧ ∀ i, t.val (1 - (a i)⁻¹ ^ D) ≠ 0 := by
  obtain ⟨len, nd, good, _⟩ := scan_spec t cover (enough t three div size)
  rw [bases, Ordered.lookup_eq _ _ len]
  let a := Ordered.index (finSuccEquiv v).symm (scan xs t.val D (v+1)).1 len
  have ha (i : Var v) : a i ≠ 0 ∧ a i ^ D ≠ 1 ∧ t.val (1 - (a i)⁻¹ ^ D) ≠ 0 :=
    of_decide_eq_true (good _ (List.get_mem _ _))
  exact ⟨fun i => (ha i).1, Ordered.index_map _ _ len (fun x => x^D) nd,
    fun i => (ha i).2.1, fun i => (ha i).2.2⟩

end Andreev.Cubic
