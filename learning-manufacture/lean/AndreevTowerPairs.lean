module

public import AndreevTowerSieve

/-! # Pair sums on the progression group

A projection onto the units modulo twelve controls all square classes.
The identities keep the group size in the numerator throughout.
-/

@[expose] public section
namespace Andreev.Tower

abbrev Small := (ZMod 12)ˣ

def project (k : ℕ) : GroupAt k →* Small :=
  Units.map (ZMod.castHom (show 12 ∣ step k from dvd_mul_right _ _) (ZMod 12)).toMonoidHom

theorem project_val {k : ℕ} (a : GroupAt k) : (project k a).val.val = residue a := by
  change ((ZMod.castHom _ (ZMod 12)) a.val).val = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rfl

theorem small_card : Fintype.card Small = 4 := by
  rw [ZMod.card_units_eq_totient]
  decide

end Andreev.Tower

namespace Andreev.Moments
open Finset

variable {G H K : Type} [CommGroup G] [Fintype G] [CommGroup H] [Fintype H] [DecidableEq H]
  [Field K]

def fiber (r : G →* H) (h : H) := univ.filter fun x => r x = h

omit [Fintype H] in
theorem mem_fiber (r : G →* H) (h : H) (x : G) : x ∈ fiber r h ↔ r x = h := by
  simp [fiber]

omit [Fintype H] in
theorem translate (r : G →* H) (h : H) (a : G) (f : G → K) :
    ∑ x ∈ fiber r h, f (x / a) = ∑ y ∈ fiber r (h / r a), f y := by
  apply sum_bij (fun x _ => x / a)
  · intro x hx
    rw [mem_fiber, map_div, (mem_fiber _ _ _).mp hx]
  · intro x _ y _ e
    exact (Equiv.divRight a).injective e
  · intro y hy
    refine ⟨y*a, ?_, mul_div_cancel_right y a⟩
    rw [mem_fiber, map_mul, (mem_fiber _ _ _).mp hy, div_mul_cancel]
  · intros; rfl

theorem four_fibers (r : G →* H) (four : Fintype.card H = 4) (a : G) :
    Fintype.card G ≤ 4 * (fiber r (r a)).card := by
  have cap (h : H) : (fiber r h).card ≤ (fiber r (r a)).card := by
    by_cases ne : (fiber r h).Nonempty
    · obtain ⟨x,hx⟩ := ne
      have e : h / r (x/a) = r a := by
        rw [map_div, (mem_fiber _ _ _).mp hx, div_div_cancel]
      have m := translate r h (x/a) (fun _ => (1:ℚ))
      simp only [e, sum_const, nsmul_eq_mul, mul_one] at m
      exact le_of_eq (by exact_mod_cast m)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have sum : ∑ h, (fiber r h).card = Fintype.card G := by
    simpa [fiber] using (sum_fiberwise univ r (fun _ => (1:ℕ)))
  simpa [sum, four] using sum_le_sum (s := univ) (fun h _ => cap h)

def conv (a b : G → K) (x : G) := ∑ y, a y * b (x/y)

theorem total (a b : G → K) :
    ∑ x, conv a b x = (∑ x, a x) * ∑ x, b x := by
  unfold conv
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← (Equiv.divRight x).sum_comp b]
  rfl

omit [Fintype H] in
theorem local_total (r : G →* H) (h : H) (a b : G → K) :
    ∑ x ∈ fiber r h, conv a b x = ∑ y, a y * ∑ z ∈ fiber r (h/r y), b z := by
  unfold conv
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← mul_sum, translate]

theorem conv_third (a : G → K) : conv a (conv a a) 1 = Mixing.third a := by
  unfold conv Mixing.third
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← div_mul_eq_div_div, one_div, mul_assoc]

end Andreev.Moments
