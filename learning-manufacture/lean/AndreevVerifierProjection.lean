module

public import AndreevProjection

/-! # One literal matrix for every setting of the external inputs

The same field, factor family and row addresses work simultaneously for
all inputs to a fixed verifier. We obtain a bijection on each fiber.
-/

@[expose] public section
noncomputable section
namespace Andreev

variable {e n v D t p a b : ℕ}

theorem field_tests [hp : Fact p.Prime] (h : p % 12 = 1) :
    (2 : ZMod p) ≠ 0 ∧ Sq (-1 : ZMod p) := by
  have hl := hp.out.one_lt
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro he
    have eq : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp eq)
    omega
  exact ⟨h₂, minus_one_square h₂ (by rw [ZMod.card]; omega)⟩

namespace Pins
variable [hp : Fact p.Prime] (c : Circuit (e+n) v)

def Realizes (t : ℕ) (Y : Projection e p) : Prop :=
  ∀ x, Nonempty (Accepted c x ≃ Witness t (marked (Y.eval x)))

theorem Realizes.spec {c : Circuit (e+n) v} {Y : Projection e p} (h : Realizes c t Y)
    (ht : 0 < t) (x : Bits e) :
    (Nonempty (Witness t (marked (Y.eval x))) ↔ ∃ w, c.Accept (Fin.append x w)) ∧
    Nat.card (Witness t (marked (Y.eval x))) = Nat.card (Accepted c x) ∧
    Nat.card {w : Words t p // verify (Y.eval x) w = true} = Nat.card (Accepted c x) ∧
    Nat.card (Tableau.Accepting t (Y.eval x)) = Nat.card (Accepted c x) := by
  obtain ⟨eq⟩ := h x
  have cnt := Nat.card_congr eq.symm
  have mat : matrixOf (marked (Y.eval x)) = Y.eval x := by
    funext a b
    simp [matrixOf, marked]
  have hw := certificate_count ht (marked (Y.eval x))
  rw [mat] at hw
  exact ⟨eq.symm.nonempty_congr.trans nonempty_subtype, cnt, hw.trans cnt,
    (Tableau.count ht (Y.eval x)).trans cnt⟩

variable [NeZero D] (o : LocalData (full c) D (ZMod p))

theorem estimates (lo : dim (v+1) D ≤ t) :
    o.d.poly.natDegree < t ∧ (special o.d.poly o.B o.C).card + 1 ≤ t := by
  have small := o.d.special_count (NeZero.pos D) o.controls o.clauses
  constructor
  · exact lt_of_lt_of_le (Nat.lt_succ_of_le (o.d.degree.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 7 ≤ 14))))) lo
  · exact le_trans (Nat.add_le_add_right (small.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 4 ≤ 14)))) 1) lo

theorem fibers (params : Parameters (v+1) (full c).length D t p)
    (bound : QuadraticBound (ZMod p)) (x : Bits e) :
    Nonempty (Accepted c x ≃ Witness t (o.switched (label c) x)) := by
  obtain ⟨h₂, hm⟩ := field_tests (params.mod_twelve hp.out)
  let r := o.realize_switched (label c) h₂ hm x (fixed c x) (tests c x)
  let d := r.data params.lower
  have size : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact params.upper
  obtain ⟨eq⟩ := witness_equiv h₂ bound size d.atZero d.degree d.layout d.anchor d.ranks d.factors
  exact ⟨(Equiv.ofBijective _ (encode_bijective c x)).trans eq⟩

include o in
theorem equal (params : Parameters (v+1) (full c).length D t p)
    (bound : QuadraticBound (ZMod p)) :
    ∃ Y : Projection e p, (∀ x, Uniform p (marked (Y.eval x))) ∧ Realizes c t Y := by
  obtain ⟨h₂, hm⟩ := field_tests (params.mod_twelve hp.out)
  obtain ⟨hd, hs⟩ := estimates c o params.lower
  have size : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact params.upper
  obtain ⟨A, dep, ok⟩ := (o.local_rows (label c)).equalize h₂ hm bound size hd
    o.d.nonsquare (Nat.le_of_succ_le hs) (o.switched_layout (label c) h₂ hm)
  obtain ⟨Y, he⟩ := dep.project
  refine ⟨Y, fun x => ?_, fun x => ?_⟩
  · rw [he x]
    simpa only [Uniform, quota, ZMod.card] using (ok x).1
  · rw [he x]
    obtain ⟨pre⟩ := fibers c o params bound x
    obtain ⟨post⟩ := (ok x).2
    exact ⟨pre.trans post⟩

include o in
theorem rate (params : Parameters (v+1) (full c).length D (dim (v+1) D) p)
    (bound : QuadraticBound (ZMod p)) (ha : 0 < a) (hab : a < b) (hd : b ≤ D) :
    ∃ Y : Projection e p, Realizes c (a*p/b) Y := by
  obtain ⟨h₂, hm⟩ := field_tests (params.mod_twelve hp.out)
  have odd : Odd D := by
    obtain ⟨h, u⟩ := params.power
    rw [u]
    exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  have div : D ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    exact dvd_trans (dvd_mul_left _ 4) params.divides
  obtain ⟨ζ, hz⟩ := primitive div
  obtain ⟨deg, limit⟩ := estimates c o params.lower
  have lo := floor_large params.positive ha hab hd params.large
  have hi := floor_room ha hab hd p
  obtain ⟨Z, card, reserve⟩ := padding_set odd hz limit lo (by rw [ZMod.card]; exact hi)
  have size : modulus (v+1) D < Fintype.card (ZMod p) := by rw [ZMod.card]; exact params.large
  obtain ⟨Y, he⟩ := ((o.local_rows (label c)).padded Z).project
  refine ⟨Y, fun x => ?_⟩
  rw [he x]
  obtain ⟨pre⟩ := fibers c o params bound x
  have post := padding_equiv params.valid.1 (recover_reserved bound odd hz
    (padding_room params.positive params.three size le_rfl) deg
    (o.switched_layout (label c) h₂ hm x) reserve)
  rw [card] at post
  exact ⟨pre.trans post.some⟩

end Pins
end Andreev
