module

public import AndreevBitAux

/-! # The control eligibility and parity predicates -/

@[expose] public section
namespace Andreev.BitProgram.Control
open Roots.Parameters

abbrev Data := Auxiliary.Data × List ℕ
abbrev Probe := Data × ℕ × Mask.Bits

def prime (z : Data) := z.1.1.1
def period (z : Data) := z.1.1.2.1
def width (z : Data) := z.1.1.2.2+1
def site (z : Data) (i : ℕ) := read z.1.2 i 0
def aux (z : Data) (i : ℕ) := read z.2 i 0
def point (z : Data) (i j : ℕ) := Factors.point (prime z,period z,site z i) j
def fromAux (z : Data) (x i : ℕ) := Auxiliary.bitAt (prime z) (period z) x (aux z i)
def fromBase (z : Data) (x i : ℕ) :=
  let p := prime z
  Units.log p (Units.gen p) (difference p 1 (power p (ratio p x (site z i)) (period z))) % 2

def parity (z : Data) (x : ℕ) :=
  (sumMod 2 (width z) (fromBase z x) + sumMod 2 (2 * width z) (fromAux z x)) % 2

def ok (z : Data) (x : ℕ) :=
  !(decide (x = 0)) &&
    !(someBelow (period z) fun j => decide (Factors.phase (prime z) (period z) j = x)) &&
    !(someBelow (width z) fun i => someBelow (period z) fun j => decide (point z i j = x))

theorem fast_prime : Fast prime := Auxiliary.fast_field.comp .fst
theorem fast_period : Fast period := Fast.fst.comp (Fast.snd.comp (Fast.fst.comp .fst))
theorem fast_width : Fast width := Auxiliary.fast_width.comp .fst
theorem fast_site : Fast (fun x : Data × ℕ => site x.1 x.2) :=
  (Fast.snd.comp (Fast.fst.comp .fst)).get .snd .zero
theorem fast_aux : Fast (fun x : Data × ℕ => aux x.1 x.2) :=
  (Fast.snd.comp .fst).get .snd .zero

open Fast in
theorem fast_point : Fast (fun x : (Data × ℕ) × ℕ => point x.1.1 x.1.2 x.2) :=
  Factors.fast_point.comp (((fast_prime.comp (fst.comp fst)).pair
    ((fast_period.comp (fst.comp fst)).pair (fast_site.comp fst))).pair snd)

open Fast in
theorem fast_fromAux : Fast (fun x : (Data × ℕ) × ℕ => fromAux x.1.1 x.1.2 x.2) :=
  Auxiliary.fast_bit.comp (((fast_prime.comp (fst.comp fst)).pair
    (fast_period.comp (fst.comp fst))).pair
    ((snd.comp fst).pair (fast_aux.comp ((fst.comp fst).pair snd))))

open Fast in
theorem fast_fromBase : Fast (fun x : (Data × ℕ) × ℕ => fromBase x.1.1 x.1.2 x.2) := by
  have z : Fast (fun x : (Data × ℕ) × ℕ => x.1.1) := fst.comp fst
  have p := fast_prime.comp z
  have d := fast_period.comp z
  have r := p.ratio' (snd.comp fst) (fast_site.comp (z.pair snd))
  exact p.char (p.diff (constNat 1) (p.powMod r d)) (constNat 2)

open Fast in
theorem fast_parity : Fast (fun x : Data × ℕ => parity x.1 x.2) := by
  have w : Fast (fun x : Data × ℕ => width x.1) := fast_width.comp fst
  exact (((constNat 2).sum w fast_fromBase).add
    ((constNat 2).sum ((constNat 2).mul w) fast_fromAux)).mod (constNat 2)

open Fast in
theorem fast_ok : Fast (fun x : Data × ℕ => ok x.1 x.2) := by
  have z : Fast (fun x : Data × ℕ => x.1) := fst
  have d := fast_period.comp z
  have cfg := (fast_prime.comp z).pair d
  have a := d.any ((Factors.fast_phase.comp ((cfg.comp fst).pair snd)).eq (snd.comp fst))
  have b := (fast_width.comp z).any ((d.comp fst).any
    ((fast_point.comp ((((z.comp fst).pair snd).comp fst).pair snd)).eq (snd.comp (fst.comp fst))))
  exact (((snd.eq zero).neg.and a.neg).and b.neg)

variable {v D p : ℕ} [hp : Fact p.Prime] (xs us : List (ZMod p))

def input (v D : ℕ) (xs us : List (ZMod p)) : Data :=
  (Auxiliary.input v D xs, us.map ZMod.val)

def bases (v : ℕ) (xs : List (ZMod p)) := Auxiliary.bases v xs
def params (v : ℕ) (us : List (ZMod p)) := Ordered.lookup (slots v).symm us
def root (p D : ℕ) := (Units.root p D : ZMod p)

theorem site_spec (i : Fin (v+1)) :
    site (input v D xs us) i.val = (bases v xs (finSuccEquiv v i)).val := Enum.lookup xs i

theorem aux_spec (i : Fin (2*(v+1))) :
    aux (input v D xs us) i.val = (params v us (slots v i)).val := Enum.aux_lookup us i

theorem root_val : Units.root p D = (root p D).val := by
  unfold root Units.root power
  rw [max_eq_right hp.out.pos, ZMod.val_natCast, Nat.mod_mod]

variable (h : 2 ∣ p-1)

theorem row_spec (x : ZMod p) (j : Fin (2*(v+1))) :
    fromAux (input v D xs us) x.val j.val =
      (rowOf D (Units.coord (by decide) h) (params v us) x j).val := by
  rw [fromAux, aux_spec]
  exact Auxiliary.bit_spec h _ _

theorem parity_spec (v D : ℕ) (x : ZMod p) :
    parity (input v D xs us) x.val =
      (parityOf D (Units.coord (by decide) h) (bases v xs) (params v us) x).val := by
  rw [parity, show width (input v D xs us) = v+1 from rfl, parityOf, ZMod.val_add, ← (finSuccEquiv v).sum_comp,
    ← (slots v).sum_comp]
  congr 2
  · apply sum_val
    intro i
    change ((Units.log p (Units.gen p) (difference p 1 (power p
      (ratio p x.val (site (input v D xs us) i.val)) D)) % 2 : ℕ) : ZMod 2) = _
    rw [site_spec, ratio_val, power_val, Auxiliary.sub_one, Units.coord_val (by decide) h,
      ZMod.natCast_zmod_val]
  · apply sum_val
    intro i
    rw [row_spec xs us h, ZMod.natCast_zmod_val]
    rfl

variable [NeZero D]

theorem point_spec (i : Fin (v+1)) (j : Fin D) :
    point (input v D xs us) i.val j.val =
      (bases v xs (finSuccEquiv v i) * Orbit.phase (root p D) j).val := by
  rw [point, site_spec]
  exact (congrArg (fun y => (bases v xs (finSuccEquiv v i)).val * y % p)
    (Factors.phase_spec (p := p) root_val j)).trans (ZMod.val_mul _ _).symm

theorem ok_spec (v : ℕ) (x : ZMod p) :
    ok (input v D xs us) x.val = eligible D (bases v xs) (root p D) x := by
  rw [Bool.eq_iff_iff]
  have z : prime (input v D xs us) = p := rfl
  have d : period (input v D xs us) = D := rfl
  have w : width (input v D xs us) = v+1 := rfl
  simp only [ok, w, z, d, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    some_fin, decide_eq_true_eq, ZMod.val_eq_zero, Factors.phase_spec root_val, point_spec,
    (ZMod.val_injective p).eq_iff, eligible, not_exists, Prod.forall, and_assoc]
  rw [(finSuccEquiv v).surjective.forall]

end Andreev.BitProgram.Control
