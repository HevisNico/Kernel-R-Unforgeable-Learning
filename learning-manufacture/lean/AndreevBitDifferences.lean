module

public import AndreevBitControlRank

/-! # The binary differences matrix for the rotation test -/

@[expose] public section
namespace Andreev.BitProgram.Control
open Rotation

def rawBit (z : Data) (x i l : ℕ) :=
  let p := prime z
  Units.log p (Units.gen p) (difference p 1 (ratio p x (point z i l))) % 2

def diffBit (z : Data) (x j i l : ℕ) :=
  difference 2 (rawBit z x i (difference (period z) l j)) (rawBit z x i l)

def delta (z : Probe) (r c : ℕ) :=
  let D := period z.1
  diffBit z.1 (candidate z (r/D)) (r%D) (c/D) (c%D)

def firstRank (z : Probe) :=
  Binary.measure (width z.1 * period z.1) (countRows z * period z.1) (delta z)

open Fast in
theorem fast_raw : Fast (fun x : (Data × ℕ) × ℕ × ℕ =>
    rawBit x.1.1 x.1.2 x.2.1 x.2.2) := by
  have z : Fast (fun x : (Data × ℕ) × ℕ × ℕ => x.1.1) := fst.comp fst
  have p := fast_prime.comp z
  have a := fast_point.comp ((z.pair (fst.comp snd)).pair (snd.comp snd))
  exact p.char (p.diff (constNat 1) (p.ratio' (snd.comp fst) a)) (constNat 2)

open Fast in
theorem fast_delta : Fast (fun x : (Probe × ℕ) × ℕ => delta x.1.1 x.1.2 x.2) := by
  have in' : Fast (fun x : (Probe × ℕ) × ℕ => x.1.1) := fst.comp fst
  have z := fst.comp in'
  have d := fast_period.comp z
  have x := fast_candidate.comp (in'.pair ((snd.comp fst).div d))
  have j := (snd.comp fst).mod d
  have i := snd.div d
  have l := snd.mod d
  exact (constNat 2).diff (fast_raw.comp ((z.pair x).pair (i.pair (d.diff l j))))
    (fast_raw.comp ((z.pair x).pair (i.pair l)))

theorem fast_first : Fast firstRank :=
  Binary.fast_measure ((fast_width.comp .fst).mul (fast_period.comp .fst))
    (fast_count.mul (fast_period.comp .fst)) fast_delta

variable {p D v : ℕ} [Fact p.Prime] [NeZero D] (xs us : List (ZMod p)) (h : 2 ∣ p-1)

theorem raw_spec (x : ZMod p) (i : Fin (v+1)) (l : Fin D) :
    rawBit (input v D xs us) x.val i.val l.val =
      (raw (root p D) (Units.coord (by decide) h) (bases v xs) x (finSuccEquiv v i,l)).val := by
  rw [rawBit, point_spec, show prime (input v D xs us) = p from rfl, ratio_val,
    Auxiliary.sub_one, Units.coord_val (by decide) h]
  rfl

theorem diff_spec (x : ZMod p) (j : Fin D) (i : Fin (v+1)) (l : Fin D) :
    diffBit (input v D xs us) x.val j.val i.val l.val =
      (diff j (raw (root p D) (Units.coord (by decide) h) (bases v xs) x)
        (finSuccEquiv v i,l)).val := by
  have e : difference (period (input v D xs us)) l.val j.val = (l-j).val := by
    change difference D l.val j.val = _
    rw [difference, Nat.mod_eq_of_lt j.isLt, Fin.val_sub]
    congr 1
    omega
  rw [diffBit, e, raw_spec xs us h, raw_spec xs us h, difference_val]
  rfl

theorem address_row {X : Type} (A : X → Block v D) (ys : List X)
    (r : ℕ) (hr : r < (ControlTest.rows A ys).length)
    (hy : r / D < ys.length) :
    (ControlTest.rows A ys)[r] = diff ⟨r%D,Nat.mod_lt _ (NeZero.pos D)⟩ (A ys[r/D]) := by
  induction ys generalizing r with
  | nil => simp at hy
  | cons y ys ih =>
    have step : ControlTest.rows A (y::ys) =
        ((List.finRange D).map fun j => diff j (A y)) ++ ControlTest.rows A ys := rfl
    have len : ((List.finRange D).map fun j => diff j (A y)).length = D := by simp
    simp only [step]
    by_cases small : r < D
    · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_finRange]
      simp only [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, List.getElem_cons_zero]
      rfl
    · have eq : r/D = (r-D)/D+1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_gt small), Nat.add_div_right _ (NeZero.pos D)]
      have em : r%D = (r-D)%D := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_gt small), Nat.add_mod_right]
      rw [List.getElem_append_right (by omega)]
      simp only [len, eq, em, List.getElem_cons_succ]
      exact ih _ _ (by rw [List.length_cons] at hy; omega)

theorem first_spec (v k : ℕ) {s S} (model : Mask.Models s (S : Finset (ZMod p))) :
    firstRank (input v D xs us,k,s) =
      let A : ZMod p → Block v D := raw (root p D) (Units.coord (by decide) h) (bases v xs)
      (Elimination.run (ControlTest.order v D)
        (ControlTest.rows A (Elimination.select (Tableau.elems p) S))).1 := by
  let A : ZMod p → Block v D := raw (root p D) (Units.coord (by decide) h) (bases v xs)
  let ys := Elimination.select (Tableau.elems p) S
  have w : width (input v D xs us) = v+1 := rfl
  have d : period (input v D xs us) = D := rfl
  have size : countRows (input v D xs us,k,s) = S.card := model.size
  change _ = (Elimination.run (ControlTest.order v D) (ControlTest.rows A ys)).1
  simp only [firstRank, w, d, size]
  apply Binary.measure_spec
  · rw [ControlTest.length, Elimination.length Tableau.covers]
  intro i hi j
  have lt : i / D < ys.length := (Nat.div_lt_iff_lt_mul (NeZero.pos D)).mpr
    (by rwa [ControlTest.length] at hi)
  rw [address_row A ys i hi lt]
  simp only [delta, d, cand_spec xs us model v D k _ lt]
  exact diff_spec xs us h ys[i/D] ⟨_,Nat.mod_lt i (NeZero.pos D)⟩ j.divNat j.modNat

end Andreev.BitProgram.Control
