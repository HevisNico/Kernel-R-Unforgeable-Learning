module

public import AndreevBitDifferences

/-! # The entire control search as a fixed program -/

@[expose] public section
namespace Andreev.BitProgram.Control
open Rotation Roots.Parameters

def check (x : Data) (i : ℕ) := ok x i && decide (parity x i = 0)

def test : Mask.Test Data := fun z =>
  decide (countRows z = z.2.1) &&
    decide (∀ i < prime z.1, (!Mask.mem z.2.2 i || check z.1 i) = true) &&
    decide (firstRank z = z.2.1 * (period z.1 - 1)) &&
    decide (second z = width z.1 + z.2.1)

def search (x : Data) := Mask.values (prime x) (Mask.run prime test x (width x))

theorem fast_check : Fast (fun x : Data × ℕ => check x.1 x.2) := fast_ok.and (fast_parity.eq .zero)

open Fast in
theorem fast_test : Fast test := by
  have x : Fast (fun z : Probe => z.1) := fst
  have k : Fast (fun z : Probe => z.2.1) := fst.comp snd
  have s : Fast (fun z : Probe => z.2.2) := snd.comp snd
  have a := (fast_prime.comp x).all ((Mask.fast_mem.comp ((s.comp fst).pair snd)).imp
    (fast_check.comp ((x.comp fst).pair snd)))
  have b := fast_first.eq (k.mul ((fast_period.comp x).sub (constNat 1)))
  exact (((fast_count.eq k).and a).and b).and (fast_second.eq ((fast_width.comp x).add k))

theorem fast : Fast search := Mask.fast_values.comp
  (fast_prime.pair (Mask.fast_run fast_prime fast_test fast_width))

variable {p D : ℕ} [Fact p.Prime] [NeZero D] (xs us : List (ZMod p)) (h : 2 ∣ p-1) (v : ℕ)

theorem check_spec (x : ZMod p) :
    check (input v D xs us) x.val =
      (eligible D (bases v xs) (root p D) x &&
        decide (parityOf D (Units.coord (by decide) h) (bases v xs) (params v us) x = 0)) := by
  rw [Bool.eq_iff_iff]
  simp only [check, Bool.and_eq_true, ok_spec, decide_eq_true_eq, parity_spec xs us h,
    ZMod.val_eq_zero]

theorem checks :
    let a := bases v xs
    let u := params v us
    let c := Units.coord (by decide) h
    let row := rowOf D c u
    Mask.Checks test (input v D xs us)
      (ControlTest.check (D := D) (raw (root p D) c a) row (parityOf D c a u)
        (eligible D a (root p D)) (List.ofFn ((row ∘ a) ∘ finSuccEquiv v)) (Tableau.elems p)) := by
  intro a u c row k s S model
  have all := model.all (check (input v D xs us)) _ (check_spec xs us h v)
  have size : countRows (input v D xs us,k,s) = S.card := model.size
  have w : width (input v D xs us) = v+1 := rfl
  have d : period (input v D xs us) = D := rfl
  have q : prime (input v D xs us) = p := rfl
  have one := first_spec (D := D) xs us h v k model
  have two := second_spec xs us h model v D k
  simp only [test, size, w, d, q, all, one, two, ControlTest.check]
  rfl

theorem spec :
    search (input v D xs us) =
      (Elimination.select (Tableau.elems p)
        (scanControls D (Tableau.elems p) (bases v xs) (params v us) (root p D)
          (Units.coord (by decide) h)).1).map ZMod.val := by
  have e := Mask.run_spec (q := p) (p := prime)
    (input v D xs us) _ rfl (checks xs us h v) (v+1)
  exact e.ordered

end Andreev.BitProgram.Control
