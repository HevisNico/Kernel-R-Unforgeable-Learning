module

public import AndreevBitEnumeration
public import AndreevBitTime
public import AndreevCosets

/-! # Finding the distinct variable cosets in field order -/

@[expose] public section
namespace Andreev.BitProgram.Bases
open Families

abbrev Args := ℕ × ℕ
abbrev Data := Args × ℕ × List ℕ

def good (p D a : ℕ) :=
  !(decide (a = 0)) && !(decide (power p a D = 1)) &&
    !(decide (Units.log p (Units.gen p) (difference p 1 (power p (inverse p a) D)) % 3 = 0))

def test (z : Data × ℕ) :=
  let p := z.1.1.1
  let D := z.1.1.2
  good p D z.2 && decide (∀ j < z.1.2.1,
    !(decide (power p (read z.1.2.2 j 0) D = power p z.2 D)) = true)

def choose (z : Args) (l : List ℕ) := first test (z,l.length,l) z.1

def run (z : Args) : ℕ → List ℕ
  | 0 => []
  | i+1 =>
    let l := run z i
    let a := choose z l
    if a < z.1 then l ++ [a] else l

def snoc (n : ℕ) (l : List ℕ) (a : ℕ) :=
  List.ofFn fun i : Fin (n+1) => if i.val < n then read l i.val 0 else a

theorem snoc_eq (l : List ℕ) (a : ℕ) : snoc l.length l a = l ++ [a] := by
  rw [snoc, List.ofFn_succ']
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ite_false, List.concat_eq_append]
  congr 1
  conv_rhs => rw [← List.ofFn_get l]
  congr 1
  funext i
  simp [i.isLt, read]

open Fast in
theorem fast_snoc : Fast (fun x : (ℕ × List ℕ) × ℕ => snoc x.1.1 x.1.2 x.2) := by
  have n : Fast (fun x : (ℕ × List ℕ) × ℕ => x.1.1) := fst.comp fst
  exact (inc.comp n).table ((snd.lt (n.comp fst)).cond
    ((snd.comp (fst.comp fst)).get snd zero) (snd.comp fst))

open Fast in
theorem fast_good : Fast (fun x : Args × ℕ => good x.1.1 x.1.2 x.2) := by
  have p : Fast (fun x : Args × ℕ => x.1.1) := fst.comp fst
  have d : Fast (fun x : Args × ℕ => x.1.2) := snd.comp fst
  have t := p.char (p.diff (constNat 1) (p.powMod (p.inv snd) d)) (constNat 3)
  exact ((snd.eq zero).neg.and ((p.powMod snd d).eq (constNat 1)).neg).and (t.eq zero).neg

open Fast in
theorem fast_test : Fast test := by
  have z : Fast (fun x : Data × ℕ => x.1.1) := fst.comp fst
  have l : Fast (fun x : Data × ℕ => x.1.2) := snd.comp fst
  have p := fst.comp z
  have d := snd.comp z
  have y := (snd.comp (l.comp (fst (B := ℕ)))).get snd zero
  have prev := (p.comp fst).powMod y (d.comp fst)
  exact (fast_good.comp (z.pair snd)).and ((fst.comp l).all
    (prev.eq ((p.powMod snd d).comp fst)).neg)

def update (z : Data) :=
  let a := first test z z.1.1
  if a < z.1.1 then (z.2.1+1,snoc z.2.1 z.2.2 a) else z.2

open Fast in
theorem fast_update : Fast update := by
  have p : Fast (fun x : Data => x.1.1) := fst.comp fst
  have a := p.search fast_test
  exact (a.lt p).cond ((inc.comp (fst.comp snd)).pair (fast_snoc.comp (snd.pair a))) snd

theorem size (z : Args) (i : ℕ) :
    (run z i).length ≤ i ∧ bits (run z i) ≤ (z.1+2)*i+1 := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run, Nat.mul_succ]
    split
    · rw [List.length_append, List.length_singleton, Gates.append_bits, nat_bits]; omega
    · omega

open Fast in
theorem fast : Fast (fun x : Args × ℕ => run x.1 x.2) := by
  let u := fun (x : Args × ℕ) i => ((run x.1 i).length, run x.1 i)
  have st : Fast (fun x : Args × ℕ => u x x.2) := by
    refine iterate snd (zero.pair nil)
      (fast_update.comp ((fst.comp fst).pair (snd.comp snd))) u (fun _ => rfl) ?_
      (((poly_mul (Poly.linear.add (.const 2)) Poly.linear).add Poly.linear).add (.const 2)) ?_
    · intro x i _
      simp only [u, update, run, choose, snoc_eq]
      by_cases good : first test (x.1,(run x.1 i).length,run x.1 i) x.1.1 < x.1.1
      · simp [good]
      · simp [good]
    · intro x m h i hi
      obtain ⟨len,sz⟩ := size x.1 i
      simp only [u, pair_bits, nat_bits] at h ⊢
      have := Nat.mul_le_mul (show x.1.1+2 ≤ m+2 by omega) (show i ≤ m by omega)
      omega
  exact snd.comp st

variable {p D : ℕ} [hp : Fact p.Prime] (h : 3 ∣ p-1)

theorem good_spec (a : ZMod p) :
    good p D a.val = Cubic.admissible (Units.coord (by decide) h).val D a := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have sub (x : ZMod p) : difference p 1 x.val = (1-x).val := by
    rw [← ZMod.val_one p, difference_val]
  have unit (x : ZMod p) : x.val = 1 ↔ x = 1 := by
    rw [← ZMod.val_one p, (ZMod.val_injective p).eq_iff]
  rw [Bool.eq_iff_iff]
  simp only [good, inverse_val, power_val, sub, Units.coord_val (by decide) h,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, unit, ZMod.val_eq_zero,
    Cubic.admissible, decide_eq_true_eq, and_assoc]

theorem fresh (xs : List (ZMod p)) (a : ZMod p) :
    (∀ j < xs.length, !(decide (power p (read (xs.map ZMod.val) j 0) D = power p a.val D)) = true)
      ↔ a^D ∉ (xs.map (fun x => x^D)).toFinset := by
  simp only [Enum.read_val, power_val, Bool.not_eq_true', decide_eq_false_iff_not,
    (ZMod.val_injective p).eq_iff, List.mem_toFinset, List.mem_map, not_exists, not_and]
  constructor
  · intro hn x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    simpa [read,hi] using hn i hi
  · intro hn i hi
    simpa [read,hi] using hn _ (List.getElem_mem hi)

theorem test_spec (xs : List (ZMod p)) (a : ZMod p) :
    test (((p,D),xs.length,xs.map ZMod.val),a.val) =
      (Cubic.admissible (Units.coord (by decide) h).val D a &&
        decide (a^D ∉ (xs.map fun x => x^D).toFinset)) := by
  rw [Bool.eq_iff_iff]
  simp only [test, good_spec h, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right (fun _ => fresh xs a)

theorem spec (D n : ℕ) :
    run (p,D) n =
      (Cubic.scan (Tableau.elems p) (Units.coord (by decide) h).val D n).1.map ZMod.val := by
  unfold Cubic.scan
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, Ordered.take, ih]
    let xs := (Ordered.take (Tableau.elems p)
      (Cubic.admissible (Units.coord (by decide) h).val D) (fun a => a^D) n).1
    have e := Enum.find_field test ((p,D),xs.length,xs.map ZMod.val)
      (fun a => Cubic.admissible (Units.coord (by decide) h).val D a &&
        decide (a^D ∉ (xs.map fun x => x^D).toFinset)) (test_spec h xs)
    dsimp only [xs] at e
    simp only [choose, List.length_map, Enum.first_find]
    rw [e]
    split
    · next lt => simp [ZMod.val_natCast, Nat.mod_eq_of_lt lt]
    · rfl

end Andreev.BitProgram.Bases
