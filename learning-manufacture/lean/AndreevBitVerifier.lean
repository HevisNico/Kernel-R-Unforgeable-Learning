module

public import AndreevBitWords
public import AndreevBitFold

/-! # A single bit program for verification at all field orders

Represent the incidence matrix and witness as row-major bit tables.
Counters p and t have one mark per row and per coefficient. Only the
prescribed t rows of width ceil(log₂ p) are guessed. The evaluation
uses modular powers and a modular sum over the coefficients.
-/

@[expose] public section
namespace Andreev.BitProgram.Verifier
open Polynomial Finset

abbrev Table := List (List Bool)
abbrev Input := ℕ × ℕ × Table × Table

def coeff (z : Input) (i : ℕ) := parse z.1 (read z.2.2.2 i [])

def value (z : Input) (x : ℕ) :=
  sumMod z.1 z.2.1 fun i => coeff z i * power z.1 x i

def cell (z : Input) (x : ℕ) := read (read z.2.2.1 x []) (value z x) false

def check (z : Input) :=
  decide (z.1.Prime) && decide (1 ≤ z.2.1) && decide (z.2.1 ≤ z.1) &&
    decide (∀ i < z.2.1, decide (coeff z i < z.1) = true) &&
    decide (∀ x < z.1, cell z x = true)

theorem fast_coeff : Fast (fun x : Input × ℕ => coeff x.1 x.2) :=
  Fast.decode.comp ((Fast.fst.comp .fst).pair
    ((Fast.snd.comp (Fast.snd.comp (Fast.snd.comp .fst))).get .snd .nil))

theorem fast_value : Fast (fun x : Input × ℕ => value x.1 x.2) := by
  let term : (Input × ℕ) × ℕ → ℕ :=
    fun z => coeff z.1.1 z.2 * power z.1.1.1 z.1.2 z.2
  have work : Fast term := (fast_coeff.comp ((Fast.fst.comp .fst).pair .snd)).mul
    ((Fast.fst.comp (Fast.fst.comp .fst)).powMod (Fast.snd.comp .fst) .snd)
  exact (Fast.fst.comp .fst).sum (Fast.fst.comp (Fast.snd.comp .fst)) work

theorem fast_cell : Fast (fun x : Input × ℕ => cell x.1 x.2) :=
  ((Fast.fst.comp (Fast.snd.comp (Fast.snd.comp .fst))).get .snd .nil).get fast_value (.constBool false)

/-- No field order, dimensions or matrix entries are part of the program. -/
theorem fast : Fast check := by
  have p : Fast (fun z : Input => z.1) := .fst
  have t : Fast (fun z : Input => z.2.1) := Fast.fst.comp .snd
  exact ((((Fast.prime.comp p).and ((Fast.constNat 1).le t)).and (t.le p)).and
    (t.all (fast_coeff.lt (p.comp .fst)))).and (p.all fast_cell)

variable {p t : ℕ} [hp : Fact p.Prime]

def matrix (Y : Matrix p) : Table :=
  List.ofFn fun i : Fin p => List.ofFn fun j : Fin p => Y i.val j.val

abbrev Certificate (t p : ℕ) := Fin t → Bits (Nat.clog 2 p)

def loadInput (Y : Matrix p) (b : Certificate t p) : Input :=
  (p, t, matrix Y, List.ofFn fun i => List.ofFn (b i))

def pack (w : Words t p) : Certificate t p := fun i => word _ (w i)

omit hp in
theorem pack_bijective : Function.Bijective (pack (t := t) (p := p)) := by
  let e : Words t p ≃ Certificate t p :=
    Equiv.piCongrRight fun _ => Equiv.ofBijective _ (word_bijective _)
  exact e.bijective

theorem coeff_spec (Y : Matrix p) (w : Words t p) (i : Fin t) :
    coeff (loadInput Y (pack w)) i.val = min (w i).val p := by
  simp only [coeff, loadInput, pack, read_table, parse_word]

theorem value_spec (Y : Matrix p) (w : Words t p) (hw : ∀ i, (w i).val < p) (x : ZMod p) :
    value (loadInput Y (pack w)) x.val = (horner x (decode w)).val := by
  rw [horner_eq, polyOf, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  apply sum_val (p := p) (n := t)
  intro i
  rw [Nat.cast_mul, coeff_spec, min_eq_left (hw i).le]
  change ((w i).val : ZMod p) * (power p x.val i.val : ZMod p) = _
  rw [power_val, ZMod.natCast_zmod_val]
  rfl

theorem matrix_spec (Y : Matrix p) (x y : ZMod p) :
    read (read (matrix Y) x.val []) y.val false = Y x y := by
  let i : Fin p := ⟨x.val, ZMod.val_lt x⟩
  let j : Fin p := ⟨y.val, ZMod.val_lt y⟩
  change read (read (matrix Y) i.val []) j.val false = _
  rw [matrix, read_table, read_table]
  exact congrArg₂ Y (ZMod.natCast_zmod_val x) (ZMod.natCast_zmod_val y)

theorem correct (lo : 0 < t) (hi : t ≤ p) (Y : Matrix p) (w : Words t p) :
    check (loadInput Y (pack w)) = verify Y w := by
  have good : (∀ i < t, decide (coeff (loadInput Y (pack w)) i < p) = true) ↔
      ∀ i, (w i).val < p := by
    constructor
    · intro h i
      have b := h i.val i.isLt
      rw [decide_eq_true_eq, coeff_spec] at b
      omega
    · intro h i hi
      have e := coeff_spec Y w ⟨i,hi⟩
      rw [decide_eq_true_eq, e]
      exact lt_of_le_of_lt (min_le_left _ _) (h _)
  have hc (h : ∀ i, (w i).val < p) (x : ZMod p) :
      cell (loadInput Y (pack w)) x.val = Y x (horner x (decode w)) := by
    rw [cell, value_spec Y w h]
    exact matrix_spec _ _ _
  rw [Bool.eq_iff_iff, check, verify]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simp only [decide_eq_true_eq] at good
  change (((p.Prime ∧ 1 ≤ t) ∧ t ≤ p) ∧ (∀ i < t, coeff (loadInput Y (pack w)) i < p)) ∧
    (∀ x < p, _) ↔ _
  rw [good, and_iff_right (show (p.Prime ∧ 1 ≤ t) ∧ t ≤ p from ⟨⟨hp.out,lo⟩,hi⟩)]
  apply and_congr_right
  intro h
  constructor
  · intro test x
    rw [← hc h]
    exact test _ (ZMod.val_lt x)
  · intro pass x hx
    have e := hc h (x : ZMod p)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx] at e
    exact e.trans (pass _)

/-- Each accepting bit table names one polynomial and conversely. -/
noncomputable def equivalence (lo : 0 < t) (hi : t ≤ p) (Y : Matrix p) :
    {b : Certificate t p // check (loadInput Y b) = true} ≃ Witness t (marked Y) := by
  let e : Words t p ≃ Certificate t p := Equiv.ofBijective _ pack_bijective
  let r : {w : Words t p // verify Y w = true} ≃
      {b : Certificate t p // check (loadInput Y b) = true} :=
    e.subtypeEquiv fun w => by
      change verify Y w = true ↔ check (loadInput Y (pack w)) = true
      rw [correct lo hi]
  exact r.symm.trans (certificateEquiv lo Y)

theorem count (lo : 0 < t) (hi : t ≤ p) (Y : Matrix p) :
    Nat.card {b : Certificate t p // check (loadInput Y b) = true} =
    Nat.card (Witness t (marked Y)) :=
  Nat.card_congr (equivalence lo hi Y)

theorem input_size (hi : t ≤ p) (Y : Matrix p) (b : Certificate t p) :
    bits (loadInput Y b) ≤ 4 * (p+1)^2 := by
  have cap : Nat.clog 2 p ≤ p := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have row {n : ℕ} (a : Bits n) : bits (List.ofFn a) ≤ n * (1+1) + 1 :=
    table_bits a fun _ => le_rfl
  have mat : bits (matrix Y) ≤ p * (p*(1+1)+1+1) + 1 :=
    table_bits _ fun _ => row _
  have cert : bits (List.ofFn fun i => List.ofFn (b i)) ≤
      t * (Nat.clog 2 p * (1+1)+1+1) + 1 := table_bits _ fun _ => row _
  have h := Nat.mul_le_mul hi (show Nat.clog 2 p * (1+1)+1+1 ≤ p*(1+1)+1+1 by omega)
  simp only [loadInput, pair_bits, nat_bits]
  nlinarith only [mat, cert, hi, h]

/-- The same program and polynomial work for all primes and for all
dimensions. The certificate shape is fixed by the public parameters. -/
theorem time :
    ∃ (cost : Input → ℕ) (q : ℕ → ℕ), Nonempty (Code check cost) ∧ Families.Poly q ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ t ≤ p, ∀ Y : Matrix p, ∀ b : Certificate t p,
        cost (loadInput Y b) ≤ q p := by
  obtain ⟨cost, q, code, poly, le⟩ := fast
  refine ⟨cost, _, code, poly_comp poly (((Families.Poly.linear.add (.const 1)).pow 2).scale 4),
    fun _ _ _ hi Y b => (le _ _ (input_size hi Y b)).1⟩

end Andreev.BitProgram.Verifier
