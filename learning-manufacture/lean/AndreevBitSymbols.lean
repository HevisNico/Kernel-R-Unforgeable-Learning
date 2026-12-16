module

public import AndreevBitTests

/-! # Deciding the local symbols without factoring a polynomial -/

@[expose] public section
namespace Andreev.BitProgram

namespace Fast
variable {A : Type} [Width A] {f g : A → Bool}

theorem or (hf : Fast f) (hg : Fast g) : Fast (fun x => f x || g x) :=
  (hf.pick (constBool true) hg).congr fun x => by cases f x <;> rfl

theorem imp (hf : Fast f) (hg : Fast g) : Fast (fun x => !(f x) || g x) :=
  hf.neg.or hg

end Fast
namespace Symbols

def isPower (p r x : ℕ) := someBelow p fun i => decide (x = power p i r)
def sym (p a b : ℕ) := power p (ratio p (difference p a b) (2%p)) 2
def root (p y : ℕ) :=
  someBelow p fun a => !(decide (a = 0)) && isPower p 2 a && decide (sym p a 0 = y)

abbrev PairTest := (ℕ × ℕ) × ℕ → Bool
def ctrl : PairTest := fun z => isPower z.1.1 2 z.1.2 && isPower z.1.1 2 z.2
def cl : PairTest := fun z => !(isPower z.1.1 3 (ratio z.1.1 z.1.2 z.2))

def observe (test : PairTest) (p c y : ℕ) :=
  someBelow p fun a => someBelow p fun b =>
    decide (a*b%p = c) && decide (sym p a b = y) && test ((p,a),b)

open Fast in
theorem fast_power (r : ℕ) : Fast (fun z : ℕ × ℕ => isPower z.1 r z.2) :=
  fst.any ((snd.comp fst).eq ((fst.comp fst).powMod snd (constNat r)))

open Fast in
theorem fast_sym : Fast (fun z : (ℕ × ℕ) × ℕ => sym z.1.1 z.1.2 z.2) := by
  have p : Fast (fun z : (ℕ × ℕ) × ℕ => z.1.1) := fst.comp fst
  exact p.powMod (p.ratio' (p.diff (snd.comp fst) snd) ((constNat 2).mod p)) (constNat 2)

open Fast in
theorem fast_root : Fast (fun z : ℕ × ℕ => root z.1 z.2) := by
  have a : Fast (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.2)) := (fst.comp fst).pair snd
  exact fst.any (((snd.eq zero).neg.and ((fast_power 2).comp a)).and
    ((fast_sym.comp (a.pair zero)).eq (snd.comp fst)))

open Fast in
theorem fast_ctrl : Fast ctrl :=
  ((fast_power 2).comp fst).and ((fast_power 2).comp ((fst.comp fst).pair snd))

open Fast in
theorem fast_cl : Fast cl :=
  ((fast_power 3).comp ((fst.comp fst).pair
    ((fst.comp fst).ratio' (snd.comp fst) snd))).neg

open Fast in
theorem fast_observe {test : PairTest} (ht : Fast test) :
    Fast (fun z : ℕ × ℕ × ℕ => observe test z.1 z.2.1 z.2.2) := by
  have cfg : Fast (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.1) := fst.comp fst
  have p := fst.comp cfg
  have a : Fast (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.2) := snd.comp fst
  have arg := (p.pair a).pair snd
  exact fst.any ((fst.comp fst).any
    ((((a.mul snd).mod p).eq (fst.comp (snd.comp cfg))).and
      ((fast_sym.comp arg).eq (snd.comp (snd.comp cfg))) |>.and (ht.comp arg)))

variable {p : ℕ} [Fact p.Prime]

theorem power_spec (r : ℕ) (x : ZMod p) :
    isPower p r x.val = true ↔ ∃ a : ZMod p, x = a^r := by
  simp only [isPower, some_field, power_val, decide_eq_true_eq, (ZMod.val_injective p).eq_iff]

theorem sym_spec (a b : ZMod p) : sym p a.val b.val = (symbol a b).val := by
  have two : 2%p = (2 : ZMod p).val := by rw [← ZMod.val_natCast, Nat.cast_ofNat]
  rw [sym, two, difference_val, ratio_val, power_val, symbol, div_eq_mul_inv, mul_comm]

theorem root_spec (y : ZMod p) : root p y.val = true ↔ y ∈ rootSymbols (ZMod p) := by
  have he (a : ZMod p) : sym p a.val 0 = (symbol a 0).val := by simpa only [ZMod.val_zero] using sym_spec a 0
  simp only [root, some_field, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ZMod.val_eq_zero, power_spec, he, decide_eq_true_eq, (ZMod.val_injective p).eq_iff,
    rootSymbols, Finset.mem_image, mem_survivors, Sq]

theorem ctrl_spec (a b : ZMod p) : ctrl ((p,a.val),b.val) = true ↔ Control a b := by
  simp only [ctrl, Bool.and_eq_true, power_spec, Control, Sq]

theorem cl_spec (a b : ZMod p) : cl ((p,a.val),b.val) = true ↔ Clause a b := by
  simp only [cl, ratio_val, Bool.not_eq_true', ← Bool.not_eq_true, power_spec, Clause, Cube]

theorem observe_spec {test : PairTest} {t : ZMod p → ZMod p → Prop}
    (ht : ∀ a b : ZMod p, test ((p,a.val),b.val) = true ↔ t a b) (c y : ZMod p) :
    observe test p c.val y.val = true ↔ observed t c y := by
  simp only [observe, some_field, Bool.and_eq_true, decide_eq_true_eq, ← ZMod.val_mul,
    sym_spec, (ZMod.val_injective p).eq_iff, ht, observed, and_assoc]

end Symbols
end Andreev.BitProgram
