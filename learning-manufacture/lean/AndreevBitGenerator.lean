module

public import AndreevBitWords
public import AndreevBitFold
public import AndreevCharacters

/-! # The multiplicative generator and its two character tables

The scan uses only modular powers and comparisons. A logarithm is found
by trying all possible exponents in order. A table can therefore be
computed uniformly even when the field order varies with the input.
-/

@[expose] public section
namespace Andreev.BitProgram

variable {A : Type}

theorem first_before (test : A × ℕ → Bool) (x : A) {m n : ℕ} (hm : m < n)
    (yes : test (x,m) = true) : first test x n ≤ m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [first]
    rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl | lt
    · simp [yes]; split <;> omega
    · have h := ih lt
      simp only [ite_eq_left (h.trans_lt lt)]
      exact h

namespace Units

def test (p a : ℕ) :=
  decide (power p a (p-1) = 1) &&
    decide (∀ i < p-1, !(decide (0 < i) && decide (power p a i = 1)) = true)

def gen (p : ℕ) := first (fun z : ℕ × ℕ => test z.1 z.2) p p

def log (p g a : ℕ) :=
  first (fun z : (ℕ × ℕ × ℕ) × ℕ => decide (power z.1.1 z.1.2.1 z.2 = z.1.2.2))
    (p,g,a) (p-1)

open Fast in
theorem fast_test : Fast (fun x : ℕ × ℕ => test x.1 x.2) := by
  let probe : (ℕ × ℕ) × ℕ → Bool := fun x =>
    !(decide (0 < x.2) && decide (power x.1.1 x.1.2 x.2 = 1))
  have ok : Fast probe := ((zero.lt snd).and
    (((fst.comp fst).powMod (snd.comp fst) snd).eq (constNat 1))).neg
  exact ((fst.powMod snd (fst.sub (constNat 1))).eq (constNat 1)).and
    ((fst.sub (constNat 1)).all ok)

theorem fast_gen : Fast gen := Fast.id'.search fast_test

open Fast in
theorem fast_log : Fast (fun x : ℕ × ℕ × ℕ => log x.1 x.2.1 x.2.2) :=
  (fst.sub (constNat 1)).search
    (((fst.comp fst).powMod (fst.comp (snd.comp fst)) snd).eq (snd.comp (snd.comp fst)))

variable {p : ℕ} [hp : Fact p.Prime]

theorem test_spec (x : ZMod p) :
    test p x.val = true ↔ IsPrimitiveRoot x (p-1) := by
  have pos := Nat.sub_pos_of_lt hp.out.one_lt
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have eq (i : ℕ) : power p x.val i = 1 ↔ x^i = 1 := by
    rw [power_val]
    exact ⟨fun h => ZMod.val_injective p (h.trans (ZMod.val_one p).symm),
      fun h => h.symm ▸ ZMod.val_one p⟩
  rw [IsPrimitiveRoot.iff pos]
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  grind

theorem generator : gen p < p ∧ IsPrimitiveRoot (gen p : ZMod p) (p-1) := by
  obtain ⟨g, hg⟩ := primitive (K := ZMod p) (show p-1 ∣ Fintype.card (ZMod p) - 1 by
    rw [ZMod.card])
  have lt : gen p < p := (first_before _ _ (ZMod.val_lt g)
    ((test_spec g).mpr hg)).trans_lt (ZMod.val_lt g)
  refine ⟨lt, (test_spec _).mp ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt]
  exact first_hit _ _ _ lt

theorem log_spec (g x : ZMod p) (hg : IsPrimitiveRoot g (p-1)) (hx : x ≠ 0) :
    log p g.val x.val = Generator.log (p-1) g x := by
  have spec := Generator.log_spec (by rw [ZMod.card]; exact hg :
    IsPrimitiveRoot g (Fintype.card (ZMod p)-1)) hx
  simp only [ZMod.card] at spec
  apply first_spec _ _ spec.1
  · exact decide_eq_true ((power_val g _).trans (congrArg ZMod.val spec.2))
  · intro j hj eq
    have e : power p g.val j = x.val := of_decide_eq_true eq
    rw [power_val] at e
    exact hj.ne (hg.pow_inj (hj.trans spec.1) spec.1 ((ZMod.val_injective p e).trans spec.2.symm))

theorem coordinate {r : ℕ} (hr : 0 < r) (div : r ∣ Fintype.card (ZMod p)-1)
    (g x : ZMod p) (hg : IsPrimitiveRoot g (Fintype.card (ZMod p)-1)) (hx : x ≠ 0) :
    log p g.val x.val % r = ((Coord.ofGenerator hr div g hg).val x).val := by
  have : NeZero r := ⟨hr.ne'⟩
  change _ = ((Generator.residue _ r g x).1 : ZMod r).val
  rw [ZMod.val_natCast, Generator.residue_spec hr div hg hx, Nat.mod_mod]
  rw [ZMod.card] at hg ⊢
  rw [log_spec g x hg hx]

def root (p D : ℕ) := power p (gen p) ((p-1)/D)

open Fast in
theorem fast_root : Fast (fun x : ℕ × ℕ => root x.1 x.2) :=
  fst.powMod (fast_gen.comp fst) ((fst.sub (constNat 1)).div snd)

theorem gen_val : (gen p : ZMod p).val = gen p := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt generator.1]

theorem root_spec {D : ℕ} (h : D ∣ p-1) :
    ∃ ζ : ZMod p, IsPrimitiveRoot ζ D ∧ root p D = ζ.val := by
  refine ⟨(gen p : ZMod p) ^ ((p-1)/D),
    generator.2.pow (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.div_mul_cancel h).symm, ?_⟩
  rw [← power_val, gen_val, root]

/-- Use the same scan for the two characters. On zero the scan returns
the group order, which has residue zero for both characters. -/
noncomputable def coord {r : ℕ} (hr : 0 < r) (h : r ∣ p-1) : Coord (ZMod p) r := by
  have div : r ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card]; exact h
  have hg : IsPrimitiveRoot (gen p : ZMod p) (Fintype.card (ZMod p)-1) := by
    rw [ZMod.card]
    exact generator.2
  let c := Coord.ofGenerator hr div _ hg
  let f (x : ZMod p) := (log p (gen p) x.val : ZMod r)
  have he {x : ZMod p} (hx : x ≠ 0) : f x = c.val x := by
    have : NeZero r := ⟨hr.ne'⟩
    apply ZMod.val_injective r
    unfold f
    rw [ZMod.val_natCast]
    have e := coordinate hr div _ x hg hx
    rw [gen_val] at e
    exact e
  exact ⟨f, fun hx hy => by rw [he hx, he hy, he (mul_ne_zero hx hy), c.mul hx hy],
    fun hx => by rw [he hx, c.kernel hx]⟩

theorem coord_val {r : ℕ} (hr : 0 < r) (h : r ∣ p-1) (x : ZMod p) :
    log p (gen p) x.val % r = ((coord hr h).val x).val := by
  have : NeZero r := ⟨hr.ne'⟩
  exact (ZMod.val_natCast _ _).symm

end Units
end Andreev.BitProgram
