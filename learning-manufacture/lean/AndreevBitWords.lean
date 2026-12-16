module

public import AndreevBitTable

/-! # Decoding fixed-width binary certificates

All patterns of the prescribed width occur exactly once. Compare to
each possible residue and return the sentinel p for out-of-range words.
The length and the bit extracts are computed by repeated halving.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

variable {A : Type}

theorem first_hit (test : A × ℕ → Bool) (x : A) (n : ℕ) (h : first test x n < n) :
    test (x,first test x n) = true := by
  induction n with
  | zero => omega
  | succ i ih =>
    simp only [first] at h ⊢
    split
    · next yes => exact ih yes
    · next hn =>
      split
      · next hit => exact hit
      · next miss => simp [hn, miss] at h

def word (k : ℕ) (a : Fin (2^k)) : Bits k := fun i => a.val.testBit i.val

theorem word_injective (k : ℕ) : Function.Injective (word k) := by
  intro a b eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · exact congrFun eq ⟨i,h⟩
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (a.isLt.trans_le large), Nat.div_eq_of_lt (b.isLt.trans_le large)]

theorem word_bijective (k : ℕ) : Function.Bijective (word k) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨word_injective k, by simp [Bits]⟩

def same (p : ℕ) (s : List Bool) (j : ℕ) :=
  decide (∀ i < Nat.clog 2 p, decide (read s i false = j.testBit i) = true)

def parse (p : ℕ) (s : List Bool) :=
  first (fun z : (ℕ × List Bool) × ℕ => same z.1.1 z.1.2 z.2) (p,s) p

variable {p : ℕ}

theorem same_iff (a : Fin (2^Nat.clog 2 p)) (j : ℕ) (hj : j < p) :
    same p (List.ofFn (word _ a)) j = true ↔ a.val = j := by
  let k := Nat.clog 2 p
  let b : Fin (2^k) := ⟨j, hj.trans_le (Nat.le_pow_clog (by decide) _)⟩
  simp only [same, decide_eq_true_eq]
  constructor
  · intro h
    suffices a = b from congrArg Fin.val this
    apply word_injective
    funext i
    rw [← read_table (word _ a) i false]
    exact h i.val i.isLt
  · intro h i hi
    rw [show i = (⟨i,hi⟩ : Fin k).val from rfl, read_table]
    exact congrArg (fun n : ℕ => n.testBit i) h

theorem parse_word (a : Fin (2^Nat.clog 2 p)) :
    parse p (List.ofFn (word _ a)) = min a.val p := by
  by_cases h : a.val < p
  · rw [min_eq_left h.le]
    apply first_spec _ _ h ((same_iff a _ h).mpr rfl)
    exact fun i hi e => hi.ne' ((same_iff a i (hi.trans h)).mp e)
  rw [min_eq_right (Nat.le_of_not_gt h)]
  unfold parse
  apply le_antisymm (first_le _ _ _) (Nat.le_of_not_gt _)
  intro lt
  exact h (((same_iff a _ lt).mp (first_hit _ _ _ lt)).trans_lt lt)

namespace Fast
variable [Width A]

theorem boolEq {f g : A → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => decide (f x = g x)) :=
  (hf.pick hg hg.neg).congr fun x => by cases f x <;> cases g x <;> rfl

theorem halve : Fast (fun x : ℕ × ℕ => x.1 / 2^x.2) := by
  refine iterate snd fst ((snd.comp snd).div (constNat 2)) (fun x i => x.1/2^i)
    (fun x => by simp) (fun x i _ => ?_) Poly.linear ?_
  · change x.1/2^i/2 = x.1/2^(i+1)
    rw [Nat.div_div_eq_div_mul, pow_succ]
  · intro x m h i _
    simp only [pair_bits, nat_bits] at h ⊢
    have := Nat.div_le_self x.1 (2^i)
    omega

theorem digit {f g : A → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x).testBit (g x)) :=
  (((halve.comp (hf.pair hg)).mod (constNat 2)).eq (constNat 1)).congr fun _ =>
    Nat.testBit_eq_decide_div_mod_eq.symm

theorem width : Fast (Nat.clog 2) := by
  let test : ℕ × ℕ → Bool := fun x => decide ((x.1 - 1)/2^x.2 = 0)
  have prog : Fast test := (halve.comp ((fst.sub (constNat 1)).pair snd)).eq zero
  have spec (p i : ℕ) : test (p,i) = true ↔ Nat.clog 2 p ≤ i := by
    simp only [test, decide_eq_true_eq, Nat.div_eq_zero_iff, Nat.clog_le_iff_le_pow
      (by decide : 1 < 2)]
    have : 0 < 2^i := Nat.pow_pos (by decide)
    omega
  apply ((inc.comp id').search prog).congr
  intro n
  have le : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact first_spec _ _ (Nat.lt_succ_of_le le) ((spec n _).mpr le_rfl)
    (fun i hi eq => hi.not_ge ((spec n i).mp eq))

theorem matchesWord : Fast (fun z : (ℕ × List Bool) × ℕ => same z.1.1 z.1.2 z.2) := by
  let t : ((ℕ × List Bool) × ℕ) × ℕ → Bool := fun z =>
    decide (read z.1.1.2 z.2 false = z.1.2.testBit z.2)
  have ht : Fast t := (((snd.comp (fst.comp fst)).get snd (constBool false)).boolEq
    ((snd.comp fst).digit snd))
  exact (width.comp (fst.comp fst)).all ht

theorem decode : Fast (fun z : ℕ × List Bool => parse z.1 z.2) :=
  fst.search matchesWord

end Fast
end Andreev.BitProgram
