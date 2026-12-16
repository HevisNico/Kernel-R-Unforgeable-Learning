module

public import AndreevBitLoop

/-! # Trial division and bounded searches on unary registers

Remainders are computed by incrementing a counter and resetting it
at the modulus. The clock of every search is itself computed by a
program. No primality or modular arithmetic primitive is used.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

variable {A : Type}

def first (test : A × ℕ → Bool) (x : A) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let j := first test x i
    if j < i then j else if test (x,i) then i else i+1

theorem first_le (test : A × ℕ → Bool) (x : A) (n : ℕ) : first test x n ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => simp only [first]; split_ifs <;> omega

theorem first_spec (test : A × ℕ → Bool) (x : A) {m n : ℕ} (hm : m < n)
    (yes : test (x,m) = true) (least : ∀ i < m, test (x,i) ≠ true) :
    first test x n = m := by
  have none (i : ℕ) (hi : i ≤ m) : first test x i = i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [first, ih (by omega), least i hi]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl | lt
    · simp [first, none _ le_rfl, yes]
    · simp only [first, ih lt, ite_eq_left lt]

namespace Fast

variable [Width A] {u v : A → ℕ}

theorem cond {B : Type} [Width B] {P : A → Prop} [DecidablePred P]
    {f g : A → B} (h : Fast (fun x => decide (P x))) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if P x then f x else g x) :=
  (h.pick hf hg).congr fun x => by simp

theorem mod' : Fast (fun x : ℕ × ℕ => x.1 % x.2) := by
  let st : (ℕ × ℕ) × ℕ × ℕ → ℕ := fun y => if y.2.2+1 = y.1.2 then 0 else y.2.2+1
  have hs : Fast st := by
    have r : Fast (fun y : (ℕ × ℕ) × ℕ × ℕ => y.2.2+1) := inc.comp (snd.comp snd)
    exact (r.eq (snd.comp fst)).cond zero r
  refine iterate fst zero hs (fun x i => i % x.2) (fun _ => (Nat.zero_mod _).symm)
    (fun x i _ => ?_) Poly.linear ?_
  · change (if i % x.2 + 1 = x.2 then 0 else i % x.2 + 1) = _
    rw [← Nat.mod_add_mod]
    by_cases h : x.2 = 0
    · simp [h]
    have bound := Nat.mod_lt i (Nat.pos_of_ne_zero h)
    split
    · next e => rw [e, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  · intro x m h i hi
    simp only [pair_bits, nat_bits] at h ⊢
    have := Nat.mod_le i x.2
    omega

theorem mod (hu : Fast u) (hv : Fast v) : Fast (fun x => u x % v x) :=
  mod'.comp (hu.pair hv)

theorem dvd (hu : Fast u) (hv : Fast v) : Fast (fun x => decide (u x ∣ v x)) :=
  ((hv.mod hu).eq zero).congr fun _ => by simp [Nat.dvd_iff_mod_eq_zero]

theorem div' : Fast (fun x : ℕ × ℕ => x.1 / x.2) := by
  let st : (ℕ × ℕ) × ℕ × ℕ → ℕ := fun y => y.2.2 + if y.1.2 ∣ y.2.1+1 then 1 else 0
  have hs : Fast st := by
    exact (snd.comp snd).add (((snd.comp fst).dvd (inc.comp (fst.comp snd))).cond (constNat 1) zero)
  refine iterate fst zero hs (fun x i => i / x.2) (fun _ => (Nat.zero_div _).symm)
    (fun _ _ _ => Nat.succ_div.symm) Poly.linear ?_
  intro x m h i hi
  simp only [pair_bits, nat_bits] at h ⊢
  have := Nat.div_le_self i x.2
  omega

theorem div (hu : Fast u) (hv : Fast v) : Fast (fun x => u x / v x) :=
  div'.comp (hu.pair hv)

theorem all {f : A × ℕ → Bool} (hu : Fast u) (hf : Fast f) :
    Fast (fun x => decide (∀ i < u x, f (x,i) = true)) := by
  let body : A × ℕ × Bool → Bool := fun z => z.2.2 && f (z.1,z.2.1)
  have step : Fast body := (snd.comp snd).and (hf.comp (fst.pair (fst.comp snd)))
  refine iterate hu (constBool true) step (fun x n => decide (∀ i < n, f (x,i) = true))
    (fun _ => by simp) (fun x i _ => ?_) (.const 1) (fun _ _ _ _ _ => le_rfl)
  rw [Bool.eq_iff_iff]
  simp only [body, Bool.and_eq_true, decide_eq_true_eq, Nat.forall_lt_succ_right]

theorem prime : Fast (fun p : ℕ => decide (Nat.Prime p)) := by
  let test : ℕ × ℕ → Bool := fun z => !(decide (2 ≤ z.2) && decide (z.2 ∣ z.1))
  have ft : Fast test := (((constNat 2).le snd).and (snd.dvd fst)).neg
  apply (((constNat 2).le id').and (id'.all ft)).congr
  intro p
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
    Nat.prime_def_lt']
  apply and_congr_right
  intro _
  simp only [test, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  grind

theorem search {test : A × ℕ → Bool} (hu : Fast u) (ht : Fast test) :
    Fast (fun x => first test x (u x)) := by
  let f : A × ℕ × ℕ → ℕ := fun z => if z.2.2 < z.2.1 then z.2.2
    else if test (z.1,z.2.1) then z.2.1 else z.2.1+1
  have program : Fast f := by
    have i : Fast (fun z : A × ℕ × ℕ => z.2.1) := fst.comp snd
    have j : Fast (fun z : A × ℕ × ℕ => z.2.2) := snd.comp snd
    exact (j.lt i).cond j ((ht.comp (fst.pair i)).pick i (inc.comp i))
  obtain ⟨_, p, _, hp, bound⟩ := id hu
  refine iterate hu zero program (first test) (fun _ => rfl) (fun _ _ _ => rfl) hp ?_
  intro x m hm i hi
  exact (Nat.succ_le_succ ((first_le _ _ _).trans hi)).trans (bound x m hm).2

end Fast
end Andreev.BitProgram
