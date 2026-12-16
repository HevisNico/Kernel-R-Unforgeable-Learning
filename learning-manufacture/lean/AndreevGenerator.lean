module

public import AndreevPowers
public import AndreevScan

/-! # Finding a generator and computing discrete logarithms

A single loop visits successive powers by multiplication. Its return
value is the number of multiplications, including the initial counter.
Starting at g detects the first return to one. Starting at one computes
a discrete logarithm.
-/

@[expose] public section
namespace Andreev.Generator

variable {K : Type} [Field K] [DecidableEq K] {m : ℕ}

/-- Stop after at most n multiplications. Starting with counter zero,
a result equal to n means that no tested power matched. -/
def seek (g x : K) : ℕ → K → ℕ → ℕ
  | 0, _, k => k
  | n+1, a, k => if a = x then k else seek g x n (a*g) (k+1)

theorem bounds (g x : K) (n : ℕ) (a : K) (k : ℕ) :
    k ≤ seek g x n a k ∧ seek g x n a k ≤ k+n := by
  induction n generalizing a k with
  | zero => simp [seek]
  | succ n ih =>
    have := ih (a*g) (k+1)
    rw [seek]
    split <;> omega

theorem seek_iff (g x : K) (n : ℕ) (a : K) (k i : ℕ) (hi : i < n) :
    seek g x n a k = k+i ↔ a * g^i = x ∧ ∀ j < i, a * g^j ≠ x := by
  induction n generalizing a k i with
  | zero => omega
  | succ n ih =>
    rw [seek]
    cases i with
    | zero =>
      have := (bounds g x n (a*g) (k+1)).1
      simp only [add_zero, pow_zero, mul_one, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
        and_true]
      split
      · next h => exact iff_of_true rfl h
      · next h => exact iff_of_false (by omega) h
    | succ i =>
      have shift (u : ℕ) : a * g^(u+1) = a*g * g^u := by rw [pow_succ', mul_assoc]
      rw [shift, show k+i.succ = k+1+i by omega]
      split
      · next h =>
        have bad : ¬∀ j < i.succ, a * g^j ≠ x := fun H => H 0 (Nat.succ_pos _) (by simpa)
        simp only [bad, and_false, iff_false]
        omega
      · next h =>
        rw [ih _ _ _ (by omega)]
        apply and_congr_right
        intro _
        constructor
        · intro H j hj
          cases j with
          | zero => simpa using h
          | succ j => rw [shift]; exact H j (by omega)
        · intro H j hj
          rw [← shift]
          exact H (j+1) (by omega)

def test (m : ℕ) (g : K) : Bool × ℕ :=
  let r := seek g 1 m g 0
  (decide (r = m-1), r)

theorem test_spec (hm : 0 < m) (g : K) :
    ((test m g).1 = true ↔ IsPrimitiveRoot g m) ∧ (test m g).2 ≤ m := by
  refine ⟨?_, by simpa [test] using (bounds g 1 m g 0).2⟩
  have he := seek_iff g 1 m g 0 (m-1) (by omega)
  simp only [zero_add, ← pow_succ', Nat.sub_add_cancel hm] at he
  rw [IsPrimitiveRoot.iff hm]
  simp only [test, decide_eq_true_eq, he]
  apply and_congr_right
  intro _
  constructor
  · intro h l hl small
    simpa only [Nat.sub_add_cancel hl] using h (l-1) (by omega)
  · intro h j hj
    exact h (j+1) (Nat.succ_pos _) (by omega)

def generator (xs : List K) (m : ℕ) : K :=
  (Scan.weighted (test m) xs).1.getD 0

theorem generator_spec [Fintype K] {xs : List K} (cover : ∀ x, x ∈ xs)
    (div : m ∣ Fintype.card K - 1) :
    IsPrimitiveRoot (generator xs m) m ∧ (Scan.weighted (test m) xs).2.1 ≤ xs.length ∧
      (Scan.weighted (test m) xs).2.2 ≤ xs.length * m := by
  have hm := Nat.pos_of_dvd_of_pos div (Nat.sub_pos_of_lt Fintype.one_lt_card)
  obtain ⟨g, hg⟩ := primitive div
  obtain ⟨x, i, j, he, yes, hi, hj⟩ := Scan.weighted_spec (test m) xs
    (fun z => (test_spec hm z).2) ⟨g, cover g, (test_spec hm g).1.mpr hg⟩
  rw [generator, he]
  exact ⟨(test_spec hm x).1.mp yes, hi, hj.trans (Nat.mul_le_mul_right _ hi)⟩

def log (m : ℕ) (g x : K) := seek g x m 1 0

theorem log_spec [Fintype K] {g x : K} (hg : IsPrimitiveRoot g (Fintype.card K - 1))
    (hx : x ≠ 0) : let m := Fintype.card K - 1
      log m g x < m ∧ g ^ log m g x = x := by
  let m := Fintype.card K - 1
  have pos : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero m := ⟨pos.ne'⟩
  have e : (Units.mk0 x hx) ^ Nat.card Kˣ = 1 := pow_card_eq_one'
  rw [Nat.card_units, Nat.card_eq_fintype_card] at e
  have he : x ^ m = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using congrArg Units.val e
  obtain ⟨i, hi, h⟩ := hg.eq_pow_of_pow_eq_one he
  have eq : log m g x = i := by
    have := seek_iff g x m 1 0 i hi
    simp only [one_mul, zero_add] at this
    exact this.mpr ⟨h, fun j hj hjx => hj.ne (hg.pow_inj (hj.trans hi) hi (hjx.trans h.symm))⟩
  change log m g x < m ∧ g ^ log m g x = x
  rw [eq]
  exact ⟨hi, h⟩

end Andreev.Generator
