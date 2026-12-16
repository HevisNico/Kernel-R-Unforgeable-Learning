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

/-- Repeated squaring with a counter for field products. -/
def square (x : K) : ℕ → ℕ → K × ℕ
  | 0, _ => (1, 0)
  | k+1, n =>
    let r := square x k (n/2)
    let y := r.1 * r.1
    if n % 2 = 0 then (y, r.2+1) else (x*y, r.2+2)

omit [DecidableEq K] in
theorem square_spec (x : K) (k n : ℕ) (hn : n < 2^k) :
    (square x k n).1 = x^n ∧ (square x k n).2 ≤ 2*k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [square, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)]
  | succ k ih =>
    rw [pow_succ] at hn
    obtain ⟨eq, bound⟩ := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hn)
    have step : x^n = x^(n%2) * (x^(n/2) * x^(n/2)) := by
      rw [← sq, ← pow_mul, mul_comm (n/2), ← pow_add, Nat.mod_add_div]
    rw [square, step]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · simp only [he, ↓reduceIte, eq, pow_zero, one_mul, true_and]
      omega
    · simp only [ho, Nat.one_ne_zero, ↓reduceIte, eq, pow_one, true_and]
      omega

def power (x : K) (n : ℕ) := square x (n.log2+1) n

omit [DecidableEq K] in
theorem power_spec (x : K) (n : ℕ) :
    (power x n).1 = x^n ∧ (power x n).2 ≤ 2*(n.log2+1) :=
  square_spec _ _ _ Nat.lt_log2_self

/-- Project to the subgroup of order r before taking a logarithm. -/
def residue (m r : ℕ) (g x : K) : ℕ × ℕ :=
  let a := power g (m/r)
  let b := power x (m/r)
  let k := log r a.1 b.1
  (k, a.2 + b.2 + k)

theorem residue_cost (m r : ℕ) (g x : K) :
    (residue m r g x).2 ≤ 4*((m/r).log2+1) + r := by
  have ha := (power_spec g (m/r)).2
  have hb := (power_spec x (m/r)).2
  have hc := (bounds (power g (m/r)).1 (power x (m/r)).1 r 1 0).2
  simp only [residue, log]
  omega

theorem log_power {g : K} (hg : IsPrimitiveRoot g m) (hm : 0 < m) (k : ℕ) :
    log m g (g^k) = k % m := by
  have ht := Nat.mod_lt k hm
  have eq : g ^ (k % m) = g ^ k := by rw [hg.eq_orderOf, pow_mod_orderOf]
  have h := seek_iff g (g^k) m 1 0 (k % m) ht
  simp only [one_mul, zero_add] at h
  exact h.mpr ⟨eq, fun j hj e => hj.ne (hg.pow_inj (hj.trans ht) ht (e.trans eq.symm))⟩

theorem residue_spec [Fintype K] {r : ℕ} (hr : 0 < r)
    (div : r ∣ Fintype.card K - 1) {g x : K} (hg : IsPrimitiveRoot g (Fintype.card K - 1))
    (hx : x ≠ 0) : let m := Fintype.card K - 1
      (residue m r g x).1 = log m g x % r := by
  let m := Fintype.card K - 1
  have hm : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hz : IsPrimitiveRoot (g ^ (m/r)) r := hg.pow hm (Nat.div_mul_cancel div).symm
  have eq : x^(m/r) = (g^(m/r))^(log m g x) := by
    conv => lhs; lhs; rw [← (log_spec hg hx).2]
    rw [← pow_mul, ← pow_mul, mul_comm]
  change (residue m r g x).1 = log m g x % r
  simp only [residue, (power_spec _ _).1, eq, log_power hz hr]

end Andreev.Generator
