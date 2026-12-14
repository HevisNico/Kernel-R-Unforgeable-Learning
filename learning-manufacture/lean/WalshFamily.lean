module

public import BooleanQuadratic
public import Mathlib.Data.Fin.Tuple.Basic

/-! # The shifted family of §2 and the single-pair contribution of Theorem E -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology

variable {d k : ℕ}

def dot : {r : ℕ} → Bits r → Bits r → Bool
  | 0, _, _ => false
  | _+1, a, x => (a 0 && x 0) ^^ dot (Fin.tail a) (Fin.tail x)

lemma dot_cons (a x : Bits d) (b c : Bool) :
    dot (Fin.cons b a) (Fin.cons c x) = ((b && c) ^^ dot a x) := by
  simp [dot]

lemma splitAvg (f : Bits (d+1) → ℝ) :
    avg f = (avg (fun x => f (Fin.cons true x)) + avg (fun x => f (Fin.cons false x))) / 2 := by
  rw [← changeVar (Fin.consEquiv (n := d) (fun _ => Bool)), prodAvg]
  unfold avg
  rw [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  rfl

def walsh (f : Bits d → ℝ) (a : Bits d) := avg (fun x => sign (dot a x) * f x)

/-- Inverting one bit at a time avoids any assumption about the spectrum. -/
theorem walsh_injective_zero (f : Bits d → ℝ) (h : ∀ a, walsh f a = 0) :
    ∀ x, f x = 0 := by
  induction d with
  | zero =>
    intro x
    have e := h x
    unfold walsh avg at e
    rw [Fintype.sum_unique] at e
    have he : ∀ y : Bits 0, f y = f x := fun y => congrArg f (Subsingleton.elim y x)
    rw [he] at e
    simpa [dot, sign, Bits] using e
  | succ d ih =>
    have hz (c : Bool) : ∀ a : Bits d, walsh (fun x => f (Fin.cons c x)) a = 0 := by
      intro a
      have hp := h (Fin.cons false a)
      have hm := h (Fin.cons true a)
      unfold walsh at hp hm ⊢
      rw [splitAvg] at hp hm
      have hs : ∀ b, sign (!b) = -1 * sign b := by intro b; cases b <;> norm_num [sign]
      simp only [dot_cons, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        hs, mul_assoc, scale] at hp hm
      cases c <;> linarith
    intro x
    have he := ih _ (hz (x 0)) (Fin.tail x)
    simpa using he

def shifted (g : Bits d → Bool) (a : Bits d) (x : Bits d) := dot a x ^^ g x

theorem exists_shift (g : Bits d → Bool) :
    ∃ a : Bits d, avg (fun x => sign (shifted g a x)) ≠ 0 := by
  by_contra! h
  have he := walsh_injective_zero (fun x => sign (g x))
    (fun a => by simpa only [shifted, sign_xor, walsh] using h a) (fun _ => false)
  cases hg : g (fun _ => false) <;> simp [hg, sign] at he

/-- XOR of all squarefree degree-D products. -/
def elementary (D : ℕ) (x : Bits d) : Bool :=
  decide (((Finset.univ.filter fun i => x i).card.choose D) % 2 = 1)

def degree (k : ℕ) := k / 2 + 1
def coreSize (k : ℕ) := k + degree k - 1
def parity (x : Bits k) := dot (fun _ => true) x

def family (k : ℕ) (a : Bits (coreSize k)) : PredBits k (coreSize k) :=
  labelled parity (shifted (elementary (degree k)) a)

lemma parameters (k : ℕ) :
    coreSize k - degree k + 1 = k ∨ k = 0 := by
  unfold coreSize degree
  omega

lemma locality (k : ℕ) : k + coreSize k = 5*k/2 ∧ k < 2*degree k := by
  unfold coreSize degree
  omega

theorem family_necessary (hk : 3 ≤ k) (a : Bits (coreSize k))
    (ha : avg (fun x => sign (shifted (elementary (degree k)) a x)) ≠ 0)
    {b : ℕ} (hb : 1 ≤ b) {M : ℕ → ℕ} (h : Fools (family k a) b M) : Below k M := by
  apply necessary _ parity (by omega) _ hb h
  rw [family, label_coefficient]
  exact ha

theorem all_exponents (hk : 3 ≤ k) :
    ∃ a : Bits (coreSize k), ∀ (b : ℕ), 1 ≤ b → ∀ M, Fools (family k a) b M → Below k M := by
  obtain ⟨a,ha⟩ := exists_shift (d := coreSize k) (elementary (degree k))
  exact ⟨a, fun _ hb _ h => family_necessary hk a ha hb h⟩

lemma flip_parity (i : Fin k) (x : Bits k) :
    parity (shift (unitBit i) x) = !(parity x) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have ht : Fin.tail (shift (unitBit (0 : Fin (k+1))) x) = Fin.tail x := by
        funext j
        simp [Fin.tail, shift, unitBit]
      simp only [parity, dot, ht]
      simp [shift, unitBit]
    | succ i =>
      have ht : Fin.tail (shift (unitBit i.succ) x) = shift (unitBit i) (Fin.tail x) := by
        funext j
        simp [Fin.tail, shift, unitBit]
      change (shift (unitBit i.succ) x 0 ^^ parity (Fin.tail (shift (unitBit i.succ) x))) =
        !(x 0 ^^ parity (Fin.tail x))
      rw [ht, ih]
      simp [shift, unitBit, Ne.symm (Fin.succ_ne_zero i)]

/-- Every character missing even one parity slot has zero coefficient. -/
theorem missing_slot (g : Bits d → Bool) (i : Fin k) (q : PredBits k d)
    (hq : ∀ x z, q (Sum.elim (shift (unitBit i) x) z) = q (Sum.elim x z)) :
    avg (fun y => sign (q y) * sign (labelled parity g y)) = 0 := by
  rw [← changeVar (Equiv.sumArrowEquivProdArrow (Fin k) (Fin d) Bool).symm, prodAvg,
    exchange]
  change avg (fun z : Bits d => avg (fun x : Bits k =>
    sign (q (Sum.elim x z)) * sign (parity x ^^ g z))) = 0
  have he (z : Bits d) : avg (fun x : Bits k =>
      sign (q (Sum.elim x z)) * sign (parity x ^^ g z)) = 0 := by
    have h := balanced (fun x => q (Sum.elim x z) ^^ (parity x ^^ g z))
      (unitBit i) (fun x => by simp [hq, flip_parity])
    simpa only [sign_xor] using h
  simp only [he, constAvg]

/-- A clean pair shares the k parity inputs and has two independent cores. -/
theorem clean_pair (q : Bits k → Bool) (g : Bits d → Bool) :
    avg (fun p : Bits k × Bits d × Bits d =>
      sign ((q p.1 ^^ g p.2.1) ^^ (q p.1 ^^ g p.2.2))) =
    avg (fun x => sign (g x)) ^ 2 := by
  have he (x : Bits k) (z t : Bits d) :
      sign ((q x ^^ g z) ^^ (q x ^^ g t)) = sign (g z) * sign (g t) := by
    simp only [sign_xor]
    rw [mul_mul_mul_comm, ← sq, sign_sq, one_mul]
  rw [prodAvg]
  simp only [prodAvg, he, scale]
  rw [constAvg]
  unfold avg
  rw [← Finset.sum_mul]
  ring

theorem tsa_pair :
    |avg (fun p : Bits 3 × Bits 2 × Bits 2 =>
      sign ((tri p.1 ^^ andTwo p.2.1) ^^ (tri p.1 ^^ andTwo p.2.2)))| / 2 = 1/8 := by
  rw [clean_pair, and_bias]
  norm_num

/-- Leading term of E, with W the level-k absolute Walsh mass. -/
def leading (k m n : ℕ) (W : ℝ) :=
  (m.choose 2 : ℝ) * k.factorial / (2 * (n:ℝ)^k) * W^2

lemma tsa_leading (n : ℕ) (hn : 0 < n) :
    leading 3 (2*n) n (1/2) = 3/(2*(n:ℝ)) - 3/(4*(n:ℝ)^2) := by
  have he : (2*n).choose 2 * 2 = 2*n*(2*n-1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (2*n) 2
    norm_num [Nat.descFactorial_succ, Nat.factorial] at h
    nlinarith
  have hc := (Nat.cast_inj (R := ℝ)).mpr he
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc
  push_cast at hc
  unfold leading
  rw [show Nat.factorial 3 = 6 by decide]
  push_cast
  field_simp
  nlinarith

end BooleanQuadratic
