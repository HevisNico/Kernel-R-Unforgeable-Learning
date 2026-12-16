module

public import AndreevScan
public import AndreevPairs
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The finite reduction in Theorem 1 from the proposition of Section 3

Existence of primes in residue one suffices for the finite construction.
The quantitative bound enters only the upper estimate on field size.
The construction of rows for triples is a separate premise here.
Neither a polynomial bound on the output size nor an equivalence of witness
types by itself asserts a running-time bound.
-/

@[expose] public section
namespace Andreev

variable {n v m D t p : ℕ}

def dim (v D : ℕ) := 14 * v * D + 1
/-- The factor 6528 is 48 times the loss 136 in the character estimate.
This changes only the constant in the polynomial bound for the field. -/
def modulus (v D : ℕ) := (6528 * v * D ^ 2) ^ 2

/-- The parameter v counts the reference wire as well. -/
structure Parameters (v m D t p : ℕ) : Prop where
  positive : 1 ≤ v
  power : ∃ h : ℕ, D = 3 ^ h
  three : 3 ≤ D
  enough : m ≤ D
  divides : 4 * D ∣ p - 1
  large : modulus v D < p
  lower : dim v D ≤ t
  upper : (8 * (136 * t)) ^ 2 < p

theorem Parameters.mod_twelve (h : Parameters v m D t p) (hp : p.Prime) : p % 12 = 1 := by
  obtain ⟨k, hk⟩ := h.power
  have hd : 3 ∣ D := by
    have hk0 : k ≠ 0 := by
      intro e
      have := h.three
      simp [hk, e] at this
    rw [hk]
    exact dvd_pow_self 3 hk0
  have hd' : 12 ∣ p - 1 := dvd_trans (Nat.mul_dvd_mul (dvd_refl 4) hd) h.divides
  exact ((Nat.modEq_iff_dvd' (Nat.le_of_lt hp.one_lt)).mpr hd').symm

theorem Parameters.valid (h : Parameters v m D t p) : 1 ≤ t ∧ t ≤ p := by
  have h₁ := h.lower
  unfold dim at h₁
  have h₂ := (Nat.le_self_pow (by decide : 2 ≠ 0) (8 * (136 * t))).trans h.upper.le
  omega

theorem orbit_length (m : ℕ) :
    ∃ D : ℕ, (∃ h : ℕ, D = 3 ^ h) ∧ 3 ≤ D ∧ m ≤ D ∧ D ≤ 3 * max 3 m := by
  let k := Nat.clog 3 (max 3 m)
  have hlo : max 3 m ≤ 3 ^ k := Nat.le_pow_clog (by decide) _
  have hx : 1 < max 3 m := by omega
  have hk : 0 < k := Nat.clog_pos (by decide) hx
  have hhi : 3 ^ k.pred < max 3 m := Nat.pow_pred_clog_lt_self (by decide) hx
  refine ⟨3 ^ k, ⟨k, rfl⟩, by omega, by omega, ?_⟩
  calc
    _ = 3 * 3 ^ k.pred := by rw [← pow_succ', show k.pred + 1 = k from Nat.succ_pred_eq_of_pos hk]
    _ ≤ _ := Nat.mul_le_mul_left _ hhi.le

theorem room (hv : 1 ≤ v) (hd : 3 ≤ D) : (8 * (136 * dim v D)) ^ 2 < modulus v D := by
  have hmul := Nat.mul_le_mul hv hd
  have he : 8 * (136 * dim v D) < 6528 * v * D ^ 2 := by
    unfold dim
    nlinarith [Nat.mul_le_mul_left (v * D) hd]
  exact Nat.pow_lt_pow_left he (by decide)

theorem modulus_dvd (v D : ℕ) : 4 * D ∣ modulus v D := by
  apply dvd_trans _ (dvd_pow_self _ (by decide : 2 ≠ 0))
  exact ⟨1632 * v * D, by ring⟩

/-- The precise number-theoretic input used to control the matrix size. -/
def PrimeBound (c L : ℕ) : Prop :=
  ∀ M : ℕ, 1 < M → ∃ p : ℕ, p.Prime ∧ M ∣ p - 1 ∧ p ≤ c * M ^ L

theorem PrimeBound.scan {c L : ℕ} (h : PrimeBound c L) (M : ℕ) (hm : 1 < M) :
    ∃ p k, Scan.prime M (c * M ^ L) = (some p, k) ∧ k ≤ c * M ^ L + 1 ∧
      p.Prime ∧ M ∣ p - 1 ∧ p ≤ c * M ^ L ∧ ∀ q : ℕ, q.Prime → M ∣ q - 1 → p ≤ q :=
  Scan.prime_spec (h M hm)

/-- Qualitative existence, supplied by the cyclotomic argument. -/
def PrimeSupply : Prop :=
  ∀ M : ℕ, 1 < M → ∃ p : ℕ, p.Prime ∧ M ∣ p - 1

/-- Select the prime independently of any constants in the quantitative
bound. Every bound on the least prime then applies to this same choice. -/
theorem PrimeSupply.least (primes : PrimeSupply) (M : ℕ) (hm : 1 < M) :
    ∃ p : ℕ, p.Prime ∧ M ∣ p - 1 ∧ ∀ c L, PrimeBound c L → p ≤ c * M ^ L := by
  obtain ⟨r, hr, dr⟩ := primes M hm
  obtain ⟨p, _, _, _, hp, dp, _, least⟩ := Scan.prime_spec (M := M) (B := r) ⟨r, hr, dr, le_rfl⟩
  refine ⟨p, hp, dp, ?_⟩
  intro c L estimate
  obtain ⟨q, _, _, _, hq, dq, size, _⟩ := estimate.scan M hm
  exact (least q hq dq).trans size

def Uniform (p : ℕ) (Y : Rows (ZMod p)) : Prop :=
  ∀ x, (Y x).card = (p + 3) / 4

/-- Finite witness part of the reduction-of-triples proposition. -/
def TripleReduction : Prop :=
  ∀ {v : ℕ} (F : List (Triple v)) {D t p : ℕ} [Fact p.Prime],
    Parameters (v + 1) F.length D t p →
      ∃ Y : Rows (ZMod p), Uniform p Y ∧ Nonempty (Solutions F ≃ Witness t Y)

/-- A common choice for arbitrary clause lists, including input pins.
The extra lower bound b on the orbit length is used for fixed rates. -/
theorem parameters_for (primes : PrimeSupply) (he : m ≤ 3*v + 1) (b : ℕ) :
    ∃ D p : ℕ, p.Prime ∧ b ≤ D ∧ D ≤ 9 * (v + b + 1) ∧
      Parameters (v+1) m D (dim (v+1) D) p ∧
      (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + b + 1) ^ 3) ^ 2) ^ L) := by
  obtain ⟨d, hpow, hd, hm, hu⟩ := orbit_length (max m b)
  have hd' : d ≤ 9 * (v + b + 1) := by omega
  have hr := room (v := v + 1) (by omega) hd
  have hM : 1 < modulus (v + 1) d := by
    have ht : 1 ≤ dim (v + 1) d := Nat.succ_pos _
    exact lt_of_le_of_lt (by nlinarith) hr
  obtain ⟨q, hq, hdiv, least⟩ := primes.least _ hM
  have hbig : modulus (v + 1) d < q := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdiv
    omega
  refine ⟨d, q, hq, by omega, hd', ⟨by omega, hpow, hd, by omega, dvd_trans (modulus_dvd _ _) hdiv,
    hbig, le_rfl, hr.trans hbig⟩, ?_⟩
  intro c L estimate
  apply (least c L estimate).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 6528 * (v + b + 1) * (9 * (v + b + 1)) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hd' _)
    _ = _ := by ring

theorem equal_parameters (primes : PrimeSupply) (he : m ≤ 3*v + 1) :
    ∃ D t p : ℕ, p.Prime ∧ Parameters (v + 1) m D t p ∧
      t ≤ 127 * (v + 1) ^ 2 ∧
      (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) := by
  obtain ⟨d, p, hp, _, hd, params, size⟩ := parameters_for primes he 0
  simp only [Nat.add_zero] at hd size
  refine ⟨d, dim (v+1) d, p, hp, params, ?_, size⟩
  unfold dim
  nlinarith [Nat.mul_le_mul_left (v + 1) hd]

theorem choose_parameters (primes : PrimeSupply) (circuit : Circuit n v) :
    ∃ D t p : ℕ, p.Prime ∧ Parameters (v + 1) circuit.formula.length D t p ∧
      t ≤ 127 * (v + 1) ^ 2 ∧
      (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) := by
  exact equal_parameters primes (by have := circuit.length; omega)

/-- The decision, counting and size conclusions of Theorem 1 from the
two stated inputs. The count is of polynomials, with no factor of two. -/
theorem equal_lists_of_triples (primes : PrimeSupply)
    (reduce : TripleReduction) (circuit : Circuit n v) :
    ∃ (p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Rows (ZMod p), p % 12 = 1 ∧ Uniform p Y ∧ 1 ≤ t ∧ t ≤ p ∧
        (8 * t) ^ 2 < p ∧ t ≤ 127 * (v + 1) ^ 2 ∧
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) ∧
        (Nonempty (Witness t Y) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness t Y) = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness t Y) := by
  obtain ⟨d, t, p, hp, params, ht, hsize⟩ := choose_parameters primes circuit
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := reduce circuit.formula params
  let w := circuit.solutionEquiv.trans e
  exact ⟨p, t, hp, Y, params.mod_twelve hp, hY, params.valid.1, params.valid.2,
    lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) params.upper, ht, hsize,
    w.symm.nonempty_congr.trans nonempty_subtype, Nat.card_congr w.symm, ⟨w⟩⟩

end Andreev
