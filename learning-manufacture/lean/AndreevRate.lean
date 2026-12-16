module

public import AndreevPadding

/-! # The finite fixed-rate conclusion, Theorem 2

Write the rational rate as a/b. Taking the orbit size D at least b
allows the same D to serve as the odd substitution exponent. The original
prime threshold already dominates b times the unpadded dimension.
-/

@[expose] public section
namespace Andreev

variable {a b v n D p : ℕ}

theorem floor_room (ha : 0 < a) (hab : a < b) (hD : b ≤ D) (p : ℕ) :
    a * p / b + (p - 1) / D ≤ p := by
  have hb : 0 < b := by omega
  have le : (p - 1) / D ≤ p / b := Nat.div_le_div (Nat.sub_le _ _) hD hb.ne'
  apply le_trans _ (Nat.mul_div_cancel_left p hb).le
  apply (Nat.le_div_iff_mul_le hb).mpr
  rw [add_mul, mul_comm _ b, mul_comm ((p - 1) / D) b]
  calc
    _ ≤ a * p + p := Nat.add_le_add (Nat.mul_div_le _ _)
      ((Nat.mul_le_mul_left b le).trans (Nat.mul_div_le _ _))
    _ = (a + 1) * p := by rw [add_mul, one_mul]
    _ ≤ _ := Nat.mul_le_mul_right p hab

theorem floor_large (hv : 1 ≤ v) (ha : 0 < a) (hab : a < b) (hd : b ≤ D)
    (size : modulus v D < p) : dim v D ≤ a * p / b := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
  have h : D ≤ v * D ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (Nat.le_mul_of_pos_left _ hv)
  calc
    _ ≤ dim v D * D := Nat.mul_le_mul_left _ hd
    _ ≤ 6528 * v * D ^ 2 := by unfold dim; nlinarith
    _ ≤ modulus v D := Nat.le_self_pow (by decide : 2 ≠ 0) _
    _ ≤ p := size.le
    _ ≤ a * p := Nat.le_mul_of_pos_left _ ha

theorem rate_parameters (primes : PrimeSupply) (circuit : Circuit n v) (b : ℕ) :
    ∃ D p : ℕ, p.Prime ∧ b ≤ D ∧
      Parameters (v+1) circuit.formula.length D (dim (v+1) D) p ∧
      (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + b + 1) ^ 3) ^ 2) ^ L) := by
  obtain ⟨d, hpow, hd, hm, hu⟩ := orbit_length (max circuit.formula.length b)
  have he := circuit.length
  have hd' : d ≤ 9 * (v + b + 1) := by omega
  have hr := room (v := v + 1) (by omega) hd
  have hM : 1 < modulus (v + 1) d := by
    have ht : 1 ≤ dim (v + 1) d := Nat.succ_pos _
    exact lt_of_le_of_lt (by nlinarith) hr
  obtain ⟨q, hq, hdiv, least⟩ := primes.least _ hM
  have hbig : modulus (v + 1) d < q := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdiv
    omega
  refine ⟨d, q, hq, by omega, ⟨by omega, hpow, hd, by omega, dvd_trans (modulus_dvd _ _) hdiv,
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

/-- Finite witness and matrix-size statements for every positive proper
rational rate, with the same external inputs as in the equal-list case. -/
theorem fixed_rate (ha : 0 < a) (hab : a < b) (primes : PrimeSupply)
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (build : ∀ {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [Fact p.Prime],
      Parameters (w+1) G.length d k p → Nonempty (Realization G d (ZMod p)))
    (circuit : Circuit n v) :
    ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Rows (ZMod p),
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + b + 1) ^ 3) ^ 2) ^ L) ∧
        1 ≤ a * p / b ∧ a * p / b ≤ p ∧
        (Nonempty (Witness (a * p / b) Y) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness (a * p / b) Y) = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness (a * p / b) Y) := by
  obtain ⟨d, p, hp, hd, params, size⟩ := rate_parameters primes circuit b
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨o⟩ := build circuit.formula params
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro he
    have he' : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp he')
    have := params.mod_twelve hp
    have := hp.one_lt
    omega
  have odd : Odd d := by
    obtain ⟨h, e⟩ := params.power
    rw [e]
    exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  have lo := floor_large params.positive ha hab hd params.large
  have hi := floor_room ha hab hd p
  obtain ⟨Y, ⟨e⟩⟩ := o.larger_dimension h₂ (bound p (params.mod_twelve hp)) (by rw [ZMod.card]; exact params)
    odd (dvd_refl d) lo (by rw [ZMod.card]; exact hi)
  let w := circuit.solutionEquiv.trans e
  exact ⟨p, hp, Y, size, params.valid.1.trans lo, (Nat.le_add_right _ _).trans hi,
    w.symm.nonempty_congr.trans nonempty_subtype, Nat.card_congr w.symm, ⟨w⟩⟩

end Andreev
