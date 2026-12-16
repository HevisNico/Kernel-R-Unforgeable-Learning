module

public import SixFifthsLattice
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.ModEq

/-! The function `f(ρ)` of ratios.tex and its properties (18): for a residue
`ρ` modulo `2^m`, `f(ρ)` is the probability for a uniform `m`-bit word `x`
that `ν(x) ≤ 1` and `ρ x mod 2^m` agrees with `x` outside the varying
positions `D`. -/
@[expose] public section
namespace SixFifths.Lattice
open Finset

/-- `a` and `b` have the same binary digits outside `D`. -/
def AgreeOff (D : Finset ℕ) (a b : ℕ) : Prop := ∀ i, i ∉ D → a.testBit i = b.testBit i

open Classical in
/-- `f(ρ)` of ratios.tex, for varying positions `D`. -/
noncomputable def fRatio (m : ℕ) (D : Finset ℕ) (ρ : ZMod (2^m)) : ℝ :=
  ((univ.filter fun x : ZMod (2^m) => ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val).card : ℝ)
    / 2^m

/-- If `2^k ∣ d x` with `ν(x) ≤ 1`, then `2^(k-1) ∣ d`. -/
theorem dvd_of_dvd_mul_lowval {k : ℕ} {d x : ℤ} (hx : ¬ (4:ℤ) ∣ x) (h : (2:ℤ)^k ∣ d * x) :
    (2:ℤ)^(k-1) ∣ d := by
  have cop : ∀ j : ℕ, ∀ y : ℤ, Odd y → IsCoprime ((2:ℤ)^j) y := by
    intro j y hy
    rw [Int.isCoprime_iff_nat_coprime]
    simp only [Int.natAbs_pow]
    exact Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hy))
  rcases Int.even_or_odd x with ⟨y, hy⟩ | hodd
  · have hy' : Odd y := by
      rcases Int.even_or_odd y with ⟨z, hz⟩ | h
      · exact absurd ⟨z, by rw [hy, hz]; ring⟩ hx
      · exact h
    rcases k with _ | k
    · simp
    · have h2 : (2:ℤ) * 2^k ∣ 2 * (d * y) := by
        have : d * x = 2 * (d * y) := by rw [hy]; ring
        rw [← this, ← pow_succ']
        exact h
      have h3 := (mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp h2
      exact (cop k y hy').dvd_of_dvd_mul_right h3
  · exact (pow_dvd_pow 2 (Nat.sub_le k 1)).trans ((cop k x hodd).dvd_of_dvd_mul_right h)

theorem fRatio_nonneg (m : ℕ) (D : Finset ℕ) (ρ : ZMod (2^m)) : 0 ≤ fRatio m D ρ := by
  unfold fRatio
  positivity

/-- (18), first part: `f ≤ 1`. -/
theorem fRatio_le_one (m : ℕ) (D : Finset ℕ) (ρ : ZMod (2^m)) : fRatio m D ρ ≤ 1 := by
  classical
  unfold fRatio
  rw [div_le_one (by positivity)]
  have := card_le_univ (univ.filter fun x : ZMod (2^m) =>
    ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val)
  rw [ZMod.card] at this
  exact_mod_cast (by convert this)

open Classical in
/-- At fixed `x` with `ν(x) ≤ 1` at most `2^(|D|+1)` residues `ρ` make
`ρ x` agree with `x` outside `D`: each compatible word has at most two
preimages. -/
theorem card_rho_le (m : ℕ) (D : Finset ℕ) (x : ZMod (2^m)) (hx : ¬ 4 ∣ x.val) :
    (univ.filter fun ρ : ZMod (2^m) => AgreeOff D (ρ * x).val x.val).card ≤ 2^(D.card + 1) := by
  classical
  let φ : ZMod (2^m) → Finset ℕ × Bool := fun ρ =>
    (D.filter fun i => (ρ * x).val.testBit i, decide (2^(m-1) ≤ ρ.val))
  have hmaps : Set.MapsTo φ (univ.filter fun ρ : ZMod (2^m) => AgreeOff D (ρ * x).val x.val)
      ((D.powerset ×ˢ univ : Finset (Finset ℕ × Bool))) := by
    intro ρ _
    simp only [Finset.mem_coe, mem_product, mem_powerset, mem_univ, and_true, φ]
    exact filter_subset _ _
  have hinj : Set.InjOn φ (univ.filter fun ρ : ZMod (2^m) => AgreeOff D (ρ * x).val x.val) := by
    intro ρ hρ ρ' hρ' he
    rw [Finset.mem_coe, mem_filter] at hρ hρ'
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨hD, htop⟩ := he
    have hval : (ρ * x).val = (ρ' * x).val := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i ∈ D
      · have := congrArg (fun s => i ∈ s) hD
        simp only [mem_filter, hi, true_and, eq_iff_iff] at this
        exact Bool.eq_iff_iff.mpr (by simpa using this)
      · rw [hρ.2 i hi, hρ'.2 i hi]
    have hmul : ρ * x = ρ' * x := ZMod.val_injective _ hval
    -- 2^m ∣ (ρ - ρ') x, hence 2^(m-1) ∣ ρ - ρ'
    have hdvd : (2:ℤ)^m ∣ ((ρ.val : ℤ) - ρ'.val) * x.val := by
      have hmod : ρ'.val * x.val ≡ ρ.val * x.val [MOD 2^m] := by
        unfold Nat.ModEq
        rw [← ZMod.val_mul, ← ZMod.val_mul, hval]
      have := (Nat.modEq_iff_dvd).mp hmod
      push_cast at this
      rw [sub_mul]
      exact this
    have hx' : ¬ (4:ℤ) ∣ (x.val : ℤ) := by
      intro h4
      exact hx (by exact_mod_cast h4)
    obtain ⟨q, hq⟩ := dvd_of_dvd_mul_lowval hx' hdvd
    have hlt : ρ.val < 2^m := ZMod.val_lt ρ
    have hlt' : ρ'.val < 2^m := ZMod.val_lt ρ'
    apply ZMod.val_injective
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [pow_zero] at hlt hlt'
      omega
    have htop' : 2^(m-1) ≤ ρ.val ↔ 2^(m-1) ≤ ρ'.val := by
      simpa only [decide_eq_decide] using htop
    have hm2 : (2:ℕ)^m = 2 * 2^(m-1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hlt2 : ρ.val < 2 * 2^(m-1) := lt_of_lt_of_eq hlt hm2
    have hlt2' : ρ'.val < 2 * 2^(m-1) := lt_of_lt_of_eq hlt' hm2
    clear hlt hlt'
    have hP : (0:ℕ) < 2^(m-1) := by positivity
    set P : ℕ := 2^(m-1) with hPdef
    have hq' : (ρ.val : ℤ) - ρ'.val = (P : ℤ) * q := by rw [hq, hPdef]; push_cast; ring
    have hb : (ρ.val : ℤ) - ρ'.val < P ∧ (ρ'.val : ℤ) - ρ.val < P := by
      by_cases ht : P ≤ ρ.val
      · have ht' := htop'.mp ht
        constructor <;> omega
      · have ht' : ¬ P ≤ ρ'.val := fun h => ht (htop'.mpr h)
        constructor <;> omega
    rw [hq'] at hb
    have hPz : (0:ℤ) < P := by exact_mod_cast hP
    obtain ⟨b1, b2⟩ := hb
    have c1 : q < 1 := by nlinarith
    have c2 : -q < 1 := by nlinarith
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero, sub_eq_zero] at hq'
    exact_mod_cast hq'
  have hcard := card_le_card_of_injOn φ hmaps hinj
  rw [card_product, card_powerset, card_univ, Fintype.card_bool, ← pow_succ] at hcard
  exact hcard

/-- (18), second part: `∑_ρ f(ρ) ≤ 2^(|D|+1)`. -/
theorem sum_fRatio_le (m : ℕ) (D : Finset ℕ) :
    ∑ ρ, fRatio m D ρ ≤ 2^(D.card + 1) := by
  classical
  unfold fRatio
  rw [← sum_div, div_le_iff₀ (by positivity)]
  have hswap : ∑ ρ : ZMod (2^m), ((univ.filter fun x : ZMod (2^m) =>
        ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val).card : ℝ) =
      ∑ x : ZMod (2^m), ((univ.filter fun ρ : ZMod (2^m) =>
        ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    exact sum_comm
  rw [hswap]
  calc ∑ x : ZMod (2^m), ((univ.filter fun ρ : ZMod (2^m) =>
        ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val).card : ℝ)
      ≤ ∑ _x : ZMod (2^m), (2:ℝ)^(D.card + 1) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : 4 ∣ x.val
        · simp [hx]
        · have := card_rho_le m D x hx
          simp only [hx, not_false_eq_true, true_and]
          exact_mod_cast this
    _ = 2^(D.card + 1) * 2^m := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
        push_cast
        ring

/-- (18), third part: if every varying position is at least `u ≤ m`, then
`f(ρ) > 0` forces `ρ ≡ 1 (mod 2^(u-1))` (with truncated subtraction, i.e.
modulo `2^((u-1)_+)`). -/
theorem fRatio_supp {m u : ℕ} (hu : u ≤ m) {D : Finset ℕ} (hD : ∀ i ∈ D, u ≤ i)
    {ρ : ZMod (2^m)} (hf : 0 < fRatio m D ρ) : (2:ℤ)^(u-1) ∣ (ρ.val : ℤ) - 1 := by
  classical
  unfold fRatio at hf
  have hne : (univ.filter fun x : ZMod (2^m) =>
      ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, card_empty, Nat.cast_zero, zero_div] at hf
    exact lt_irrefl _ hf
  obtain ⟨x, hx⟩ := hne
  obtain ⟨-, hx4, hag⟩ := mem_filter.mp hx
  have hmod : (ρ.val * x.val) % 2^u = x.val % 2^u := by
    have : (ρ * x).val % 2^u = x.val % 2^u := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < u
      · have : i ∉ D := fun h => absurd (hD i h) (by omega)
        rw [hag i this]
      · simp [hi]
    rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)] at this
    exact this
  have hdvd : (2:ℤ)^u ∣ ((ρ.val : ℤ) - 1) * x.val := by
    have := (Nat.modEq_iff_dvd).mp hmod
    push_cast at this
    have e : ((ρ.val : ℤ) - 1) * x.val = -((x.val : ℤ) - ρ.val * x.val) := by ring
    rw [e]
    exact (dvd_neg).mpr this
  have hx' : ¬ (4:ℤ) ∣ (x.val : ℤ) := by
    intro h4
    exact hx4 (by exact_mod_cast h4)
  exact dvd_of_dvd_mul_lowval hx' hdvd

end SixFifths.Lattice
