import LeakReduceBase

/-! # A message for one random bit: the hybrid identity (consensus.tex, §16)

Let `C : (Fin m → Bool) → Bool` be a circuit on `m` bits and let `h j : Ω → Bool` be the bit
that replaces the input `j`, read from a codeword at a common seed `ω ∈ Ω` (in the paper
`ω = (z, b')` and `h j ω = ⟨b', P_{Y_j}(z)⟩`). The `i`-th hybrid feeds `h 0 ω, …, h (i-1) ω`
followed by fair bits `r i, …, r (m-1)`: all replaced bits use the *same* seed `ω`.

Main results
* `hybrid_step`: replacing the fair bit `j` by `h j` changes the mean by exactly
  `½ 𝔼_r ρ_r`, where `ρ_r = 𝔼_ω w_r(ω) (-1)^{h j ω}` and
  `w_r(ω) = C(a₀(ω), 0, r) − C(a₀(ω), 1, r)` (`wdiff`, `rho`). This is the paper's identity
  `½ 𝔼_v ρ_v(Y)`; `rho` only reads the suffix of `r` after `j`.
* `dangerous_suffixes`: if the change is at least `η` (a *dangerous* message), then
  `|ρ_r| ≥ η` for at least an `η` fraction of `r`.
* `hybMean_zero`, `hybMean_full`: the first hybrid is the acceptance probability, the last one is
  the average of `C` over the `|Ω|` seeds.
* `hybrid_total`: if no step is dangerous, the total change is at most `m η`.
* `separation`, `exists_accept`: with `η = 1/(32 s)` and `m ≤ s`, enumerating the seeds
  separates acceptance `≥ 2/3` from `≤ 1/3`, and density `≥ 1/2` leaves an accepting seed.
-/

namespace Leak.Reduce
open Finset
open scoped BigOperators

noncomputable section

/-- The value `0` or `1` of a bit. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

/-- The sign `(-1)^b` of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

theorem bv_nonneg (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]

theorem bv_le_one (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

/-- Expectation of a function of one fair bit. -/
theorem expect_bool (F : Bool → ℝ) : 𝔼 b, F b = (F false + F true) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  push_cast; ring

/-- Resampling one fair bit. -/
theorem expect_flip {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (G : (ι → Bool) → ℝ) :
    𝔼 r, (G (Function.update r j false) + G (Function.update r j true)) / 2 = 𝔼 r, G r := by
  rw [← expect_update j G]
  simp_rw [expect_bool]

variable {m : ℕ} {Ω : Type*}

/-- The `i`-th hybrid input: code bits before position `i`, fair bits from position `i` on. -/
def hyb (h : Fin m → Ω → Bool) (i : ℕ) (ω : Ω) (r : Fin m → Bool) : Fin m → Bool :=
  fun j => if (j : ℕ) < i then h j ω else r j

/-- Mean of the circuit on the `i`-th hybrid. -/
def hybMean [Fintype Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (i : ℕ) : ℝ :=
  𝔼 ω, 𝔼 r, bv (C (hyb h i ω r))

/-- The paper's `w_v(z,b') = C(a₀(z,b'),0,v) − C(a₀(z,b'),1,v)` at step `j`. -/
def wdiff (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m) (ω : Ω)
    (r : Fin m → Bool) : ℝ :=
  bv (C (Function.update (hyb h j ω r) j false)) - bv (C (Function.update (hyb h j ω r) j true))

/-- The paper's `ρ_v(Y) = 𝔼_{z,b'} w_v(z,b') H_Y(z,b')` with `H_Y = (-1)^{h_Y}`. -/
def rho [Fintype Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m) (r : Fin m → Bool) : ℝ :=
  𝔼 ω, wdiff C h j ω r * sg (h j ω)

theorem hyb_succ (h : Fin m → Ω → Bool) (j : Fin m) (ω : Ω) (r : Fin m → Bool) :
    hyb h ((j : ℕ) + 1) ω r = Function.update (hyb h j ω r) j (h j ω) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hyb]
  · have hv : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    have : ((i : ℕ) < j + 1 ↔ (i : ℕ) < j) := by omega
    simp [hyb, Function.update, hij, this]

theorem update_hyb (h : Fin m → Ω → Bool) (j : Fin m) (ω : Ω) (r : Fin m → Bool) (b : Bool) :
    Function.update (hyb h j ω r) j b = hyb h j ω (Function.update r j b) := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hyb]
  · simp [hyb, Function.update, hij]

/-- The suffix property: `wdiff` (hence `rho`) does not read the coordinates of `r` before `j`,
nor the coordinate `j` itself. -/
theorem wdiff_suffix (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m) (ω : Ω)
    (r r' : Fin m → Bool) (hr : ∀ i : Fin m, (j : ℕ) < i → r i = r' i) :
    wdiff C h j ω r = wdiff C h j ω r' := by
  have : ∀ b, Function.update (hyb h j ω r) j b = Function.update (hyb h j ω r') j b := by
    intro b; funext i
    by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      simp only [hyb]
      split_ifs with hi
      · rfl
      · exact hr i (by have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e); omega)
  simp only [wdiff, this]

theorem bv_update_eq (C : (Fin m → Bool) → Bool) (x : Fin m → Bool) (j : Fin m) (b : Bool) :
    bv (C (Function.update x j b)) =
      (bv (C (Function.update x j false)) + bv (C (Function.update x j true))) / 2 +
        (1 / 2) * (sg b * (bv (C (Function.update x j false)) -
          bv (C (Function.update x j true)))) := by
  cases b <;> simp [sg] <;> ring

/-- **The hybrid identity.** Replacing the fair bit `j` by the code bit `h j` changes the mean by
`½ 𝔼_r ρ_r`. -/
theorem hybrid_step [Fintype Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m) :
    hybMean C h ((j : ℕ) + 1) - hybMean C h j = (1 / 2) * 𝔼 r, rho C h j r := by
  unfold hybMean rho
  simp_rw [hyb_succ, bv_update_eq C _ j (h _ _)]
  simp_rw [Finset.expect_add_distrib]
  have hav : ∀ ω : Ω, (𝔼 r, (bv (C (Function.update (hyb h j ω r) j false)) +
      bv (C (Function.update (hyb h j ω r) j true))) / 2) = 𝔼 r, bv (C (hyb h j ω r)) := by
    intro ω
    simp_rw [update_hyb]
    exact expect_flip j (fun r => bv (C (hyb h j ω r)))
  simp_rw [hav]
  have hc : (𝔼 ω, 𝔼 r, (1 / 2 : ℝ) * (sg (h j ω) *
      (bv (C (Function.update (hyb h j ω r) j false)) -
        bv (C (Function.update (hyb h j ω r) j true))))) =
      (1 / 2) * 𝔼 r, 𝔼 ω, wdiff C h j ω r * sg (h j ω) := by
    rw [Finset.mul_expect, Finset.expect_comm]
    refine Finset.expect_congr rfl fun r _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun ω _ => ?_
    simp only [wdiff]; ring
  rw [hc]
  ring

theorem abs_wdiff_le (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m) (ω : Ω)
    (r : Fin m → Bool) : |wdiff C h j ω r| ≤ 1 := by
  unfold wdiff
  rw [abs_le]
  constructor <;> linarith [bv_nonneg (C (Function.update (hyb h j ω r) j false)),
    bv_le_one (C (Function.update (hyb h j ω r) j false)),
    bv_nonneg (C (Function.update (hyb h j ω r) j true)),
    bv_le_one (C (Function.update (hyb h j ω r) j true))]

theorem abs_rho_le [Fintype Ω] [Nonempty Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) (j : Fin m)
    (r : Fin m → Bool) : |rho C h j r| ≤ 1 := by
  unfold rho
  refine (Finset.abs_expect_le _ _).trans ?_
  calc (𝔼 ω, |wdiff C h j ω r * sg (h j ω)|) ≤ 𝔼 _ω : Ω, (1 : ℝ) :=
        Finset.expect_le_expect fun ω _ => by
          rw [abs_mul, abs_sg, mul_one]; exact abs_wdiff_le C h j ω r
    _ = 1 := Fintype.expect_const 1

/-- **Dangerous messages have many good suffixes.** If replacing bit `j` changes the mean by at
least `η`, then `|ρ_r| ≥ η` for at least an `η` fraction of `r`. -/
theorem dangerous_suffixes [Fintype Ω] [Nonempty Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool)
    (j : Fin m) {η : ℝ} (hd : η ≤ |hybMean C h ((j : ℕ) + 1) - hybMean C h j|) :
    η ≤ pr (fun r => η ≤ |rho C h j r|) := by
  refine pr_abs_ge _ (abs_rho_le C h j) ?_
  rw [hybrid_step, abs_mul] at hd
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hd
  linarith

/-- The first hybrid is the acceptance probability of `C`. -/
theorem hybMean_zero [Fintype Ω] [Nonempty Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) :
    hybMean C h 0 = 𝔼 r, bv (C r) := by
  unfold hybMean
  have : ∀ ω r, hyb h 0 ω r = r := fun ω r => by funext i; simp [hyb]
  simp_rw [this]
  exact Fintype.expect_const _

/-- The last hybrid is the average of `C` over the seeds, all `m` bits read at the same seed. -/
theorem hybMean_full [Fintype Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) :
    hybMean C h m = 𝔼 ω, bv (C (fun j => h j ω)) := by
  unfold hybMean
  have : ∀ ω r, hyb h m ω r = fun j => h j ω := fun ω r => by funext i; simp [hyb, i.isLt]
  simp_rw [this]
  refine Finset.expect_congr rfl fun ω _ => Fintype.expect_const _

/-- **Total error.** If no step changes the mean by `η` or more, the total change is at most
`m η`. -/
theorem hybrid_total [Fintype Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) {η : ℝ}
    (hη : ∀ j : Fin m, |hybMean C h ((j : ℕ) + 1) - hybMean C h j| < η) :
    |hybMean C h m - hybMean C h 0| ≤ m * η := by
  have htel : hybMean C h m - hybMean C h 0 =
      ∑ i ∈ range m, (hybMean C h (i + 1) - hybMean C h i) :=
    (Finset.sum_range_sub (fun i => hybMean C h i) m).symm
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range m, |hybMean C h (i + 1) - hybMean C h i| ≤ ∑ _i ∈ range m, η :=
        Finset.sum_le_sum fun i hi => (hη ⟨i, Finset.mem_range.mp hi⟩).le
    _ = m * η := by simp

/-- **Separation by enumeration** (§16). With `η = 1/(32 s)` and `m ≤ s`, if no step is
dangerous then the average over the seeds is above `1/2` when the acceptance probability is at
least `2/3`, and below `1/2` when it is at most `1/3`. -/
theorem separation [Fintype Ω] [Nonempty Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) {s : ℕ}
    (hs : 1 ≤ s) (hm : m ≤ s)
    (hη : ∀ j : Fin m, |hybMean C h ((j : ℕ) + 1) - hybMean C h j| < 1 / (32 * s)) :
    (2 / 3 ≤ 𝔼 r, bv (C r) → 1 / 2 < 𝔼 ω, bv (C (fun j => h j ω))) ∧
    (𝔼 r, bv (C r) ≤ 1 / 3 → 𝔼 ω, bv (C (fun j => h j ω)) < 1 / 2) := by
  have ht := hybrid_total C h hη
  rw [hybMean_zero, hybMean_full] at ht
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hms : (m : ℝ) * (1 / (32 * s)) ≤ 1 / 32 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℝ) ≤ s := by exact_mod_cast hm
    nlinarith
  have hb := abs_le.mp (ht.trans hms)
  constructor <;> intro hc <;> linarith [hb.1, hb.2]

/-- For one-sided error: a density at least `1/2` leaves an accepting seed. -/
theorem exists_accept [Fintype Ω] [Nonempty Ω] (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool) {s : ℕ}
    (hs : 1 ≤ s) (hm : m ≤ s)
    (hη : ∀ j : Fin m, |hybMean C h ((j : ℕ) + 1) - hybMean C h j| < 1 / (32 * s))
    (hacc : 1 / 2 ≤ 𝔼 r, bv (C r)) : ∃ ω, C (fun j => h j ω) = true := by
  have ht := hybrid_total C h hη
  rw [hybMean_zero, hybMean_full] at ht
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hms : (m : ℝ) * (1 / (32 * s)) ≤ 1 / 32 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℝ) ≤ s := by exact_mod_cast hm
    nlinarith
  have hb := abs_le.mp (ht.trans hms)
  by_contra hno
  simp only [not_exists, Bool.not_eq_true] at hno
  have : (𝔼 ω, bv (C (fun j => h j ω))) = 0 := by
    refine Finset.expect_eq_zero fun ω _ => ?_
    simp [bv, hno ω]
  linarith [hb.1]

end

end Leak.Reduce
