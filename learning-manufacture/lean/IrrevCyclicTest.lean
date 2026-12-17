import IrrevCyclicKernel
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

/-!
# One full transition can suffice

Paragraph "One full transition can suffice" of `arrow.tex`, equation (11) and the order test.
The noise law `q` on `𝔽₂^m` is the law of a uniform word of a code (in the paper a linear
subspace `W` of dimension at most `m/4`) followed by independent flips of probability `1/32`.

* `ent_codeNoise_le`, `ent_codeNoise_subspace_le`: `H(q) ≤ m/4 + m H₂(1/32) ≤ 0.46 m`, (11);
* `flip_tail_chernoff`, `flip_tail_32`: a Chernoff bound for the binomial number of flips, giving
  the forward failure bound `exp(-2m/32²)` claimed from Hoeffding;
* `card_ball_le`: the Hamming-ball bound `|B(m, δm)| ≤ 2^{m H₂(δ)}` for `δ ≤ 1/2`, by the
  binomial theorem at probability `δ`;
* `probOf_fail_forward`, `probOf_pass_reverse`: the test "`Y₂ + X₁` is within Hamming distance
  `m/16` of `W`" fails forward with probability `≤ exp(-2m/32²)` and passes in reverse with
  probability `≤ 2^{-m} 2^{m/4} 2^{m H₂(1/16)} < 2^{-0.4 m}`;
* `one_full_transition`: with equal priors the order of two consecutive full frames is decided
  with error `≤ 2^{-m/512}`, while `KL(J ‖ J^rev) ≥ 1.62 m` (so `σ ≥ 0.54` per site with `3m`
  sites) and `H(Y ∣ X) ≤ 0.46 · 3m` (so `h ≤ 1 - 0.54`).
-/

namespace Irrev
namespace Cyclic

open Finset Real

/-! ### Bernoulli flips -/

/-- Bernoulli law on `𝔽₂` with `Pr[1] = p`. -/
noncomputable def bern (p : ℝ) : ZMod 2 → ℝ := fun a => if a = 0 then 1 - p else p

/-- Independent flips of probability `p` on the `m` coordinates. -/
noncomputable def flipLaw (m : ℕ) (p : ℝ) : Word m → ℝ := prodLaw (bern p)

lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

@[simp] lemma bern_zero (p : ℝ) : bern p 0 = 1 - p := by simp [bern]

@[simp] lemma bern_one (p : ℝ) : bern p 1 = p := by
  simp [bern, show (1 : ZMod 2) ≠ 0 from by decide]

lemma isLaw_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (bern p) :=
  ⟨fun a => by unfold bern; split_ifs <;> linarith, by rw [sum_zmod_two, bern_zero, bern_one]; ring⟩

lemma bern_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (a : ZMod 2) : 0 < bern p a := by
  unfold bern; split_ifs <;> linarith

lemma ent_bern (p : ℝ) : ent (bern p) = binEnt p := by
  rw [ent, sum_zmod_two, bern_zero, bern_one, binEnt]; ring

variable {m : ℕ}

lemma isLaw_flipLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (flipLaw m p) :=
  isLaw_prodLaw (isLaw_bern h0 h1)

lemma flipLaw_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (e : Word m) : 0 < flipLaw m p e :=
  prodLaw_pos (bern_pos h0 h1) e

/-- `H(flips) = m H₂(p)`. -/
lemma ent_flipLaw {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ent (flipLaw m p) = m * binEnt p := by
  rw [flipLaw, ent_prodLaw (isLaw_bern h0.le h1.le) (bern_pos h0 h1), ent_bern, Fintype.card_fin]

lemma card_zero_coords (e : Word m) :
    ((univ.filter fun i => e i = 0).card : ℝ) = m - hammingNorm e := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => e i = 0)
  simp only [card_univ, Fintype.card_fin] at h
  have : ((univ.filter fun i => e i = 0).card : ℝ) + (hammingNorm e : ℝ) = m := by
    rw [hammingNorm]; exact_mod_cast h
  linarith

/-- `log₂ Pr[e] = (m - |e|) log₂(1-p) + |e| log₂ p` for the flip law. -/
lemma logb_flipLaw {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (e : Word m) :
    logb 2 (flipLaw m p e) = (m - hammingNorm e) * logb 2 (1 - p) + hammingNorm e * logb 2 p := by
  rw [flipLaw, prodLaw, logb_prod _ _ fun i _ => (bern_pos h0 h1 (e i)).ne']
  have : ∀ i, logb 2 (bern p (e i)) = if e i = 0 then logb 2 (1 - p) else logb 2 p := by
    intro i; unfold bern; split_ifs <;> rfl
  simp only [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, card_zero_coords]
  rfl

/-- `2^{|e|} = ∏ᵢ exp(s [eᵢ ≠ 0])` written with a general rate `s`. -/
lemma prod_exp_ind (s : ℝ) (e : Word m) :
    ∏ i, exp (s * (if e i = 0 then 0 else 1)) = exp (s * hammingNorm e) := by
  rw [← exp_sum, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add]
  rfl

/-- Chernoff bound for the number of flips: for every `s ≥ 0`,
`Pr[|e| ≥ a] ≤ e^{-s a} (1 - p + p e^s)^m`. -/
theorem flip_tail_chernoff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    ∑ e : Word m, flipLaw m p e * (if a ≤ (hammingNorm e : ℝ) then 1 else 0)
      ≤ exp (-(s * a)) * (1 - p + p * exp s) ^ m := by
  have hind : ∀ e : Word m, (if a ≤ (hammingNorm e : ℝ) then (1 : ℝ) else 0)
      ≤ exp (-(s * a)) * exp (s * hammingNorm e) := by
    intro e
    rw [← exp_add]
    split_ifs with h
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  calc ∑ e : Word m, flipLaw m p e * (if a ≤ (hammingNorm e : ℝ) then 1 else 0)
      ≤ ∑ e : Word m, flipLaw m p e * (exp (-(s * a)) * exp (s * hammingNorm e)) :=
        Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (hind e) ((isLaw_flipLaw h0 h1).1 e)
    _ = exp (-(s * a)) * ∑ e : Word m, prodLaw (bern p) e *
          ∏ i, exp (s * (if e i = 0 then 0 else 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [prod_exp_ind, flipLaw]; ring
    _ = exp (-(s * a)) * (1 - p + p * exp s) ^ m := by
        have h := sum_prodLaw_mul_prod (ι := Fin m) (bern p)
          (fun b => exp (s * if b = 0 then 0 else 1))
        rw [h, Fintype.card_fin, sum_zmod_two, bern_zero, bern_one]
        simp [show (1 : ZMod 2) ≠ 0 from by decide]

/-- The forward tail used in the paper: more than `m/16` flips at rate `1/32` have probability
at most `exp(-2m/32²)` (Hoeffding's bound; we prove it by Chernoff with `s = ln 2`). -/
theorem flip_tail_32 :
    ∑ e : Word m, flipLaw m (1 / 32) e * (if (m : ℝ) / 16 ≤ (hammingNorm e : ℝ) then 1 else 0)
      ≤ exp (-(2 * m / 32 ^ 2)) := by
  refine (flip_tail_chernoff (by norm_num) (by norm_num) (log_nonneg one_le_two) _).trans ?_
  rw [exp_log two_pos]
  have h33 : (1 - 1 / 32 + 1 / 32 * 2 : ℝ) ^ m ≤ exp (m / 32) := by
    rw [show (m : ℝ) / 32 = m * (1 / 32) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 / 32 : ℝ)]) m
  calc exp (-(log 2 * (m / 16))) * (1 - 1 / 32 + 1 / 32 * 2) ^ m
      ≤ exp (-(log 2 * (m / 16))) * exp (m / 32) :=
        mul_le_mul_of_nonneg_left h33 (exp_pos _).le
    _ = exp (-(log 2 * (m / 16)) + m / 32) := (exp_add _ _).symm
    _ ≤ exp (-(2 * m / 32 ^ 2)) := by
        apply exp_le_exp.mpr
        have hl := log_two_gt_d9
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

/-! ### The Hamming ball -/

/-- Hamming-ball bound by the binomial theorem at probability `δ`:
`|{e : |e| ≤ δ m}| ≤ 2^{m H₂(δ)}` for `0 < δ ≤ 1/2`. -/
theorem card_ball_le {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ((univ.filter fun e : Word m => (hammingNorm e : ℝ) ≤ δ * m).card : ℝ)
      ≤ (2 : ℝ) ^ (m * binEnt δ) := by
  have h1 : δ < 1 := by linarith
  have hlow : ∀ e : Word m, (hammingNorm e : ℝ) ≤ δ * m →
      (2 : ℝ) ^ (-(m * binEnt δ)) ≤ flipLaw m δ e := by
    intro e he
    rw [← rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (flipLaw_pos h0 h1 e)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [logb_flipLaw h0 h1, binEnt]
    have hL : logb 2 δ ≤ logb 2 (1 - δ) := logb_le_logb_of_le one_lt_two h0 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hL)]
  have hsum : ∑ e ∈ univ.filter (fun e : Word m => (hammingNorm e : ℝ) ≤ δ * m),
      flipLaw m δ e ≤ 1 := by
    rw [← (isLaw_flipLaw (m := m) h0.le h1.le).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun e _ _ => (isLaw_flipLaw h0.le h1.le).1 e
  have key : ((univ.filter fun e : Word m => (hammingNorm e : ℝ) ≤ δ * m).card : ℝ)
      * (2 : ℝ) ^ (-(m * binEnt δ)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun e he => hlow e (mem_filter.mp he).2).trans hsum
  have hpos : 0 < (2 : ℝ) ^ (m * binEnt δ) := rpow_pos_of_pos two_pos _
  rw [rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ hpos, one_mul] at key
  exact key

/-! ### Numerical constants -/

lemma logb_two_inv_pow (k : ℕ) : logb 2 ((2 : ℝ) ^ k)⁻¹ = -k := by
  rw [logb_inv, logb_pow, logb_self_eq_one one_lt_two, mul_one]

lemma logb_le_div_log_two {x : ℝ} (hx : 0 < x) : logb 2 x ≤ (x - 1) / log 2 :=
  div_le_div_of_nonneg_right (log_le_sub_one_of_pos hx) (log_pos one_lt_two).le

/-- `H₂(1/32) < 0.21`. -/
lemma binEnt_32_lt : binEnt (1 / 32) < 21 / 100 := by
  have h1 : logb 2 (1 / 32 : ℝ) = -5 := by
    rw [one_div, show (32 : ℝ) = 2 ^ 5 by norm_num, logb_two_inv_pow]; norm_num
  have h2 : logb 2 (1 - 1 / 32 : ℝ) = -logb 2 (32 / 31) := by
    rw [← logb_inv]; norm_num
  have h3 := logb_le_div_log_two (show (0 : ℝ) < 32 / 31 by norm_num)
  have hl := log_two_gt_d9
  have h4 : ((32 : ℝ) / 31 - 1) / log 2 < 1 / 31 * (20 / 13) := by
    rw [div_lt_iff₀ (log_pos one_lt_two)]; nlinarith
  rw [binEnt, h1, h2]
  nlinarith

/-- `H₂(1/16) < 0.35`. -/
lemma binEnt_16_lt : binEnt (1 / 16) < 7 / 20 := by
  have h1 : logb 2 (1 / 16 : ℝ) = -4 := by
    rw [one_div, show (16 : ℝ) = 2 ^ 4 by norm_num, logb_two_inv_pow]; norm_num
  have h2 : logb 2 (1 - 1 / 16 : ℝ) = -logb 2 (16 / 15) := by
    rw [← logb_inv]; norm_num
  have h3 := logb_le_div_log_two (show (0 : ℝ) < 16 / 15 by norm_num)
  have hl := log_two_gt_d9
  have h4 : ((16 : ℝ) / 15 - 1) / log 2 < 1 / 15 * (3 / 2) := by
    rw [div_lt_iff₀ (log_pos one_lt_two)]; nlinarith
  rw [binEnt, h1, h2]
  nlinarith

/-- `2^{-m} 2^{m/4} 2^{m H₂(1/16)} < 2^{-0.4 m}` for `m > 0`. -/
lemma reverse_bound_lt (hm : 0 < m) :
    (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ (m * binEnt (1 / 16))
      < (2 : ℝ) ^ (-(2 / 5 * (m : ℝ))) := by
  rw [← rpow_add two_pos, ← rpow_add two_pos]
  apply rpow_lt_rpow_of_exponent_lt (by norm_num)
  have := binEnt_16_lt
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  nlinarith

/-! ### The code-plus-flips noise of (11) -/

section Code
variable {ι : Type*} [Fintype ι]

/-- The noise law of (11): a uniform word of the code `c : ι → 𝔽₂^m` (in the paper the words of a
linear subspace `W`) followed by independent flips of probability `p`. -/
noncomputable def codeNoise (c : ι → Word m) (p : ℝ) : Word m → ℝ :=
  fun z => ∑ i, (Fintype.card ι : ℝ)⁻¹ * flipLaw m p (z - c i)

lemma codeNoise_eq_pushLaw (c : ι → Word m) (p : ℝ) :
    codeNoise c p = pushLaw (joint (unif ι) (fun _ => flipLaw m p)) (fun w => c w.1 + w.2) := by
  funext z
  simp only [codeNoise, pushLaw, joint, unif, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ e : Word m, (c i + e = z) ↔ e = z - c i := fun e => by
    constructor <;> intro h <;> subst h <;> abel
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [Nonempty ι]

lemma isLaw_codeNoise (c : ι → Word m) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsLaw (codeNoise c p) := by
  rw [codeNoise_eq_pushLaw]
  refine isLaw_pushLaw (μ := joint (unif ι) (fun _ => flipLaw m p)) ⟨fun w => mul_nonneg (isLaw_unif.1 _) ((isLaw_flipLaw h0 h1).1 _), ?_⟩ _
  simp only [joint, Fintype.sum_prod_type, ← Finset.mul_sum, (isLaw_flipLaw h0 h1).2, mul_one]
  exact isLaw_unif.2

lemma codeNoise_pos (c : ι → Word m) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (z : Word m) :
    0 < codeNoise c p z :=
  Finset.sum_pos (fun i _ => mul_pos (unif_pos i) (flipLaw_pos h0 h1 _)) univ_nonempty

/-- First half of (11): `H(q) ≤ log₂ |code| + m H₂(p)`. -/
theorem ent_codeNoise_le (c : ι → Word m) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ent (codeNoise c p) ≤ logb 2 (Fintype.card ι) + m * binEnt p := by
  rw [codeNoise_eq_pushLaw]
  refine (ent_pushLaw_le (μ := joint (unif ι) (fun _ => flipLaw m p)) (fun w => mul_nonneg (isLaw_unif.1 _) ((isLaw_flipLaw h0.le h1.le).1 _))
    _).trans (le_of_eq ?_)
  rw [ent_joint (fun _ => (isLaw_flipLaw h0.le h1.le).2), ent_unif, ent_flipLaw h0 h1,
    ← Finset.sum_mul, isLaw_unif.2, one_mul]

end Code

/-! ### The order test -/

/-- Probability of an event under a finite law. -/
def probOf {α : Type*} [Fintype α] (J : α → ℝ) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ a, if E a then J a else 0

/-- Error probability, with equal priors, of the rule "declare forward order iff `D`" for
deciding whether a pair of frames was drawn from `J` or from its reversal `J^rev`. -/
noncomputable def orderError {α : Type*} [Fintype α] (J : α × α → ℝ) (D : α × α → Prop)
    [DecidablePred D] : ℝ :=
  (1 / 2) * probOf J (fun p => ¬ D p) + (1 / 2) * probOf (rev J) D

section Test
variable {ι : Type*} [Fintype ι]

/-- A word is within Hamming distance `m/16` of the code. -/
def NearCode (c : ι → Word m) (u : Word m) : Prop := ∃ i, 16 * hammingDist u (c i) ≤ m

instance (c : ι → Word m) : DecidablePred (NearCode c) := fun u => by
  unfold NearCode; infer_instance

/-- The paper's test on a pair `(X, Y)` of consecutive full frames: `Y₂ + X₁` is within Hamming
distance `m/16` of the code. -/
def PassTest (c : ι → Word m) (p : Tri (Word m) × Tri (Word m)) : Prop :=
  NearCode c (p.2.2.1 + p.1.1)

instance (c : ι → Word m) : DecidablePred (PassTest c) := fun p => by
  unfold PassTest; infer_instance

lemma word_add_self (u : Word m) : u + u = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]
  generalize u i = a; revert a; decide

lemma hammingDist_eq_norm_sub (u v : Word m) : hammingDist u v = hammingNorm (u - v) := by
  simp [hammingDist, hammingNorm, sub_eq_zero]

lemma sum_joint_kCyc (q : Word m → ℝ) (F : Tri (Word m) × Tri (Word m) → ℝ) :
    ∑ p, joint (unif (Tri (Word m))) (kCyc q) p * F p
      = ∑ x, ∑ z, unif (Tri (Word m)) x * noise3 q z * F (x, z + rot x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (rot x))]
  simp [joint, kCyc]

lemma probOf_eq_sum {α : Type*} [Fintype α] (J : α → ℝ) (E : α → Prop) [DecidablePred E] :
    probOf J E = ∑ a, J a * if E a then 1 else 0 := by
  simp [probOf, mul_ite]

lemma sum_noise3_mid {q : Word m → ℝ} (hq : ∑ u, q u = 1) (g : Word m → ℝ) :
    ∑ z : Tri (Word m), noise3 q z * g z.2.1 = ∑ u, q u * g u := by
  have : ∀ a b : Word m, ∑ c : Word m, q a * (q b * q c) * g b = q a * (q b * g b) := by
    intro a b
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, hq]; ring
  simp only [noise3_apply, Fintype.sum_prod_type, this]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]

variable [Nonempty ι] (c : ι → Word m)

/-- Forward, `Y₂ + X₁ = Z₂` is a code word plus flips: the test fails with probability at most
`exp(-2m/32²)`. -/
theorem probOf_fail_forward :
    probOf (joint (unif (Tri (Word m))) (kCyc (codeNoise c (1 / 32))))
      (fun p => ¬ PassTest c p) ≤ exp (-(2 * m / 32 ^ 2)) := by
  set q := codeNoise c (1 / 32) with hqdef
  have hq := isLaw_codeNoise c (m := m) (p := 1 / 32) (by norm_num) (by norm_num)
  rw [probOf_eq_sum, sum_joint_kCyc]
  have hz : ∀ x z : Tri (Word m), (z + rot x).2.1 + x.1 = z.2.1 := by
    intro x z
    simp only [Prod.snd_add, Prod.fst_add, rot_apply, add_assoc, word_add_self, add_zero]
  simp only [PassTest, hz]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [(isLaw_unif (α := Tri (Word m))).2, one_mul]
  rw [sum_noise3_mid hq.2 (fun u => if ¬ NearCode c u then (1 : ℝ) else 0)]
  -- the noise word is a code word plus flips
  have hfail : ∀ u : Word m, ∀ i, (if ¬ NearCode c u then (1 : ℝ) else 0)
      ≤ if (m : ℝ) / 16 ≤ (hammingNorm (u - c i) : ℝ) then 1 else 0 := by
    intro u i
    by_cases h : NearCode c u
    · simp only [h, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
    · have hi : m < 16 * hammingDist u (c i) := by
        by_contra h'; exact h ⟨i, not_lt.mp h'⟩
      have : (m : ℝ) / 16 ≤ (hammingNorm (u - c i) : ℝ) := by
        rw [← hammingDist_eq_norm_sub]
        have : (m : ℝ) < 16 * (hammingDist u (c i) : ℝ) := by exact_mod_cast hi
        linarith
      simp [h, this]
  calc ∑ u, q u * (if ¬ NearCode c u then (1 : ℝ) else 0)
      = ∑ i, (Fintype.card ι : ℝ)⁻¹ * ∑ u, flipLaw m (1 / 32) (u - c i) *
          (if ¬ NearCode c u then (1 : ℝ) else 0) := by
        simp only [hqdef, codeNoise, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
        ring
    _ ≤ ∑ i, (Fintype.card ι : ℝ)⁻¹ * ∑ u, flipLaw m (1 / 32) (u - c i) *
          (if (m : ℝ) / 16 ≤ (hammingNorm (u - c i) : ℝ) then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hfail u i)
            ((isLaw_flipLaw (by norm_num) (by norm_num)).1 _)) (isLaw_unif.1 i)
    _ = ∑ i, (Fintype.card ι : ℝ)⁻¹ * ∑ e : Word m, flipLaw m (1 / 32) e *
          (if (m : ℝ) / 16 ≤ (hammingNorm e : ℝ) then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact Equiv.sum_comp (Equiv.subRight (c i))
          (fun e => flipLaw m (1 / 32) e * if (m : ℝ) / 16 ≤ (hammingNorm e : ℝ) then 1 else 0)
    _ ≤ exp (-(2 * m / 32 ^ 2)) := by
        rw [← Finset.sum_mul]
        have : ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := isLaw_unif.2
        rw [this, one_mul]
        exact flip_tail_32

omit [Nonempty ι] in
/-- The number of words within distance `m/16` of the code is at most `|code| 2^{m H₂(1/16)}`. -/
lemma card_nearCode_le :
    (∑ u : Word m, if NearCode c u then (1 : ℝ) else 0)
      ≤ Fintype.card ι * (2 : ℝ) ^ (m * binEnt (1 / 16)) := by
  have hunion : ∀ u : Word m, (if NearCode c u then (1 : ℝ) else 0)
      ≤ ∑ i, if 16 * hammingDist u (c i) ≤ m then (1 : ℝ) else 0 := by
    intro u
    by_cases h : NearCode c u
    · obtain ⟨i, hi⟩ := h
      have h' : NearCode c u := ⟨i, hi⟩
      simp only [h', ↓reduceIte]
      have := Finset.single_le_sum (f := fun j => if 16 * hammingDist u (c j) ≤ m then (1 : ℝ)
        else 0) (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      simpa [hi] using this
    · simp only [h, ↓reduceIte]; exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hball : ∀ i, (∑ u : Word m, if 16 * hammingDist u (c i) ≤ m then (1 : ℝ) else 0)
      ≤ (2 : ℝ) ^ (m * binEnt (1 / 16)) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.addRight (c i))]
    have : ∀ e : Word m, 16 * hammingDist ((Equiv.addRight (c i)) e) (c i) ≤ m
        ↔ (hammingNorm e : ℝ) ≤ 1 / 16 * m := by
      intro e
      rw [Equiv.coe_addRight, hammingDist_eq_norm_sub, add_sub_cancel_right]
      constructor
      · intro h; have : (16 * hammingNorm e : ℝ) ≤ m := by exact_mod_cast h
        linarith
      · intro h; have : (16 * hammingNorm e : ℝ) ≤ m := by linarith
        exact_mod_cast this
    simp only [this]
    rw [Finset.sum_boole]
    exact card_ball_le (by norm_num) (by norm_num)
  calc (∑ u : Word m, if NearCode c u then (1 : ℝ) else 0)
      ≤ ∑ u : Word m, ∑ i, if 16 * hammingDist u (c i) ≤ m then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ => hunion u
    _ = ∑ i, ∑ u : Word m, if 16 * hammingDist u (c i) ≤ m then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ (m * binEnt (1 / 16)) := Finset.sum_le_sum fun i _ => hball i
    _ = Fintype.card ι * (2 : ℝ) ^ (m * binEnt (1 / 16)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_tri_mid_last (g : Word m → ℝ) (a : Word m) :
    ∑ x : Tri (Word m), g (x.2.1 + (a + x.2.2))
      = (Fintype.card (Word m) : ℝ) ^ 2 * ∑ u, g u := by
  have h : ∀ x2 : Word m, ∑ x3 : Word m, g (x2 + (a + x3)) = ∑ u, g u := fun x2 => by
    rw [← Equiv.sum_comp (Equiv.addLeft (x2 + a)) g]
    exact Finset.sum_congr rfl fun x3 _ => by simp
  simp only [Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma card_word_real : (Fintype.card (Word m) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
  rw [rpow_natCast]; simp [ZMod.card]

/-- In reverse, `Y₂ + X₁` is a uniform word: the test passes with probability at most
`|code| 2^{m H₂(1/16)} / 2^m`. -/
theorem probOf_pass_reverse :
    probOf (rev (joint (unif (Tri (Word m))) (kCyc (codeNoise c (1 / 32))))) (PassTest c)
      ≤ (2 : ℝ) ^ (-(m : ℝ)) * Fintype.card ι * (2 : ℝ) ^ (m * binEnt (1 / 16)) := by
  set q := codeNoise c (1 / 32) with hqdef
  have hq := isLaw_codeNoise c (m := m) (p := 1 / 32) (by norm_num) (by norm_num)
  have hswap : probOf (rev (joint (unif (Tri (Word m))) (kCyc q))) (PassTest c)
      = ∑ p, joint (unif (Tri (Word m))) (kCyc q) p *
          (if NearCode c (p.1.2.1 + p.2.1) then 1 else 0) := by
    rw [probOf_eq_sum, ← Equiv.sum_comp (Equiv.prodComm _ _)]
    rfl
  rw [hswap, sum_joint_kCyc]
  have hy : ∀ x z : Tri (Word m), x.2.1 + (z + rot x).1 = x.2.1 + (z.1 + x.2.2) := by
    intro x z; rfl
  simp only [hy]
  rw [Finset.sum_comm]
  have hx : ∀ z : Tri (Word m), ∑ x : Tri (Word m), unif (Tri (Word m)) x * noise3 q z *
      (if NearCode c (x.2.1 + (z.1 + x.2.2)) then (1 : ℝ) else 0)
      = noise3 q z * ((Fintype.card (Word m) : ℝ)⁻¹ *
          ∑ u : Word m, if NearCode c u then (1 : ℝ) else 0) := by
    intro z
    have hc : (Fintype.card (Word m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [unif, Fintype.card_prod, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      sum_tri_mid_last (fun u => if NearCode c u then (1 : ℝ) else 0)]
    push_cast
    field_simp
  simp only [hx]
  rw [← Finset.sum_mul, (isLaw_noise3 hq).2, one_mul, card_word_real, ← rpow_neg two_pos.le,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_nearCode_le c) (rpow_pos_of_pos two_pos _).le

end Test

/-! ### The main statement for a linear subspace -/

/-- The noise law of (11) for a linear subspace `W`: a uniform word of `W` plus flips of
probability `1/32`. -/
noncomputable def subspaceNoise (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] :
    Word m → ℝ :=
  codeNoise (fun w : W => (w : Word m)) (1 / 32)

lemma card_subspace_le (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]
    (hW : 4 * Module.finrank (ZMod 2) W ≤ m) :
    (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 4) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have : (4 * Module.finrank (ZMod 2) W : ℝ) ≤ m := by exact_mod_cast hW
  linarith

lemma logb_card_subspace_le (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]
    (hW : 4 * Module.finrank (ZMod 2) W ≤ m) :
    logb 2 (Fintype.card W) ≤ (m : ℝ) / 4 := by
  have hpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  calc logb 2 (Fintype.card W) ≤ logb 2 ((2 : ℝ) ^ ((m : ℝ) / 4)) :=
        logb_le_logb_of_le one_lt_two hpos (card_subspace_le W hW)
    _ = (m : ℝ) / 4 := logb_rpow two_pos (by norm_num)

/-- Equation (11): `H(q) ≤ m/4 + m H₂(1/32) ≤ 0.46 m`. -/
theorem ent_subspaceNoise_le (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]
    (hW : 4 * Module.finrank (ZMod 2) W ≤ m) :
    ent (subspaceNoise W) ≤ (m : ℝ) / 4 + m * binEnt (1 / 32) ∧
    ent (subspaceNoise W) ≤ 23 / 50 * (m : ℝ) := by
  have h1 : ent (subspaceNoise W) ≤ (m : ℝ) / 4 + m * binEnt (1 / 32) :=
    (ent_codeNoise_le _ (by norm_num) (by norm_num)).trans
      (by linarith [logb_card_subspace_le W hW])
  refine ⟨h1, h1.trans ?_⟩
  have := binEnt_32_lt
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- "One full transition can suffice" (with (10) and (11)).  Let `q` be a uniform word of a linear
subspace `W ⊆ 𝔽₂^m` with `dim W ≤ m/4`, followed by independent flips of probability `1/32`, and
let `J` be the stationary joint law of two consecutive frames of the cyclic rule on `(𝔽₂^m)³`.
Then the test "`Y₂ + X₁` is within Hamming distance `m/16` of `W`"
1. fails forward with probability at most `exp(-2m/32²)`;
2. passes in reverse with probability at most `2^{-m} 2^{m/4} 2^{m H₂(1/16)}`, which is
   `< 2^{-0.4 m}` when `m > 0`;
3. decides the order of the two frames with equal priors with error at most `2^{-m/512}`;
moreover `KL(J ‖ J^rev) ≥ 1.62 m`, i.e. `σ ≥ 0.54` per site for the `n = 3m` sites, and
`H(Y ∣ X) ≤ 0.46 n`, i.e. `h ≤ 1 - 0.54`. -/
theorem one_full_transition (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]
    (hW : 4 * Module.finrank (ZMod 2) W ≤ m) :
    probOf (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W)))
        (fun p => ¬ PassTest (fun w : W => (w : Word m)) p) ≤ exp (-(2 * m / 32 ^ 2)) ∧
    probOf (rev (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W))))
        (PassTest (fun w : W => (w : Word m)))
      ≤ (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ (m * binEnt (1 / 16)) ∧
    (0 < m → (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ (m * binEnt (1 / 16))
      < (2 : ℝ) ^ (-(2 / 5 * (m : ℝ)))) ∧
    orderError (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W)))
        (PassTest (fun w : W => (w : Word m))) ≤ (2 : ℝ) ^ (-((m : ℝ) / 512)) ∧
    81 / 50 * (m : ℝ) ≤ asym (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W))) ∧
    condEnt (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W)))
      ≤ (1 - 27 / 50) * (3 * (m : ℝ)) := by
  have hq : IsLaw (subspaceNoise W) := isLaw_codeNoise _ (by norm_num) (by norm_num)
  have hpos : ∀ z, 0 < subspaceNoise W z := codeNoise_pos _ (by norm_num) (by norm_num)
  have hent := ent_subspaceNoise_le W hW
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfwd : probOf (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W)))
      (fun p => ¬ PassTest (fun w : W => (w : Word m)) p) ≤ exp (-(2 * m / 32 ^ 2)) :=
    probOf_fail_forward _
  have hrev' : probOf (rev (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W))))
      (PassTest (fun w : W => (w : Word m)))
      ≤ (2 : ℝ) ^ (-(m : ℝ)) * Fintype.card W * (2 : ℝ) ^ (m * binEnt (1 / 16)) :=
    probOf_pass_reverse _
  have hrev : probOf (rev (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W))))
        (PassTest (fun w : W => (w : Word m)))
      ≤ (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ (m * binEnt (1 / 16)) := by
    refine hrev'.trans ?_
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (m * binEnt (1 / 16)) := (rpow_pos_of_pos two_pos _).le
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := (rpow_pos_of_pos two_pos _).le
    gcongr
    exact card_subspace_le W hW
  refine ⟨hfwd, hrev, reverse_bound_lt, ?_, ?_, ?_⟩
  · -- the order error
    have hrev2 : probOf (rev (joint (unif (Tri (Word m))) (kCyc (subspaceNoise W))))
        (PassTest (fun w : W => (w : Word m))) ≤ (2 : ℝ) ^ (-((m : ℝ) / 512)) := by
      refine hrev.trans ?_
      rw [← rpow_add two_pos, ← rpow_add two_pos]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      have := binEnt_16_lt
      nlinarith
    have hfwd2 : exp (-(2 * m / 32 ^ 2)) ≤ (2 : ℝ) ^ (-((m : ℝ) / 512)) := by
      rw [rpow_def_of_pos two_pos]
      apply exp_le_exp.mpr
      have := log_two_lt_d9
      have := log_two_gt_d9
      nlinarith
    unfold orderError
    linarith
  · -- the time asymmetry, from (10) and (11)
    rw [asym_kCyc hq hpos, kl_unif_word hq]
    have := kl_nonneg (isLaw_unif (α := Word m)) hq hpos
    linarith [hent.2]
  · -- the entropy rate
    rw [condEnt_kCyc hq]
    linarith [hent.2]

/-- The subspace noise is a strictly positive law, so Lemma 4 and (10) apply to it. -/
lemma subspaceNoise_isLaw_pos (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] :
    IsLaw (subspaceNoise W) ∧ ∀ z, 0 < subspaceNoise W z :=
  ⟨isLaw_codeNoise _ (by norm_num) (by norm_num), codeNoise_pos _ (by norm_num) (by norm_num)⟩

/-- The hypotheses of `one_full_transition` are satisfiable for every `m`: the zero subspace. -/
example (m : ℕ) : 4 * Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (Word m)) ≤ m := by
  simp

end Cyclic
end Irrev
