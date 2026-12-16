import LeakReduceCorrect
import LeakReduceHybrid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # The random decoder for one dangerous bit (consensus.tex, §§16–17)

This file assembles the hybrid identity, the character lists, Sudan's list bound, the shared
anchor and the correction along shared directions into the statement of §16: for a dangerous
message the random decoder `W`, which is built without looking at the message, recovers `P_Y`
*everywhere* with probability at least `δ = η/(2q)`.

Parameters (as in §16): `0 < η ≤ 1/64` (the paper's `η = 1/(32 s)` with `s ≥ 2`), `d ≥ 1`,
`k ≥ 1`, `q = |K| ≥ 1024 (d + 1) η^{-4}`, `T = ⌈q η / 4⌉`, `e = ⌊(q - 1)/4⌋`, and `n = 16 m`
correction directions with `16 q^k ≤ 2^m` (the paper's `16 ⌈log₂ (16 q^k)⌉`). The pairing `ψ`
is the binary inner product of the paper (any nondegenerate `ZMod 2`-bilinear pairing on `K`).

Main results
* `good_density`, `lists_card`: the lists `S_z` of §17 have at most `⌊4/η²⌋` entries and contain
  `P(z)` on at least an `η/2` fraction of points.
* `anchor_numeric`: the anchor bound is at most `1/128`.
* `local_decode`: conditional only on `|ρ| ≥ η`, the decoder `localDec` (anchor `A`, guess `c`,
  directions) equals `P` everywhere with probability at least `9/(16 q)`.
* `wdiff_update`: the weights `w_v` used by the decoder do not depend on the message `Y` of the
  current step.
* `one_bit_recovery`: if replacing the fair bit `j` by the code bit `⟨b', P(z)⟩` changes the
  acceptance probability by at least `η`, then over the suffix `v`, the anchor, the guess and
  the directions, the decoder recovers `P` everywhere with probability at least `η/(2q)`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

/-! ### Lists from the weights -/

/-- The lists `S_z = {c : |𝔼_{b'} w(z,b') (-1)^{⟨b',c⟩}| ≥ η/2}` of §17. -/
def lists (ψ : Pairing K) (w : (Fin k → K) → K → ℝ) (η : ℝ) (z : Fin k → K) : Finset K :=
  univ.filter fun c => η / 2 ≤ |𝔼 b, w z b * chi ψ b c|

omit [DecidableEq K] in
/-- At least an `η/2` fraction of the points are good. -/
theorem good_density (ψ : Pairing K) (w : (Fin k → K) → K → ℝ) (hw : ∀ z b, |w z b| ≤ 1)
    {η : ℝ} (P : (Fin k → K) → K) (hcorr : η ≤ |𝔼 z, 𝔼 b, w z b * chi ψ b (P z)|) :
    η / 2 ≤ pr (fun z => P z ∈ lists ψ w η z) := by
  have hf : ∀ z, |𝔼 b, w z b * chi ψ b (P z)| ≤ 1 := by
    intro z
    refine (Finset.abs_expect_le _ _).trans ?_
    refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun b _ => ?_).trans
      (by rw [Fintype.expect_const])
    rw [abs_mul, abs_chi, mul_one]; exact hw z b
  have := pr_abs_ge (fun z => 𝔼 b, w z b * chi ψ b (P z)) hf (ε := η / 2) (by linarith)
  refine this.trans (le_of_eq (pr_congr fun z => ?_))
  simp [lists]

/-- Parseval: every list has at most `⌊4/η²⌋` entries. -/
theorem lists_card (ψ : Pairing K) (w : (Fin k → K) → K → ℝ) (hw : ∀ z b, |w z b| ≤ 1)
    {η : ℝ} (hη : 0 < η) (z : Fin k → K) : (lists ψ w η z).card ≤ ⌊4 / η ^ 2⌋₊ := by
  apply Nat.le_floor
  have h := card_list_le_one ψ (w z) (hw z) (θ := η / 2) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have : (η / 2) ^ 2 * 4 = η ^ 2 := by ring
  unfold lists
  nlinarith

/-! ### The decoder -/

/-- The random decoder of §17: anchored list decoding on lines through the anchor `A` with the
guess `c`, followed by the correction of §18 along the directions `dirs`. -/
def localDec (ψ : Pairing K) (w : (Fin k → K) → K → ℝ) (η : ℝ) (d : ℕ) {n : ℕ}
    (A : Fin k → K) (c : K) (dirs : Fin n → Fin k → K) : (Fin k → K) → K :=
  corrTable d ((Fintype.card K - 1) / 4)
    (anchorDec (lists ψ w η) d ⌈(Fintype.card K : ℝ) * η / 4⌉₊ A c) dirs

omit [DecidableEq K] in
/-- Averaging over the guess costs a factor `1/q`. -/
theorem pr_guess {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (E : Ω → K → Ξ → Prop) (f : Ω → K) :
    pr (fun t : Ω × Ξ => E t.1 (f t.1) t.2) / Fintype.card K ≤
      pr (fun t : (Ω × K) × Ξ => E t.1.1 t.1.2 t.2) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  unfold pr
  rw [expect_prod, expect_prod, Finset.expect_div]
  simp_rw [expect_prod (fun p : Ω × K => 𝔼 b : Ξ, ind (E p.1 p.2 b))]
  refine Finset.expect_le_expect fun a _ => ?_
  rw [Finset.expect_eq_sum_div_card (s := (univ : Finset K)), Finset.card_univ]
  gcongr
  exact Finset.single_le_sum (f := fun c => 𝔼 b : Ξ, ind (E a c b))
    (fun c _ => Finset.expect_nonneg fun _ _ => ind_nonneg _) (Finset.mem_univ (f a))

/-- **The numbers of the anchor bound** (§17): `q^{-k} + 8/(q η) + (T - 1)/q ≤ 1/128`. -/
theorem anchor_numeric {q d T : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 64)
    (hq : 1024 * (d + 1) / η ^ 4 ≤ (q : ℝ)) (hT : (T : ℝ) < q * η / 4 + 1) (hT1 : 1 ≤ T) :
    1 / (q : ℝ) ^ k + 8 / (q * η) + ((T - 1 : ℕ) : ℝ) / q ≤ 1 / 128 := by
  have hη4 : 0 < η ^ 4 := by positivity
  have hq1 : (1024 : ℝ) / η ^ 4 ≤ q := by
    refine le_trans ?_ hq
    gcongr
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hηle1 : η ≤ 1 := by linarith
  have hη4le : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hηle1
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hq1' : (1 : ℝ) ≤ q := le_trans (by rw [le_div_iff₀ hη4]; linarith) hq1
  have hqk : (q : ℝ) ≤ (q : ℝ) ^ k := by
    calc (q : ℝ) = q ^ 1 := (pow_one _).symm
      _ ≤ q ^ k := pow_le_pow_right₀ hq1' hk
  have h1 : 1 / (q : ℝ) ^ k ≤ 1 / 1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1024 : ℝ) ≤ q := le_trans (by rw [le_div_iff₀ hη4]; linarith) hq1
    linarith
  have h2 : 8 / (q * η) ≤ 1 / 2048 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hqη : 1024 ≤ q * η ^ 4 := by rwa [div_le_iff₀ hη4] at hq1
    have : η ^ 4 ≤ η * (1 / 64) ^ 3 := by
      have h3 : η ^ 3 ≤ (1 / 64) ^ 3 := pow_le_pow_left₀ hη0.le hη 3
      calc η ^ 4 = η * η ^ 3 := by ring
        _ ≤ η * (1 / 64) ^ 3 := mul_le_mul_of_nonneg_left h3 hη0.le
    nlinarith
  have h3 : ((T - 1 : ℕ) : ℝ) / q ≤ 1 / 256 := by
    rw [Nat.cast_sub hT1, Nat.cast_one, div_le_iff₀ hqpos]
    nlinarith
  linarith

/-- **Local decoding** (§17). If the weights correlate with the characters of `P` by at least
`η`, the decoder recovers `P` everywhere with probability at least `9/(16 q)` over the anchor,
the guess and the directions. -/
theorem local_decode (ψ : Pairing K) {d n m : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 64) (hq : 1024 * (d + 1) / η ^ 4 ≤ (Fintype.card K : ℝ))
    (hn : n = 16 * m) (hm : 16 * Fintype.card (Fin k → K) ≤ 2 ^ m)
    (w : (Fin k → K) → K → ℝ) (hw : ∀ z b, |w z b| ≤ 1) {P : (Fin k → K) → K}
    (hP : LineDeg P d) (hcorr : η ≤ |𝔼 z, 𝔼 b, w z b * chi ψ b (P z)|) :
    9 / (16 * Fintype.card K) ≤ pr (fun t : ((Fin k → K) × K) × (Fin n → Fin k → K) =>
      ∀ x, localDec ψ w η d t.1.1 t.1.2 t.2 x = P x) := by
  classical
  set q := Fintype.card K with hqdef
  set S := lists ψ w η
  set T := ⌈(q : ℝ) * η / 4⌉₊ with hTdef
  set L := ⌊4 / η ^ 2⌋₊
  set e := (q - 1) / 4
  have hη4 : 0 < η ^ 4 := by positivity
  have hηle1 : η ≤ 1 := by linarith
  have hqr : (1024 : ℝ) * (d + 1) ≤ q := by
    refine le_trans ?_ hq
    rw [le_div_iff₀ hη4]
    have : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hηle1
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hqn : 1024 * (d + 1) ≤ q := by exact_mod_cast hqr
  have hqpos : (0 : ℝ) < q := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  -- good points and list sizes
  have hgood := good_density ψ w hw P hcorr
  have hp : 0 < pr (fun z => P z ∈ S z) := lt_of_lt_of_le (by linarith) hgood
  have hL : ∀ z, (S z).card ≤ L := lists_card ψ w hw hη0
  -- the agreement threshold
  have hθ0 : (0 : ℝ) ≤ q * η / 4 := by positivity
  have hTlt : (T : ℝ) < q * η / 4 + 1 := Nat.ceil_lt_add_one hθ0
  have hTge : (q : ℝ) * η / 4 ≤ T := Nat.le_ceil _
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hTge
    exact_mod_cast this
  -- Sudan's monomial count
  have hmon : q * L < (monos T d).card := by
    have hsq := sq_le_card_monos (T := T) hd
    have hLr : (L : ℝ) ≤ 4 / η ^ 2 := Nat.floor_le (by positivity)
    have hkey : (2 * d * (q * L) : ℝ) < (T : ℝ) ^ 2 := by
      have hqη : 1024 * (d + 1) ≤ q * η ^ 4 := by rwa [div_le_iff₀ hη4] at hq
      have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hη2 : 0 < η ^ 2 := by positivity
      calc (2 * d * (q * L) : ℝ) ≤ 2 * d * (q * (4 / η ^ 2)) := by gcongr
        _ < (q * η / 4) ^ 2 := by
            rw [show (2 * d * (q * (4 / η ^ 2)) : ℝ) = 8 * d * q / η ^ 2 by ring,
              div_lt_iff₀ hη2]
            have : (q * η / 4) ^ 2 * η ^ 2 = q * (q * η ^ 4) / 16 := by ring
            rw [this]
            nlinarith
        _ ≤ (T : ℝ) ^ 2 := by gcongr
    have hkeyN : 2 * d * (q * L) < T ^ 2 := by exact_mod_cast hkey
    have : 2 * d * (q * L) < 2 * d * (monos T d).card := lt_of_lt_of_le hkeyN hsq
    exact Nat.lt_of_mul_lt_mul_left this
  have hlist : ListBound S d T ((T - 1) / d) := listBound_of_sudan hd hT0 hL hmon
  have hdq : d < q := by omega
  -- the anchor bound
  have hθ : 2 * ((q : ℝ) * η / 4) ≤ q * pr (fun z => P z ∈ S z) := by nlinarith
  have hanchor := anchor_error hdq hP hlist hTlt hp hθ
  have hε : pr (fun p : (Fin k → K) × (Fin k → K) => anchorDec S d T p.2 (P p.2) p.1 ≠ P p.1)
      ≤ 1 / 128 := by
    refine hanchor.trans ?_
    have hcardV : (Fintype.card (Fin k → K) : ℝ) = (q : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    have hrv : (((T - 1) / d : ℕ) : ℝ) * d ≤ ((T - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (T - 1) d
    have h4 : 4 / ((q : ℝ) * pr (fun z => P z ∈ S z)) ≤ 8 / (q * η) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hnum := anchor_numeric (q := q) (d := d) (T := T) hk hη0 hη hq hTlt hT0
    rw [hcardV]
    have : (((T - 1) / d : ℕ) : ℝ) * d / q ≤ ((T - 1 : ℕ) : ℝ) / q := by gcongr
    linarith
  -- expected error of the anchored table with the correct guess
  have hG : 𝔼 A : Fin k → K, pr (fun z => anchorDec S d T A (P A) z ≠ P z) ≤ 1 / 128 := by
    refine le_trans (le_of_eq ?_) hε
    unfold pr
    rw [expect_prod, Finset.expect_comm]
  have hqe : d + 2 * e + 1 < q := by omega
  have hqe' : q - 1 ≤ 4 * (e + 1) := by omega
  have hrec := local_recovery (n := n) (fun A => anchorDec S d T A (P A)) hqe hqe' hP
    (by norm_num) hG
  -- the majority numbers
  have hV1 : 1 ≤ Fintype.card (Fin k → K) := Fintype.card_pos
  have hmaj := (maj_numeric hV1 hm).2
  rw [← hn] at hmaj
  have hVpos : (1 : ℝ) ≤ Fintype.card (Fin k → K) := by exact_mod_cast hV1
  have hB : (255 : ℝ) / 256 ≤ 1 - Fintype.card (Fin k → K) * (7 / 8) ^ n := by
    have : 1 / (256 * (Fintype.card (Fin k → K) : ℝ)) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsucc : (7 / 8 : ℝ) * (255 / 256) ≤
      pr (fun p : (Fin k → K) × (Fin n → Fin k → K) =>
        ∀ x, corrTable d e (anchorDec S d T p.1 (P p.1)) p.2 x = P x) := by
    refine le_trans ?_ hrec
    linarith
  have hguess := pr_guess (Ξ := Fin n → Fin k → K)
    (fun A c dirs => ∀ x, corrTable d e (anchorDec S d T A c) dirs x = P x) P
  calc 9 / (16 * (q : ℝ)) ≤ (7 / 8 * (255 / 256)) / q := by
        rw [div_le_div_iff₀ (by positivity) hqpos]; nlinarith
    _ ≤ _ := div_le_div_of_nonneg_right hsucc hqpos.le
    _ ≤ _ := hguess

/-! ### One dangerous bit -/

/-- The code bit `h_Y(z, b') = ⟨b', P(z)⟩`, as a Boolean. -/
def codeBit (ψ : Pairing K) (P : (Fin k → K) → K) (ω : (Fin k → K) × K) : Bool :=
  decide (ψ.ip ω.2 (P ω.1) ≠ 0)

omit [Fintype K] [DecidableEq K] in
theorem sg_codeBit (ψ : Pairing K) (P : (Fin k → K) → K) (ω : (Fin k → K) × K) :
    sg (codeBit ψ P ω) = chi ψ ω.2 (P ω.1) := by
  by_cases h : ψ.ip ω.2 (P ω.1) = 0 <;> simp [sg, codeBit, chi, sgnZ, h]

/-- The weights used by the decoder at step `j` do not depend on the message of step `j`. -/
theorem wdiff_update {m : ℕ} {Ω : Type*} (C : (Fin m → Bool) → Bool) (h : Fin m → Ω → Bool)
    (j : Fin m) (h' : Ω → Bool) : wdiff C (Function.update h j h') j = wdiff C h j := by
  funext ω r
  have : hyb (Function.update h j h') j ω r = hyb h j ω r := by
    funext i
    simp only [hyb]
    split_ifs with hi
    · have : i ≠ j := fun e => by rw [e] at hi; exact lt_irrefl _ hi
      rw [Function.update_of_ne this]
    · rfl
  simp only [wdiff, this]

/-- **One random bit** (§16). Let the bit `j` be replaced by the code bit `⟨b', P(z)⟩` of a
polynomial `P` of degree at most `d` on every line, with all replaced bits sharing the seed
`(z, b')`. If the replacement changes the mean by at least `η` (a dangerous message), the
decoder built from the weights `w_v` of the suffix `v` (which do not depend on `P`, see
`wdiff_update`) recovers `P` everywhere with probability at least `δ = η/(2q)` over the suffix,
the anchor, the guess and the directions. -/
theorem one_bit_recovery (ψ : Pairing K) {m d n m' : ℕ} (C : (Fin m → Bool) → Bool)
    (h : Fin m → (Fin k → K) × K → Bool) (j : Fin m) {P : (Fin k → K) → K} (hP : LineDeg P d)
    (hcode : h j = codeBit ψ P) (hk : 1 ≤ k) (hd : 1 ≤ d) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 64) (hq : 1024 * (d + 1) / η ^ 4 ≤ (Fintype.card K : ℝ))
    (hn : n = 16 * m') (hm : 16 * Fintype.card (Fin k → K) ≤ 2 ^ m')
    (hdanger : η ≤ |hybMean C h ((j : ℕ) + 1) - hybMean C h j|) :
    η / (2 * Fintype.card K) ≤
      pr (fun t : (Fin m → Bool) × (((Fin k → K) × K) × (Fin n → Fin k → K)) =>
        ∀ x, localDec ψ (fun z b => wdiff C h j (z, b) t.1) η d t.2.1.1 t.2.1.2 t.2.2 x =
          P x) := by
  have hqpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hsuff := dangerous_suffixes C h j hdanger
  have hloc : ∀ r : Fin m → Bool, η ≤ |rho C h j r| →
      9 / (16 * Fintype.card K) ≤ pr (fun t : ((Fin k → K) × K) × (Fin n → Fin k → K) =>
        ∀ x, localDec ψ (fun z b => wdiff C h j (z, b) r) η d t.1.1 t.1.2 t.2 x = P x) := by
    intro r hr
    refine local_decode ψ hk hd hη0 hη hq hn hm _ (fun z b => abs_wdiff_le C h j (z, b) r) hP ?_
    refine hr.trans (le_of_eq ?_)
    unfold rho
    rw [expect_prod]
    simp_rw [hcode, sg_codeBit]
  unfold pr
  rw [expect_prod]
  calc η / (2 * Fintype.card K) ≤ (𝔼 r : Fin m → Bool, ind (η ≤ |rho C h j r|)) *
        (9 / (16 * Fintype.card K)) := by
        have : η / (2 * Fintype.card K) ≤ η * (9 / (16 * Fintype.card K)) := by
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        refine this.trans ?_
        exact mul_le_mul_of_nonneg_right hsuff (by positivity)
    _ = 𝔼 r : Fin m → Bool, ind (η ≤ |rho C h j r|) * (9 / (16 * Fintype.card K)) :=
        Finset.expect_mul _ _ _
    _ ≤ _ := by
        refine Finset.expect_le_expect fun r _ => ?_
        by_cases hr : η ≤ |rho C h j r|
        · rw [ind_pos hr, one_mul]; exact hloc r hr
        · rw [ind_neg hr, zero_mul]
          exact Finset.expect_nonneg fun _ _ => ind_nonneg _

end

end Leak.Reduce
