import IrrevCyclicTest
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# The noise word of the saturating construction

Paper *How much irreversibility can local observations miss?*
(`papers/local-arrow-of-time/capacity.tex`), Theorem 1 and the sections "One matrix, two
dynamics and a code" and "Approaching both limits with one process".

The noise word `q` on `𝔽₂^m` is the law of `A U ⊕ E` with `U` a uniform source vector and `E`
independent flips of rate `p`.  Since `A U` is uniform on `W = im A`, `q` is a uniform word of
the subspace `W` followed by the flips (`wNoise W p`; the matrix form is identified with it in
`IrrevCapSatMain`).  This file proves

* the constants: `ell p = ℓ = log₂((1-p)/p)`, `capGamma p = Γ = (1/2 - p) ℓ`,
  `capC1 p = C₁ = 1 - H_b(p)`, and the identity `Γ = D(b_p ‖ u) + D(u ‖ b_p)` stated after
  Theorem 1, with `D(b_p ‖ u) = C₁` (`capGamma_eq`, `kl_bern_unif`);
* the entropy of the noise word, `m H_b(p) ≤ H(q) ≤ d + m H_b(p)` with `d = dim W`
  (`ent_wNoise_ge`, `ent_wNoise_le`): the ideal word uses at most `d` bits;
* the Jensen bound for the reverse cross term, `D(λ ‖ q) ≤ m D(u ‖ b_p)` (`kl_unif_wNoise_le`),
  where `λ` is the uniform law on `𝔽₂^m`.

All information quantities are in bits (`Real.logb 2`), as in the paper and in `Irrev.Cyclic`.
-/

namespace Irrev
namespace Cap

open Finset Real Irrev.Cyclic

/-! ### The constants `ℓ`, `Γ`, `C₁` -/

/-- `ℓ = log₂((1-p)/p)`, the log-likelihood ratio of one flip. -/
noncomputable def ell (p : ℝ) : ℝ := logb 2 ((1 - p) / p)

/-- `Γ = (1/2 - p) log₂((1-p)/p)`, the limit of hidden time asymmetry per active site. -/
noncomputable def capGamma (p : ℝ) : ℝ := (1 / 2 - p) * ell p

/-- `C₁ = 1 - H_b(p)`, the limit of hidden memory per active site. -/
noncomputable def capC1 (p : ℝ) : ℝ := 1 - binEnt p

namespace Saturate

lemma ell_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ell p = logb 2 (1 - p) - logb 2 p :=
  logb_div (by linarith) h0.ne'

lemma ell_nonneg {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) : 0 ≤ ell p :=
  logb_nonneg one_lt_two (by rw [le_div_iff₀ h0]; linarith)

lemma unif_zmod_two (a : ZMod 2) : unif (ZMod 2) a = 2⁻¹ := by
  simp [unif, ZMod.card]

lemma logb_two_inv' : logb 2 (2⁻¹ : ℝ) = -1 := by
  rw [logb_inv, logb_self_eq_one one_lt_two]

/-- `D(b_p ‖ u) = 1 - H_b(p) = C₁`. -/
lemma kl_bern_unif {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    kl (bern p) (unif (ZMod 2)) = capC1 p := by
  rw [kl, sum_zmod_two]
  simp only [unif_zmod_two, bern_zero, bern_one]
  rw [capC1, binEnt, logb_div (by linarith) (by norm_num), logb_div h0.ne' (by norm_num),
    logb_two_inv']
  ring

/-- `D(u ‖ b_p) = -1 - (log₂(1-p) + log₂ p)/2`. -/
lemma kl_unif_bern {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    kl (unif (ZMod 2)) (bern p) = -1 - (logb 2 (1 - p) + logb 2 p) / 2 := by
  rw [kl, sum_zmod_two]
  simp only [unif_zmod_two, bern_zero, bern_one]
  rw [logb_div (by norm_num) (by linarith), logb_div (by norm_num) h0.ne', logb_two_inv']
  ring

/-- **The statistical meaning of `Γ`** (after Theorem 1): `Γ = D(b_p ‖ u) + D(u ‖ b_p)`. -/
theorem capGamma_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    capGamma p = kl (bern p) (unif (ZMod 2)) + kl (unif (ZMod 2)) (bern p) := by
  rw [kl_bern_unif h0 h1, kl_unif_bern h0 h1, capGamma, ell_eq h0 h1, capC1, binEnt]
  ring

/-- `Γ = C₁ + D(u ‖ b_p)`. -/
lemma capGamma_eq_add {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    capGamma p = capC1 p + kl (unif (ZMod 2)) (bern p) := by
  rw [capGamma_eq h0 h1, kl_bern_unif h0 h1]

/-! ### Cross entropy of product laws -/

section Prod
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- Cross entropy of i.i.d. products: `∑ b^{⊗ι}(e) log₂ c^{⊗ι}(e) = |ι| ∑ b(a) log₂ c(a)`. -/
lemma sum_prodLaw_mul_logb_prodLaw {b c : A → ℝ} (hb : ∑ a, b a = 1) (hc : ∀ a, 0 < c a) :
    ∑ e : ι → A, prodLaw b e * logb 2 (prodLaw c e) =
      Fintype.card ι * ∑ a, b a * logb 2 (c a) := by
  have hlog : ∀ e : ι → A, logb 2 (prodLaw c e) = ∑ i, logb 2 (c (e i)) :=
    fun e => logb_prod _ _ fun i _ => (hc (e i)).ne'
  have hm : ∀ j : ι, ∑ e : ι → A, prodLaw b e * logb 2 (c (e j)) = ∑ a, b a * logb 2 (c a) :=
    fun j => sum_prodLaw_mul_apply hb j (fun a => logb 2 (c a))
  simp only [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- Divergence of i.i.d. products: `D(b^{⊗ι} ‖ c^{⊗ι}) = |ι| D(b ‖ c)`. -/
lemma kl_prodLaw {b c : A → ℝ} (hb : IsLaw b) (hbpos : ∀ a, 0 < b a) (hc : ∀ a, 0 < c a) :
    kl (prodLaw (ι := ι) b) (prodLaw c) = Fintype.card ι * kl b c := by
  have h1 : kl (prodLaw (ι := ι) b) (prodLaw c) = ∑ e : ι → A, prodLaw b e * logb 2 (prodLaw b e)
      - ∑ e : ι → A, prodLaw b e * logb 2 (prodLaw c e) := by
    rw [kl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [logb_div (prodLaw_pos hbpos e).ne' (prodLaw_pos hc e).ne']
    ring
  have h2 : kl b c = ∑ a, b a * logb 2 (b a) - ∑ a, b a * logb 2 (c a) := by
    rw [kl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [logb_div (hbpos a).ne' (hc a).ne']
    ring
  rw [h1, h2, sum_prodLaw_mul_logb_prodLaw hb.2 hbpos, sum_prodLaw_mul_logb_prodLaw hb.2 hc]
  ring

end Prod

/-! ### The noise word `q` -/

variable {m : ℕ}

/-- The uniform law on `𝔽₂^m` is the product of fair bits. -/
lemma unif_word_eq_prodLaw : unif (Word m) = prodLaw (unif (ZMod 2)) := by
  funext v
  simp [unif, prodLaw, ZMod.card]

lemma unif_word_apply (v : Word m) : unif (Word m) v = ((2 : ℝ) ^ m)⁻¹ := by
  simp [unif, ZMod.card]

lemma logb_unif_word (v : Word m) : logb 2 (unif (Word m) v) = -m := by
  rw [unif_word_apply, logb_inv, logb_pow, logb_self_eq_one one_lt_two, mul_one]

/-- `D(λ ‖ flips) = m D(u ‖ b_p)`. -/
lemma kl_unif_flipLaw {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    kl (unif (Word m)) (flipLaw m p) = m * kl (unif (ZMod 2)) (bern p) := by
  rw [unif_word_eq_prodLaw, flipLaw,
    kl_prodLaw isLaw_unif (fun a => unif_pos a) (bern_pos h0 h1), Fintype.card_fin]

/-- The noise word: a uniform word of the subspace `W ⊆ 𝔽₂^m` followed by independent flips of
rate `p`.  This is the law of `A U ⊕ E` for any matrix `A` with image `W`
(`IrrevCapSatMain.noiseLaw_eq_wNoise`). -/
noncomputable def wNoise (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] (p : ℝ) :
    Word m → ℝ :=
  codeNoise (fun w : W => (w : Word m)) p

section WNoise
variable (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]

lemma wNoise_apply (p : ℝ) (v : Word m) :
    wNoise W p v = ∑ w : W, (Fintype.card W : ℝ)⁻¹ * flipLaw m p (v - w) := rfl

lemma isLaw_wNoise {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (wNoise W p) :=
  isLaw_codeNoise _ h0 h1

lemma wNoise_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (v : Word m) : 0 < wNoise W p v :=
  codeNoise_pos _ h0 h1 v

lemma card_subspace_eq : (Fintype.card W : ℝ) = 2 ^ Module.finrank (ZMod 2) W := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  push_cast
  ring

lemma logb_card_subspace : logb 2 (Fintype.card W : ℝ) = Module.finrank (ZMod 2) W := by
  rw [card_subspace_eq, logb_pow, logb_self_eq_one one_lt_two, mul_one]

/-- Upper half of the entropy estimate: `H(q) ≤ d + m H_b(p)`, `d = dim W` ("the ideal noise
word uses at most `d` bits of entropy", before (13)). -/
theorem ent_wNoise_le {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    ent (wNoise W p) ≤ Module.finrank (ZMod 2) W + m * binEnt p := by
  have := ent_codeNoise_le (fun w : W => (w : Word m)) h0 h1
  rwa [logb_card_subspace] at this

end WNoise

/-- Lower half of the entropy estimate, for any mixture of translates of the flips:
`m H_b(p) ≤ H(q)` (the flips stay independent of the ideal word). -/
theorem ent_codeNoise_ge {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Word m) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) : m * binEnt p ≤ ent (codeNoise c p) := by
  set q := codeNoise c p with hqdef
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hq : IsLaw q := isLaw_codeNoise c h0.le h1.le
  have hqpos : ∀ z, 0 < q z := codeNoise_pos c h0 h1
  have hfl : IsLaw (flipLaw m p) := isLaw_flipLaw h0.le h1.le
  have hf : ∀ i, IsLaw (fun z => flipLaw m p (z - c i)) := fun i =>
    ⟨fun z => hfl.1 _, by rw [sum_sub_right_G (flipLaw m p) (c i)]; exact hfl.2⟩
  have hkl : ∀ i, 0 ≤ kl (fun z => flipLaw m p (z - c i)) q := fun i => kl_nonneg (hf i) hq hqpos
  have hent : ∀ i, ∑ z, flipLaw m p (z - c i) * logb 2 (flipLaw m p (z - c i)) =
      -(m * binEnt p) := by
    intro i
    rw [sum_sub_right_G (fun z => flipLaw m p z * logb 2 (flipLaw m p z)) (c i),
      ← ent_flipLaw h0 h1, ent, neg_neg]
  have hkl' : ∀ i, kl (fun z => flipLaw m p (z - c i)) q =
      -(m * binEnt p) - ∑ z, flipLaw m p (z - c i) * logb 2 (q z) := by
    intro i
    rw [← hent i, kl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [logb_div (flipLaw_pos h0 h1 _).ne' (hqpos z).ne']
    ring
  have key : ∑ i, N⁻¹ * kl (fun z => flipLaw m p (z - c i)) q = ent q - m * binEnt p := by
    simp only [hkl', mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ z, ∑ i, N⁻¹ * (flipLaw m p (z - c i) * logb 2 (q z)) = q z * logb 2 (q z) := by
      intro z
      rw [hqdef, codeNoise, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [this, ent, ← hN]
    field_simp
    ring
  have : 0 ≤ ∑ i, N⁻¹ * kl (fun z => flipLaw m p (z - c i)) q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (inv_nonneg.2 hNpos.le) (hkl i)
  linarith

/-- `m H_b(p) ≤ H(q)` for the noise word. -/
theorem ent_wNoise_ge (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) : m * binEnt p ≤ ent (wNoise W p) :=
  ent_codeNoise_ge _ h0 h1

/-- Jensen for `log₂`: `∑ wᵢ log₂ xᵢ ≤ log₂ ∑ wᵢ xᵢ` for positive `xᵢ` and weights summing to
one. -/
lemma sum_mul_logb_le_logb_sum {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, w i * logb 2 (x i) ≤ logb 2 (∑ i ∈ s, w i * x i) := by
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw hw1 (fun i hi => hx i hi)
  simp only [smul_eq_mul] at h
  simp only [logb, ← Finset.sum_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right h (log_pos one_lt_two).le

/-- **The Jensen bound for the reverse cross term** ("The reverse cross entropy approaches the
Jensen bound"): for every mixture of translates of the flips, `D(λ ‖ q) ≤ m D(u ‖ b_p)`. -/
theorem kl_unif_codeNoise_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Word m) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) :
    kl (unif (Word m)) (codeNoise c p) ≤ m * kl (unif (ZMod 2)) (bern p) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hlam : ∀ v : Word m, 0 < unif (Word m) v := fun v => unif_pos v
  -- pointwise Jensen
  have hpt : ∀ v : Word m, ∑ i, N⁻¹ * logb 2 (flipLaw m p (v - c i)) ≤
      logb 2 (codeNoise c p v) := by
    intro v
    refine sum_mul_logb_le_logb_sum univ (fun i _ => inv_nonneg.2 hNpos.le) ?_
      (fun i _ => flipLaw_pos h0 h1 _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, mul_inv_cancel₀ hNpos.ne']
  -- the divergence of `λ` from each translate is that from the flips
  have htr : ∀ i, ∑ v, unif (Word m) v * logb 2 (flipLaw m p (v - c i)) =
      ∑ v, unif (Word m) v * logb 2 (flipLaw m p v) := by
    intro i
    have := Equiv.sum_comp (Equiv.subRight (c i))
      (fun v => unif (Word m) v * logb 2 (flipLaw m p v))
    simp only [Equiv.subRight_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [unif]
  have hklf : kl (unif (Word m)) (flipLaw m p) = ∑ v, unif (Word m) v * logb 2 (unif (Word m) v)
      - ∑ v, unif (Word m) v * logb 2 (flipLaw m p v) := by
    rw [kl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [logb_div (hlam v).ne' (flipLaw_pos h0 h1 v).ne']
    ring
  have hklq : kl (unif (Word m)) (codeNoise c p) =
      ∑ v, unif (Word m) v * logb 2 (unif (Word m) v)
        - ∑ v, unif (Word m) v * logb 2 (codeNoise c p v) := by
    rw [kl, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [logb_div (hlam v).ne' (codeNoise_pos c h0 h1 v).ne']
    ring
  have hcross : ∑ v, unif (Word m) v * logb 2 (flipLaw m p v) ≤
      ∑ v, unif (Word m) v * logb 2 (codeNoise c p v) := by
    calc ∑ v, unif (Word m) v * logb 2 (flipLaw m p v)
        = ∑ i, N⁻¹ * ∑ v, unif (Word m) v * logb 2 (flipLaw m p (v - c i)) := by
          simp only [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← mul_assoc,
            mul_inv_cancel₀ hNpos.ne', one_mul]
      _ = ∑ v, unif (Word m) v * ∑ i, N⁻¹ * logb 2 (flipLaw m p (v - c i)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ∑ v, unif (Word m) v * logb 2 (codeNoise c p v) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (hlam v).le
  rw [← kl_unif_flipLaw h0 h1, hklq, hklf]
  linarith

/-- `D(λ ‖ q) ≤ m D(u ‖ b_p)` for the noise word. -/
theorem kl_unif_wNoise_le (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) :
    kl (unif (Word m)) (wNoise W p) ≤ m * kl (unif (ZMod 2)) (bern p) :=
  kl_unif_codeNoise_le _ h0 h1

end Saturate
end Cap
end Irrev
