module

public import QuantSmallSampler

/-! # The explicit list of the bounded-field case and its size

Section "The bounded-field case" of the note, end of "Generating one sample". With
`η = ε/3`, `t` least with `C ≤ η q^t`, `s = (q-1) t + a`, `θ = η/5` and `δ = θ^(2^(s-1))`, the sum
of `s` independent copies of the AGHP family over an extension `K` with `n ≤ δ |K|` has the
sampling property with error `ε`. Taking `|K| = q^m` with `m` least, the list has `|K|^(2s)`
entries; for fields of bounded size this is `(n+1)^{O_{C,a,ε,q₀}(1)}`. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The least `t` with `C ≤ η q^t` (the note's `t = ⌈log_q (C/η)⌉`). -/
def tB (C η : ℝ) : ℕ :=
  if h : ∃ t : ℕ, C ≤ η * (Fintype.card F : ℝ) ^ t then Nat.find h else 0

theorem exists_tB {C η : ℝ} (hη : 0 < η) : ∃ t : ℕ, C ≤ η * (Fintype.card F : ℝ) ^ t := by
  refine ⟨⌈C / η⌉₊, ?_⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h1 : (⌈C / η⌉₊ : ℝ) ≤ (Fintype.card F : ℝ) ^ ⌈C / η⌉₊ := by
    have := Nat.lt_pow_self (n := ⌈C / η⌉₊) hq
    exact_mod_cast this.le
  calc C = η * (C / η) := by field_simp
    _ ≤ η * (⌈C / η⌉₊ : ℝ) := by gcongr; exact Nat.le_ceil _
    _ ≤ η * (Fintype.card F : ℝ) ^ ⌈C / η⌉₊ := by gcongr

theorem tB_spec {C η : ℝ} (hη : 0 < η) : C ≤ η * (Fintype.card F : ℝ) ^ tB F C η := by
  unfold tB
  split
  · rename_i h
    exact Nat.find_spec h
  · rename_i h
    exact absurd (exists_tB hη) h

theorem tB_le {C η : ℝ} (hη : 0 < η) : tB F C η ≤ ⌈C / η⌉₊ := by
  unfold tB
  split
  swap
  · exact Nat.zero_le _
  refine Nat.find_min' _ ?_
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h1 : (⌈C / η⌉₊ : ℝ) ≤ (Fintype.card F : ℝ) ^ ⌈C / η⌉₊ := by
    have := Nat.lt_pow_self (n := ⌈C / η⌉₊) hq
    exact_mod_cast this.le
  calc C = η * (C / η) := by field_simp
    _ ≤ η * (⌈C / η⌉₊ : ℝ) := by gcongr; exact Nat.le_ceil _
    _ ≤ η * (Fintype.card F : ℝ) ^ ⌈C / η⌉₊ := by gcongr

theorem one_le_tB {C η : ℝ} (hη : 0 < η) (hηC : η < C) : 1 ≤ tB F C η := by
  by_contra h
  have h0 : tB F C η = 0 := by omega
  have := tB_spec (F := F) (C := C) hη
  rw [h0, pow_zero, mul_one] at this
  linarith

/-- The degree `s = (q-1) t + a` handled by the bounded-field list. -/
def sB (F : Type*) [Field F] [Fintype F] (C : ℝ) (a : ℕ) (ε : ℝ) : ℕ :=
  (Fintype.card F - 1) * tB F C (ε / 3) + a

/-- The bias `δ = (η/5)^(2^(s-1))`. -/
def deltaB (F : Type*) [Field F] [Fintype F] (C : ℝ) (a : ℕ) (ε : ℝ) : ℝ :=
  (ε / 3 / 5) ^ 2 ^ (sB F C a ε - 1)

theorem prob_comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (S : ι → α)
    (E : Set α) : prob (S ∘ e) E = prob S E :=
  Fintype.expect_equiv e _ _ fun _ => rfl

theorem nontrivial_addChar : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : F))).mpr one_ne_zero
  exact ⟨ψ, fun h => hψ (by rw [h]; rfl)⟩

/-- The bounded-field list over any extension `K` with `n ≤ δ |K|` has the sampling property. -/
theorem samplerProp_bounded {C : ℝ} (hC : 1 ≤ C) (a : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K : Type*} [Field K] [Fintype K] [Algebra F K] (lam : K →ₗ[F] F)
    (hlam : Function.Surjective lam) (n : ℕ)
    (hK : (n : ℝ) ≤ deltaB F C a ε * Fintype.card K) :
    SamplerProp C a ε (sumFam (aghp lam n) (sB F C a ε)) := by
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  have hηC : η < C := by linarith
  set t := tB F C η
  set s := sB F C a ε
  have hs1 : 1 ≤ s := by
    have h1 := one_le_tB (F := F) hη0 hηC
    have h2 : 1 ≤ Fintype.card F - 1 := by
      have := (Fintype.one_lt_card : 1 < Fintype.card F)
      omega
    show 1 ≤ (Fintype.card F - 1) * t + a
    nlinarith
  obtain ⟨ψ, hψ⟩ := nontrivial_addChar (F := F)
  have hθ0 : 0 ≤ η / 5 := by positivity
  have hθ1 : η / 5 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    linarith
  have hKpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hbias : SmallBias ψ (aghp lam n) ((n : ℝ) / Fintype.card K) :=
    aghp_smallBias hψ lam hlam n
  have hδ : (n : ℝ) / Fintype.card K ≤ (η / 5) ^ 2 ^ (s - 1) := by
    rw [div_le_iff₀ hKpos]
    exact hK
  have h3 := samplerProp_of_lowDegree (S := sumFam (aghp lam n) s) (by linarith) (a := a)
    (tB_spec (F := F) (C := C) hη0) fun P hP =>
      sumFam_prob_ne_zero hψ (by positivity) hbias hs1 hθ0 hθ1 hδ hP |>.trans_eq (by ring)
  have : 3 * η = ε := by rw [hη]; ring
  rwa [this] at h3

/-- **Bounded-field case of Theorem `sampler`.** For fields with at most `q₀` elements there is
a list of length at most `(n+1)^K`, with `K` depending only on `C, a, ε, q₀`, that has the
sampling property with error `ε` simultaneously for all `d` and `g`. -/
theorem bounded_sampler {C : ℝ} (hC : 1 ≤ C) (a : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (q₀ : ℕ) : ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F ≤ q₀ →
      ∀ n : ℕ, 1 ≤ n → ∃ (N : ℕ) (S : Fin N → Fin n → F),
        0 < N ∧ N ≤ (n + 1) ^ K ∧ SamplerProp C a ε S := by
  set η := ε / 3 with hη
  have hη0 : 0 < η := by positivity
  have hθ0 : 0 < η / 5 := by positivity
  have hθ1 : η / 5 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    linarith
  set T := ⌈C / η⌉₊
  set s₀ := (q₀ - 1) * T + a
  set δ₀ : ℝ := (η / 5) ^ 2 ^ (s₀ - 1) with hδ₀def
  have hδ₀pos : 0 < δ₀ := by positivity
  set c₀ : ℝ := ((q₀ : ℝ) * (1 / δ₀ + 1)) ^ (2 * s₀)
  set k₀ := ⌈c₀⌉₊
  refine ⟨k₀ + 2 * s₀, fun F _ _ hq n hn => ?_⟩
  set q := Fintype.card F with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set s := sB F C a ε with hsdef
  set δ := deltaB F C a ε with hδdef
  have hs : s ≤ s₀ := by
    have ht := tB_le (F := F) (C := C) hη0
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right hq 1) ht) a
  have hδpos : 0 < δ := by rw [hδdef, deltaB]; positivity
  have hδ₀ : δ₀ ≤ δ := by
    rw [hδdef, deltaB, hδ₀def]
    exact pow_le_pow_of_le_one hθ0.le hθ1 (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hs 1))
  -- the extension degree `m`, least with `n ≤ δ q^m`
  have hm : ∃ m : ℕ, 0 < m ∧ (n : ℝ) ≤ δ * (q : ℝ) ^ m := by
    refine ⟨⌈(n : ℝ) / δ⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have h1 : ((⌈(n : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ (⌈(n : ℝ) / δ⌉₊ + 1) := by
      exact_mod_cast (Nat.lt_pow_self (n := ⌈(n : ℝ) / δ⌉₊ + 1) hq2).le
    rw [← div_le_iff₀' hδpos]
    calc (n : ℝ) / δ ≤ ⌈(n : ℝ) / δ⌉₊ := Nat.le_ceil _
      _ ≤ ((⌈(n : ℝ) / δ⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ _ := h1
  set m := Nat.find hm with hmdef
  have hm0 : 0 < m := (Nat.find_spec hm).1
  have hmK : (n : ℝ) ≤ δ * (q : ℝ) ^ m := (Nat.find_spec hm).2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmle : (q : ℝ) ^ m ≤ q * ((n : ℝ) / δ + 1) := by
    rcases Nat.lt_or_ge m 2 with h1 | h1
    · have : m = 1 := by omega
      rw [this, pow_one]
      have : (0 : ℝ) ≤ n / δ := by positivity
      nlinarith
    · have hmin := Nat.find_min hm (show m - 1 < m by omega)
      have hlt : δ * (q : ℝ) ^ (m - 1) < n := by
        by_contra hc
        exact hmin ⟨by omega, not_lt.mp hc⟩
      have hpow : (q : ℝ) ^ m = q * (q : ℝ) ^ (m - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow]
      have : (q : ℝ) ^ (m - 1) ≤ n / δ := by
        rw [le_div_iff₀ hδpos]
        linarith
      have : (0 : ℝ) ≤ n / δ := by positivity
      nlinarith
  -- the extension field
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero m := ⟨hm0.ne'⟩
  let : Fintype (FiniteField.Extension F (ringChar F) m) := Fintype.ofFinite _
  have hcardK : Fintype.card (FiniteField.Extension F (ringChar F) m) = q ^ m := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  obtain ⟨lam, hlam⟩ := exists_surjective_functional (F := F)
    (K := FiniteField.Extension F (ringChar F) m)
  have hspec := samplerProp_bounded hC a hε0 hε1 lam hlam n (by rw [hcardK]; push_cast; exact hmK)
  set ι := Fin s → FiniteField.Extension F (ringChar F) m × FiniteField.Extension F (ringChar F) m
  refine ⟨Fintype.card ι, sumFam (aghp lam n) s ∘ (Fintype.equivFin ι).symm, Fintype.card_pos,
    ?_, fun d g hg hp => by rw [prob_comp_equiv]; exact hspec d g hg hp⟩
  -- the size bound
  have hcard : Fintype.card ι = (q ^ m) ^ (2 * s) := by
    rw [Fintype.card_fun, Fintype.card_prod, hcardK, Fintype.card_fin, ← sq, ← pow_mul]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq₀ : (q : ℝ) ≤ q₀ := by exact_mod_cast hq
  have hB : (1 : ℝ) ≤ (q₀ : ℝ) * (1 / δ₀ + 1) * n := by
    have h1 : (1 : ℝ) ≤ q₀ := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      linarith
    have h2 : (1 : ℝ) ≤ 1 / δ₀ + 1 := by
      have : 0 ≤ 1 / δ₀ := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hreal : ((Fintype.card ι : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k₀ + 2 * s₀) := by
    rw [hcard]
    push_cast
    calc ((q : ℝ) ^ m) ^ (2 * s) ≤ ((q₀ : ℝ) * (1 / δ₀ + 1) * n) ^ (2 * s) := by
          gcongr
          calc (q : ℝ) ^ m ≤ q * ((n : ℝ) / δ + 1) := hmle
            _ ≤ q₀ * ((n : ℝ) / δ₀ + 1) := by
                gcongr
            _ ≤ q₀ * ((1 / δ₀ + 1) * n) := by
                gcongr
                rw [add_mul, one_div, inv_mul_eq_div, one_mul]
                linarith
            _ = (q₀ : ℝ) * (1 / δ₀ + 1) * n := by ring
      _ ≤ ((q₀ : ℝ) * (1 / δ₀ + 1) * n) ^ (2 * s₀) := by
          gcongr
      _ = c₀ * (n : ℝ) ^ (2 * s₀) := by rw [mul_pow]
      _ ≤ (k₀ : ℝ) * ((n : ℝ) + 1) ^ (2 * s₀) := by
          gcongr
          · exact Nat.le_ceil _
          · linarith
      _ ≤ ((n : ℝ) + 1) ^ k₀ * ((n : ℝ) + 1) ^ (2 * s₀) := by
          gcongr
          have h1 : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
          have h2 : (2 : ℝ) ^ k₀ ≤ ((n : ℝ) + 1) ^ k₀ := by gcongr; linarith
          linarith
      _ = ((n : ℝ) + 1) ^ (k₀ + 2 * s₀) := by rw [pow_add]
  exact_mod_cast hreal

end Quant.Small
