module

public import QuantSmallChanges
public import QuantSmallFlat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

/-! # From sparse supports to circuits (Corollary `general` and the binary case)

Section "From sparse supports to circuits" of the note. Fix `c`, `0 < α < 1` and `a`; put
`h = ⌊n^α⌋ + 1` and `d = n - h`. If `f` is the sum of a polynomial of degree at most `(q-1) d + a`
and at most `n^c` weighted flat indicators, and `f` differs from a value `b` on at most `q^{n^α}`
inputs, then any list with the sampling property for `C = 1`, allowance `a + k` (`k > c/(1-α)`)
and `ε = 1/64` recovers `b` by strict majority, for all `n ≥ n₀` uniformly in `q`.

The binary case: a `⊕∘AND∘⊕` circuit over `F_2` is such a sum (each middle AND tests affine
equations, an inconsistent system contributes zero, and a complemented AND changes the outer
constant). -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset Filter Topology
open scoped BigOperators Classical

universe u

/-! ### The rank estimate `n^c N_k(h-1) / N_k(n) = O(n^{c - k(1-α)})` -/

/-- The analytic part of the proof of Corollary `general`. -/
theorem ratio_le {n k : ℕ} {c α : ℝ} (hn : 0 < n) (hk1 : (k : ℝ) ≤ (n : ℝ) ^ α)
    (hk2 : 2 * k ≤ n)
    (hE : 4 ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (c + α * k - k) ≤ 1 / 8) :
    (n : ℝ) ^ c * ((⌊(n : ℝ) ^ α⌋₊ + k).choose k : ℝ) ≤ 1 / 8 * (n.choose k : ℝ) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hk2' : (2 * k : ℝ) ≤ n := by exact_mod_cast hk2
  set N : ℝ := (n : ℝ) with hNdef
  set X : ℝ := N ^ α with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN.le α
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
  have hchoose1 : ((⌊X⌋₊ + k).choose k : ℝ) ≤ 2 ^ k * X ^ k := by
    have h1 : ((⌊X⌋₊ + k).choose k : ℝ) ≤ ((⌊X⌋₊ + k : ℕ) : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow _ _
    refine h1.trans ?_
    rw [← mul_pow]
    gcongr
    push_cast
    linarith
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hchoose2 : (N / 2) ^ k / k.factorial ≤ (n.choose k : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
    gcongr
    have : ((n + 1 - k : ℕ) : ℝ) = N + 1 - k := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [this]
    linarith
  have key : N ^ (c + α * k - k) * N ^ k = N ^ c * X ^ k := by
    rw [← Real.rpow_natCast N k, ← Real.rpow_add hN, sub_add_cancel, Real.rpow_add hN,
      Real.rpow_mul hN.le, Real.rpow_natCast]
  have hE0 : 0 ≤ N ^ (c + α * k - k) := Real.rpow_nonneg hN.le _
  calc N ^ c * ((⌊X⌋₊ + k).choose k : ℝ) ≤ N ^ c * (2 ^ k * X ^ k) := by
        gcongr
    _ = (4 ^ k * (k.factorial : ℝ) * N ^ (c + α * k - k)) * ((N / 2) ^ k / k.factorial) := by
        rw [div_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        field_simp
        exact key.symm
    _ ≤ 1 / 8 * ((N / 2) ^ k / k.factorial) := by gcongr
    _ ≤ 1 / 8 * (n.choose k : ℝ) := by gcongr

/-- The asymptotic conditions on `n` used in the proof of Corollary `general`. -/
theorem eventually_params (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ)
    (hk : c < k * (1 - α)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 8 ≤ n ∧ 2 * k ≤ n ∧ (k : ℝ) ≤ (n : ℝ) ^ α ∧
      (2 : ℝ) ≤ (n : ℝ) ^ (1 - α) ∧
      4 ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (c + α * k - k) ≤ 1 / 8 := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(k * (1 - α) - c))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hK : (0 : ℝ) < 4 ^ k * k.factorial := by
    have := Nat.factorial_pos k
    positivity
  have e3 := h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * (4 ^ k * k.factorial)) by
    positivity))
  have e1 := h1.eventually_ge_atTop (k : ℝ)
  have e2 := h2.eventually_ge_atTop (2 : ℝ)
  have e4 := eventually_ge_atTop (max 8 (2 * k))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hn₀ n hn
  refine ⟨le_of_max_le_left hk4, le_of_max_le_right hk4, hk1, hk2, ?_⟩
  have hexp : c + α * k - k = -(k * (1 - α) - c) := by ring
  rw [hexp]
  have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (4 ^ k * k.factorial))).mp
    (show (n : ℝ) ^ (-(k * (1 - α) - c)) < 1 / (8 * (4 ^ k * k.factorial)) from hk3)
  have hre : 4 ^ k * (k.factorial : ℝ) * (n : ℝ) ^ (-(k * (1 - α) - c)) =
      (n : ℝ) ^ (-(k * (1 - α) - c)) * (8 * (4 ^ k * k.factorial)) / 8 := by ring
  rw [hre]
  linarith

/-- **Corollary `general` (recovering a common value)**, for any list with the sampling property
of Theorem `sampler` for `C = 1`, allowance `a + k` and `ε = 1/64` (`k > c/(1-α)` is fixed).
With `h = ⌊n^α⌋ + 1` and `d = n - h`: if `f` is the sum of a polynomial `P` of degree at most
`(q-1) d + a` and at most `n^c` weighted flat indicators, and `f` differs from `b` on at most
`q^{n^α}` inputs, the list recovers `b` by strict majority, for all `n ≥ n₀` and all fields. -/
theorem general_of_sampler (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a : ℕ) :
    ∃ k n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F : Type u) [Field F] [Fintype F] {ι : Type*} [Fintype ι]
      [Nonempty ι] (S : ι → Fin n → F), SamplerProp 1 (a + k) (1 / 64) S →
      ∀ (f P : (Fin n → F) → F) (b : F) (m : ℕ) (w : Fin m → F)
        (A : Fin m → AffineSubspace F (Fin n → F)),
        IsPolyFn ((Fintype.card F - 1) * (n - (⌊(n : ℝ) ^ α⌋₊ + 1)) + a) P →
        (m : ℝ) ≤ (n : ℝ) ^ c →
        (∀ x, f x = P x + ∑ i, w i * flatInd (A i) x) →
        ((Finset.univ.filter fun x => f x ≠ b).card : ℝ) ≤
          (Fintype.card F : ℝ) ^ ((n : ℝ) ^ α) →
        1 / 2 < prob S {x | f x = b} := by
  set k := ⌊c / (1 - α)⌋₊ + 1 with hkdef
  have hk : c < k * (1 - α) := by
    have h1 : c / (1 - α) < k := by
      rw [hkdef]
      push_cast
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - α)] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_params c hα0 hα1 k hk
  refine ⟨k, n₀, fun n hn F _ _ ι _ _ S hS f P b m w A hP hm hf hcount => ?_⟩
  obtain ⟨hn8, hn2k, hkα, h2α, hE⟩ := hn₀ n hn
  have hNpos : (0 : ℝ) < n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    linarith
  have hXnn : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hNpos.le α
  set h := ⌊(n : ℝ) ^ α⌋₊ + 1 with hh
  set d := n - h with hd
  -- `h + 3 ≤ n`, so `d ≥ 3`
  have hh3 : h + 3 ≤ n := by
    have hmul : (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) = n := by
      rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
    have hαle : 2 * (n : ℝ) ^ α ≤ n := by nlinarith
    have hfl : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le hXnn
    have : ((2 * ⌊(n : ℝ) ^ α⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : 2 * ⌊(n : ℝ) ^ α⌋₊ ≤ n := by exact_mod_cast this
    omega
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  -- the support of `g = f - b`
  set g : (Fin n → F) → F := fun x => f x - b with hgdef
  have hgsupp : probU {x | g x ≠ 0} ≤ 1 / (Fintype.card F : ℝ) ^ d := by
    rw [probU, prob_eq_card]
    have hfilt : (Finset.univ.filter fun x => id x ∈ {x | g x ≠ 0}) =
        Finset.univ.filter fun x => f x ≠ b := by
      refine Finset.filter_congr fun x _ => ?_
      simp [hgdef, sub_eq_zero]
    rw [hfilt, Fintype.card_fun, Fintype.card_fin]
    have hpow : (Fintype.card F : ℝ) ^ ((n : ℝ) ^ α) ≤ (Fintype.card F : ℝ) ^ h := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      rw [hh]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hn : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ h := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    rw [hn]
    nlinarith [hcount.trans hpow, pow_pos (show (0 : ℝ) < Fintype.card F by linarith) d]
  -- big flats are absorbed into the polynomial
  set big : Finset (Fin m) := Finset.univ.filter fun i => h ≤ Module.finrank F (A i).direction
  set small : Finset (Fin m) := Finset.univ.filter fun i => ¬ h ≤ Module.finrank F (A i).direction
  set P' : (Fin n → F) → F := fun x => P x + ∑ i ∈ big, w i * flatInd (A i) x - b with hP'
  have hP'deg : IsPolyFn ((Fintype.card F - 1) * d + a) P' := by
    refine (hP.add (IsPolyFn.sum _ fun i hi => ?_)).sub (IsPolyFn.const b)
    have hbig : h ≤ Module.finrank F (A i).direction := (Finset.mem_filter.mp hi).2
    refine ((isPolyFn_flatInd (A i)).const_mul (w i)).mono ?_
    have : n - Module.finrank F (A i).direction ≤ d := by omega
    have := Nat.mul_le_mul_left (Fintype.card F - 1) this
    omega
  set B : Set (Fin n → F) := ⋃ i ∈ small, (A i : Set (Fin n → F)) with hB
  have hgP : ∀ x, x ∉ B → g x = P' x := by
    intro x hx
    have hsmall : ∑ i ∈ small, w i * flatInd (A i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : x ∉ A i := fun hxA => hx (Set.mem_biUnion hi hxA)
      simp [flatInd, this]
    simp only [hgdef, hP', hf x]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => h ≤ Module.finrank F (A i).direction)]
    rw [show (Finset.univ.filter fun i => ¬ h ≤ Module.finrank F (A i).direction) = small from rfl,
      hsmall, add_zero]
  -- Theorem `robust`
  have hrob := robust (le_refl (1 : ℝ)) hS hgsupp hP'deg hgP
  -- the rank of the small flats
  have hrank : rhok k B ≤ 1 / 8 := by
    have hNk : (0 : ℝ) < Nk F n k := by exact_mod_cast Nk_pos n k
    rw [rhok, div_le_iff₀ hNk]
    have h1 : Module.finrank F (Vk k B) ≤ m * (⌊(n : ℝ) ^ α⌋₊ + k).choose k := by
      refine (finrank_Vk_biUnion_le small _).trans ?_
      calc ∑ i ∈ small, Module.finrank F (Vk k (A i : Set (Fin n → F)))
          ≤ ∑ _i ∈ small, (⌊(n : ℝ) ^ α⌋₊ + k).choose k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hsm : ¬ h ≤ Module.finrank F (A i).direction := (Finset.mem_filter.mp hi).2
            exact (finrank_Vk_flat_le k (A i) (by omega)).trans (Nk_le_choose _ _)
        _ ≤ m * (⌊(n : ℝ) ^ α⌋₊ + k).choose k := by
            rw [Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ ?_
            exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((Module.finrank F (Vk k B) : ℕ) : ℝ) ≤
        (m : ℝ) * ((⌊(n : ℝ) ^ α⌋₊ + k).choose k : ℝ) := by exact_mod_cast h1
    have h3 := ratio_le (by omega) hkα (by omega) hE
    have h4 : (n.choose k : ℝ) ≤ Nk F n k := by exact_mod_cast choose_le_Nk n k
    have hch : (0 : ℝ) ≤ ((⌊(n : ℝ) ^ α⌋₊ + k).choose k : ℝ) := by positivity
    calc ((Module.finrank F (Vk k B) : ℕ) : ℝ) ≤ (m : ℝ) * ((⌊(n : ℝ) ^ α⌋₊ + k).choose k : ℝ) :=
          h2
      _ ≤ (n : ℝ) ^ c * ((⌊(n : ℝ) ^ α⌋₊ + k).choose k : ℝ) := by gcongr
      _ ≤ 1 / 8 * (n.choose k : ℝ) := h3
      _ ≤ 1 / 8 * Nk F n k := by gcongr
  -- the support fraction is small
  have hqd : 1 / (Fintype.card F : ℝ) ^ d ≤ 1 / 8 := by
    have : (8 : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (Fintype.card F : ℝ) ^ d := by gcongr
    exact one_div_le_one_div_of_le (by norm_num) this
  have hSg : prob S {x | g x ≠ 0} < 1 / 2 := by
    have := (abs_le.mp hrob).2
    linarith
  have hset : {x | f x = b} = {x | g x ≠ 0}ᶜ := by
    ext x
    simp [hgdef, sub_eq_zero]
  rw [hset, prob_compl]
  linarith

/-! ### The binary case: `⊕∘AND∘⊕` circuits -/

/-- The flat tested by a middle AND gate whose inputs are the affine forms `x ↦ v ⬝ᵥ x + β`,
`(v, β) ∈ L` (inner XOR gates; a negated input is absorbed in `β`). It is empty when the system
is inconsistent. -/
def gateFlat {n : ℕ} (L : List ((Fin n → ZMod 2) × ZMod 2)) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∀ p ∈ L, p.1 ⬝ᵥ x + p.2 = 1}
  smul_vsub_vadd_mem' := fun t x y z hx hy hz p hp => by
    have h1 := hx p hp
    have h2 := hy p hp
    have h3 := hz p hp
    simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
    linear_combination t * h1 - t * h2 + h3

/-- A `⊕∘AND∘⊕` circuit over `F_2`, written from output to input: an output constant `b₀`
(`1` for a complemented output gate), and `m` middle AND gates, the `i`-th one complemented when
`ν i = 1` and testing the affine forms of `L i` (inner XOR gates; complemented inputs are
absorbed in the constants of the forms). -/
def xorAndXor {n m : ℕ} (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
    (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) (x : Fin n → ZMod 2) : ZMod 2 :=
  b₀ + ∑ i, (ν i + ((L i).map fun p => p.1 ⬝ᵥ x + p.2).prod)

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  exacts [Or.inl rfl, Or.inr rfl]

/-- Each middle AND gate tests affine equations: it computes the indicator of its flat. -/
theorem andGate_eq_flatInd {n : ℕ} (L : List ((Fin n → ZMod 2) × ZMod 2)) (x : Fin n → ZMod 2) :
    (L.map fun p => p.1 ⬝ᵥ x + p.2).prod = flatInd (gateFlat L) x := by
  induction L with
  | nil =>
    have : x ∈ gateFlat ([] : List ((Fin n → ZMod 2) × ZMod 2)) := fun p hp => by simp at hp
    simp [flatInd, this]
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hmem : x ∈ gateFlat (p :: L) ↔ p.1 ⬝ᵥ x + p.2 = 1 ∧ x ∈ gateFlat L := by
      change (∀ r ∈ p :: L, r.1 ⬝ᵥ x + r.2 = 1) ↔
        p.1 ⬝ᵥ x + p.2 = 1 ∧ ∀ r ∈ L, r.1 ⬝ᵥ x + r.2 = 1
      simp
    rcases zmod2_eq_zero_or_one (p.1 ⬝ᵥ x + p.2) with h0 | h1
    · have : x ∉ gateFlat (p :: L) := fun hx => by
        have := (hmem.mp hx).1
        rw [h0] at this
        exact zero_ne_one this
      simp [flatInd, h0, this]
    · by_cases hx : x ∈ gateFlat L
      · simp [flatInd, h1, hx, hmem.mpr ⟨h1, hx⟩]
      · have : x ∉ gateFlat (p :: L) := fun h => hx (hmem.mp h).2
        simp [flatInd, h1, hx, this]

/-- **The binary case.** For `⊕∘AND∘⊕` circuits over `F_2` with at most `n^c` middle AND gates,
any list with the sampling property for `q = 2`, `C = 1`, allowance `k` and `ε = 1/64`
recovers the bit `b` by strict majority whenever the circuit differs from `b` on at most
`2^{n^α}` inputs, for all `n ≥ n₀`; the list does not inspect the circuit. -/
theorem binary_of_sampler (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (S : ι → Fin n → ZMod 2), SamplerProp 1 k (1 / 64) S →
      ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
        (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) (b : ZMod 2),
        (m : ℝ) ≤ (n : ℝ) ^ c →
        ((Finset.univ.filter fun x => xorAndXor b₀ ν L x ≠ b).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) ^ α) →
        1 / 2 < prob S {x | xorAndXor b₀ ν L x = b} := by
  obtain ⟨k, n₀, h⟩ := general_of_sampler.{0} c hα0 hα1 0
  refine ⟨k, n₀, fun n hn ι _ _ S hS m b₀ ν L b hm hcount => ?_⟩
  rw [zero_add] at h
  refine h n hn (ZMod 2) S hS (xorAndXor b₀ ν L) (fun _ => b₀ + ∑ i, ν i) b m (fun _ => 1)
    (fun i => gateFlat (L i)) (IsPolyFn.const _) hm (fun x => ?_) ?_
  · simp only [xorAndXor, one_mul, andGate_eq_flatInd, Finset.sum_add_distrib, add_assoc]
  · rw [ZMod.card]
    exact_mod_cast hcount

end Quant.Small
