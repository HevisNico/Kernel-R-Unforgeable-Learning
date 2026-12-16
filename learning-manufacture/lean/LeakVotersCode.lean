import LeakBlocks
import LeakWeilPaper

/-! # A code with two distance requirements (voters.tex, §7)

A group reads `b` bits. Its `a = n + h` *fixed* bits (index and circuit description) are
protected by the rows of `H` and its `m` *random* bits by the rows of `G`:
`wt(vH) > t` for `v ≠ 0` (`long`) and `wt(vH + wG) > t/2` for `(v, w) ≠ 0` (`short`).

Construction (extending the odd-power construction of the preceding paper). Write
`s₀ = 2^{a₀} ⌊s₀/2^{a₀}⌋ + (s₀ mod 2^{a₀})`: every binary digit `e` of the quotient gives a block
over `F_q`, `q = 2^{e + a₀} ≥ 2^{a₀}`, in which `v` is injected linearly into the first `K`
coefficients and `w` (by padding) into the next `m`; the block is
`z ↦ Tr(Σ_{j<K+m} c_j z^{2j+1})`, and the remainder (blocks below `2^{a₀}`) is zero. With
`P, Q` the concatenations, `H = [I_a | P | P]` and `G = [0 | Q | Q]`.

Main results
* `two_code`: if `a ≤ a₀ K`, `8K√s₀ + 2^{a₀} < s₀ - t` and `8(K+m)√s₀ + 2^{a₀} < s₀ - t/2`,
  there are binary linear maps `P, Q` into words of length `s₀` with `wt(Pv) > t/2` for `v ≠ 0`
  and `wt(Pv + Qw) > t/4` for `(v,w) ≠ 0`. The per-block imbalance is the odd-power Weil bound
  `odd_sum_weil` (`(2K-2)√q`, resp. `(2K+2m-2)√q`); the large blocks sum to at most `4√s₀` in
  `√q` (`sqrt_geom`).
* (`LeakVotersReads.paper_long`, `paper_short`: `H = [I_a | P | P]`, `G = [0 | Q | Q]` satisfy
  (long) and (short).)
* `paper_code`: the paper's parameters `s₀ = t + ⌈20K√t⌉`, `√t ≤ 2^{a₀} ≤ 2√t`, under
  `2^{a₀} ≤ 2√t`, `K ≥ 1`, `24(K+m) + 4 ≤ √t` (the paper's `m, h = o(t^{1/4})` is more than
  enough) and `a ≤ a₀K`.
* `paper_width`: `b = a + 2s₀ ≤ 2t + (40K + 2)√t` when `a + 2 ≤ 2√t`; with `h = 0`,
  `K = ⌈3/τ⌉` this is the paper's `C_τ = 40⌈3/τ⌉ + 2`.
* `exists_a₀`, `index_fits`: a suitable `a₀` exists, and `a₀ K ≥ n + h` for
  `K = ⌈3/τ⌉ + h` once `t ≥ 2^{nτ}/2` and `n ≥ 3/τ` (the paper's `e⌈3/τ⌉ ≥ n` eventually).
-/

namespace Leak.Voters
open Finset Exposure Leak.Vector Leak.Weil
open scoped BigOperators

noncomputable section

local instance fintypeGaloisV (k : ℕ) : Fintype (GaloisField 2 k) := Fintype.ofFinite _

section Block

variable {E : Type} [Field E] [Fintype E] [Algebra F E] {a m K : ℕ}

/-- The coordinatewise embedding `F^m → E^m` (padding). -/
def padMap (m : ℕ) : (Fin m → F) →ₗ[F] (Fin m → E) :=
  LinearMap.pi fun j => (Algebra.linearMap F E) ∘ₗ LinearMap.proj j

omit [Fintype E] in
theorem padMap_injective (m : ℕ) : Function.Injective (padMap (E := E) m) := by
  intro w w' h
  funext j
  have := congr_fun h j
  simpa [padMap] using this

/-- The block word `z ↦ Tr(Σ_{j<K} (e v)_j z^{2j+1} + Σ_{j<m} (pad w)_j z^{2(K+j)+1})`. -/
def blockMap (e : (Fin a → F) →ₗ[F] (Fin K → E)) (m : ℕ) :
    (Fin a → F) × (Fin m → F) →ₗ[F] (E → F) where
  toFun p z := Algebra.trace F E (∑ j : Fin K, e p.1 j * z ^ (2 * (j : ℕ) + 1) +
    ∑ j : Fin m, padMap m p.2 j * z ^ (2 * (K + (j : ℕ)) + 1))
  map_add' p p' := by
    funext z
    simp only [Pi.add_apply]
    rw [← map_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' c p := by
    funext z
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    simp only [smul_add, smul_sum, smul_mul_assoc]

/-- The coefficient sequence of a block. -/
def blockCoef (e : (Fin a → F) →ₗ[F] (Fin K → E)) (m : ℕ) (p : (Fin a → F) × (Fin m → F))
    (j : ℕ) : E :=
  if h : j < K then e p.1 ⟨j, h⟩ else if h' : j - K < m then padMap m p.2 ⟨j - K, h'⟩ else 0

omit [Fintype E] in
theorem blockMap_eq (e : (Fin a → F) →ₗ[F] (Fin K → E)) (m : ℕ)
    (p : (Fin a → F) × (Fin m → F)) (z : E) :
    blockMap e m p z = Algebra.trace F E
      (∑ j ∈ range (K + m), blockCoef e m p j * z ^ (2 * j + 1)) := by
  simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [Finset.sum_range, Fin.sum_univ_add]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp [blockCoef, j.2]
  · refine sum_congr rfl fun j _ => ?_
    have h1 : ¬ (K + (j : ℕ) < K) := by omega
    have h2 : K + (j : ℕ) - K < m := by omega
    have h3 : (⟨K + (j : ℕ) - K, h2⟩ : Fin m) = j := Fin.ext (by simp)
    simp only [Fin.natAdd, blockCoef, h1, dite_false, h2, dite_true, h3]

omit [Fintype E] in
theorem blockMap_long (e : (Fin a → F) →ₗ[F] (Fin K → E)) (m : ℕ) (v : Fin a → F) (z : E) :
    blockMap e m (v, 0) z = Algebra.trace F E
      (∑ j ∈ range K, blockCoef e m (v, 0) j * z ^ (2 * j + 1)) := by
  rw [blockMap_eq]
  congr 1
  rw [Finset.sum_range_add]
  have : ∑ x ∈ range m, blockCoef e m (v, 0) (K + x) * z ^ (2 * (K + x) + 1) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have h1 : ¬ (K + j < K) := by omega
    simp [blockCoef, h1]
  rw [this, add_zero]

/-- **The imbalance of one block**, for a nonzero fixed part and no random part. -/
theorem block_long_bias (e : (Fin a → F) →ₗ[F] (Fin K → E)) (he : Function.Injective e)
    (m : ℕ) (v : Fin a → F) (hv : v ≠ 0) :
    |∑ z, sign (blockMap e m (v, 0) z)| ≤ 2 * (K : ℝ) * Real.sqrt (Fintype.card E) := by
  simp_rw [blockMap_long]
  have hne : e v ≠ 0 := fun h => hv (he (by rw [h, map_zero]))
  obtain ⟨j, hj⟩ : ∃ j, e v j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have h := odd_sum_weil (m := K) (blockCoef e m (v, 0)) ⟨j, j.2, by simpa [blockCoef, j.2] using hj⟩
  refine h.trans ?_
  gcongr
  linarith

/-- **The imbalance of one block**, for any nonzero label. -/
theorem block_short_bias (e : (Fin a → F) →ₗ[F] (Fin K → E)) (he : Function.Injective e)
    (m : ℕ) (p : (Fin a → F) × (Fin m → F)) (hp : p ≠ 0) :
    |∑ z, sign (blockMap e m p z)| ≤ 2 * ((K : ℝ) + m) * Real.sqrt (Fintype.card E) := by
  simp_rw [blockMap_eq]
  have hc : ∃ j < K + m, blockCoef e m p j ≠ 0 := by
    by_cases hv : p.1 = 0
    · have hw : p.2 ≠ 0 := fun hw => hp (Prod.ext hv hw)
      have hne : padMap (E := E) m p.2 ≠ 0 := fun h =>
        hw (padMap_injective m (by rw [h, map_zero]))
      obtain ⟨j, hj⟩ : ∃ j, padMap (E := E) m p.2 j ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      refine ⟨K + j, by omega, ?_⟩
      have h1 : ¬ (K + (j : ℕ) < K) := by omega
      have h2 : K + (j : ℕ) - K < m := by omega
      simp only [blockCoef, h1, dite_false, h2, dite_true]
      convert hj using 2; ext; simp
    · have hne : e p.1 ≠ 0 := fun h => hv (he (by rw [h, map_zero]))
      obtain ⟨j, hj⟩ : ∃ j, e p.1 j ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      exact ⟨j, by omega, by simpa [blockCoef, j.2] using hj⟩
  refine (odd_sum_weil _ hc).trans ?_
  gcongr
  push_cast
  linarith

end Block

/-! ### The concatenated code -/

/-- **The two-distance code.** For `a ≤ a₀ K`, `8K√s₀ + 2^{a₀} < s₀ - t` and
`8(K+m)√s₀ + 2^{a₀} < s₀ - t/2`, there are binary linear maps `P`, `Q` into words of length `s₀`
with `wt(P v) > t/2` for `v ≠ 0` and `wt(P v + Q w) > t/4` for `(v, w) ≠ 0`. -/
theorem two_code {a m K a₀ s₀ t : ℕ} (ha₀ : 1 ≤ a₀) (ha : a ≤ a₀ * K)
    (h1 : 8 * (K : ℝ) * Real.sqrt s₀ + 2 ^ a₀ < s₀ - t)
    (h2 : 8 * ((K : ℝ) + m) * Real.sqrt s₀ + 2 ^ a₀ < s₀ - t / 2) :
    ∃ (I : Type) (_ : Fintype I) (P : (Fin a → F) →ₗ[F] (I → F))
      (Q : (Fin m → F) →ₗ[F] (I → F)), Fintype.card I = s₀ ∧
      (∀ v, v ≠ 0 → t < 2 * weight (P v)) ∧
      (∀ v w, (v, w) ≠ 0 → t < 4 * weight (P v + Q w)) := by
  classical
  set q0 := 2 ^ a₀ with hq0
  set A := (s₀ / q0).bitIndices.toFinset with hA
  set pad := s₀ % q0 with hpad
  have hcard : ∀ e : ℕ, Fintype.card (GaloisField 2 (e + a₀)) = 2 ^ (e + a₀) :=
    fun e => galois_card (by omega)
  have hemb : ∀ e : ℕ, ∃ f : (Fin a → F) →ₗ[F] (Fin K → GaloisField 2 (e + a₀)),
      Function.Injective f := by
    intro e
    apply exists_injective
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      GaloisField.finrank 2 (by omega : e + a₀ ≠ 0)]
    calc a ≤ a₀ * K := ha
      _ ≤ (e + a₀) * K := Nat.mul_le_mul_right _ (by omega)
      _ = K * (e + a₀) := mul_comm _ _
  choose emb hemb using hemb
  let Φ : (Fin a → F) × (Fin m → F) →ₗ[F]
      (((Σ e : A, GaloisField 2 (e.1 + a₀)) ⊕ Fin pad) → F) :=
    LinearMap.pi (Sum.elim (fun p => LinearMap.proj p.2 ∘ₗ blockMap (emb p.1.1) m)
      (fun _ => 0))
  refine ⟨(Σ e : A, GaloisField 2 (e.1 + a₀)) ⊕ Fin pad, inferInstance,
    Φ ∘ₗ LinearMap.inl F _ _, Φ ∘ₗ LinearMap.inr F _ _, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp_rw [hcard, pow_add]
    rw [sum_coe_sort A (fun e => 2 ^ e * 2 ^ a₀), ← sum_mul, hA,
      Finset.sum_toFinset_bitIndices_two_pow, mul_comm, Nat.div_add_mod]
  -- common bookkeeping for both bounds
  all_goals
    have hgeom := sqrt_geom A ((s₀ / q0 : ℕ) : ℝ) (fun e he => by
      exact_mod_cast Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp he))
    have hsplit : ∀ c : ℝ, ∑ e : A, c * Real.sqrt (2 ^ (e.1 + a₀)) =
        c * Real.sqrt (2 ^ a₀) * ∑ e ∈ A, Real.sqrt (2 ^ e) := by
      intro c
      rw [sum_coe_sort A (fun e => c * Real.sqrt (2 ^ (e + a₀))), mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [pow_add, Real.sqrt_mul (by positivity)]; ring
    have hroot : Real.sqrt (2 ^ a₀) * Real.sqrt ((s₀ / q0 : ℕ) : ℝ) ≤ Real.sqrt s₀ := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have := Nat.mul_div_le s₀ q0
      rw [hq0] at this ⊢
      exact_mod_cast this
    have hpadlt : (pad : ℝ) < 2 ^ a₀ := by
      have := Nat.mod_lt s₀ (show 0 < q0 by positivity)
      exact_mod_cast this
    have hcI : ((∑ e : A, Fintype.card (GaloisField 2 (e.1 + a₀)) + pad : ℕ) : ℝ) = s₀ := by
      simp_rw [hcard, pow_add]
      rw [sum_coe_sort A (fun e => 2 ^ e * 2 ^ a₀), ← sum_mul, hA,
        Finset.sum_toFinset_bitIndices_two_pow, mul_comm, Nat.div_add_mod]
    have hsum : ∀ p, ∑ i, sign (Φ p i) = ∑ e : A, ∑ z : GaloisField 2 (e.1 + a₀),
        sign (blockMap (emb e.1) m p z) + pad := by
      intro p
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp [Φ, sign_zero]
    have htotal : ∀ (p : (Fin a → F) × (Fin m → F)) (c : ℝ), 0 ≤ c →
        (∀ e : A, |∑ z : GaloisField 2 (e.1 + a₀), sign (blockMap (emb e.1) m p z)| ≤
          c * Real.sqrt (2 ^ (e.1 + a₀))) →
        |∑ i, sign (Φ p i)| ≤ 4 * c * Real.sqrt s₀ + 2 ^ a₀ := by
      intro p c hc hblock
      rw [hsum]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show (0:ℝ) ≤ pad from Nat.cast_nonneg pad)]
      refine add_le_add ?_ hpadlt.le
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => hblock e).trans ?_)
      rw [hsplit]
      have hc0 : 0 ≤ c * Real.sqrt (2 ^ a₀) := by positivity
      calc c * Real.sqrt (2 ^ a₀) * ∑ e ∈ A, Real.sqrt (2 ^ e)
          ≤ c * Real.sqrt (2 ^ a₀) * (4 * Real.sqrt ((s₀ / q0 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hgeom hc0
        _ = 4 * c * (Real.sqrt (2 ^ a₀) * Real.sqrt ((s₀ / q0 : ℕ) : ℝ)) := by ring
        _ ≤ 4 * c * Real.sqrt s₀ := by
            apply mul_le_mul_of_nonneg_left hroot; positivity
  · intro v hv
    have hb : |∑ i, sign ((Φ ∘ₗ LinearMap.inl F _ _) v i)| ≤
        4 * (2 * (K : ℝ)) * Real.sqrt s₀ + 2 ^ a₀ := by
      refine htotal (v, 0) (2 * K) (by positivity) fun e => ?_
      have := block_long_bias (emb e.1) (hemb e.1) m v hv
      rw [hcard] at this; push_cast at this; exact this
    apply weight_of_bias _ hb
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at *
    rw [hcI]
    linarith
  · intro v w hvw
    have hΦ : (Φ ∘ₗ LinearMap.inl F _ _) v + (Φ ∘ₗ LinearMap.inr F _ _) w = Φ (v, w) := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]; simp
    rw [hΦ]
    have hb : |∑ i, sign (Φ (v, w) i)| ≤ 4 * (2 * ((K : ℝ) + m)) * Real.sqrt s₀ + 2 ^ a₀ := by
      refine htotal (v, w) (2 * ((K : ℝ) + m)) (by positivity) fun e => ?_
      have := block_short_bias (emb e.1) (hemb e.1) m (v, w) hvw
      rw [hcard] at this; push_cast at this; exact this
    have hwt := weight_of_bias (t := t / 2) (Φ (v, w)) hb (by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hcI]
      have : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self t 2
      linarith)
    omega

/-! ### The paper's parameters -/

/-- **The paper's code**: `s₀ = t + ⌈20K√t⌉`, blocks of size at least `2^{a₀} ≤ 2√t`, `K ≥ 1`,
`24(K + m) + 4 ≤ √t` and `a ≤ a₀ K`. -/
theorem paper_code {a m K a₀ t : ℕ} (hK : 1 ≤ K) (ha₀ : 1 ≤ a₀) (ha : a ≤ a₀ * K)
    (hhi : (2 : ℝ) ^ a₀ ≤ 2 * Real.sqrt t) (ht : 24 * ((K : ℝ) + m) + 4 ≤ Real.sqrt t) :
    ∃ (I : Type) (_ : Fintype I) (P : (Fin a → F) →ₗ[F] (I → F))
      (Q : (Fin m → F) →ₗ[F] (I → F)), Fintype.card I = t + ⌈20 * (K : ℝ) * Real.sqrt t⌉₊ ∧
      (∀ v, v ≠ 0 → t < 2 * weight (P v)) ∧
      (∀ v w, (v, w) ≠ 0 → t < 4 * weight (P v + Q w)) := by
  set s := Real.sqrt t with hs
  set S := t + ⌈20 * (K : ℝ) * s⌉₊ with hS
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs28 : 28 ≤ s := by linarith
  have hts : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg t)).symm
  have hc0 : 0 ≤ 20 * (K : ℝ) * s := by positivity
  have hcl : 20 * (K : ℝ) * s ≤ ⌈20 * (K : ℝ) * s⌉₊ := Nat.le_ceil _
  have hcu : (⌈20 * (K : ℝ) * s⌉₊ : ℝ) < 20 * (K : ℝ) * s + 1 := Nat.ceil_lt_add_one hc0
  have hSr : (S : ℝ) = t + ⌈20 * (K : ℝ) * s⌉₊ := by rw [hS]; push_cast; ring
  have hKs : 24 * (K : ℝ) * s ≤ s ^ 2 := by nlinarith
  have hSle : (S : ℝ) ≤ (3 / 2 * s) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt S ≤ 3 / 2 * s := by
    calc Real.sqrt S ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt hSle
      _ = 3 / 2 * s := Real.sqrt_sq (by positivity)
  refine two_code (s₀ := S) ha₀ ha ?_ ?_
  · have h8 : 8 * (K : ℝ) * Real.sqrt S ≤ 8 * K * (3 / 2 * s) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have hKs1 : s ≤ (K : ℝ) * s := by nlinarith
    linarith
  · have h8 : 8 * ((K : ℝ) + m) * Real.sqrt S ≤ 8 * (K + m) * (3 / 2 * s) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    have hss : s * (24 * ((K : ℝ) + m) + 4) ≤ s ^ 2 := by nlinarith
    have hKs1 : 0 < (K : ℝ) * s := by positivity
    linarith

/-- **The width**: `b = a + 2 s₀ ≤ 2t + (40K + 2)√t` when `a + 2 ≤ 2√t`. -/
theorem paper_width {a K t : ℕ} (ha : (a : ℝ) + 2 ≤ 2 * Real.sqrt t) :
    ((a + 2 * (t + ⌈20 * (K : ℝ) * Real.sqrt t⌉₊) : ℕ) : ℝ) ≤
      2 * t + (40 * K + 2) * Real.sqrt t := by
  have hc0 : 0 ≤ 20 * (K : ℝ) * Real.sqrt t := by positivity
  have hcu := Nat.ceil_lt_add_one hc0
  push_cast
  nlinarith

/-- **A block size** `√t ≤ 2^{a₀} ≤ 2√t` with `a₀ ≥ 1` exists once `t ≥ 4`. -/
theorem exists_a₀ {t : ℕ} (ht : 4 ≤ t) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ Real.sqrt t ≤ 2 ^ a₀ ∧ (2 : ℝ) ^ a₀ ≤ 2 * Real.sqrt t := by
  classical
  have hex : ∃ k : ℕ, Real.sqrt t ≤ 2 ^ k := pow_unbounded_of_one_lt _ (by norm_num) |>.imp
    fun _ h => h.le
  have h2 : (2 : ℝ) ≤ Real.sqrt t := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h0
    have h00 : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h00, pow_zero] at this
    linarith
  · have hpos : 0 < Nat.find hex := by
      by_contra h0
      have h00 : Nat.find hex = 0 := by omega
      have := Nat.find_spec hex
      rw [h00, pow_zero] at this
      linarith
    have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hlt
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    linarith

/-- **The index fits**: with `t ≥ 2^{nτ}/2` (as for `t = ⌊N^τ⌋`, `N = 2^n`), `√t ≤ 2^{a₀}`,
`a₀ ≥ 1`, `n ≥ 3/τ` and `K = ⌈3/τ⌉ + h`, the injection needs `n + h ≤ a₀ K` bits and has them. -/
theorem index_fits {n h t a₀ : ℕ} {τ : ℝ} (hτ : 0 < τ) (hn : 3 / τ ≤ n)
    (ht : (2 : ℝ) ^ ((n : ℝ) * τ) ≤ 2 * t) (hlo : Real.sqrt t ≤ 2 ^ a₀) (ha₀ : 1 ≤ a₀) :
    n + h ≤ a₀ * (⌈3 / τ⌉₊ + h) := by
  set c := 3 / τ with hc
  have hcτ : τ * c = 3 := by rw [hc]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have htle : (t : ℝ) ≤ (2 ^ a₀) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg t)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
  have hpow : (2 : ℝ) ^ ((n : ℝ) * τ) ≤ 2 ^ ((2 * a₀ + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc (2 : ℝ) ^ ((n : ℝ) * τ) ≤ 2 * t := ht
      _ ≤ 2 * (2 ^ a₀) ^ 2 := by linarith
      _ = 2 ^ (2 * a₀ + 1) := by ring
  have hle : (n : ℝ) * τ ≤ 2 * a₀ + 1 := by
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow
    exact_mod_cast this
  have hmain : (n : ℝ) ≤ a₀ * c := by
    have h1 : (n : ℝ) * τ * c ≤ (2 * a₀ + 1) * c := mul_le_mul_of_nonneg_right hle hc0
    have h2 : (n : ℝ) * τ * c = 3 * n := by rw [mul_assoc, hcτ]; ring
    nlinarith
  have hceil : (a₀ : ℝ) * c ≤ a₀ * ⌈c⌉₊ :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil c) (Nat.cast_nonneg _)
  have hn' : n ≤ a₀ * ⌈c⌉₊ := by exact_mod_cast hmain.trans hceil
  have hh : h ≤ a₀ * h := Nat.le_mul_of_pos_left h ha₀
  rw [Nat.mul_add]
  omega

end

end Leak.Voters
