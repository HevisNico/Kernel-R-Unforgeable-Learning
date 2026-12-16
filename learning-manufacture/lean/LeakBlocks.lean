module

public import LeakRecovery
public import ArithWeilSimplePole
public import Mathlib.Combinatorics.Colex
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Theorem 2 (§upper), the code. Blocks of rational trace words with simple poles
over binary fields of several sizes give a binary code of length `m` whose nonzero
words have weight above `t/2` as soon as `m - t > 12K√m + 2^{a₀}`. The character
sum estimate is `Arithmetic.Weil.simple_pole_bound`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

/-- Signs count zeros minus ones. -/
theorem sum_sign_eq {I : Type} [Fintype I] (w : I → F) :
    ∑ i, sign (w i) = Fintype.card I - 2 * (weight w : ℝ) := by
  have h : ∀ i, sign (w i) = 1 - 2 * (if w i ≠ 0 then (1:ℝ) else 0) := fun i => by
    by_cases hi : w i = 0 <;> simp [sign, hi]; norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, weight, sum_const, card_univ,
    nsmul_eq_mul, mul_one]

/-- A bias bound on a word of length `m` gives weight above `t/2` when `m - β > t`. -/
theorem weight_of_bias {I : Type} [Fintype I] (w : I → F) {β : ℝ} {t : ℕ}
    (hb : |∑ i, sign (w i)| ≤ β) (ht : (t:ℝ) < Fintype.card I - β) : t < 2 * weight w := by
  rw [sum_sign_eq] at hb
  have := (abs_le.mp hb).2
  exact_mod_cast (show (t:ℝ) < 2 * weight w by linarith)

section Block
variable {E : Type} [Field E] [Fintype E] [Algebra F E] {K : ℕ}

/-- The block word `z ↦ χ(Σ_j c_j (z + v_j)⁻¹)` with poles `v_j`; the inverse of zero is zero. -/
def blockWord (v : Fin K → E) (χ : Mask E) : (Fin K → E) →ₗ[F] (E → F) where
  toFun c z := χ (∑ j, c j * (z + v j)⁻¹)
  map_add' c c' := by
    funext z
    simp only [Pi.add_apply, add_mul, sum_add_distrib, map_add]
  map_smul' a c := by
    funext z
    simp only [Pi.smul_apply, smul_mul_assoc, ← smul_sum, map_smul, RingHom.id_apply]

/-- The odd-character estimate for one block: `|Σ_z (-1)^{word}| ≤ (2K-1)√q + K`. -/
theorem block_bias (v : Fin K → E) (hv : Function.Injective v) (χ : Mask E) (hχ : χ ≠ 0)
    (c : Fin K → E) (hc : c ≠ 0) :
    |∑ z, sign (blockWord v χ c z)| ≤ (2 * K - 1) * Real.sqrt (Fintype.card E) + K := by
  set s := univ.filter fun j => c j ≠ 0 with hs_def
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hc (funext fun j => by simpa using h (mem_univ j))
  have hsK : s.card ≤ K := (card_le_univ s).trans (by simp)
  have hval : ∀ z, blockWord v χ c z = χ (∑ j ∈ s, c j * (z + v j)⁻¹) := fun z => by
    simp only [blockWord, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs with h <;> simp_all
  have hpole := Arithmetic.Weil.simple_pole_bound E (Fin K) s v c χ hs
    (hv.injOn) (fun j hj => (mem_filter.mp hj).2) hχ
  rw [← sum_filter_add_sum_filter_not univ (fun z => ∀ j ∈ s, z + v j ≠ 0)]
  simp_rw [hval]
  refine (abs_add_le _ _).trans ?_
  have hbad : ((univ.filter fun z : E => ¬ ∀ j ∈ s, z + v j ≠ 0).card : ℝ) ≤ s.card := by
    have hsub : (univ.filter fun z : E => ¬ ∀ j ∈ s, z + v j ≠ 0) ⊆ s.image fun j => -v j := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and, not_forall, not_not] at hz
      obtain ⟨j, hj, hz⟩ := hz
      exact mem_image.mpr ⟨j, hj, (eq_neg_of_add_eq_zero_left hz).symm⟩
    exact_mod_cast (card_le_card hsub).trans card_image_le
  have h2 : |∑ z ∈ univ.filter (fun z : E => ¬ ∀ j ∈ s, z + v j ≠ 0),
      sign (χ (∑ j ∈ s, c j * (z + v j)⁻¹))| ≤ s.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_sign, sum_const, nsmul_eq_mul, mul_one]
    exact hbad
  have hK : (s.card : ℝ) ≤ K := by exact_mod_cast hsK
  have hq : 0 ≤ Real.sqrt (Fintype.card E) := Real.sqrt_nonneg _
  have h1 : |∑ z ∈ univ.filter (fun z : E => ∀ j ∈ s, z + v j ≠ 0),
      sign (χ (∑ j ∈ s, c j * (z + v j)⁻¹))| ≤ (2 * s.card - 1) * Real.sqrt (Fintype.card E) := by
    convert hpole using 4
  nlinarith

end Block

/-- `Σ_{a ∈ A} √(2^a) ≤ 4√M` when every `2^a ≤ M`: a geometric sum of ratio `√2`. -/
theorem sqrt_geom (A : Finset ℕ) (M : ℝ) (h : ∀ a ∈ A, (2:ℝ) ^ a ≤ M) :
    ∑ a ∈ A, Real.sqrt (2 ^ a) ≤ 4 * Real.sqrt M := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [sum_empty]; positivity
  set L := A.max' hA
  have hr : ∀ a : ℕ, Real.sqrt ((2:ℝ) ^ a) = Real.sqrt 2 ^ a := fun a => by
    rw [show (2:ℝ) ^ a = (Real.sqrt 2 ^ a) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
      Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (4:ℝ) / 3 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsub : A ⊆ range (L + 1) := fun a ha =>
    mem_range.mpr (Nat.lt_succ_of_le (A.le_max' a ha))
  have h1 : ∑ a ∈ A, Real.sqrt (2 ^ a) ≤ ∑ a ∈ range (L + 1), Real.sqrt 2 ^ a := by
    simp_rw [hr]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [geom_sum_eq (by nlinarith)] at h1
  have hL : Real.sqrt 2 ^ L ≤ Real.sqrt M := by
    rw [← hr]; exact Real.sqrt_le_sqrt (h L (A.max'_mem hA))
  have hpos : 0 < Real.sqrt 2 - 1 := by nlinarith
  refine h1.trans ?_
  rw [div_le_iff₀ hpos, pow_succ]
  have hM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  nlinarith

/-- An injective binary linear map into a space of at least the same dimension. -/
theorem exists_injective {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {n : ℕ} (h : n ≤ Module.finrank F W) :
    ∃ f : (Fin n → F) →ₗ[F] W, Function.Injective f := by
  let b := Module.finBasis F W
  have hli := b.linearIndependent.comp (Fin.castLE h) (Fin.castLE_injective h)
  refine ⟨Fintype.linearCombination F (b ∘ Fin.castLE h), ?_⟩
  intro v w hvw
  have hz : ∑ i, (v - w) i • (b ∘ Fin.castLE h) i = 0 := by
    rw [← Fintype.linearCombination_apply, map_sub, hvw, sub_self]
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hz i)

local instance fintypeGalois (k : ℕ) : Fintype (GaloisField 2 k) := Fintype.ofFinite _

theorem galois_card {k : ℕ} (hk : k ≠ 0) : Fintype.card (GaloisField 2 k) = 2 ^ k := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk]

/-- The code of §upper: for `n ≤ a₀K`, `K < 2^{a₀}` and `m - t > 12K√m + 2^{a₀}` there is a
binary linear code of length `m` and dimension `n` whose nonzero words have weight above `t/2`.
Write `m = 2^{a₀}⌊m/2^{a₀}⌋ + (m mod 2^{a₀})`; each bit `a` of the quotient gives a block over
`F_{2^{a+a₀}}`, and the remainder is filled with zeros. -/
theorem weil_code {n K a₀ m t : ℕ} (ha₀ : 1 ≤ a₀) (hn : n ≤ a₀ * K) (hKa : K < 2 ^ a₀)
    (hm : 12 * K * Real.sqrt m + 2 ^ a₀ < (m:ℝ) - t) :
    ∃ (I : Type) (_ : Fintype I) (enc : (Fin n → F) →ₗ[F] (I → F)),
      Fintype.card I = m ∧ ∀ v, v ≠ 0 → t < 2 * weight (enc v) := by
  set q0 := 2 ^ a₀ with hq0
  set A := (m / q0).bitIndices.toFinset with hA
  set pad := m % q0 with hpad
  have hcard : ∀ a : ℕ, Fintype.card (GaloisField 2 (a + a₀)) = 2 ^ (a + a₀) :=
    fun a => galois_card (by omega)
  have hpoles : ∀ a : ℕ, ∃ v : Fin K → GaloisField 2 (a + a₀), Function.Injective v := by
    intro a
    have : Fintype.card (Fin K) ≤ Fintype.card (GaloisField 2 (a + a₀)) := by
      rw [Fintype.card_fin, hcard, pow_add]
      exact hKa.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le this
    exact ⟨f, f.injective⟩
  have hmask : ∀ a : ℕ, ∃ χ : Mask (GaloisField 2 (a + a₀)), χ ≠ 0 := by
    intro a
    by_contra hall
    push Not at hall
    have := (Module.forall_dual_apply_eq_zero_iff F (1 : GaloisField 2 (a + a₀))).mp
      (fun φ => by rw [hall φ]; rfl)
    exact one_ne_zero this
  have hemb : ∀ a : ℕ, ∃ e : (Fin n → F) →ₗ[F] (Fin K → GaloisField 2 (a + a₀)),
      Function.Injective e := by
    intro a
    apply exists_injective
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      GaloisField.finrank 2 (by omega : a + a₀ ≠ 0)]
    calc n ≤ a₀ * K := hn
      _ ≤ (a + a₀) * K := Nat.mul_le_mul_right _ (by omega)
      _ = K * (a + a₀) := mul_comm _ _
  choose v hv using hpoles
  choose χ hχ using hmask
  choose e he using hemb
  let enc : (Fin n → F) →ₗ[F] (((Σ a : A, GaloisField 2 (a.1 + a₀)) ⊕ Fin pad) → F) :=
    LinearMap.pi (Sum.elim (fun p => LinearMap.proj p.2 ∘ₗ blockWord (v p.1.1) (χ p.1.1) ∘ₗ
      e p.1.1) (fun _ => 0))
  refine ⟨(Σ a : A, GaloisField 2 (a.1 + a₀)) ⊕ Fin pad, inferInstance, enc, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp_rw [hcard, pow_add]
    rw [sum_coe_sort A (fun a => 2 ^ a * 2 ^ a₀), ← sum_mul, hA,
      Finset.sum_toFinset_bitIndices_two_pow, mul_comm, Nat.div_add_mod]
  intro w hw
  have hsum : ∑ i, sign (enc w i) = ∑ a : A, ∑ z : GaloisField 2 (a.1 + a₀),
      sign (blockWord (v a.1) (χ a.1) (e a.1 w) z) + pad := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [enc, sign_zero]
  have hblock : ∀ a : A, |∑ z : GaloisField 2 (a.1 + a₀),
      sign (blockWord (v a.1) (χ a.1) (e a.1 w) z)| ≤ 3 * K * Real.sqrt (2 ^ (a.1 + a₀)) := by
    intro a
    have hb := block_bias (v a.1) (hv a.1) (χ a.1) (hχ a.1) (e a.1 w)
      (fun h0 => hw ((he a.1) (by rw [h0, map_zero])))
    rw [hcard] at hb
    have h1 : (1:ℝ) ≤ Real.sqrt (2 ^ (a.1 + a₀)) := by
      rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_two_pow
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    push_cast at hb
    nlinarith
  have hgeom := sqrt_geom A ((m / q0 : ℕ) : ℝ) (fun a ha => by
    exact_mod_cast Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp ha))
  have hsplit : ∑ a : A, 3 * K * Real.sqrt (2 ^ (a.1 + a₀)) =
      3 * K * Real.sqrt (2 ^ a₀) * ∑ a ∈ A, Real.sqrt (2 ^ a) := by
    rw [sum_coe_sort A (fun a => 3 * K * Real.sqrt (2 ^ (a + a₀))), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_add, Real.sqrt_mul (by positivity)]; ring
  have hroot : Real.sqrt (2 ^ a₀) * Real.sqrt ((m / q0 : ℕ) : ℝ) ≤ Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := Nat.mul_div_le m q0
    rw [hq0] at this ⊢
    exact_mod_cast this
  have hpadlt : (pad : ℝ) < 2 ^ a₀ := by
    have := Nat.mod_lt m (show 0 < q0 by positivity)
    exact_mod_cast this
  have hbias : |∑ i, sign (enc w i)| ≤ 12 * K * Real.sqrt m + pad := by
    rw [hsum]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0:ℝ) ≤ pad from Nat.cast_nonneg pad)]
    refine add_le_add_left ?_ (pad : ℝ)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hblock a).trans ?_)
    rw [hsplit]
    have hK0 : (0:ℝ) ≤ 3 * K * Real.sqrt (2 ^ a₀) := by positivity
    calc 3 * K * Real.sqrt (2 ^ a₀) * ∑ a ∈ A, Real.sqrt (2 ^ a)
        ≤ 3 * K * Real.sqrt (2 ^ a₀) * (4 * Real.sqrt ((m / q0 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom hK0
      _ = 12 * K * (Real.sqrt (2 ^ a₀) * Real.sqrt ((m / q0 : ℕ) : ℝ)) := by ring
      _ ≤ 12 * K * Real.sqrt m := by
          apply mul_le_mul_of_nonneg_left hroot; positivity
  apply weight_of_bias _ hbias
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at *
  have hcI : ((∑ a : A, Fintype.card (GaloisField 2 (a.1 + a₀)) + pad : ℕ) : ℝ) = m := by
    simp_rw [hcard, pow_add]
    rw [sum_coe_sort A (fun a => 2 ^ a * 2 ^ a₀), ← sum_mul, hA,
      Finset.sum_toFinset_bitIndices_two_pow, mul_comm, Nat.div_add_mod]
  rw [hcI]
  linarith

end Leak.Vector
