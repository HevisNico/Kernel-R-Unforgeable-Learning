import IrrevShareMaskHalf

/-!
# Lemma 11: masks with balanced halves

"When does shared randomness change what a graph can hide?", section "Masks for the two
large-budget constructions":

> Fix `0 < ε < 1/2`. Let `m = ck`, `n = 2m`, `d = Lk` with `c` large and `L = ⌈log(2ec)⌉ + 2`.
> Write the mask matrix as `A = (A₀ᵀ, A₁ᵀ)ᵀ` with two `m`-row halves.
>
> **Lemma 11.** For sufficiently large `c` and then large `k`, we may satisfy Lemma 7 at width
> `k` on all `n` rows and also require `||A_i u| - m/2| ≤ εm` (`i = 0, 1`, `u ≠ 0`), where `|·|`
> is Hamming weight.
>
> **Proof.** For independent fair entries the first failure probability is at most
> `(2ec)^k 2^{-d}`. For fixed `u ≠ 0` each half is uniform. Hoeffding and a union bound give a
> second failure probability at most `4 · 2^d exp(-2mε²)`. Their sum tends to zero for
> sufficiently large `c`.

The rows are `Fin 2 × Fin m` (half, index); the uniform law on matrices is the counting measure.

## Definitions
* `unbalanced m ε`: the words of `𝔽₂^m` whose weight is more than `εm` away from `m/2`.
* `depSet t`: the matrices with a dependent nonempty set of at most `t` rows.
* `halfWord i u`: the half `A_i u` of `A u`, an additive map of the matrix.
* `widthRatio c`: `L = ⌈log₂(2ec)⌉ + 2`.

## Main results
* `card_unbalanced_le` (Hoeffding): at most `2 e^{-2mε²} 2^m` words are unbalanced.
* `exists_balanced` (**Lemma 11**, finite form): if
  `∑_{j=1}^k C(2m, j) / 2^d + 4 · 2^d e^{-2mε²} < 1`, some `2m × d` matrix has every set of at
  most `k` rows independent and `||A_i u| - m/2| ≤ εm` for both halves and all `u ≠ 0`.
* `lemma11` (**Lemma 11**): for every `ε > 0` there is `c₀` such that for every `c ≥ c₀` there
  is `k₀` with the finite form holding at `m = ck`, `d = Lk` for all `k ≥ k₀`.
* `halfReset_le_asymCoinSh`, `halfReset_le_asymSh`, `lemma11_halfReset`: with these masks the
  half-reset rule bounds the largest time asymmetry on the edgeless graph from below by
  `(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`, at every range.
-/

open Finset
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Cap Irrev.Matrix Irrev.Repl.Conc

/-! ## Hoeffding for the weight of a uniform word -/

/-- The words of `𝔽₂^m` whose weight is more than `εm` away from `m/2`. -/
noncomputable def unbalanced (m : ℕ) (ε : ℝ) : Finset (Fin m → ZMod 2) :=
  {w | ε * m < |(hammingNorm w : ℝ) - m / 2|}

/-- **Hoeffding.** At most a `2 e^{-2mε²}` fraction of the words of `𝔽₂^m` are unbalanced. -/
theorem card_unbalanced_le (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (#(unbalanced m ε) : ℝ) ≤ 2 * Real.exp (-2 * m * ε ^ 2) * 2 ^ m := by
  have hμ : ∀ _ : Fin m, IsLaw (Irrev.Cap.bitLaw (1 / 2)) :=
    fun _ => Irrev.Cap.bitLaw_isLaw (by norm_num) (by norm_num)
  have h := mcdiarmid hμ (boundedDiff_hammingDist (0 : Fin m → ZMod 2)) (t := ε * m)
    (by positivity)
  rw [expect_hammingDist_bitLaw (1 / 2) (by norm_num) (by norm_num)] at h
  have hp : ∀ ω : Fin m → ZMod 2,
      prodLaw (fun _ : Fin m => Irrev.Cap.bitLaw (1 / 2)) ω = (1 / 2) ^ m := by
    intro ω
    unfold prodLaw Irrev.Cap.bitLaw
    rw [prod_congr rfl fun i _ => (by split_ifs <;> norm_num :
      (if ω i = 1 then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2)]
    simp
  have hexp : -2 * (ε * m) ^ 2 / ∑ _i : Fin m, (1 : ℝ) ^ 2 = -2 * m * ε ^ 2 := by
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · have : (0 : ℝ) < m := by exact_mod_cast hm
      field_simp
  simp only [hp, hexp, hammingDist_zero_right, hammingNorm_zero, Nat.cast_zero, mul_zero,
    add_zero, Fintype.card_fin] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have hsub : unbalanced m ε ⊆
      ({ω | ε * m ≤ |(hammingNorm ω : ℝ) - m * (1 / 2)|} : Finset (Fin m → ZMod 2)) := by
    intro w hw
    simp only [unbalanced, mem_filter, mem_univ, true_and] at hw ⊢
    rw [show (m : ℝ) * (1 / 2) = m / 2 by ring]
    exact hw.le
  have hc : (#(unbalanced m ε) : ℝ) ≤ #{ω : Fin m → ZMod 2 |
      ε * m ≤ |(hammingNorm ω : ℝ) - m * (1 / 2)|} := by
    exact_mod_cast card_le_card hsub
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  calc (#(unbalanced m ε) : ℝ) ≤ #{ω : Fin m → ZMod 2 |
        ε * m ≤ |(hammingNorm ω : ℝ) - m * (1 / 2)|} * (1 / 2) ^ m * 2 ^ m := by
        rw [mul_assoc, ← mul_pow]
        norm_num
        exact_mod_cast hc
    _ ≤ 2 * Real.exp (-2 * m * ε ^ 2) * 2 ^ m := by gcongr

/-! ## Counting matrices -/

/-- The preimage of a set under a surjective additive map has the proportional size. -/
theorem card_preimage_mul {G H F : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    [DecidableEq H] [FunLike F G H] [AddMonoidHomClass F G H] (f : F)
    (hf : Function.Surjective f) (B : Finset H) :
    #{g | f g ∈ B} * Fintype.card H = #B * Fintype.card G := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := B) (fun g hg => by simpa using hg), sum_mul,
    show #B * Fintype.card G = ∑ _b ∈ B, Fintype.card G by rw [sum_const, smul_eq_mul]]
  refine sum_congr rfl fun b hb => ?_
  rw [← card_fiber_mul_card f hf b, filter_filter]
  congr 2
  ext g
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact And.right
  · intro h
    exact ⟨h ▸ hb, h⟩

section Dep

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The matrices (as row families) with a dependent nonempty set of at most `t` rows. -/
def depSet (t : ℕ) : Finset (ι → β → ZMod 2) :=
  (smallSets (ι := ι) t).biUnion fun S => {A | ∑ i ∈ S, A i = 0}

/-- The first failure probability is at most `∑_{j=1}^t C(n, j) 2^{-d}`. -/
theorem card_depSet_mul_le (t : ℕ) :
    #(depSet (β := β) (ι := ι) t) * 2 ^ Fintype.card β ≤
      (∑ j ∈ Icc 1 t, (Fintype.card ι).choose j) * Fintype.card (ι → β → ZMod 2) := by
  calc #(depSet (β := β) (ι := ι) t) * 2 ^ Fintype.card β
      ≤ (∑ S ∈ smallSets (ι := ι) t, #{A : ι → β → ZMod 2 | ∑ i ∈ S, A i = 0}) *
          2 ^ Fintype.card β := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ _S ∈ smallSets (ι := ι) t, Fintype.card (ι → β → ZMod 2) := by
        rw [sum_mul]
        refine sum_congr rfl fun S hS => ?_
        simp only [smallSets, mem_filter, mem_univ, true_and] at hS
        exact card_rowSum_eq_zero_mul hS.1
    _ = #(smallSets (ι := ι) t) * Fintype.card (ι → β → ZMod 2) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_smallSets_le t)

theorem rowsIndependent_of_notMem {t : ℕ} {A : ι → β → ZMod 2} (hA : A ∉ depSet t) :
    RowsIndependent t (Matrix.of A) :=
  fun S hS => linearIndependent_of_sum_ne_zero A S fun P hPS hPne h0 => hA (by
    simp only [depSet, mem_biUnion, smallSets, mem_filter, mem_univ, true_and]
    exact ⟨P, ⟨hPne, (card_le_card hPS).trans hS⟩, h0⟩)

end Dep

section Halves

variable {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- The half `A_i u` of `A u`, as an additive map of the matrix (written as a row family). -/
def halfWord (i : Fin 2) (u : β → ZMod 2) :
    (Fin 2 × Fin m → β → ZMod 2) →+ (Fin m → ZMod 2) where
  toFun A r := ∑ j, A (i, r) j * u j
  map_zero' := by
    funext r
    simp
  map_add' A B := by
    funext r
    simp [add_mul, sum_add_distrib]

omit [DecidableEq β] in
theorem halfWord_apply (i : Fin 2) (u : β → ZMod 2) (A : Fin 2 × Fin m → β → ZMod 2)
    (r : Fin m) : halfWord i u A r = (Matrix.of A *ᵥ u) (i, r) := rfl

omit [DecidableEq β] in
/-- For `u ≠ 0` each half of `A u` is uniform: `A ↦ A_i u` is onto. -/
theorem halfWord_surjective {u : β → ZMod 2} (hu : u ≠ 0) (i : Fin 2) :
    Function.Surjective (halfWord (m := m) i u) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have h1 : u j₀ = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hj₀
  intro w
  refine ⟨fun v j => if v.1 = i ∧ j = j₀ then w v.2 else 0, ?_⟩
  funext r
  simp [halfWord, h1]

/-- The second failure probability: for `u ≠ 0` at most a `2 e^{-2mε²}` fraction of the
matrices make the half `A_i u` unbalanced. -/
theorem card_halfWord_unbalanced_le {u : β → ZMod 2} (hu : u ≠ 0) (i : Fin 2) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (#{A : Fin 2 × Fin m → β → ZMod 2 | halfWord i u A ∈ unbalanced m ε} : ℝ) ≤
      2 * Real.exp (-2 * m * ε ^ 2) * Fintype.card (Fin 2 × Fin m → β → ZMod 2) := by
  have h := card_preimage_mul (halfWord (m := m) i u) (halfWord_surjective hu i)
    (unbalanced m ε)
  have hR : (#{A : Fin 2 × Fin m → β → ZMod 2 | halfWord i u A ∈ unbalanced m ε} : ℝ) *
      2 ^ m = #(unbalanced m ε) * Fintype.card (Fin 2 × Fin m → β → ZMod 2) := by
    have h' : ((#{A : Fin 2 × Fin m → β → ZMod 2 | halfWord i u A ∈ unbalanced m ε} *
        Fintype.card (Fin m → ZMod 2) : ℕ) : ℝ) =
        ((#(unbalanced m ε) * Fintype.card (Fin 2 × Fin m → β → ZMod 2) : ℕ) : ℝ) := by
      rw [h]
    simpa [Fintype.card_fun, ZMod.card] using h'
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hb := card_unbalanced_le m hε
  have hN : (0 : ℝ) ≤ Fintype.card (Fin 2 × Fin m → β → ZMod 2) := Nat.cast_nonneg _
  refine le_of_mul_le_mul_right ?_ h2
  rw [hR]
  calc (#(unbalanced m ε) : ℝ) * Fintype.card (Fin 2 × Fin m → β → ZMod 2)
      ≤ 2 * Real.exp (-2 * m * ε ^ 2) * 2 ^ m * Fintype.card (Fin 2 × Fin m → β → ZMod 2) :=
        mul_le_mul_of_nonneg_right hb hN
    _ = _ := by ring

/-- **Lemma 11, finite form.** If `∑_{j=1}^k C(2m, j) 2^{-d} + 4 · 2^d e^{-2mε²} < 1`, then some
`2m × d` matrix `A = (A₀ᵀ, A₁ᵀ)ᵀ` has every set of at most `k` rows linearly independent (Lemma 7
at width `k` on all rows) and `||A_i u| - m/2| ≤ εm` for `i = 0, 1` and every `u ≠ 0`. -/
theorem exists_balanced {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) / 2 ^ Fintype.card β +
      4 * 2 ^ Fintype.card β * Real.exp (-2 * m * ε ^ 2) < 1) :
    ∃ A : Matrix (Fin 2 × Fin m) β (ZMod 2), RowsIndependent k A ∧
      ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 →
        |(#{r | (A *ᵥ u) (i, r) ≠ 0} : ℝ) - m / 2| ≤ ε * m := by
  set N := Fintype.card (Fin 2 × Fin m → β → ZMod 2)
  set d := Fintype.card β
  set D := depSet (ι := Fin 2 × Fin m) (β := β) k
  set pairs : Finset (Fin 2 × (β → ZMod 2)) := {s | s.2 ≠ 0}
  set U := pairs.biUnion fun s => {A : Fin 2 × Fin m → β → ZMod 2 |
    halfWord s.1 s.2 A ∈ unbalanced m ε}
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < 2 ^ d := by positivity
  have hD : (#D : ℝ) ≤ (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) / 2 ^ d * N := by
    have h1 := card_depSet_mul_le (ι := Fin 2 × Fin m) (β := β) k
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    have h1' : (#D : ℝ) * 2 ^ d ≤ (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) * N := by
      exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact h1'
  have hpairs : (#pairs : ℝ) ≤ 2 * 2 ^ d := by
    have : #pairs ≤ 2 * 2 ^ d := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    exact_mod_cast this
  have hU : (#U : ℝ) ≤ 4 * 2 ^ d * Real.exp (-2 * m * ε ^ 2) * N := by
    have h1 : (#U : ℝ) ≤ ∑ s ∈ pairs, (#{A : Fin 2 × Fin m → β → ZMod 2 |
        halfWord s.1 s.2 A ∈ unbalanced m ε} : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : ∑ s ∈ pairs, (#{A : Fin 2 × Fin m → β → ZMod 2 |
        halfWord s.1 s.2 A ∈ unbalanced m ε} : ℝ) ≤
        ∑ _s ∈ pairs, 2 * Real.exp (-2 * m * ε ^ 2) * N := by
      refine sum_le_sum fun s hs => ?_
      simp only [pairs, mem_filter, mem_univ, true_and] at hs
      exact card_halfWord_unbalanced_le hs s.1 hε
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (#pairs : ℝ) * (2 * Real.exp (-2 * m * ε ^ 2) * N) ≤
        2 * 2 ^ d * (2 * Real.exp (-2 * m * ε ^ 2) * N) :=
      mul_le_mul_of_nonneg_right hpairs (by positivity)
    linarith
  have hlt : #(D ∪ U) < #(univ : Finset (Fin 2 × Fin m → β → ZMod 2)) := by
    rw [card_univ]
    have h1 : (#(D ∪ U) : ℝ) ≤ #D + #U := by exact_mod_cast card_union_le D U
    have h2 : (#D : ℝ) + #U < N := by
      have := mul_lt_mul_of_pos_right h hNpos
      nlinarith
    exact_mod_cast h1.trans_lt h2
  obtain ⟨A, -, hA⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Matrix.of A, rowsIndependent_of_notMem fun h' => hA (mem_union_left _ h'),
    fun i u hu => ?_⟩
  have hnot : halfWord i u A ∉ unbalanced m ε := fun h' =>
    hA (mem_union_right _ (mem_biUnion.2 ⟨(i, u), by simp [pairs, hu], by simpa using h'⟩))
  simp only [unbalanced, mem_filter, mem_univ, true_and, not_lt] at hnot
  exact hnot

end Halves

/-! ## The asymptotic form: `m = ck`, `d = Lk` -/

/-- `L = ⌈log₂(2ec)⌉ + 2`. -/
noncomputable def widthRatio (c : ℕ) : ℕ := ⌈Real.logb 2 (2 * Real.exp 1 * c)⌉₊ + 2

theorem two_pow_widthRatio_ge {c : ℕ} (hc : 1 ≤ c) :
    4 * (2 * Real.exp 1 * c) ≤ (2 : ℝ) ^ widthRatio c := by
  have hx : 0 < 2 * Real.exp 1 * c := by positivity
  have h : 2 * Real.exp 1 * c ≤ (2 : ℝ) ^ ⌈Real.logb 2 (2 * Real.exp 1 * c)⌉₊ := by
    calc 2 * Real.exp 1 * c = (2 : ℝ) ^ (Real.logb 2 (2 * Real.exp 1 * c)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (2 * Real.exp 1 * c)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  unfold widthRatio
  rw [pow_add]
  linarith

theorem widthRatio_mul_log_lt {c : ℕ} (hc : 1 ≤ c) :
    (widthRatio c : ℝ) * Real.log 2 < Real.log (2 * Real.exp 1 * c) + 3 * Real.log 2 := by
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 * c := by
    have := Real.add_one_le_exp 1
    nlinarith
  have hx : 0 ≤ Real.logb 2 (2 * Real.exp 1 * c) := Real.logb_nonneg (by norm_num) h1
  have hceil := Nat.ceil_lt_add_one hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : Real.logb 2 (2 * Real.exp 1 * c) * Real.log 2 = Real.log (2 * Real.exp 1 * c) := by
    unfold Real.logb
    field_simp
  unfold widthRatio
  push_cast
  nlinarith

/-- **The condition of Lemma 11 holds** for sufficiently large `c` and then large `k`: with
`m = ck`, `n = 2m`, `d = Lk`, `∑_{j=1}^k C(n, j) 2^{-d} + 4 · 2^d e^{-2mε²} < 1`. -/
theorem lemma11_condition {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      (∑ j ∈ Icc 1 k, ((2 * (c * k)).choose j : ℝ)) / 2 ^ (widthRatio c * k) +
        4 * 2 ^ (widthRatio c * k) * Real.exp (-2 * (c * k : ℕ) * ε ^ 2) < 1 := by
  set a := Real.log (16 * Real.exp 1 / ε ^ 2)
  refine ⟨⌈a / ε ^ 2⌉₊ + 1, fun c hc => ?_⟩
  have hc1 : 1 ≤ c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
  have hε2 : 0 < ε ^ 2 := by positivity
  have hca : a ≤ c * ε ^ 2 := by
    have h1 : a / ε ^ 2 ≤ c := by
      have := Nat.le_ceil (a / ε ^ 2)
      have h2 : ((⌈a / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈a / ε ^ 2⌉₊ ≤ c)
      linarith
    rwa [div_le_iff₀ hε2] at h1
  have e1 : Real.log (2 * Real.exp 1 * c) + 3 * Real.log 2 = a + Real.log (c * ε ^ 2) := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity)
        (by positivity)]
    congr 1
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (c : ℝ) * ε ^ 2 by positivity)
  have hL := widthRatio_mul_log_lt hc1
  set L := widthRatio c
  set δ := 2 * c * ε ^ 2 - L * Real.log 2
  have hδ : 0 < δ := by
    simp only [δ]
    linarith
  refine ⟨⌈5 / δ⌉₊ + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkδ : 5 ≤ k * δ := by
    have h1 : 5 / δ ≤ k := by
      have := Nat.le_ceil (5 / δ)
      have h2 : ((⌈5 / δ⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌈5 / δ⌉₊ ≤ k)
      linarith
    rwa [div_le_iff₀ hδ] at h1
  -- the first failure probability
  have hT1 : (∑ j ∈ Icc 1 k, ((2 * (c * k)).choose j : ℝ)) / 2 ^ (L * k) ≤ 1 / 4 := by
    have hs := sum_choose_le (m := 2 * (c * k)) hk1 (by nlinarith)
    have e2 : ((2 * (c * k) : ℕ) : ℝ) / k = 2 * c := by
      push_cast
      field_simp
    rw [e2, ← Real.exp_one_pow, ← mul_pow] at hs
    have hpow : (4 * (2 * Real.exp 1 * c)) ^ k ≤ (2 : ℝ) ^ (L * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (two_pow_widthRatio_ge hc1) k
    have hpos : (0 : ℝ) < (4 * (2 * Real.exp 1 * c)) ^ k := by positivity
    calc (∑ j ∈ Icc 1 k, ((2 * (c * k)).choose j : ℝ)) / 2 ^ (L * k)
        ≤ (2 * c * Real.exp 1) ^ k / (4 * (2 * Real.exp 1 * c)) ^ k :=
          div_le_div₀ (by positivity) hs hpos hpow
      _ = (1 / 4) ^ k := by
          rw [← div_pow]
          congr 1
          field_simp
      _ ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the second failure probability
  have hT2 : 4 * 2 ^ (L * k) * Real.exp (-2 * (c * k : ℕ) * ε ^ 2) < 3 / 4 := by
    have e3 : (2 : ℝ) ^ (L * k) * Real.exp (-2 * (c * k : ℕ) * ε ^ 2) = Real.exp (-(k * δ)) := by
      rw [show (2 : ℝ) ^ (L * k) = Real.exp ((L * k : ℕ) * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
      congr 1
      simp only [δ]
      push_cast
      ring
    rw [mul_assoc, e3]
    have h1 := Real.add_one_le_exp (k * δ)
    have h2 : Real.exp (-(k * δ)) * Real.exp (k * δ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : 0 < Real.exp (-(k * δ)) := Real.exp_pos _
    nlinarith
  linarith

/-- **Lemma 11.** For every `ε > 0`, for sufficiently large `c` and then large `k`, with
`m = ck`, `n = 2m`, `d = Lk` and `L = ⌈log₂(2ec)⌉ + 2`, some `n × d` matrix
`A = (A₀ᵀ, A₁ᵀ)ᵀ` satisfies Lemma 7 at width `k` on all `n` rows and
`||A_i u| - m/2| ≤ εm` for `i = 0, 1` and every `u ≠ 0`. -/
theorem lemma11 {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∃ A : Matrix (Fin 2 × Fin (c * k)) (Fin (widthRatio c * k)) (ZMod 2),
        RowsIndependent k A ∧ ∀ (i : Fin 2) (u : Fin (widthRatio c * k) → ZMod 2), u ≠ 0 →
          |(#{r | (A *ᵥ u) (i, r) ≠ 0} : ℝ) - (c * k : ℕ) / 2| ≤ ε * (c * k : ℕ) := by
  obtain ⟨c₀, hc₀⟩ := lemma11_condition hε
  refine ⟨c₀, fun c hc => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ c hc
  exact ⟨k₀, fun k hk => exists_balanced hε.le (by simpa using hk₀ k hk)⟩

/-! ## Half reset with the masks of Lemma 11 -/

section Attain

variable {m : ℕ}

/-- **Half reset on the suprema.** Under the finite condition of Lemma 11 the largest time
asymmetry with coin records at budget `k` on the edgeless graph with `n = 2m` sites, under the
bit budget `d`, at any range, is at least `(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem halfReset_le_asymCoinSh (hm : 0 < m) (R : ℕ) {d k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) / 2 ^ d +
      4 * 2 ^ d * Real.exp (-2 * m * ε ^ 2) < 1)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (1 - ((2 : ℝ) ^ d)⁻¹) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) -
        Upper.logOdds p * √(d * Real.log 2 / (2 * (2 * m))) ≤
      asymCoinSh (⊥ : SimpleGraph (Fin 2 × Fin m)) p (bitBudget d) R k := by
  obtain ⟨A, hA, hbal⟩ := exists_balanced (β := Fin d) hε (by simpa using h)
  obtain ⟨P, π, hP, hc, hσ⟩ := halfReset_attains hm R hA (ε := ε) (fun i u hu => by
      have := (abs_le.1 (hbal i u hu)).1
      linarith) hp0 hp
  simp only [Fintype.card_fin] at hP hσ
  exact hσ.trans (le_asymCoinSh hp0 hp hP hc)

/-- The same lower bound for `asymSh`: coin records give `Δ_k = 0`. -/
theorem halfReset_le_asymSh (hm : 0 < m) (R : ℕ) {d k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : (∑ j ∈ Icc 1 k, ((2 * m).choose j : ℝ)) / 2 ^ d +
      4 * 2 ^ d * Real.exp (-2 * m * ε ^ 2) < 1)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (1 - ((2 : ℝ) ^ d)⁻¹) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) -
        Upper.logOdds p * √(d * Real.log 2 / (2 * (2 * m))) ≤
      asymSh (⊥ : SimpleGraph (Fin 2 × Fin m)) p (bitBudget d) R k := by
  obtain ⟨A, hA, hbal⟩ := exists_balanced (β := Fin d) hε (by simpa using h)
  obtain ⟨P, π, hP, hc, hσ⟩ := halfReset_attains hm R hA (ε := ε) (fun i u hu => by
      have := (abs_le.1 (hbal i u hu)).1
      linarith) hp0 hp
  simp only [Fintype.card_fin] at hP hσ
  exact hσ.trans (le_asymSh_of_coinRecords hp0 hp hP hc)

end Attain

/-- **Half reset, half permutation, in the regime of Lemma 11.** For every `ε > 0` and
`0 < p ≤ 1/2`, for sufficiently large `c` and then large `k`, on the edgeless graph with
`n = 2ck` sites under the bit budget `d = Lk`, at every range,
`(1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n)) ≤ asymCoinSh`. -/
theorem lemma11_halfReset {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ R : ℕ,
      (1 - ((2 : ℝ) ^ (widthRatio c * k))⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          (widthRatio c * k : ℕ) / (2 * (c * k : ℕ)) -
          Upper.logOdds p * √((widthRatio c * k : ℕ) * Real.log 2 / (2 * (2 * (c * k : ℕ)))) ≤
        asymCoinSh (⊥ : SimpleGraph (Fin 2 × Fin (c * k))) p
          (bitBudget (widthRatio c * k : ℕ)) R k := by
  obtain ⟨c₀, hc₀⟩ := lemma11_condition hε
  refine ⟨c₀ + 1, fun c hc => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ c (by omega)
  refine ⟨k₀ + 1, fun k hk R => ?_⟩
  have hck : 0 < c * k := Nat.mul_pos (by omega) (by omega)
  exact halfReset_le_asymCoinSh hck R hε.le (by simpa using hk₀ k (by omega)) hp0 hp

end Irrev.Share.Mask
