import IrrevCapSatMain
import IrrevCapSatCode

/-!
# Nine sites that can be checked by hand

Paper `capacity.tex`, section "One matrix, two dynamics and a code", paragraph "Nine sites that
can be checked by hand":

> Use three successive triples on a path. On each group take the uniform word `(u, u ⊕ v, v)`
> on the even subspace `W`, using independent fair bits at its first two sites. Range three
> suffices. At `p = 0.1` each even word has probability `0.189`, each odd one `0.061`. Two
> sensors give coin records forever, yet on a complete pair the optimal equal-prior error for
> Cycle is `77/250`.

Everything is checked here with `decide` (kernel evaluation of small finite statements) and
`norm_num`.

* `nineA` is the matrix `(u, v) ↦ (u, u + v, v)`; `nineA_rowsIndependent`: any two rows are
  independent (two sensors), `mem_range_nineA_iff`: its image is the even subspace,
  `finrank_range_nineA`: `d = 2`.
* `nineNoise_eq`: the noise word at `p = 1/10` has probability `0.189` on even words and
  `0.061` on odd words.
* `bayesError J = ½ ∑ min(J, J^rev)`; `bayesError_le_orderError`: no test does better,
  `orderError_lr`: the likelihood-ratio test attains it.
* `bayesError_nine`: for Cycle on the nine sites the optimal equal-prior error on a complete
  pair of frames is exactly `77/250`.
* `nine_saturate`, `nine_records`: the hypotheses of `saturate_bounds` and `saturate_records`
  hold for this matrix (non-vacuity), and `nine_code`: its code `W^⊥` (the repetition code
  `{000, 111}` on each group) has distance `3 > 2`.
-/

namespace Irrev
namespace Cap
namespace Saturate

open Finset Real Irrev.Cyclic
open scoped _root_.Matrix

/-- The matrix of the nine-site example: `(u, v) ↦ (u, u + v, v)`. -/
def nineA : Matrix (Fin 3) (Fin 2) (ZMod 2) := !![1, 0; 1, 1; 0, 1]

/-- The parity of a word of length three. -/
def par3 : Word 3 →+ ZMod 2 where
  toFun v := v 0 + v 1 + v 2
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply]; ring

lemma par3_apply (v : Word 3) : par3 v = v 0 + v 1 + v 2 := rfl

lemma nineA_sums : ∀ P : Finset (Fin 3), P.card ≤ 2 → P.Nonempty → ∑ i ∈ P, nineA i ≠ 0 := by
  decide

/-- **Two sensors**: any two rows of `nineA` are independent. -/
theorem nineA_rowsIndependent : Irrev.Matrix.RowsIndependent 2 nineA := fun S hS =>
  Irrev.Matrix.linearIndependent_of_sum_ne_zero nineA S fun P hP hne =>
    nineA_sums P ((card_le_card hP).trans hS) hne

lemma nineA_range_dec : ∀ v : Word 3,
    (∃ U : Fin 2 → ZMod 2, nineA *ᵥ U = v) ↔ v 0 + v 1 + v 2 = 0 := by
  decide

/-- The image of `nineA` is the even subspace. -/
theorem mem_range_nineA_iff (v : Word 3) :
    v ∈ LinearMap.range nineA.mulVecLin ↔ par3 v = 0 := by
  rw [LinearMap.mem_range, par3_apply, ← nineA_range_dec]
  rfl

/-- `d = dim W = 2`. -/
theorem finrank_range_nineA : Module.finrank (ZMod 2) (LinearMap.range nineA.mulVecLin) = 2 := by
  rw [LinearMap.finrank_range_of_inj]
  · simp
  · intro U V h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp [nineA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
    funext j
    fin_cases j
    · exact h0
    · exact h2

/-! ### The noise word at `p = 1/10` -/

/-- The noise law scaled by `4000`, as a natural number. -/
def nineN (v : Word 3) : ℕ :=
  ∑ U : Fin 2 → ZMod 2, ∏ i : Fin 3, if (v - nineA *ᵥ U) i = 1 then 1 else 9

lemma nineN_eq : ∀ v : Word 3, nineN v = if v 0 + v 1 + v 2 = 0 then 756 else 244 := by
  decide

/-- The probability of a word under the noise word, by parity. -/
noncomputable def nineQ (a : ZMod 2) : ℝ := if a = 0 then 189 / 1000 else 61 / 1000

/-- **Each even word has probability `0.189`, each odd one `0.061`** (`p = 1/10`). -/
theorem nineNoise_eq (v : Word 3) :
    Irrev.Matrix.noiseLaw nineA (Irrev.Matrix.bernProd (1 / 10)) v = nineQ (par3 v) := by
  have h : Irrev.Matrix.noiseLaw nineA (Irrev.Matrix.bernProd (1 / 10)) v = (nineN v : ℝ) / 4000 := by
    simp only [Irrev.Matrix.noiseLaw, Irrev.Matrix.bernProd, nineN, Nat.cast_sum, Nat.cast_prod,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun U _ => ?_
    have hf : ∀ i, (if (v - nineA *ᵥ U) i = 1 then (1 / 10 : ℝ) else 1 - 1 / 10) =
        ((if (v - nineA *ᵥ U) i = 1 then 1 else 9 : ℕ) : ℝ) / 10 := by
      intro i
      split_ifs <;> norm_num
    simp only [hf, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  rw [h, nineN_eq, nineQ, par3_apply]
  split_ifs <;> norm_num

/-! ### The optimal equal-prior error -/

/-- The optimal error with equal priors for deciding between `J` and `J^rev`:
`½ ∑ min(J, J^rev)`. -/
noncomputable def bayesError {α : Type*} [Fintype α] (J : α × α → ℝ) : ℝ :=
  (1 / 2) * ∑ z, min (J z) (rev J z)

/-- No test does better than `bayesError`. -/
theorem bayesError_le_orderError {α : Type*} [Fintype α] (J : α × α → ℝ)
    (D : α × α → Prop) [DecidablePred D] : bayesError J ≤ orderError J D := by
  rw [bayesError, orderError, probOf, probOf, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
  by_cases h : D z
  · simp [h]
  · simp [h]

/-- The likelihood-ratio test ("forward iff `J^rev < J`") attains `bayesError`. -/
theorem orderError_lr {α : Type*} [Fintype α] (J : α × α → ℝ) :
    orderError J (fun z => rev J z < J z) = bayesError J := by
  rw [bayesError, orderError, probOf, probOf, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : rev J z < J z
  · simp [h, min_eq_right h.le]
  · push Not at h
    simp [not_lt.2 h, min_eq_left h]

/-- The parities of the six words of a pair of frames. -/
def parPair : Tri (Word 3) × Tri (Word 3) →+
    (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2) :=
  (par3.prodMap (par3.prodMap par3)).prodMap (par3.prodMap (par3.prodMap par3))

lemma par3_surjective : Function.Surjective par3 := fun a =>
  ⟨![a, 0, 0], by simp [par3_apply]⟩

lemma parPair_surjective : Function.Surjective parPair := by
  have h3 : Function.Surjective (par3.prodMap (par3.prodMap par3)) :=
    Function.Surjective.prodMap par3_surjective
      (Function.Surjective.prodMap par3_surjective par3_surjective)
  exact Function.Surjective.prodMap h3 h3

lemma card_fiber_parPair (h : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    #{z : Tri (Word 3) × Tri (Word 3) | parPair z = h} = 4096 := by
  have := Irrev.Matrix.card_fiber_mul_card parPair parPair_surjective h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin] at this
  omega

/-- The forward likelihood as a function of the parities. -/
noncomputable def nineGf (h : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)) : ℝ :=
  (1 / 512) * (nineQ (h.2.1 - h.1.2.2) * (nineQ (h.2.2.1 - h.1.1) * nineQ (h.2.2.2 - h.1.2.1)))

/-- The stationary pair law of Cycle on the nine sites. -/
noncomputable abbrev nineJ : Tri (Word 3) × Tri (Word 3) → ℝ :=
  cycJ (Irrev.Matrix.noiseLaw nineA (Irrev.Matrix.bernProd (1 / 10)))

lemma nineJ_eq (z : Tri (Word 3) × Tri (Word 3)) : nineJ z = nineGf (parPair z) := by
  simp only [nineJ, cycJ, joint, kCyc, noise3_apply, nineNoise_eq, unif, nineGf, parPair,
    AddMonoidHom.coe_prodMap, Prod.map, rot_apply, map_sub, Prod.fst_sub, Prod.snd_sub]
  simp [ZMod.card]

lemma nineJ_rev_eq (z : Tri (Word 3) × Tri (Word 3)) :
    rev nineJ z = nineGf (parPair z.swap) := nineJ_eq z.swap

lemma zmod_two_sub_table : (0 : ZMod 2) - 1 = 1 ∧ (1 : ZMod 2) - 0 = 1 ∧
    (1 : ZMod 2) - 1 = 0 ∧ (0 : ZMod 2) - 0 = 0 ∧ (1 : ZMod 2) ≠ 0 := by
  decide

/-- **The optimal equal-prior error for Cycle on a complete pair of the nine sites is
`77/250`** ("Sum the smaller of the two conditional likelihoods over `512²` pairs and divide
by `2 · 512`"). -/
theorem bayesError_nine : bayesError nineJ = 77 / 250 := by
  have hsum : ∑ z, min (nineJ z) (rev nineJ z) =
      ∑ z : Tri (Word 3) × Tri (Word 3),
        (fun h : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2) =>
          min (nineGf h) (nineGf (h.2, h.1))) (parPair z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [nineJ_eq, nineJ_rev_eq]
    rfl
  rw [bayesError, hsum, ← Finset.sum_fiberwise' univ parPair
    (fun h => min (nineGf h) (nineGf (h.2, h.1)))]
  simp only [Finset.sum_const, card_fiber_parPair, nsmul_eq_mul]
  simp only [Fintype.sum_prod_type, sum_zmod_two, nineGf, nineQ]
  obtain ⟨h1, h2, h3, h4, h5⟩ := zmod_two_sub_table
  simp only [h1, h2, h3, h4, h5, ite_true, ite_false]
  norm_num [min_def]

/-- The test of the theorem: some test (likelihood ratio) has error `77/250` and none has
less. -/
theorem nine_optimal_error :
    (∀ (D : Tri (Word 3) × Tri (Word 3) → Prop) [DecidablePred D], 77 / 250 ≤ orderError nineJ D) ∧
      orderError nineJ (fun z => rev nineJ z < nineJ z) = 77 / 250 := by
  refine ⟨fun D _ => ?_, by rw [orderError_lr, bayesError_nine]⟩
  rw [← bayesError_nine]
  exact bayesError_le_orderError nineJ D

/-! ### Non-vacuity of the hypotheses of the saturation theorems -/

/-- The hypotheses of `saturate_bounds` hold for the nine-site matrix with `η = 2/3`
(`d = 2`, `m = 3`, `p = 1/10`). -/
theorem nine_saturate_hyp :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 2 ∧
      (Module.finrank (ZMod 2) (LinearMap.range nineA.mulVecLin) : ℝ) ≤ 2 / 3 * (3 : ℕ) := by
  rw [finrank_range_nineA]
  norm_num

/-- The hypothesis of `saturate_records` holds with `k = 2`: two sensors give coin records for
both updates, forwards and backwards. -/
theorem nine_records :
    let Z : Irrev.Observer.Cfg (Fin 3 × Fin 3) → ℝ :=
      Irrev.Observer.blockLaw fun _ => Irrev.Matrix.noiseLaw nineA (Irrev.Matrix.bernProd (1 / 10))
    Irrev.Observer.KWiseFresh 2 (Irrev.Observer.addKernel id Z) ∧
      Irrev.Observer.KWiseFresh 2 (Irrev.Observer.revKernel (Irrev.Observer.addKernel id Z)) ∧
      Irrev.Observer.KWiseFresh 2
        (Irrev.Observer.addKernel ⇑(Irrev.Observer.cycleT (Fin 3)) Z) ∧
      Irrev.Observer.KWiseFresh 2
        (Irrev.Observer.revKernel (Irrev.Observer.addKernel ⇑(Irrev.Observer.cycleT (Fin 3)) Z)) :=
  (saturate_records nineA_rowsIndependent (1 / 10)).1

/-- The code of the nine-site matrix: `W^⊥ = {000, 111}` on each group, of dimension
`m - d = 1`, and every nonzero word has weight `> 2`. -/
theorem nine_code :
    Module.finrank (ZMod 2) (checkCode nineA) = 1 ∧
      ∀ c ∈ checkCode nineA, c ≠ 0 → 2 < hammingNorm c := by
  refine ⟨?_, fun c hc hc0 => lt_hammingNorm_of_mem_checkCode nineA nineA_rowsIndependent hc hc0⟩
  rw [finrank_checkCode, finrank_range_nineA]
  rfl

end Saturate
end Cap
end Irrev
