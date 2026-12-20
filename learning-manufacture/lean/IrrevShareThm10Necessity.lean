import IrrevShareThm10Parity
import IrrevCapTheorem

/-!
# Necessity of `b_k = o(k)` for memory on paths

"When does shared randomness change what a graph can hide?", sections "Paths with a strict limit on
every draw" and "Completion of Theorem 1":

> Fix `δ > 0` and infinitely many widths with `b_k ≥ δk`. [...] Choose large integers `c, L` with
> `log(ec) < L` and `L/c < C₁`. [...] Fix an integer `r ≥ max(1, L/δ)` and set
> `t = ⌊k/r⌋, m = ct, d = Lt ≤ b_k, n = (r + 1)m.`
>
> Failure of `b_k = o(k)` allows the fair-bit path example of Sections path–records under every
> price, since a uniform word has the same entropy at every order.

The rule of `IrrevShareThm10Parity` is realized as a shared system: given the common word `U`,
each input lamp copies its own fresh fair bit and each output lamp writes `T(x)_i ⊕ z_i ⊕ (AU)_i`
(`parDyn`), then the final flips act. On the path with `m` blocks of `r + 1` consecutive sites
(`pathBlocks`, the output last in its block) each output lamp sees its inputs at range `r`.

The construction uses `m = 2ct` blocks and `d = Lt` bits with `L = widthRatio c`, as in
`IrrevShareMaskLemma11`; `c` is chosen with `L/(2c) < C₁`. The range `r` is fixed before `k`
grows, so the memory stays at least `(C₁ - L/(2c))/(r + 1) > 0` along the budget subsequence.

## Main results
* `isSharedSystem_parKernel`, `le_memSh_parity`: the rule is a shared system on every graph where
  each output lamp sees the inputs of its block, and `memSh ≥ (C₁ - d/m)/(r + 1)` there.
* `le_memSh_path_parity`: the same on the path with `m (r + 1)` sites at range `r`.
* `memory_necessity`: if the budgets allow `δk` fair bits for infinitely many `k`, the memory of
  the paths does not vanish: at some range its `limsup` is positive.
* `memory_necessity_bits`, `memory_necessity_entropy`: for the bit budget and for every entropy
  budget, `b_k ≥ δk` infinitely often (`b_k ≠ o(k)`) keeps the memory of the paths positive.
-/

noncomputable section

open Finset Filter Topology
open scoped ENNReal Matrix

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

/-! ### The rule as a shared system -/

section Shared

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {r : ℕ}
  (e : V ≃ (ι × Fin r) ⊕ ι) {G : SimpleGraph V} {R : ℕ}

/-- Rule (path) with a fixed common word: each input lamp copies its own fresh fair bit, each
output lamp `i` writes `T(x)_i ⊕ c_i`. -/
def parDyn (hloc : ∀ i j, InBall G R (e.symm (.inr i)) (e.symm (.inl (i, j))))
    (c : ι → ZMod 2) : LocalDynamics G R where
  W := ZMod 2
  μ _ _ := 1 / 2
  μ_nonneg _ _ := by norm_num
  μ_sum _ := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  f v x u := bz.symm (Sum.elim (fun _ => u v) (fun i => par e (cz x) i + c i) (e v))
  isLocal v := by
    intro x x' u u' hx hu
    rcases hv : e v with ij | i
    · simp only [Sum.elim_inl]
      rw [hu v (mem_ball_self G R v)]
    · simp only [Sum.elim_inr]
      have hv' : v = e.symm (.inr i) := by rw [← hv, Equiv.symm_apply_apply]
      have h : par e (cz x) i = par e (cz x') i := by
        unfold par
        refine sum_congr rfl fun j _ => ?_
        have hj : e.symm (.inl (i, j)) ∈ ball G R v := by
          rw [mem_ball, hv']
          exact hloc i j
        simp only [cz_apply, hx _ hj]
      rw [h]

theorem bern_sum_sub (p : ℝ) (b : ZMod 2) :
    ∑ a : ZMod 2, (if b - a = 1 then p else 1 - p) = 1 := by
  rcases (show b = 0 ∨ b = 1 by revert b; decide) with rfl | rfl <;>
    simp [Observer.sum_zmod_two]

omit [DecidableEq ι] in
/-- The kernel of `parDyn` with final flips: fair bits on the inputs, independent flips of
`T(x) ⊕ c` on the outputs. -/
theorem flipDyn_parDyn_kernel (hloc : ∀ i j, InBall G R (e.symm (.inr i)) (e.symm (.inl (i, j))))
    (c : ι → ZMod 2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Config V) :
    (Upper.flipDyn (parDyn e hloc c) p hp0 hp1).kernel x y =
      ((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ *
        Irrev.Matrix.bernProd p (outPart e (cz y) - par e (cz x) - c) := by
  rw [Upper.flipDyn_kernel]
  unfold LocalDynamics.kernel
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  set g : V → ZMod 2 → ℝ := fun v a =>
    if cz y v - Sum.elim (fun _ => a) (fun i => par e (cz x) i + c i) (e v) = 1 then p
    else 1 - p with hg
  have hterm : ∀ u : V → ZMod 2, (parDyn e hloc c).weight u *
      Upper.flipLaw p ((parDyn e hloc c).out x u) y =
      (1 / 2 : ℝ) ^ Fintype.card V * ∏ v, g v (u v) := by
    intro u
    unfold LocalDynamics.weight
    rw [flipLaw_eq_bernProd]
    simp only [parDyn, prod_const, card_univ, Irrev.Matrix.bernProd, Pi.sub_apply, hg,
      LocalDynamics.out, cz_apply, Equiv.apply_symm_apply]
    rfl
  refine (Fintype.sum_congr _ (fun u : V → ZMod 2 => (1 / 2 : ℝ) ^ Fintype.card V *
    ∏ v, g v (u v)) hterm).trans ?_
  rw [← mul_sum, ← Fintype.prod_sum]
  have he : ∏ v, ∑ a, g v a = ∏ ω, ∑ a, g (e.symm ω) a :=
    e.prod_comp (fun ω => ∑ a, g (e.symm ω) a) |>.symm.trans (by simp) |>.symm
  rw [he, Fintype.prod_sum_type]
  have hin : ∀ ij : ι × Fin r, ∑ a, g (e.symm (.inl ij)) a = 1 := by
    intro ij
    simp only [hg, Equiv.apply_symm_apply, Sum.elim_inl]
    exact bern_sum_sub p _
  have hout : ∀ i, ∑ a, g (e.symm (.inr i)) a =
      2 * (if (outPart e (cz y) - par e (cz x) - c) i = 1 then p else 1 - p) := by
    intro i
    simp only [hg, Equiv.apply_symm_apply, Sum.elim_inr, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, Pi.sub_apply, outPart, sub_sub]
    norm_num
  simp only [hin, hout, prod_const_one, one_mul, prod_mul_distrib, prod_const, card_univ]
  unfold Irrev.Matrix.bernProd
  rw [card_eq_of_blocks e, pow_add]
  simp only [one_div, inv_pow]
  field_simp

/-- **Rule (path) is a shared system.** If each output lamp sees the inputs of its block within
range `R`, the rule `Y_O = T(X) ⊕ z ⊕ AU ⊕ E_O` with renewed inputs is a system of the shared
model at range `R` under the bit budget `d = |β|`, with the uniform stationary law. -/
theorem isSharedSystem_parKernel
    (hloc : ∀ i j, InBall G R (e.symm (.inr i)) (e.symm (.inl (i, j)))) (hr : 0 < r)
    {β : Type} [Fintype β] [DecidableEq β] (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSharedSystem G R p (bitBudget (Fintype.card β)) (boolKernel (parL e z)
      (parQ e (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))) uniformLaw := by
  set d := Fintype.card β
  let E := Fintype.equivFin (β → ZMod 2)
  set N := Fintype.card (β → ZMod 2)
  have hN : (N : ℝ) = 2 ^ d := by
    simp only [N, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, d]
  refine ⟨N, fun _ => ((2 : ℝ) ^ d)⁻¹,
    fun s => (Upper.flipDyn (parDyn e hloc (z + A *ᵥ E.symm s)) p hp0 hp1).kernel,
    ⟨fun _ => by positivity, ?_⟩, ?_, fun s => ⟨_, hp0, hp1, rfl⟩, ?_,
    isStationary_parKernel e hr z (isLaw_noise A hp0 hp1)⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
    exact mul_inv_cancel₀ (by positivity)
  · intro s
    refine ⟨1, ?_⟩
    rw [Nat.floor_natCast, Nat.cast_one, one_div]
  · intro x y
    simp only [flipDyn_parDyn_kernel]
    rw [show (∑ s, ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ *
        Irrev.Matrix.bernProd p (outPart e (cz y) - par e (cz x) - (z + A *ᵥ E.symm s)))) =
        ∑ U, ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ *
          Irrev.Matrix.bernProd p (outPart e (cz y) - par e (cz x) - (z + A *ᵥ U))) from
      E.symm.sum_comp (fun U => ((2 : ℝ) ^ d)⁻¹ * (((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ *
        Irrev.Matrix.bernProd p (outPart e (cz y) - par e (cz x) - (z + A *ᵥ U))))]
    unfold boolKernel parQ Irrev.Matrix.noiseLaw
    rw [outPart_sub_parL, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    have h : outPart e (cz y) - par e (cz x) - (z + A *ᵥ U) =
        outPart e (cz y) - z - par e (cz x) - A *ᵥ U := by abel
    rw [h]
    ring

/-- **Eq. (memory) for `memSh`.** If each output lamp sees the inputs of its block within range
`R`, `k < (t + 1) r` and Lemma 7 holds at width `t` with `d` bits on the `m` outputs, then
`(C₁ - d/m)/(r + 1) ≤ memSh` at budget `k`. -/
theorem le_memSh_parity [Nonempty ι]
    (hloc : ∀ i j, InBall G R (e.symm (.inr i)) (e.symm (.inl (i, j)))) (hr : 0 < r)
    {k t : ℕ} (hk : k < (t + 1) * r) {d : ℕ}
    (hdt : ∑ j ∈ Icc 1 t, (Fintype.card ι).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (capAlpha 1 p - d / Fintype.card ι) / (r + 1) ≤ memSh G p (bitBudget d) R k := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := ι) (β := Fin d) (t := t)
    (by simpa only [Fintype.card_fin] using hdt)
  have hP := isSharedSystem_parKernel e hloc hr A 0 hp0.le hp1.le
  have hc := coinRecords_parKernel e hr hk 0 (kWiseUniform_noiseLaw hA p)
  have hm := memoryRate_parKernel e hr A 0 hp0 hp1
  simp only [Fintype.card_fin] at hP hm
  exact hm.trans (le_csSup (bddAbove_memSh hp0 hp1) ⟨_, uniformLaw, hP, hc, rfl⟩)

end Shared

/-! ### Paths -/

section Path

/-- The path with `m` blocks of `r + 1` consecutive sites: the inputs `(i, j)` at
`(r + 1) i + j`, the output of block `i` at `(r + 1) i + r`. -/
def pathBlocks (m r : ℕ) : Fin (m * (r + 1)) ≃ (Fin m × Fin r) ⊕ Fin m :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.prodUnique _ _))))

theorem pathBlocks_symm_inl (m r : ℕ) (i : Fin m) (j : Fin r) :
    (((pathBlocks m r).symm (.inl (i, j)) : Fin (m * (r + 1))) : ℕ) = j + (r + 1) * i := by
  simp [pathBlocks, finProdFinEquiv]

theorem pathBlocks_symm_inr (m r : ℕ) (i : Fin m) :
    (((pathBlocks m r).symm (.inr i) : Fin (m * (r + 1))) : ℕ) = r + (r + 1) * i := by
  simp [pathBlocks, finProdFinEquiv]

/-- On a path, a site `d` steps below another is reached by a walk of length `d`. -/
theorem exists_walk_pathGraph {N : ℕ} (d : ℕ) : ∀ a b : Fin N, (a : ℕ) = b + d →
    ∃ w : (SimpleGraph.pathGraph N).Walk a b, w.length = d := by
  induction d with
  | zero =>
    intro a b h
    obtain rfl : a = b := Fin.ext (by simpa using h)
    exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro a b h
    let a' : Fin N := ⟨b + d, by omega⟩
    obtain ⟨w, hw⟩ := ih a' b rfl
    have hadj : (SimpleGraph.pathGraph N).Adj a a' := by
      rw [SimpleGraph.pathGraph_adj]
      right
      simp only [a']
      omega
    exact ⟨.cons hadj w, by rw [SimpleGraph.Walk.length_cons, hw]⟩

theorem inBall_pathBlocks (m r : ℕ) (i : Fin m) (j : Fin r) :
    InBall (SimpleGraph.pathGraph (m * (r + 1))) r ((pathBlocks m r).symm (.inr i))
      ((pathBlocks m r).symm (.inl (i, j))) := by
  have h1 := pathBlocks_symm_inl m r i j
  have h2 := pathBlocks_symm_inr m r i
  have hj := j.isLt
  obtain ⟨w, hw⟩ := exists_walk_pathGraph (r - j) ((pathBlocks m r).symm (.inr i))
    ((pathBlocks m r).symm (.inl (i, j))) (by rw [h1, h2]; omega)
  exact ⟨w, by omega⟩

/-- **Memory of the parity rule on a path.** On the path with `m (r + 1)` sites at range `r`,
if `k < (t + 1) r` and Lemma 7 holds at width `t` with `d` bits on `m` rows, then
`(C₁ - d/m)/(r + 1) ≤ memSh` at budget `k`. -/
theorem le_memSh_path_parity {m r k t d : ℕ} (hm : 0 < m) (hr : 0 < r) (hk : k < (t + 1) * r)
    (hdt : ∑ j ∈ Icc 1 t, m.choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (capAlpha 1 p - d / m) / (r + 1) ≤
      memSh (SimpleGraph.pathGraph (m * (r + 1))) p (bitBudget d) r k := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := le_memSh_parity (pathBlocks m r) (inBall_pathBlocks m r) hr hk
    (by simpa only [Fintype.card_fin] using hdt) hp0 hp1
  simpa only [Fintype.card_fin] using h

end Path

/-! ### Necessity of `b_k = o(k)` -/

section Necessity

variable {Bk : ℕ → SignalBudget}

theorem memSh_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : ℕ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (B : SignalBudget) (k : ℕ) : memSh G p B R k ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨P, π, h, -, rfl⟩; exact memoryRate_le_one_of_isSharedSystem hp0 hp1 h)
    zero_le_one

/-- **Necessity of `b_k = o(k)` for memory on paths.** If for some `δ > 0` the budgets allow
the image of `d` fair bits for every `d ≤ δk`, for infinitely many `k`,
then the memory of the family of paths does not vanish: at some range `R`, for infinitely
many `k`, some path keeps the memory `η > 0` under `B_k`. -/
theorem memory_necessity {δ : ℝ} (hδ : 0 < δ)
    (hB : ∃ᶠ k : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ δ * k → AllowsBits (Bk k) d) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    ∃ R : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ᶠ k in atTop,
      η ≤ familySup fun m : ℕ => memSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k := by
  have hC : 0 < capAlpha 1 p := capAlpha_pos hp0 hp one_ne_zero
  have hp1 : p < 1 := by linarith
  -- `c` with `L/(2c) < C₁`
  obtain ⟨c, hc1, hcL⟩ : ∃ c : ℕ, 1 ≤ c ∧ (widthRatio c : ℝ) / c < capAlpha 1 p := by
    obtain ⟨c, hc⟩ := ((eventually_ge_atTop 1).and
      (tendsto_widthRatio_div.eventually (gt_mem_nhds hC))).exists
    exact ⟨c, hc⟩
  set L := widthRatio c
  set r := ⌈(L : ℝ) / δ⌉₊ + 1 with hr_def
  have hr : 0 < r := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
  set η := (capAlpha 1 p - (L : ℝ) / (2 * c)) / (r + 1) with hη
  have hLc : (L : ℝ) / (2 * c) < capAlpha 1 p := by
    have h0 : (0 : ℝ) ≤ L / c := by positivity
    have : (L : ℝ) / (2 * c) = L / c / 2 := by field_simp
    rw [this]
    linarith
  refine ⟨r, η, div_pos (by linarith) (by positivity), ?_⟩
  refine hB.mp ((eventually_ge_atTop r).mono fun k hkr hAk => ?_)
  set t := k / r with ht
  have ht1 : 1 ≤ t := by
    rw [ht, Nat.one_le_div_iff hr]
    exact hkr
  have hk : k < (t + 1) * r := by
    have := Nat.div_add_mod k r
    have := Nat.mod_lt k hr
    rw [ht, add_mul, one_mul, mul_comm]
    omega
  -- the budget allows `d = L t` bits
  have hdk : ((L * t : ℕ) : ℝ) ≤ δ * k := by
    have hrt : (t : ℝ) * r ≤ k := by
      have := Nat.div_mul_le_self k r
      exact_mod_cast this
    have hLr : (L : ℝ) ≤ δ * r := by
      have h1 : (L : ℝ) / δ ≤ ⌈(L : ℝ) / δ⌉₊ := Nat.le_ceil _
      have h2 : (L : ℝ) / δ ≤ r := by
        rw [hr_def]
        push_cast
        linarith
      rwa [div_le_iff₀ hδ, mul_comm] at h2
    push_cast
    have ht0 : (0 : ℝ) ≤ t := by positivity
    nlinarith
  have hsum : ∑ j ∈ Icc 1 t, (2 * c * t).choose j < 2 ^ (L * t) := by
    have := sum_choose_lt_widthRatio hc1 ht1
    rwa [mul_assoc]
  have hmem := le_memSh_path_parity (m := 2 * c * t) (by positivity) hr hk hsum hp0 hp1
  have hmono := memSh_mono (G := SimpleGraph.pathGraph (2 * c * t * (r + 1))) (R := r) (k := k)
    hp0 hp1 bitBudget_one (hAk (L * t) hdk)
  have hratio : ((L * t : ℕ) : ℝ) / ((2 * c * t : ℕ) : ℝ) = (L : ℝ) / (2 * c) := by
    have htR : (0 : ℝ) < t := by exact_mod_cast ht1
    push_cast
    field_simp
  rw [hratio] at hmem
  obtain ⟨j, hj⟩ : ∃ j, 2 * c * t * (r + 1) = j + 1 := ⟨2 * c * t * (r + 1) - 1, by
    have : 0 < 2 * c * t * (r + 1) := by positivity
    omega⟩
  have h := hmem.trans hmono
  rw [hj] at h
  exact h.trans (le_familySup (fun m => memSh_le_one (SimpleGraph.pathGraph (m + 1)) r hp0 hp1
    (Bk k) k) j)

/-- The same as a statement on (limits): at some range the `limsup` of the worst-case memory
of the paths is positive, so the value `M` of (limits) on the paths is positive. -/
theorem memory_necessity_limsup {δ : ℝ} (hδ : 0 < δ)
    (hB : ∃ᶠ k : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ δ * k → AllowsBits (Bk k) d) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    ∃ R : ℕ, 0 < limsup (fun k => familySup fun m : ℕ =>
      memSh (SimpleGraph.pathGraph (m + 1)) p (Bk k) R k) atTop := by
  obtain ⟨R, η, hη, hfreq⟩ := memory_necessity hδ hB hp0 hp
  have hp1 : p < 1 := by linarith
  refine ⟨R, hη.trans_le (le_limsup_of_frequently_le hfreq (isBoundedUnder_of ⟨1, fun k => ?_⟩))⟩
  exact familySup_le zero_le_one fun m => memSh_le_one _ _ hp0 hp1 _ _

/-- **Theorem 1, necessity on paths, bit budget.** If `b_k ≥ δk` for infinitely many `k`
(`b_k ≠ o(k)`), the memory of the paths under the bit budget `b_k` does not vanish. -/
theorem memory_necessity_bits {b : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∃ᶠ k : ℕ in atTop, δ * k ≤ b k) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ∃ R : ℕ, 0 < limsup (fun k => familySup fun m : ℕ =>
      memSh (SimpleGraph.pathGraph (m + 1)) p (bitBudget (b k)) R k) atTop :=
  memory_necessity_limsup hδ
    (hb.mono fun _ hk _ hd _ _ _ hw => bitBudget_natCast_mono (hd.trans hk) hw) hp0 hp

/-- **Theorem 1, necessity on paths, entropy budgets.** If `b_k ≥ δk` for infinitely many `k`,
the memory of the paths under the entropy budget `H_β(S) ≤ b_k` does not vanish, at every order
`0 < β ≤ ∞`. -/
theorem memory_necessity_entropy {b : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hb : ∃ᶠ k : ℕ in atTop, δ * k ≤ b k) {β : ℝ≥0∞} (hβ : β ≠ 0) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    ∃ R : ℕ, 0 < limsup (fun k => familySup fun m : ℕ =>
      memSh (SimpleGraph.pathGraph (m + 1)) p (renyiBudget β (b k)) R k) atTop :=
  memory_necessity_limsup hδ
    (hb.mono fun _ hk _ hd _ _ hw hbw => renyiBudget_of_bitBudget (hd.trans hk) hβ hw hbw) hp0
    hp

end Necessity

end Irrev.Share.Thm10
