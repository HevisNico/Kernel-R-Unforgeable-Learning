module

public import LeakBiasMoment

/-! The common truncation for biased reads, (eq:spliterr) of consensus.tex (§bias, and
"The other side of the truncation" in §vector).

With `m = ⌊t/2048⌋`, `M = ⌊t/10⌋`, `B = Σ_j β_j²`, `V = V_+ + V_-` (the terms with
`b - |S| ≤ m`, resp. `> m`), `ε = ‖V_-‖_{2,ρ}` and `η = η(g)`:

* `small_bias`: if `4(m + B) ≤ M + 1` then `‖V_+‖²_{2,ρ} ≤ 2(η^{1/4} + ε)²` (the projection
  argument with `Π_j`, and (eq:top) applied by duality to the low part of `U = χ V_+`).
* `large_bias`: if `B ≥ 32m` and `B ≥ 192k`, `2k ≤ t`, then `V = F + R` with
  `F = 1_G V_-`, `R = 1_G V_+ + 1_{G^c} V`, `G = {X ≥ B/2}`, `‖F‖_{2,ρ} ≤ ε` and
  `‖R‖_{1,ρ} ≤ (1 + ε)(3e^{-2})^m + 2 · 2^{-k}` (Bonami, the cube tail, and the moment bound).
* `spliterr`: (eq:spliterr) for every sign `g` and nonconstant tables, in explicit form:
  `‖F‖_{2,ρ} ≤ 2(η^{1/4} + ε)` and `‖R‖_{1,ρ} ≤ (1 + ε)(3e^{-2})^m + 2 · 2^{-⌊m/6⌋}`. -/
@[expose] public section
noncomputable section
namespace Leak.Bias
open Finset Exposure Leak.Vector
open scoped BigOperators Classical

/-! ### Combinations and the operators `avg_j`, `dif_j` -/

section Ops
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] (S : System ι X U)

theorem ip_avg_combo (hS : S.Nonconstant) (j : ι) (c : Finset ι → ℝ) :
    ip S (avg S j (combo S c)) (avg S j (combo S c)) = ∑ s, if j ∈ s then 0 else c s ^ 2 := by
  have : avg S j (combo S c) = combo S (fun s => if j ∈ s then 0 else c s) :=
    funext (avg_combo S j hS c)
  rw [this, ip_combo S hS]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem ip_dif_combo (hS : S.Nonconstant) (j : ι) (c : Finset ι → ℝ) :
    ip S (dif S j (combo S c)) (dif S j (combo S c)) = ∑ s, if j ∈ s then c s ^ 2 else 0 := by
  have h := norm_split S j hS (combo S c)
  rw [ip_combo S hS, ip_avg_combo S hS j c] at h
  have e : ∑ s, c s * c s = (∑ s, if j ∈ s then 0 else c s ^ 2) +
      ∑ s, if j ∈ s then c s ^ 2 else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> ring
  linarith

/-- `Σ_j ‖Π_j f‖² = Σ_S |S| c_S²` for `f = Σ_S c_S ψ_S`. -/
theorem sum_ip_dif (hS : S.Nonconstant) (c : Finset ι → ℝ) :
    ∑ j, ip S (dif S j (combo S c)) (dif S j (combo S c)) = ∑ s, (s.card : ℝ) * c s ^ 2 := by
  simp_rw [ip_dif_combo S hS]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- `Σ_j ‖(I - Π_j) f‖² = Σ_S (b - |S|) c_S²` for `f = Σ_S c_S ψ_S`. -/
theorem sum_ip_avg (hS : S.Nonconstant) (c : Finset ι → ℝ) :
    ∑ j, ip S (avg S j (combo S c)) (avg S j (combo S c)) =
      ∑ s, ((Fintype.card ι - s.card : ℕ) : ℝ) * c s ^ 2 := by
  simp_rw [ip_avg_combo S hS]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have e : ∀ j, (if j ∈ s then (0:ℝ) else c s ^ 2) = c s ^ 2 - if j ∈ s then c s ^ 2 else 0 :=
    fun j => by split_ifs <;> ring
  simp_rw [e]
  rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_univ, Nat.cast_sub (card_le_univ s)]
  ring

omit [Fintype ι] in
theorem chi_update [Fintype ι] (j : ι) (z : ι → F) (a : F) :
    chi univ (Function.update z j a) = sign a * chi (univ.erase j) z := by
  unfold chi
  rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- Multiplication by `z_j` exchanges the two local basis vectors: `Π_j(χ f) =
ψ_j χ_{[b]∖j} (a_j avg_j f - β_j dif_j f)`. -/
theorem dif_chi (hS : S.Nonconstant) (j : ι) (f : (ι → F) → ℝ) (z : ι → F) :
    dif S j (fun w => chi univ w * f w) z =
      chi (univ.erase j) z * (S.spread j * avg S j f z - S.bias j * dif S j f z) := by
  obtain ⟨h1, h2⟩ := psi_sign_moments S (hS j)
  set A := avg S j f z
  set B := dif S j f z
  have hf : ∀ a, f (Function.update z j a) = A + S.psi j a * B := fun a => by
    rw [local_expand S j hS f (Function.update z j a), Function.update_self,
      avg_indep S j f z a, dif_indep S j f z a]
  have hl : dif S j (fun w => chi univ w * f w) z = ∑ a, S.marginal j a * S.psi j a *
      (chi univ (Function.update z j a) * f (Function.update z j a)) := rfl
  rw [hl]
  simp_rw [chi_update, hf]
  have e : ∀ a, S.marginal j a * S.psi j a * (sign a * chi (univ.erase j) z *
      (A + S.psi j a * B)) = chi (univ.erase j) z * (A * (S.marginal j a * S.psi j a * sign a) +
        B * (S.marginal j a * S.psi j a ^ 2 * sign a)) := fun a => by ring
  simp_rw [e]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]
  ring

theorem ip_chi_mul (T : Finset ι) (h : (ι → F) → ℝ) :
    ip S (fun z => chi T z * h z) (fun z => chi T z * h z) = ip S h h := by
  unfold ip
  refine sum_congr rfl fun z _ => ?_
  have := chi_mul_self T z
  linear_combination (S.prodLaw z * h z * h z) * this

/-- `‖Π_j(χ f)‖² ≤ 2 ‖(I - Π_j) f‖² + 2 β_j² ‖f‖²`. -/
theorem dif_chi_le (hS : S.Nonconstant) (j : ι) (f : (ι → F) → ℝ) :
    ip S (dif S j (fun w => chi univ w * f w)) (dif S j (fun w => chi univ w * f w)) ≤
      2 * ip S (avg S j f) (avg S j f) + 2 * S.bias j ^ 2 * ip S f f := by
  have hd : dif S j (fun w => chi univ w * f w) = fun z => chi (univ.erase j) z *
      (S.spread j * avg S j f z - S.bias j * dif S j f z) := funext (dif_chi S hS j f)
  rw [hd, ip_chi_mul, norm_split S j hS f]
  have hB0 := ip_self_nonneg S hS (dif S j f)
  have hb := bias_sq_lt S (hS j)
  have ha2 : S.spread j ^ 2 ≤ 1 := by
    rw [System.spread, Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg (S.bias j)]
  have hpt : ∀ z, S.prodLaw z * (S.spread j * avg S j f z - S.bias j * dif S j f z) *
      (S.spread j * avg S j f z - S.bias j * dif S j f z) ≤
        2 * (S.prodLaw z * avg S j f z * avg S j f z) +
          2 * S.bias j ^ 2 * (S.prodLaw z * dif S j f z * dif S j f z) := fun z => by
    have hρ := prodLaw_nonneg S hS z
    set x := avg S j f z
    set y := dif S j f z
    have h1 : (S.spread j * x - S.bias j * y) * (S.spread j * x - S.bias j * y) ≤
        2 * (x * x) + 2 * S.bias j ^ 2 * (y * y) := by
      nlinarith [sq_nonneg (S.spread j * x + S.bias j * y), mul_nonneg (sq_nonneg x)
        (by linarith : (0:ℝ) ≤ 1 - S.spread j ^ 2)]
    calc S.prodLaw z * (S.spread j * x - S.bias j * y) * (S.spread j * x - S.bias j * y)
        = S.prodLaw z * ((S.spread j * x - S.bias j * y) * (S.spread j * x - S.bias j * y)) :=
          by ring
      _ ≤ S.prodLaw z * (2 * (x * x) + 2 * S.bias j ^ 2 * (y * y)) :=
          mul_le_mul_of_nonneg_left h1 hρ
      _ = _ := by ring
  unfold ip
  calc ∑ z, S.prodLaw z * (S.spread j * avg S j f z - S.bias j * dif S j f z) *
        (S.spread j * avg S j f z - S.bias j * dif S j f z)
      ≤ ∑ z, (2 * (S.prodLaw z * avg S j f z * avg S j f z) +
          2 * S.bias j ^ 2 * (S.prodLaw z * dif S j f z * dif S j f z)) :=
        sum_le_sum fun z _ => hpt z
    _ = 2 * ip S (avg S j f) (avg S j f) + 2 * S.bias j ^ 2 * ip S (dif S j f) (dif S j f) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ ≤ _ := by
        unfold ip at hB0 ⊢
        have : 0 ≤ S.bias j ^ 2 * ∑ z, S.prodLaw z * avg S j f z * avg S j f z := by
          have := ip_self_nonneg S hS (avg S j f)
          unfold ip at this
          positivity
        nlinarith

/-- `psi_s` has real degree `|s|`. -/
theorem degree_psiSet (s : Finset ι) : DegreeLE (S.psiSet s) s.card :=
  degree_congr (degree_prod_affine s (fun j => 1 / S.spread j) (fun j => -(S.bias j / S.spread j)))
    fun z => prod_congr rfl fun j _ => by unfold System.psi; ring

end Ops

/-! ### The two parts of the density -/

section Parts
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U) (g : X → F)

/-- The coefficients of `V_+`: the terms with `b - |s| ≤ m`. -/
def vplus (m : ℕ) (s : Finset ι) : ℝ :=
  if Fintype.card ι - s.card ≤ m then S.coef g s else 0

/-- The coefficients of `V_-`: the terms with `b - |s| > m`. -/
def vminus (m : ℕ) (s : Finset ι) : ℝ :=
  if Fintype.card ι - s.card ≤ m then 0 else S.coef g s

theorem density_split (m : ℕ) (z : ι → F) :
    S.density g z = combo S (vplus S g m) z + combo S (vminus S g m) z := by
  rw [← combo_add]
  unfold combo System.density vplus vminus
  exact sum_congr rfl fun s _ => by dsimp only; split_ifs <;> ring

/-- `‖V_-‖²_{2,ρ} = ε²`. -/
theorem ip_vminus (hS : S.Nonconstant) (m : ℕ) :
    ip S (combo S (vminus S g m)) (combo S (vminus S g m)) = S.bottomMass g m := by
  rw [ip_combo S hS]
  unfold System.bottomMass vminus
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Fintype.card ι - s.card ≤ m
  · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_left (by omega)]; ring

/-- `‖V‖² = ‖V_+‖² + ‖V_-‖²`. -/
theorem ip_density (hS : S.Nonconstant) (m : ℕ) :
    ip S (S.density g) (S.density g) =
      ip S (combo S (vplus S g m)) (combo S (vplus S g m)) + S.bottomMass g m := by
  rw [← ip_vminus S g hS m, ip_combo S hS, ip_combo S hS,
    show S.density g = combo S (S.coef g) from rfl, ip_combo S hS, ← sum_add_distrib]
  unfold vplus vminus
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

theorem bottomMass_nonneg (m : ℕ) : 0 ≤ S.bottomMass g m :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- `ρ(z)|V(z)| ≤ Pr[Z = z]`: the absolute signed measure is dominated by the read law. -/
theorem density_abs_le (hS : S.Nonconstant) (z : ι → F) :
    S.prodLaw z * |S.density g z| ≤ S.law z := by
  have h := density_eq S hS g (fun w => Leak.Vector.ind (w = z))
  have e : ∑ w, S.prodLaw w * S.density g w * Leak.Vector.ind (w = z) =
      S.prodLaw z * S.density g z := by
    simp [Leak.Vector.ind]
  rw [e] at h
  rw [← abs_of_nonneg (prodLaw_nonneg S hS z), ← abs_mul, ← h, System.law, prob_eq]
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ =>
    (abs_expect_le _ _).trans (expect_le_expect fun u _ => ?_))
  rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (ind_nonneg _)]

/-- `‖V‖_{1,ρ} ≤ 1`, from (eq:density). -/
theorem norm1_density_le (hS : S.Nonconstant) : S.norm1 (S.density g) ≤ 1 := by
  unfold System.norm1
  rw [← sum_law S]
  exact sum_le_sum fun z _ => density_abs_le S g hS z

omit [Fintype U] in
/-- `‖f‖_{1,ρ} ≤ ‖f‖_{2,ρ}`. -/
theorem norm1_le_norm2 (hS : S.Nonconstant) (f : (ι → F) → ℝ) : S.norm1 f ≤ S.norm2 f := by
  unfold System.norm1 System.norm2
  have := weighted_cs S.prodLaw (fun z => |f z|) (prodLaw_nonneg S hS)
  rw [sum_prodLaw S hS, Real.sqrt_one, one_mul] at this
  simpa only [sq_abs] using this

/-- `Σ_{z ∈ P} Pr[Z = z] = Pr[Z ∈ P]`. -/
theorem sum_law_ite (P : (ι → F) → Prop) :
    ∑ z, (if P z then S.law z else 0) = prob (fun x u => P (S.read x u)) := by
  simp only [System.law, prob_eq]
  have h : ∀ z, (if P z then 𝔼 x, 𝔼 u, Leak.Vector.ind (S.read x u = z) else 0) =
      𝔼 x, 𝔼 u, Leak.Vector.ind (P z) * Leak.Vector.ind (S.read x u = z) := fun z => by
    by_cases hz : P z
    · have h1 : Leak.Vector.ind (P z) = 1 := by unfold Leak.Vector.ind; rw [ite_eq_left hz]
      rw [ite_eq_left hz, h1]; simp only [one_mul]
    · have h0 : Leak.Vector.ind (P z) = 0 := by unfold Leak.Vector.ind; rw [ite_eq_right hz]
      rw [ite_eq_right hz, h0]; simp only [zero_mul, expect_const_zero]
  simp_rw [h, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun u _ => ?_
  rw [Fintype.sum_eq_single (S.read x u) (fun w hw => by simp [Leak.Vector.ind, Ne.symm hw])]
  simp [Leak.Vector.ind]

/-- (eq:top) in the form used below: `|E g χ_{[b]} L| ≤ η^{1/4} ‖L‖_{2,ρ}`. -/
theorem top_apply (htop : TopBound) {t M : ℕ} (hrank : RankPromise S.shift t) (hM : 4 * M ≤ t)
    (hb : Fintype.card ι + 8 * M ≤ 3 * t) {L : (ι → F) → ℝ} (hL : DegreeLE L M) :
    |𝔼 x, 𝔼 u, sign (g x) * chi univ (S.read x u) * L (S.read x u)| ≤
      Real.sqrt (Real.sqrt (eta g)) * S.norm2 L := by
  have h := htop ι X U S t M g L hrank hM hb hL
  have heta : 0 ≤ eta g := by
    unfold eta; exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _
  have hn : 0 ≤ S.norm2 L := Real.sqrt_nonneg _
  have h4 : (Real.sqrt (Real.sqrt (eta g)) * S.norm2 L) ^ 4 = eta g * S.norm2 L ^ 4 := by
    rw [mul_pow, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt heta]
  rw [← h4] at h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h

/-! ### Small total squared bias -/

/-- **Small total squared bias.** If `4(m + B) ≤ M + 1`, then
`‖V_+‖²_{2,ρ} ≤ 2(η^{1/4} + ε)²`. -/
theorem small_bias (htop : TopBound) (hS : S.Nonconstant) {t M m : ℕ}
    (hrank : RankPromise S.shift t) (hM : 4 * M ≤ t) (hb : Fintype.card ι + 8 * M ≤ 3 * t)
    (hmB : 4 * ((m : ℝ) + bsq S) ≤ M + 1) :
    ip S (combo S (vplus S g m)) (combo S (vplus S g m)) ≤
      2 * (Real.sqrt (Real.sqrt (eta g)) + Real.sqrt (S.bottomMass g m)) ^ 2 := by
  set Vp := combo S (vplus S g m) with hVp
  set Vm := combo S (vminus S g m) with hVm
  set Uf : (ι → F) → ℝ := fun z => chi univ z * Vp z with hUf
  set u := fcoef S Uf with hu
  set η4 := Real.sqrt (Real.sqrt (eta g))
  set ε := Real.sqrt (S.bottomMass g m) with hε
  have hη4 : 0 ≤ η4 := Real.sqrt_nonneg _
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hUU : ip S Uf Uf = ip S Vp Vp := ip_chi_mul S univ Vp
  have hUc : Uf = combo S u := (combo_fcoef S hS Uf).symm
  have hUsum : ip S Uf Uf = ∑ s, u s ^ 2 := by rw [ip_self_eq S hS]
  -- (3) the weighted sum is the sum of the projections `Π_j U`
  have hw : ∑ s, (s.card : ℝ) * u s ^ 2 = ∑ j, ip S (dif S j Uf) (dif S j Uf) := by
    rw [← sum_ip_dif S hS u, ← hUc]
  -- (4)-(6) each projection is controlled by `(I - Π_j) V_+` and `β_j`
  have hB : ∑ j, ip S (dif S j Uf) (dif S j Uf) ≤ 2 * ((m : ℝ) + bsq S) * ip S Vp Vp := by
    have h1 : ∀ j, ip S (dif S j Uf) (dif S j Uf) ≤
        2 * ip S (avg S j Vp) (avg S j Vp) + 2 * S.bias j ^ 2 * ip S Vp Vp :=
      fun j => dif_chi_le S hS j Vp
    have h2 : ∑ j, ip S (avg S j Vp) (avg S j Vp) ≤ m * ip S Vp Vp := by
      rw [hVp, sum_ip_avg S hS, ip_combo S hS, mul_sum]
      refine sum_le_sum fun s _ => ?_
      unfold vplus
      split_ifs with hs
      · rw [← sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
      · simp
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    unfold bsq
    nlinarith
  have hUU0 : 0 ≤ ip S Uf Uf := ip_self_nonneg S hS Uf
  -- (7) the part of degree above `M`
  have hhigh : ∑ s, (if M < s.card then u s ^ 2 else 0) ≤ ip S Uf Uf / 2 := by
    have h1 : ((M : ℝ) + 1) * ∑ s, (if M < s.card then u s ^ 2 else 0) ≤
        ∑ s, (s.card : ℝ) * u s ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      split_ifs with hs
      · have : (M : ℝ) + 1 ≤ s.card := by exact_mod_cast hs
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hM0 : (0:ℝ) < M + 1 := by positivity
    rw [hw] at h1
    have h2 : ((M : ℝ) + 1) * ∑ s, (if M < s.card then u s ^ 2 else 0) ≤
        ((M : ℝ) + 1) * (ip S Uf Uf / 2) := by
      calc _ ≤ _ := h1
        _ ≤ 2 * ((m : ℝ) + bsq S) * ip S Vp Vp := hB
        _ ≤ ((M : ℝ) + 1) * (ip S Uf Uf / 2) := by rw [hUU] at hUU0 ⊢; nlinarith
    exact le_of_mul_le_mul_left h2 hM0
  -- (8) the part of degree at most `M`, by (eq:top) and duality
  set lo : Finset ι → ℝ := fun s => if s.card ≤ M then u s else 0 with hlo
  set L := combo S lo with hL
  have hLL : ip S L L = ∑ s, (if s.card ≤ M then u s ^ 2 else 0) := by
    rw [hL, ip_combo S hS]
    exact sum_congr rfl fun s _ => by simp only [hlo]; split_ifs <;> ring
  have hUL : ip S Uf L = ip S L L := by
    rw [hLL, hUc, hL, ip_combo S hS]
    exact sum_congr rfl fun s _ => by simp only [hlo]; split_ifs <;> ring
  have hdeg : DegreeLE L M := by
    refine degree_sum _ _ fun s _ => ?_
    by_cases hs : s.card ≤ M
    · simp only [hlo, ite_eq_left hs]
      exact degree_smul _ (degree_mono (degree_psiSet S s) hs)
    · simp only [hlo, ite_eq_right hs, zero_mul]
      exact degree_zero M
  have hLL0 : 0 ≤ ip S L L := ip_self_nonneg S hS L
  have hdual : ip S L L ≤ (η4 + ε) * Real.sqrt (ip S L L) := by
    have hsplit : ip S Uf L = ∑ z, S.prodLaw z * S.density g z * (chi univ z * L z) -
        ip S Vm (fun z => chi univ z * L z) := by
      unfold ip
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [density_split S g m z]
      simp only [hUf]
      ring
    have hd := density_eq S hS g (fun z => chi univ z * L z)
    have htop' := top_apply S g htop hrank hM hb hdeg
    have he1 : |∑ z, S.prodLaw z * S.density g z * (chi univ z * L z)| ≤
        η4 * Real.sqrt (ip S L L) := by
      rw [← hd, ← norm2_eq]
      have : ∀ x u, sign (g x) * (chi univ (S.read x u) * L (S.read x u)) =
          sign (g x) * chi univ (S.read x u) * L (S.read x u) := fun x u => by ring
      simp_rw [this]
      exact htop'
    have he2 : |ip S Vm (fun z => chi univ z * L z)| ≤ ε * Real.sqrt (ip S L L) := by
      refine (abs_ip_le S hS _ _).trans (le_of_eq ?_)
      rw [ip_chi_mul, hVm, ip_vminus S g hS]
    have := abs_sub (∑ z, S.prodLaw z * S.density g z * (chi univ z * L z))
      (ip S Vm (fun z => chi univ z * L z))
    calc ip S L L = ip S Uf L := hUL.symm
      _ = _ := hsplit
      _ ≤ |∑ z, S.prodLaw z * S.density g z * (chi univ z * L z) -
          ip S Vm (fun z => chi univ z * L z)| := le_abs_self _
      _ ≤ _ := this
      _ ≤ η4 * Real.sqrt (ip S L L) + ε * Real.sqrt (ip S L L) := add_le_add he1 he2
      _ = _ := by ring
  have hlow : ip S L L ≤ (η4 + ε) ^ 2 := by
    have hs := Real.sq_sqrt hLL0
    have hsn := Real.sqrt_nonneg (ip S L L)
    have : Real.sqrt (ip S L L) ≤ η4 + ε := by
      rcases hsn.lt_or_eq with hpos | hzero
      · have h2 : Real.sqrt (ip S L L) * Real.sqrt (ip S L L) ≤
            (η4 + ε) * Real.sqrt (ip S L L) := by
          rw [Real.mul_self_sqrt hLL0]; exact hdual
        exact le_of_mul_le_mul_right h2 hpos
      · rw [← hzero]; positivity
    calc ip S L L = Real.sqrt (ip S L L) ^ 2 := hs.symm
      _ ≤ (η4 + ε) ^ 2 := pow_le_pow_left₀ hsn this 2
  -- (9) combine the two parts
  have hsum : ip S Uf Uf = ip S L L + ∑ s, (if M < s.card then u s ^ 2 else 0) := by
    rw [hUsum, hLL, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> first | omega | ring
  rw [← hUU]
  linarith

/-! ### Large total squared bias -/

omit [Fintype U] in
/-- `p χ ψ_S = ∏_{j ∈ S} a_j ∏_{j ∉ S} (z_j + β_j)`, `p(z) = ∏_j (1 + β_j z_j)`. -/
theorem p_chi_psi (hS : S.Nonconstant) (s : Finset ι) (z : ι → F) :
    (∏ j, (1 + sign (z j) * S.bias j)) * chi univ z * S.psiSet s z =
      (∏ j ∈ s, S.spread j) * ∏ j ∈ sᶜ, (1 * sign (z j) + S.bias j) := by
  have hloc : ∀ j, (1 + sign (z j) * S.bias j) * sign (z j) = 1 * sign (z j) + S.bias j :=
    fun j => by
      have := Leak.Vector.sign_mul_self (z j)
      linear_combination (S.bias j) * this
  have hin : ∀ j, (1 * sign (z j) + S.bias j) * S.psi j (z j) = S.spread j := fun j => by
    have hb := bias_sq_lt S (hS j)
    have ha : 0 < S.spread j := Real.sqrt_pos.2 (by linarith)
    have ha2 : S.spread j ^ 2 = 1 - S.bias j ^ 2 := Real.sq_sqrt (by linarith)
    have hs2 := Leak.Vector.sign_mul_self (z j)
    unfold System.psi
    field_simp
    linear_combination hs2 - ha2
  rw [chi, ← prod_mul_distrib]
  simp_rw [hloc]
  rw [← prod_mul_prod_compl s (fun j => 1 * sign (z j) + S.bias j), mul_right_comm,
    System.psiSet, ← prod_mul_distrib]
  simp_rw [hin]

/-- `Q = p χ V_+` has real degree at most `m`. -/
theorem degree_Q (hS : S.Nonconstant) (m : ℕ) :
    DegreeLE (fun z => (∏ j, (1 + sign (z j) * S.bias j)) * chi univ z *
      combo S (vplus S g m) z) m := by
  refine degree_congr (P := fun z => ∑ s, vplus S g m s *
    ((∏ j, (1 + sign (z j) * S.bias j)) * chi univ z * S.psiSet s z))
    (degree_sum _ _ fun s _ => ?_) fun z => ?_
  · by_cases hs : Fintype.card ι - s.card ≤ m
    · simp_rw [p_chi_psi S hS s]
      refine degree_smul _ (degree_congr (degree_smul (∏ j ∈ s, S.spread j)
        (degree_mono (degree_prod_affine sᶜ (fun _ => 1) S.bias) ?_)) fun z => by ring)
      rw [card_compl]; exact hs
    · simp only [vplus, ite_eq_right hs, zero_mul]
      exact degree_zero m
  · unfold combo
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring

omit [Fintype U] in
/-- `ρ = p ν`: `E_ρ h = E_ν p h`. -/
theorem sum_prodLaw_mul (h : (ι → F) → ℝ) :
    ∑ z, S.prodLaw z * h z = 𝔼 z, (∏ j, (1 + sign (z j) * S.bias j)) * h z := by
  rw [Fintype.expect_eq_sum_div_card, card_cube, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [System.prodLaw]
  simp_rw [marginal_eq]
  rw [prod_div_distrib, prod_const, card_univ]
  push_cast; ring

omit [Fintype U] in
theorem p_nonneg (z : ι → F) : 0 ≤ ∏ j, (1 + sign (z j) * S.bias j) :=
  prod_nonneg fun j _ => by
    have := abs_bias_le S j
    rw [abs_le] at this
    rcases cases_bit (z j) with h | h
    · rw [h, Exposure.sign_zero]; linarith
    · rw [h, Leak.Vector.sign_one]; linarith

/-- **Large total squared bias.** If `B ≥ 32m`, `B ≥ 192k` and `2k ≤ t`, then
`V = F + R` with `‖F‖_{2,ρ} ≤ ε` and `‖R‖_{1,ρ} ≤ (1 + ε)(3e^{-2})^m + 2 · 2^{-k}`. -/
theorem large_bias (hS : S.Nonconstant) {t m k : ℕ} (hrank : RankPromise S.shift t)
    (h2k : 2 * k ≤ t) (hkB : 192 * k ≤ bsq S) (hmB : 32 * m ≤ bsq S) :
    ∃ Fs Rs : (ι → F) → ℝ, (∀ z, S.density g z = Fs z + Rs z) ∧
      S.norm2 Fs ≤ Real.sqrt (S.bottomMass g m) ∧
      S.norm1 Rs ≤ (1 + Real.sqrt (S.bottomMass g m)) * (3 * Real.exp (-2)) ^ m +
        2 * (1 / 2) ^ k := by
  set B := bsq S with hBdef
  set Vp := combo S (vplus S g m) with hVp
  set Vm := combo S (vminus S g m) with hVm
  set ε := Real.sqrt (S.bottomMass g m) with hε
  set G : (ι → F) → Prop := fun z => B / 2 ≤ ∑ j, S.bias j * sign (z j) with hG
  set p : (ι → F) → ℝ := fun z => ∏ j, (1 + sign (z j) * S.bias j) with hp
  refine ⟨fun z => if G z then Vm z else 0, fun z => if G z then Vp z else S.density g z,
    fun z => ?_, ?_, ?_⟩
  · rw [density_split S g m z]
    by_cases h : G z
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false]; rw [density_split S g m z]; ring
  · rw [norm2_eq, hε, ← ip_vminus S g hS m]
    refine Real.sqrt_le_sqrt (sum_le_sum fun z _ => ?_)
    have hρ := prodLaw_nonneg S hS z
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [← hVm]; simp only [mul_zero]; rw [mul_assoc]; exact mul_nonneg hρ (mul_self_nonneg _)
  · -- the two pieces of `R`
    have hR : S.norm1 (fun z => if G z then Vp z else S.density g z) ≤
        ∑ z, S.prodLaw z * (if G z then |Vp z| else 0) +
          ∑ z, (if ¬ G z then S.law z else 0) := by
      unfold System.norm1
      rw [← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      by_cases h : G z
      · simp [h]
      · simp only [h, ite_false, mul_zero, zero_add, not_false_eq_true, ite_true]
        exact density_abs_le S g hS z
    refine hR.trans (add_le_add ?_ ?_)
    · -- `‖1_G V_+‖_{1,ρ} ≤ e^{-B/16} 3^m (1 + ε)`
      set Q : (ι → F) → ℝ := fun z => p z * chi univ z * Vp z with hQ
      have hQabs : ∀ z, |Q z| = p z * |Vp z| := fun z => by
        simp only [hQ]
        rw [abs_mul, abs_mul, abs_chi, mul_one, abs_of_nonneg (p_nonneg S z)]
      have e1 : ∑ z, S.prodLaw z * (if G z then |Vp z| else 0) =
          𝔼 z, (if G z then |Q z| else 0) := by
        rw [sum_prodLaw_mul]
        refine expect_congr rfl fun z _ => ?_
        split_ifs
        · rw [hQabs]
        · simp
      have e2 : 𝔼 z, |Q z| = S.norm1 Vp := by
        unfold System.norm1
        rw [sum_prodLaw_mul]
        exact expect_congr rfl fun z _ => by rw [hQabs]
      have hdeg : DegreeLE Q m := degree_Q S g hS m
      have htail := cube_tail S.bias
      rw [show (∑ j, S.bias j ^ 2) = B from rfl] at htail
      have hl21 := l2_le_l1 hdeg
      have htr := Leak.Codes.trunc_le G Q
      have hGν : Real.sqrt (𝔼 z, (if G z then (1:ℝ) else 0)) ≤ Real.exp (-B / 16) := by
        have e : Real.sqrt (Real.exp (-B / 8)) = Real.exp (-B / 16) := by
          rw [show Real.exp (-B / 8) = Real.exp (-B / 16) ^ 2 by
            rw [sq, ← Real.exp_add]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
        rw [← e]
        exact Real.sqrt_le_sqrt htail
      have hn1 : 0 ≤ S.norm1 Vp := sum_nonneg fun z _ =>
        mul_nonneg (prodLaw_nonneg S hS z) (abs_nonneg _)
      have hVp1 : S.norm1 Vp ≤ 1 + ε := by
        have h1 : S.norm1 Vp ≤ S.norm1 (S.density g) + S.norm1 Vm := by
          unfold System.norm1
          rw [← sum_add_distrib]
          refine sum_le_sum fun z _ => ?_
          have hρ := prodLaw_nonneg S hS z
          have : Vp z = S.density g z - Vm z := by rw [density_split S g m z]; ring
          rw [this, ← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) hρ
        have h2 : S.norm1 Vm ≤ ε := by
          refine (norm1_le_norm2 S hS Vm).trans (le_of_eq ?_)
          rw [norm2_eq, hVm, ip_vminus S g hS]
        linarith [norm1_density_le S g hS]
      have hexp : Real.exp (-B / 16) * 3 ^ m ≤ (3 * Real.exp (-2)) ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : (32 : ℝ) * m ≤ B := hmB
        linarith
      rw [e1]
      calc 𝔼 z, (if G z then |Q z| else 0)
          ≤ Real.sqrt (𝔼 z, (if G z then (1:ℝ) else 0)) * Real.sqrt (𝔼 z, Q z ^ 2) := htr
        _ ≤ Real.exp (-B / 16) * (3 ^ m * 𝔼 z, |Q z|) :=
            mul_le_mul hGν hl21 (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-B / 16) * 3 ^ m * S.norm1 Vp := by rw [e2]; ring
        _ ≤ (3 * Real.exp (-2)) ^ m * (1 + ε) := mul_le_mul hexp hVp1 hn1 (by positivity)
        _ = (1 + ε) * (3 * Real.exp (-2)) ^ m := by ring
    · -- `Pr[Z ∉ G] ≤ 2 · 2^{-k}`
      refine Eq.trans_le ?_ (tail_actual S hrank h2k hkB)
      convert sum_law_ite S (fun z => ¬ G z)

/-! ### (eq:spliterr) -/

/-- **(eq:spliterr)** for an arbitrary sign `g` and nonconstant tables: with `m = ⌊t/2048⌋`,
`ε² = Σ_{b-|S|>m} C_g(S)²`, under the rank promise and `b + 8⌊t/10⌋ ≤ 3t`, the density splits
as `V = F + R` with `‖F‖_{2,ρ} ≤ 2(η(g)^{1/4} + ε)` and
`‖R‖_{1,ρ} ≤ (1 + ε)(3e^{-2})^m + 2 · 2^{-⌊m/6⌋}`. -/
theorem spliterr (htop : TopBound) (hS : S.Nonconstant) {t : ℕ}
    (hrank : RankPromise S.shift t) (hb : Fintype.card ι + 8 * (t / 10) ≤ 3 * t) :
    ∃ Fs Rs : (ι → F) → ℝ, (∀ z, S.density g z = Fs z + Rs z) ∧
      S.norm2 Fs ≤
        2 * (Real.sqrt (Real.sqrt (eta g)) + Real.sqrt (S.bottomMass g (t / 2048))) ∧
      S.norm1 Rs ≤ (1 + Real.sqrt (S.bottomMass g (t / 2048))) *
        (3 * Real.exp (-2)) ^ (t / 2048) + 2 * (1 / 2) ^ (t / 2048 / 6) := by
  set m := t / 2048 with hm
  set η4 := Real.sqrt (Real.sqrt (eta g))
  set ε := Real.sqrt (S.bottomMass g m) with hε
  have hη4 : 0 ≤ η4 := Real.sqrt_nonneg _
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hκ : 0 ≤ (1 + ε) * (3 * Real.exp (-2)) ^ m + 2 * (1 / 2 : ℝ) ^ (m / 6) := by positivity
  by_cases hB : bsq S ≤ 32 * m
  · refine ⟨S.density g, fun _ => 0, fun z => by ring, ?_, ?_⟩
    · have hc := Leak.Codes.small_bias_constants t (bsq S) hB
      have hmB : 4 * ((m : ℝ) + bsq S) ≤ (t / 10 : ℕ) + 1 := by
        rw [← hm] at hc; linarith [hc.1, hc.2]
      have hsmall := small_bias S g htop hS hrank (by omega) hb hmB
      have hVV := ip_density S g hS m
      rw [norm2_eq, hVV]
      have hbm : S.bottomMass g m = ε ^ 2 := (Real.sq_sqrt (bottomMass_nonneg S g m)).symm
      rw [hbm]
      have : ip S (combo S (vplus S g m)) (combo S (vplus S g m)) + ε ^ 2 ≤
          (2 * (η4 + ε)) ^ 2 := by nlinarith
      calc Real.sqrt (ip S (combo S (vplus S g m)) (combo S (vplus S g m)) + ε ^ 2)
          ≤ Real.sqrt ((2 * (η4 + ε)) ^ 2) := Real.sqrt_le_sqrt this
        _ = 2 * (η4 + ε) := Real.sqrt_sq (by positivity)
    · unfold System.norm1
      simpa using hκ
  · push Not at hB
    obtain ⟨Fs, Rs, hsplit, hF, hR⟩ := large_bias S g hS (k := m / 6) hrank
      (by omega) (by
        have : ((192 * (m / 6) : ℕ) : ℝ) ≤ ((32 * m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 192 * (m / 6) ≤ 32 * m)
        push_cast at this; linarith) hB.le
    exact ⟨Fs, Rs, hsplit, hF.trans (by linarith), hR⟩

end Parts

end Leak.Bias
