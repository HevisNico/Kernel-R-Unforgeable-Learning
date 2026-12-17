import IrrevCapSatResidual
import IrrevCyclicPaths
import IrrevMatrixNoise
import IrrevObserverMain

/-!
# Approaching both limits with one process

Paper `capacity.tex`, sections "One matrix, two dynamics and a code" (the two updates (12)) and
"Approaching both limits with one process" ((13), (14), (15)), abstracted from the graph: the
input is a binary matrix `A₀` with `m` rows (one per triple) whose sets of at most `k` rows are
independent (Lemma 4 of the paper, supplied on the graph by the packing part), and
`d = dim im A₀`.

The noise word is `q = noiseLaw A₀ (bernProd p)`, the law of `A₀ U ⊕ E`
(`Irrev.Matrix.noiseLaw`); `noiseLaw_eq_wNoise` identifies it with a uniform word of
`W = im A₀` plus flips.  The two updates are `kRev q` (Copy, `Y = X + Z`) and `kCyc q`
(Cycle, `Y = T X + Z`) of `Irrev.Cyclic`, on `n = 3m` active sites.

* `asym_kCyc_wNoise_bounds`, `asym_kCyc_ge_eta` : `3(mΓ - d - ℓ√(m d ln 2/2)) ≤ n σ ≤ 3mΓ`,
  and with `d ≤ η m`, `n σ ≥ 3m (Γ - η - ℓ √(η ln 2 / 2))`, which is (15) per active site;
* `mutualInfo_kCyc_wNoise_bounds` : `3m (C₁ - η) ≤ I(X;Y) ≤ 3m C₁`, (13);
* `asym_div_bounds`, `mutualInfo_div_bounds` : the same per active site with explicit errors,
  `Γ - d/m - ℓ √((d/m) ln 2 / 2) ≤ σ ≤ Γ` and `C₁ - d/m ≤ m₁ ≤ C₁` (`n = 3m`);
* `tendsto_saturate` : along any sequence with `d/m → 0`, `σ → Γ` and `m₁ → C₁` per site;
* `saturate_bounds` : the package for the matrix noise, both updates (equal memory and entropy
  rate, `σ = 0` for Copy, the two-sided bounds for Cycle, the same multiset of movie
  probabilities);
* `chainLaw_eq_pathMass`, `multiset_chainLaw_eq` : the observer form of the two updates
  (`addKernel` on `Fin 3 × Fin m`) has the movie masses of `kCyc`/`kRev`, and the same multiset
  of movie probabilities;
* `saturate_records` : coin records for both updates and both directions of time
  (`k`-wise freshness and equality of all budget-`k` observer laws with fresh noise), from the
  `k`-wise uniformity of the matrix noise.
-/

namespace Irrev
namespace Cap
namespace Saturate

open Finset Real Irrev.Cyclic Filter Topology
open scoped _root_.Matrix

variable {m : ℕ}

/-! ### Information quantities of the two updates with the noise word -/

section Bounds
variable (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]

/-- The stationary pair law of Cycle with the noise word. -/
noncomputable abbrev cycJ (q : Word m → ℝ) : Tri (Word m) × Tri (Word m) → ℝ :=
  joint (unif (Tri (Word m))) (kCyc q)

/-- The stationary pair law of Copy with the noise word. -/
noncomputable abbrev copyJ (q : Word m → ℝ) : Tri (Word m) × Tri (Word m) → ℝ :=
  joint (unif (Tri (Word m))) (kRev q)

/-- `D(q ‖ λ) = m - H(q) ∈ [m C₁ - d, m C₁]`. -/
lemma kl_wNoise_unif_bounds {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    m * capC1 p - Module.finrank (ZMod 2) W ≤ kl (wNoise W p) (unif (Word m)) ∧
      kl (wNoise W p) (unif (Word m)) ≤ m * capC1 p := by
  rw [kl_unif_word (isLaw_wNoise W h0.le h1.le), capC1]
  have := ent_wNoise_le W h0 h1
  have := ent_wNoise_ge W h0 h1
  constructor <;> nlinarith

/-- **(14) and (15), two-sided.** For Cycle with the noise word, `0 < p ≤ 1/2`:
`3 (m Γ - d - ℓ √(m d ln 2 / 2)) ≤ D(J ‖ J^rev) ≤ 3 m Γ`, `d = dim W`. -/
theorem asym_kCyc_wNoise_bounds {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) :
    3 * (m * capGamma p - Module.finrank (ZMod 2) W -
        ell p * √(m * Module.finrank (ZMod 2) W * log 2 / 2)) ≤ asym (cycJ (wNoise W p)) ∧
      asym (cycJ (wNoise W p)) ≤ 3 * (m * capGamma p) := by
  have h1 : p < 1 := by linarith
  rw [asym_kCyc (isLaw_wNoise W h0.le h1.le) (wNoise_pos W h0 h1), capGamma_eq_add h0 h1]
  have hA := kl_wNoise_unif_bounds W h0 h1
  have hB := kl_unif_wNoise_ge W h0 hp
  have hC := kl_unif_wNoise_le W h0 h1
  constructor <;> nlinarith

/-- `√(m d L/2) ≤ m √(η L/2)` when `d ≤ η m`. -/
lemma sqrt_le_mul_sqrt {d η L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L) (hdη : d ≤ η * m) :
    √(m * d * L / 2) ≤ m * √(η * L / 2) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hη : 0 ≤ η * m := hd.trans hdη
  calc √(m * d * L / 2) ≤ √((m : ℝ) ^ 2 * (η * L / 2)) := by
        apply sqrt_le_sqrt
        have : (m : ℝ) * d * L ≤ m * (η * m) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdη hm) hL
        nlinarith
    _ = m * √(η * L / 2) := by
        rw [sqrt_mul (sq_nonneg _), sqrt_sq hm]

/-- **(15) per active site.** If `d ≤ η m` then
`D(J ‖ J^rev) ≥ 3m (Γ - η - ℓ √(η ln 2 / 2))` for Cycle; dividing by the number `n ≥ 3m` of
sites (reset sites add nothing to the divergence) gives (15). -/
theorem asym_kCyc_ge_eta {p η : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2)
    (hdη : (Module.finrank (ZMod 2) W : ℝ) ≤ η * m) :
    3 * m * (capGamma p - η - ell p * √(η * log 2 / 2)) ≤ asym (cycJ (wNoise W p)) := by
  have h := (asym_kCyc_wNoise_bounds W h0 hp).1
  have hs := sqrt_le_mul_sqrt (Nat.cast_nonneg _) (log_pos one_lt_two).le hdη
  have hl := ell_nonneg h0 hp
  have : ell p * √(m * Module.finrank (ZMod 2) W * log 2 / 2) ≤
      ell p * (m * √(η * log 2 / 2)) := mul_le_mul_of_nonneg_left hs hl
  nlinarith

/-- **(13).** Both updates have `I(X;Y) = 3 (m - H(q))`, `H(Y | X) = 3 H(q)`, and
`3 (m C₁ - d) ≤ I(X;Y) ≤ 3 m C₁`. -/
theorem mutualInfo_kCyc_wNoise_bounds {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    mutualInfo (cycJ (wNoise W p)) = mutualInfo (copyJ (wNoise W p)) ∧
      condEnt (cycJ (wNoise W p)) = condEnt (copyJ (wNoise W p)) ∧
      mutualInfo (copyJ (wNoise W p)) + condEnt (copyJ (wNoise W p)) = 3 * m ∧
      3 * (m * capC1 p - Module.finrank (ZMod 2) W) ≤ mutualInfo (copyJ (wNoise W p)) ∧
      mutualInfo (copyJ (wNoise W p)) ≤ 3 * (m * capC1 p) := by
  have hq := isLaw_wNoise W h0.le h1.le
  obtain ⟨-, -, -, hcr, hmr⟩ := lemma4_rev hq
  obtain ⟨-, hcc, hmc, -⟩ := lemma4_cyc hq (wNoise_pos W h0 h1)
  have hA := kl_wNoise_unif_bounds W h0 h1
  rw [kl_unif_word hq] at hA
  refine ⟨by rw [hmc, hmr], by rw [hcc, hcr], by rw [hmr, hcr]; ring, ?_, ?_⟩ <;>
    · rw [hmr]; linarith [hA.1, hA.2]

/-- The memory bound (13) in the form `I(X;Y) ≥ 3m (C₁ - η)` when `d ≤ η m`. -/
theorem mutualInfo_ge_eta {p η : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (hdη : (Module.finrank (ZMod 2) W : ℝ) ≤ η * m) :
    3 * m * (capC1 p - η) ≤ mutualInfo (cycJ (wNoise W p)) := by
  obtain ⟨he, -, -, hlo, -⟩ := mutualInfo_kCyc_wNoise_bounds W h0 h1
  rw [he]
  nlinarith

/-- **Per active site, with explicit errors** (`n = 3m`, `m > 0`, `d = dim W`):
`Γ - d/m - ℓ √((d/m) ln 2 / 2) ≤ D(J ‖ J^rev)/(3m) ≤ Γ` for Cycle. -/
theorem asym_div_bounds {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) (hm : 0 < m) :
    capGamma p - (Module.finrank (ZMod 2) W : ℝ) / m -
        ell p * √((Module.finrank (ZMod 2) W : ℝ) / m * log 2 / 2) ≤
      asym (cycJ (wNoise W p)) / (3 * m) ∧
      asym (cycJ (wNoise W p)) / (3 * m) ≤ capGamma p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hdr : (Module.finrank (ZMod 2) W : ℝ) ≤ (Module.finrank (ZMod 2) W : ℝ) / m * m := by
    rw [div_mul_cancel₀ _ hm'.ne']
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have := asym_kCyc_ge_eta W h0 hp hdr
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have := (asym_kCyc_wNoise_bounds W h0 hp).2
    linarith

/-- **Memory per active site** (`n = 3m`, `m > 0`): `C₁ - d/m ≤ I(X;Y)/(3m) ≤ C₁`, for both
updates. -/
theorem mutualInfo_div_bounds {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hm : 0 < m) :
    capC1 p - (Module.finrank (ZMod 2) W : ℝ) / m ≤ mutualInfo (cycJ (wNoise W p)) / (3 * m) ∧
      mutualInfo (cycJ (wNoise W p)) / (3 * m) ≤ capC1 p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨he, -, -, hlo, hup⟩ := mutualInfo_kCyc_wNoise_bounds W h0 h1
  rw [he]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : (capC1 p - (Module.finrank (ZMod 2) W : ℝ) / m) * (3 * m) =
        3 * (m * capC1 p - Module.finrank (ZMod 2) W) := by
      field_simp
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

end Bounds

/-! ### The limits -/

/-- **Both limits with one process.** Along any sequence of sizes `m j > 0` and subspaces
`W j ⊆ 𝔽₂^{m j}` with `dim W j / m j → 0`, Cycle has divergence per active site
`D(J ‖ J^rev)/(3 m) → Γ` and memory per active site `I(X;Y)/(3 m) → C₁`, and Copy has the
same memory (`mutualInfo_kCyc_wNoise_bounds`) with zero divergence (`asym_kRev`). -/
theorem tendsto_saturate {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) (mm : ℕ → ℕ)
    (W : ∀ j, Submodule (ZMod 2) (Word (mm j))) [∀ j, DecidablePred (· ∈ W j)]
    (hm : ∀ j, 0 < mm j)
    (hd : Tendsto (fun j => (Module.finrank (ZMod 2) (W j) : ℝ) / mm j) atTop (𝓝 0)) :
    Tendsto (fun j => asym (cycJ (wNoise (W j) p)) / (3 * mm j)) atTop (𝓝 (capGamma p)) ∧
      Tendsto (fun j => mutualInfo (cycJ (wNoise (W j) p)) / (3 * mm j)) atTop
        (𝓝 (capC1 p)) := by
  have h1 : p < 1 := by linarith
  set r : ℕ → ℝ := fun j => (Module.finrank (ZMod 2) (W j) : ℝ) / mm j with hr
  have hmpos : ∀ j, (0 : ℝ) < 3 * mm j := fun j => by have := hm j; positivity
  have hdr : ∀ j, (Module.finrank (ZMod 2) (W j) : ℝ) ≤ r j * mm j := fun j => by
    rw [hr, div_mul_cancel₀]
    exact_mod_cast (hm j).ne'
  constructor
  · have hlow : Tendsto (fun j => capGamma p - r j - ell p * √(r j * log 2 / 2)) atTop
        (𝓝 (capGamma p)) := by
      have : Tendsto (fun j => capGamma p - r j - ell p * √(r j * log 2 / 2)) atTop
          (𝓝 (capGamma p - 0 - ell p * √(0 * log 2 / 2))) :=
        ((tendsto_const_nhds.sub hd).sub
          (tendsto_const_nhds.mul ((hd.mul_const _).div_const _).sqrt))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun j => ?_)
      (fun j => ?_)
    · rw [le_div_iff₀ (hmpos j)]
      have := asym_kCyc_ge_eta (W j) h0 hp (hdr j)
      linarith
    · rw [div_le_iff₀ (hmpos j)]
      have := (asym_kCyc_wNoise_bounds (W j) h0 hp).2
      linarith
  · have hlow : Tendsto (fun j => capC1 p - r j) atTop (𝓝 (capC1 p)) := by
      simpa using (tendsto_const_nhds (x := capC1 p)).sub hd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun j => ?_)
      (fun j => ?_)
    · rw [le_div_iff₀ (hmpos j)]
      have := mutualInfo_ge_eta (W j) h0 h1 (hdr j)
      linarith
    · rw [div_le_iff₀ (hmpos j)]
      obtain ⟨he, -, -, -, hup⟩ := mutualInfo_kCyc_wNoise_bounds (W j) h0 h1
      rw [he]
      linarith

open Classical in
/-- Non-vacuity of the hypotheses of `tendsto_saturate`: the zero subspaces of `𝔽₂^{j+1}`. -/
example {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) :
    Tendsto (fun j : ℕ => asym (cycJ (wNoise (⊥ : Submodule (ZMod 2) (Word (j + 1))) p)) /
      (3 * ((j + 1 : ℕ) : ℝ))) atTop (𝓝 (capGamma p)) :=
  (tendsto_saturate h0 hp (fun j => j + 1) (fun _ => ⊥) (fun j => Nat.succ_pos j)
    (by simp)).1

/-! ### The matrix noise -/

section Matrix
variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- Relabelling the rows keeps small row sets independent (to pass from the rows `T` given by
`Irrev.Matrix.exists_matrix_on_graph` to `Fin m`). -/
theorem rowsIndependent_submatrix {ι ι' : Type*} {k : ℕ} {A : Matrix ι β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (e : ι' ≃ ι) :
    Irrev.Matrix.RowsIndependent k (A.submatrix e id) := by
  intro S hS
  have h := hA (S.map e.toEmbedding) (by rw [Finset.card_map]; exact hS)
  let f : S → S.map e.toEmbedding := fun i => ⟨e i, Finset.mem_map_of_mem _ i.2⟩
  have hf : Function.Injective f := fun i j hij => by
    apply Subtype.ext
    have := congrArg Subtype.val hij
    exact e.injective this
  exact h.comp f hf

omit [DecidableEq β] in
/-- Relabelling the rows does not change `d = dim im A`. -/
theorem finrank_range_submatrix {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (A : Matrix ι β (ZMod 2)) (e : ι' ≃ ι) :
    Module.finrank (ZMod 2) (LinearMap.range (A.submatrix e id).mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) :=
  Matrix.rank_submatrix A e (Equiv.refl β)

/-- The flips of `Irrev.Matrix` are those of `Irrev.Cyclic`. -/
lemma bernProd_eq_flipLaw (p : ℝ) :
    (Irrev.Matrix.bernProd p : Word m → ℝ) = flipLaw m p := by
  funext e
  simp only [Irrev.Matrix.bernProd, flipLaw, prodLaw, bern]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : e i = 0
  · simp [h]
  · have h1 : e i = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ h
    simp [h1]

/-- The noise word of a matrix `A` with image `W`. -/
theorem noiseLaw_eq_wNoise_of_range (A : Matrix (Fin m) β (ZMod 2))
    (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)]
    (hW : LinearMap.range A.mulVecLin = W) (p : ℝ) :
    Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) = wNoise W p := by
  funext z
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹
  have hmem : ∀ U : β → ZMod 2, A *ᵥ U ∈ W := fun U => by rw [← hW]; exact ⟨U, rfl⟩
  let g : (β → ZMod 2) → W := fun U => ⟨A *ᵥ U, hmem U⟩
  have hg : ∀ U, ((g U : W) : Word m) = A *ᵥ U := fun U => rfl
  have hrank : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) =
      Module.finrank (ZMod 2) W := by rw [hW]
  have hfib : ∀ w : W, (#{U : β → ZMod 2 | g U = w} : ℝ) * c = (Fintype.card W : ℝ)⁻¹ := by
    intro w
    have h := Irrev.Matrix.card_mulVec_eq_mul A (z := (w : Word m)) (by rw [hW]; exact w.2)
    rw [hrank] at h
    have hset : (univ.filter fun U : β → ZMod 2 => g U = w) =
        univ.filter fun U : β → ZMod 2 => A *ᵥ U = (w : Word m) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, hg]
    rw [hset, card_subspace_eq W]
    have hR : (#{U : β → ZMod 2 | A *ᵥ U = (w : Word m)} : ℝ) *
        2 ^ Module.finrank (ZMod 2) W = 2 ^ Fintype.card β := by
      exact_mod_cast h
    have h2 : (2 : ℝ) ^ Module.finrank (ZMod 2) W ≠ 0 := by positivity
    rw [show (#{U : β → ZMod 2 | A *ᵥ U = (w : Word m)} : ℝ) =
      2 ^ Fintype.card β / 2 ^ Module.finrank (ZMod 2) W by rw [← hR]; field_simp]
    field_simp
    exact mul_inv_cancel₀ (by positivity)
  rw [Irrev.Matrix.noiseLaw, bernProd_eq_flipLaw, wNoise_apply]
  have := Finset.sum_fiberwise' (univ : Finset (β → ZMod 2)) g
    (fun w : W => c * flipLaw m p (z - (w : Word m)))
  simp only [hg] at this
  rw [← this]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hfib]

/-- **The noise word of the matrix** (section "One matrix, two dynamics and a code"): the law of
`A₀ U ⊕ E`, `U` a uniform source vector and `E` independent flips of rate `p`, is a uniform word
of `W = im A₀` followed by the flips. -/
theorem noiseLaw_eq_wNoise (A : Matrix (Fin m) β (ZMod 2))
    [DecidablePred (· ∈ LinearMap.range A.mulVecLin)] (p : ℝ) :
    Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) =
      wNoise (LinearMap.range A.mulVecLin) p :=
  noiseLaw_eq_wNoise_of_range A _ rfl p

variable (A : Matrix (Fin m) β (ZMod 2)) [DecidablePred (· ∈ LinearMap.range A.mulVecLin)]

/-- The matrix noise is a law, strictly positive for `0 < p < 1`. -/
lemma matrixNoise_isLaw_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    IsLaw (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) ∧
      ∀ z, 0 < Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z := by
  rw [noiseLaw_eq_wNoise]
  exact ⟨isLaw_wNoise _ h0.le h1.le, wNoise_pos _ h0 h1⟩

/-- **Approaching both limits with one process** (Theorem 1, lower bounds for `Γ` and `C₁`;
(13)–(15)), for the matrix noise `q = law(A₀ U ⊕ E)` with `0 < p ≤ 1/2`, `d = dim im A₀ ≤ η m`:
1. Cycle: `3m (Γ - η - ℓ √(η ln 2/2)) ≤ D(J ‖ J^rev) ≤ 3 m Γ`;
2. Copy: `D(J ‖ J^rev) = 0`;
3. the two updates have the same memory and the same entropy rate, and
   `3m (C₁ - η) ≤ I(X;Y) ≤ 3 m C₁`, `I(X;Y) + H(Y | X) = 3m`;
4. the two updates have the same multiset of probabilities of full movies of every length `t`,
   from any initial law `μ`. -/
theorem saturate_bounds {p η : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2)
    (hdη : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ η * m) :
    let q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
    (3 * m * (capGamma p - η - ell p * √(η * log 2 / 2)) ≤ asym (cycJ q) ∧
        asym (cycJ q) ≤ 3 * m * capGamma p) ∧
      asym (copyJ q) = 0 ∧
      (mutualInfo (cycJ q) = mutualInfo (copyJ q) ∧ condEnt (cycJ q) = condEnt (copyJ q) ∧
        mutualInfo (copyJ q) + condEnt (copyJ q) = 3 * m ∧
        3 * m * (capC1 p - η) ≤ mutualInfo (copyJ q) ∧
        mutualInfo (copyJ q) ≤ 3 * m * capC1 p) ∧
      ∀ (μ : Tri (Word m) → ℝ) (t : ℕ),
        (univ : Finset (Fin (t + 1) → Tri (Word m))).val.map (pathMass (kCyc q) μ t) =
          (univ : Finset (Fin (t + 1) → Tri (Word m))).val.map (pathMass (kRev q) μ t) := by
  intro q
  have h1 : p < 1 := by linarith
  have hq : q = wNoise (LinearMap.range A.mulVecLin) p := noiseLaw_eq_wNoise A p
  have hB := asym_kCyc_wNoise_bounds (LinearMap.range A.mulVecLin) h0 hp
  have hE := asym_kCyc_ge_eta (LinearMap.range A.mulVecLin) h0 hp hdη
  have hM := mutualInfo_kCyc_wNoise_bounds (LinearMap.range A.mulVecLin) h0 h1
  have hMη := mutualInfo_ge_eta (LinearMap.range A.mulVecLin) h0 h1 hdη
  rw [← hq] at hB hE hM hMη
  refine ⟨⟨hE, by linarith [hB.2]⟩, asym_kRev word_neg, ⟨hM.1, hM.2.1, hM.2.2.1, ?_, ?_⟩,
    fun μ t => multiset_pathMass_eq q μ t⟩
  · rw [← hM.1]; exact hMη
  · linarith [hM.2.2.2.2]

end Matrix

/-! ### Coin records for both updates -/

section Records
open Irrev.Observer

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The `k`-wise uniformity of the matrix noise, in the form used by the observer part. -/
lemma kWiseUniform_matrixNoise {k : ℕ} {A : Matrix (Fin m) β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (p : ℝ) :
    Irrev.Observer.KWiseUniform k (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) :=
  kWiseUniform_iff_inv.2 (Irrev.Matrix.noiseLaw_bernProd_kWiseUniform hA p)

/-- The observer form of Cycle (`addKernel (cycleT) Z` on `Fin 3 × Fin m`) is `kCyc q` read
through the three groups `triEquiv`. -/
theorem addKernel_cycleT_eq_kCyc (q : Word m → ℝ) (x y : Cfg (Fin 3 × Fin m)) :
    addKernel ⇑(cycleT (Fin m)) (blockLaw fun _ => q) x y =
      kCyc q (triEquiv (Fin m) x) (triEquiv (Fin m) y) := by
  rw [addKernel_cycleT_three, kCyc, noise3_apply]
  rfl

/-- The observer form of Copy is `kRev q` read through `triEquiv`. -/
theorem addKernel_id_eq_kRev (q : Word m → ℝ) (x y : Cfg (Fin 3 × Fin m)) :
    addKernel id (blockLaw fun _ => q) x y =
      kRev q (triEquiv (Fin m) x) (triEquiv (Fin m) y) := by
  rw [addKernel_id_three, kRev, noise3_apply]
  rfl

/-- The uniform law of the observer part is the uniform law on the three groups. -/
lemma uniformLaw_eq_unif (x : Cfg (Fin 3 × Fin m)) :
    uniformLaw (Fin 3 × Fin m) x = unif (Tri (Word m)) (triEquiv (Fin m) x) := by
  simp only [uniformLaw, unif, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  push_cast
  rw [one_div, inv_pow]
  ring

/-- A movie of Cycle in the observer form has the mass of the corresponding movie of
`kCyc q` (`Irrev.Cyclic.pathMass`), and likewise for Copy. -/
theorem chainLaw_eq_pathMass (q : Word m → ℝ) (t : ℕ) (ω : Fin (t + 1) → Cfg (Fin 3 × Fin m)) :
    chainLaw (uniformLaw _) (addKernel ⇑(cycleT (Fin m)) (blockLaw fun _ => q)) t ω =
        pathMass (kCyc q) (unif (Tri (Word m))) t (fun s => triEquiv (Fin m) (ω s)) ∧
      chainLaw (uniformLaw _) (addKernel id (blockLaw fun _ => q)) t ω =
        pathMass (kRev q) (unif (Tri (Word m))) t (fun s => triEquiv (Fin m) (ω s)) := by
  simp only [chainLaw, pathMass, uniformLaw_eq_unif, addKernel_cycleT_eq_kCyc,
    addKernel_id_eq_kRev, and_self]

/-- **The same list of movie probabilities**, in the observer form: for every length `t`, the
stationary movies of Cycle and of Copy have the same multiset of probabilities. -/
theorem multiset_chainLaw_eq (q : Word m → ℝ) (t : ℕ) :
    (univ : Finset (Fin (t + 1) → Cfg (Fin 3 × Fin m))).val.map
        (chainLaw (uniformLaw _) (addKernel ⇑(cycleT (Fin m)) (blockLaw fun _ => q)) t) =
      (univ : Finset (Fin (t + 1) → Cfg (Fin 3 × Fin m))).val.map
        (chainLaw (uniformLaw _) (addKernel id (blockLaw fun _ => q)) t) := by
  let e : (Fin (t + 1) → Cfg (Fin 3 × Fin m)) ≃ (Fin (t + 1) → Tri (Word m)) :=
    Equiv.arrowCongr (Equiv.refl _) (triEquiv (Fin m)).toEquiv
  have hc : chainLaw (uniformLaw _) (addKernel ⇑(cycleT (Fin m)) (blockLaw fun _ => q)) t =
      pathMass (kCyc q) (unif (Tri (Word m))) t ∘ e := by
    funext ω; exact (chainLaw_eq_pathMass q t ω).1
  have hr : chainLaw (uniformLaw _) (addKernel id (blockLaw fun _ => q)) t =
      pathMass (kRev q) (unif (Tri (Word m))) t ∘ e := by
    funext ω; exact (chainLaw_eq_pathMass q t ω).2
  rw [hc, hr, ← Multiset.map_map, ← Multiset.map_map, Multiset.map_univ_val_equiv e]
  exact multiset_pathMass_eq q _ t

/-- **Coin records for both updates** ("For either kernel, any `k` next sites are uniform given
the entire current state", and the same for the reversed chains): with `Z` three independent
copies of the matrix noise, Copy and Cycle and their time reversals are `k`-wise fresh, and
every observer with private coins reading at most `k` distinct sites per frame, adaptively and
over any number of frames, gets the same output law from fresh noise and from both updates,
forwards and backwards. -/
theorem saturate_records {k : ℕ} {A : Matrix (Fin m) β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (p : ℝ) :
    let Z : Cfg (Fin 3 × Fin m) → ℝ :=
      blockLaw fun _ => Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
    (KWiseFresh k (addKernel id Z) ∧ KWiseFresh k (revKernel (addKernel id Z)) ∧
      KWiseFresh k (addKernel ⇑(cycleT (Fin m)) Z) ∧
      KWiseFresh k (revKernel (addKernel ⇑(cycleT (Fin m)) Z))) ∧
    ∀ {C O : Type} [Fintype C] [DecidableEq O] (t : ℕ)
      (R : RandObserver C (Fin (t + 1) × (Fin 3 × Fin m)) O),
      (∀ c, Budget k (R.tree c)) → ∀ o : O,
      R.law movieAns (chainLaw (uniformLaw _) (addKernel id Z) t) o =
          R.law movieAns (freshLaw t) o ∧
        R.law movieAns (revPath (chainLaw (uniformLaw _) (addKernel id Z) t)) o =
          R.law movieAns (freshLaw t) o ∧
        R.law movieAns (chainLaw (uniformLaw _) (addKernel ⇑(cycleT (Fin m)) Z) t) o =
          R.law movieAns (freshLaw t) o ∧
        R.law movieAns (revPath (chainLaw (uniformLaw _) (addKernel ⇑(cycleT (Fin m)) Z) t)) o =
          R.law movieAns (freshLaw t) o := by
  intro Z
  have hq := kWiseUniform_matrixNoise hA p
  exact ⟨rules9_kWiseFresh hq, fun t R hR o => theorem2_item2_rules9 hq R hR o⟩

end Records

end Saturate
end Cap
end Irrev
