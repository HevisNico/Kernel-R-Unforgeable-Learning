module

public import QuantBallLower

/-!
# A parity of few flats that covers the Hamming ball

Proposition `blocks` of the note *Quantified derandomization for polynomials and depth-three
circuits* (section "How many queries are necessary?"): for `h = ⌊n^α⌋` and large `n`, a parity
of `O_k((n/h)^k)` flat indicators is one on `H_k` and has fewer than `2^h` ones. Together with
`cover_cost` this shows that the order `(n/h)^k` of the covering cost is attained.

* `exists_upper_solution`: the system `∑_{S ⊇ T, |S| ≤ k} λ_S = 1` (`|T| ≤ k`) is solvable over
  `𝔽₂` (its matrix is the transpose of the unitriangular row matrix of the ball).
* `blocks_finite`: for any partition of the coordinates into `t` blocks of size at most `d`, a
  parity of at most `D(t, k)` block flats equals one on `H_k` and has at most `D(t,k) 2^{kd}` ones.
* `blocks_asymptotic`: Proposition `blocks`.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module Real Filter

variable {n : ℕ}

/-! ## Solving the upper unitriangular system -/

/-- There are coefficients `λ_S` (`|S| ≤ k`) with `∑_{S ⊇ T, |S| ≤ k} λ_S = 1` for every
`|T| ≤ k`. -/
theorem exists_upper_solution (t k : ℕ) :
    ∃ lam : Mon t k → ZMod 2, ∀ T : Mon t k,
      ∑ S : Mon t k, (if T.1 ⊆ S.1 then lam S else 0) = 1 := by
  classical
  let R : Matrix (Mon t k) (Mon t k) (ZMod 2) := Matrix.of fun T S => row k (ofSet T.1) S
  let e : Mon t k → ball t k := fun T =>
    ⟨ofSet T.1, mem_ball.mpr (by rw [wt, supp_ofSet]; exact T.2)⟩
  have he : Function.Injective e := fun T T' h => by
    have := congrArg (fun x : ball t k => supp (x : Cube t)) h
    simp only [e, supp_ofSet] at this
    exact Subtype.ext this
  have hrows : LinearIndependent (ZMod 2) R.row := by
    have := (rowIndep_ball t k).comp e he
    exact this
  have hR : IsUnit R := Matrix.linearIndependent_row_iff_isUnit.mp hrows
  have hRt : IsUnit R.transpose := (Matrix.isUnit_transpose R).mpr hR
  obtain ⟨lam, hlam⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hRt) (fun _ => 1)
  refine ⟨lam, fun T => ?_⟩
  have := congrFun hlam T
  rw [Matrix.mulVec, dotProduct] at this
  rw [← this]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [R, Matrix.transpose_apply, Matrix.of_apply, row, mono_eq_supp, supp_ofSet]
  split_ifs <;> simp

/-! ## Block flats -/

/-- The coordinate subspace of strings supported on the blocks in `S`. -/
def blockSub {t : ℕ} (β : Fin n → Fin t) (S : Finset (Fin t)) :
    Submodule (ZMod 2) (Cube n) where
  carrier := {x | ∀ i, β i ∉ S → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

/-- The flat `A_S` of strings supported on the blocks in `S`. -/
def blockFlat {t : ℕ} (β : Fin n → Fin t) (S : Finset (Fin t)) :
    AffineSubspace (ZMod 2) (Cube n) :=
  (blockSub β S).toAffineSubspace

lemma mem_blockFlat {t : ℕ} (β : Fin n → Fin t) (S : Finset (Fin t)) (x : Cube n) :
    x ∈ blockFlat β S ↔ (supp x).image β ⊆ S := by
  rw [blockFlat, Submodule.mem_toAffineSubspace]
  show (∀ i, β i ∉ S → x i = 0) ↔ _
  constructor
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    by_contra hS
    have := h i hS
    simp [supp, this] at hi
  · intro h i hi
    by_contra hx
    exact hi (h (Finset.mem_image.mpr ⟨i, by simp [supp, hx], rfl⟩))

lemma card_blockFlat_le {t d : ℕ} (β : Fin n → Fin t)
    (hβ : ∀ j, (univ.filter fun i => β i = j).card ≤ d) (S : Finset (Fin t))
    [DecidablePred (· ∈ blockFlat β S)] :
    (univ.filter (· ∈ blockFlat β S)).card ≤ 2 ^ (S.card * d) := by
  classical
  let r : Cube n → ({i // β i ∈ S} → ZMod 2) := fun x i => x i
  have hinj : Set.InjOn r (univ.filter (· ∈ blockFlat β S) : Finset (Cube n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, ] at hx hy
    have hx' : ∀ i, β i ∉ S → x i = 0 := hx
    have hy' : ∀ i, β i ∉ S → y i = 0 := hy
    funext i
    by_cases hi : β i ∈ S
    · exact congrFun hxy ⟨i, hi⟩
    · rw [hx' i hi, hy' i hi]
  have h1 := Finset.card_le_card_of_injOn r (fun x _ => Finset.mem_univ (r x)) hinj
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype] at h1
  have h2 : (univ.filter fun i => β i ∈ S).card ≤ S.card * d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := S) (fun i hi => by simpa using hi)]
    calc ∑ j ∈ S, ((univ.filter fun i => β i ∈ S).filter fun i => β i = j).card
        ≤ ∑ _j ∈ S, d := Finset.sum_le_sum fun j _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
            (by simpa using hβ j)
      _ = S.card * d := by simp
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-- **The block construction (finite form).** For a partition `β` of the coordinates into `t`
blocks of size at most `d`, there is a parity of at most `D(t, k)` flat indicators (block flats)
which equals one on `H_k` and has at most `D(t, k) 2^{kd}` ones. -/
theorem blocks_finite {t d : ℕ} (k : ℕ) (β : Fin n → Fin t)
    (hβ : ∀ j, (univ.filter fun i => β i = j).card ≤ d) :
    ∃ f : Cube n → ZMod 2, IsFlatParity (D t k) f ∧ (∀ x ∈ ball n k, f x = 1) ∧
      (exc f 0).card ≤ D t k * 2 ^ (k * d) := by
  classical
  obtain ⟨lam, hlam⟩ := exists_upper_solution t k
  let e := Fintype.equivFin (Mon t k)
  let f : Cube n → ZMod 2 :=
    flatParity 0 (fun j => lam (e.symm j)) (fun j => blockFlat β (e.symm j).1)
  have hsum : ∀ x, f x = ∑ S : Mon t k, (if (supp x).image β ⊆ S.1 then lam S else 0) := by
    intro x
    simp only [f, flatParity, zero_add]
    rw [Equiv.sum_comp e.symm (fun S => lam S * flatInd (blockFlat β S.1) x)]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : (supp x).image β ⊆ S.1
    · rw [flatInd_of_mem ((mem_blockFlat β S.1 x).mpr hS), ite_eq_left hS, mul_one]
    · rw [flatInd_of_notMem (fun h => hS ((mem_blockFlat β S.1 x).mp h)), ite_eq_right hS,
        mul_zero]
  have hf : ∀ x, f x = if ((supp x).image β).card ≤ k then 1 else 0 := by
    intro x
    rw [hsum]
    split_ifs with hk
    · exact hlam ⟨(supp x).image β, hk⟩
    · refine Finset.sum_eq_zero fun S _ => ite_eq_right fun hS => hk ?_
      exact (Finset.card_le_card hS).trans S.2
  refine ⟨f, ?_, ?_, ?_⟩
  · exact ⟨Fintype.card (Mon t k), (card_mon t k).le, 0,
      usedFlats (fun j => lam (e.symm j)) (fun j => blockFlat β (e.symm j).1),
      flatParity_eq _ _ _⟩
  · intro x hx
    rw [hf, ite_eq_left]
    exact Finset.card_image_le.trans (mem_ball.mp hx)
  · have hsub : exc f 0 ⊆ (univ : Finset (Mon t k)).biUnion
        fun S => univ.filter (· ∈ blockFlat β S.1) := by
      intro x hx
      simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and, hf] at hx
      have hk : ((supp x).image β).card ≤ k := by
        by_contra h; exact hx (ite_eq_right h)
      refine Finset.mem_biUnion.mpr ⟨⟨(supp x).image β, hk⟩, Finset.mem_univ _, ?_⟩
      simpa using (mem_blockFlat β _ x).mpr subset_rfl
    calc (exc f 0).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ S : Mon t k, (univ.filter (· ∈ blockFlat β S.1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _S : Mon t k, 2 ^ (k * d) := Finset.sum_le_sum fun S _ =>
          (card_blockFlat_le β hβ S.1).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ S.2))
      _ = D t k * 2 ^ (k * d) := by
          rw [Finset.sum_const, Finset.card_univ, card_mon, smul_eq_mul]

/-! ## The asymptotic form -/

/-- Blocks of `d` consecutive coordinates: `β(i) = ⌊i/d⌋`. -/
def consecBlocks (n d : ℕ) : Fin n → Fin (n / d + 1) :=
  fun i => ⟨i / d, Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)⟩

lemma consecBlocks_fiber (n d : ℕ) (hd : 0 < d) (j : Fin (n / d + 1)) :
    (univ.filter fun i => consecBlocks n d i = j).card ≤ d := by
  have hinj : Set.InjOn (fun i : Fin n => (i : ℕ) % d)
      (univ.filter fun i => consecBlocks n d i = j : Finset (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, consecBlocks,
      Fin.ext_iff] at hx hy
    apply Fin.ext
    have h1 := Nat.div_add_mod (x : ℕ) d
    have h2 := Nat.div_add_mod (y : ℕ) d
    simp only at hxy
    rw [hx] at h1; rw [hy] at h2
    omega
  have := Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ) % d)
    (t := range d) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hd)) hinj
  simpa using this

/-- Polynomials are eventually smaller than `2^{(n^α - 1)/2}`. -/
lemma eventually_poly_lt_exp {α : ℝ} (hα0 : 0 < α) (k : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ N : ℕ, ∀ n ≥ N, K * (n : ℝ) ^ k < (2 : ℝ) ^ (((n : ℝ) ^ α - 1) / 2) := by
  have hb : (0 : ℝ) < Real.log 2 / 2 := by positivity
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / α) (Real.log 2 / 2) hb).comp
    ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)
  have h2 := h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * K)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := le_of_max_le_right hn; omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have h := hN n (le_of_max_le_left hn)
  simp only [Function.comp_apply] at h
  have hpow : ((n : ℝ) ^ α) ^ (k / α) = (n : ℝ) ^ k := by
    rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hα0.ne', Real.rpow_natCast]
  have hexp : Real.exp (-(Real.log 2 / 2) * (n : ℝ) ^ α) = (2 : ℝ) ^ (-((n : ℝ) ^ α / 2)) := by
    rw [Real.rpow_def_of_pos (x := 2) (by norm_num)]; congr 1; ring
  rw [hpow, hexp] at h
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ α / 2) := by positivity
  have hsplit : (2 : ℝ) ^ (((n : ℝ) ^ α - 1) / 2) =
      (2 : ℝ) ^ ((n : ℝ) ^ α / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hneg : (2 : ℝ) ^ (-((n : ℝ) ^ α / 2)) = ((2 : ℝ) ^ ((n : ℝ) ^ α / 2))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [hneg, ← div_eq_mul_inv, div_lt_iff₀ h2pos] at h
  rw [hsplit]
  have h3 : K * (n : ℝ) ^ k < (2 : ℝ) ^ ((n : ℝ) ^ α / 2) / 2 := by
    calc K * (n : ℝ) ^ k < K * (1 / (2 * K) * (2 : ℝ) ^ ((n : ℝ) ^ α / 2)) :=
          mul_lt_mul_of_pos_left h hK
      _ = (2 : ℝ) ^ ((n : ℝ) ^ α / 2) / 2 := by field_simp
  nlinarith

/-- **Proposition `blocks`.** Fix `k ≥ 1` and `0 < α < 1` and put `h = ⌊n^α⌋`. For all
sufficiently large `n`, some constant plus the parity of at most
`(k+1)(4k+2)^k (n/h)^k = O_k((n/h)^k)` flat indicators is one on `H_k` and has fewer than `2^h`
ones. (Blocks of `d = ⌊h/(2k)⌋` consecutive coordinates; the flats are the strings supported on
at most `k` blocks.) -/
theorem blocks_asymptotic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ,
      (m : ℝ) ≤ (k + 1) * (4 * k + 2) ^ k * ((n : ℝ) / ⌊(n : ℝ) ^ α⌋₊) ^ k ∧
      ∃ f : Cube n → ZMod 2, IsFlatParity m f ∧ (∀ x ∈ ball n k, f x = 1) ∧
        (exc f 0).card < 2 ^ ⌊(n : ℝ) ^ α⌋₊ := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_lt (by linarith : -α < 0)
    (by positivity : (0 : ℝ) < 1 / (4 * k + 1))
  obtain ⟨N2, hN2⟩ := eventually_poly_lt_exp hα0 k (by positivity : (0 : ℝ) < (k + 1) * 3 ^ k)
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set y := (n : ℝ) ^ α with hy
  set h := ⌊y⌋₊ with hh
  have hy0 : 0 ≤ y := by positivity
  -- `y > 4k + 1`, hence `h ≥ 4k`
  have hy4 : (4 * k + 1 : ℝ) < y := by
    have := hN1 n (le_of_max_le_left (le_of_max_le_left hn))
    rw [Real.rpow_neg hn0.le, ← hy] at this
    have hypos : 0 < y := by positivity
    rw [inv_lt_comm₀ hypos (by positivity), one_div, inv_inv] at this
    exact this
  have hh4 : 4 * k ≤ h := by
    have : ((4 * k : ℕ) : ℝ) ≤ y := by push_cast; linarith
    exact Nat.le_floor this
  have hhy : (h : ℝ) ≤ y := Nat.floor_le hy0
  have hyh : y < h + 1 := Nat.lt_floor_add_one y
  have hyn : y ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hnr hα1.le
    rwa [Real.rpow_one] at this
  have hhpos : (0 : ℝ) < h := by
    have : (4 * k : ℝ) ≤ h := by exact_mod_cast hh4
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set d := h / (2 * k) with hd
  have hdpos : 0 < d := Nat.div_pos (by omega) (by omega)
  have hd2 : d * (2 * k) ≤ h := Nat.div_mul_le_self h (2 * k)
  have hd3 : h < d * (2 * k) + 2 * k := Nat.lt_div_mul_add (by omega)
  obtain ⟨f, hf, hball, hexc⟩ := blocks_finite (t := n / d + 1) k (consecBlocks n d)
    (consecBlocks_fiber n d hdpos)
  set t := n / d + 1
  have hDt := D_le_pow t k
  -- real bound on `t + 1`
  have htr : ((t + 1 : ℕ) : ℝ) ≤ (4 * k + 2) * ((n : ℝ) / h) := by
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    have hdr : (h : ℝ) / (4 * k) ≤ d := by
      have : ((h : ℕ) : ℝ) < (d : ℝ) * (2 * k) + 2 * k := by exact_mod_cast hd3
      have hk4 : (4 * k : ℝ) ≤ h := by exact_mod_cast hh4
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hnd : (n : ℝ) / d ≤ 4 * k * ((n : ℝ) / h) := by
      have hdpos' : (0 : ℝ) < d := by exact_mod_cast hdpos
      rw [div_le_iff₀ hdpos']
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      calc (n : ℝ) = 4 * k * ((n : ℝ) / h) * ((h : ℝ) / (4 * k)) := by field_simp
        _ ≤ 4 * k * ((n : ℝ) / h) * d := by gcongr
    have hnh : (1 : ℝ) ≤ (n : ℝ) / h := by
      rw [le_div_iff₀ hhpos]; linarith
    calc ((t + 1 : ℕ) : ℝ) = ((n / d : ℕ) : ℝ) + 2 := by simp [t]; ring
      _ ≤ 4 * k * ((n : ℝ) / h) + 2 * ((n : ℝ) / h) := by linarith
      _ = (4 * k + 2) * ((n : ℝ) / h) := by ring
  refine ⟨D t k, ?_, f, hf, hball, ?_⟩
  · calc (D t k : ℝ) ≤ ((k + 1) * (t + 1) ^ k : ℕ) := by exact_mod_cast hDt
      _ = (k + 1) * ((t + 1 : ℕ) : ℝ) ^ k := by push_cast; ring
      _ ≤ (k + 1) * ((4 * k + 2) * ((n : ℝ) / h)) ^ k := by gcongr
      _ = (k + 1) * (4 * k + 2) ^ k * ((n : ℝ) / h) ^ k := by rw [mul_pow]; ring
  · -- `D(t, k) < 2^{h - kd}`
    have hkd : 2 * (k * d) ≤ h := by nlinarith
    have hlt : D t k < 2 ^ (h - k * d) := by
      have h1 : (D t k : ℝ) ≤ (k + 1) * 3 ^ k * (n : ℝ) ^ k := by
        have ht3 : ((t + 1 : ℕ) : ℝ) ≤ 3 * n := by
          have : t + 1 ≤ 3 * n := by
            have := Nat.div_le_self n d; omega
          exact_mod_cast this
        calc (D t k : ℝ) ≤ ((k + 1) * (t + 1) ^ k : ℕ) := by exact_mod_cast hDt
          _ = (k + 1) * ((t + 1 : ℕ) : ℝ) ^ k := by push_cast; ring
          _ ≤ (k + 1) * (3 * (n : ℝ)) ^ k := by gcongr
          _ = (k + 1) * 3 ^ k * (n : ℝ) ^ k := by rw [mul_pow]; ring
      have h2 := hN2 n (le_of_max_le_right (le_of_max_le_left hn))
      rw [← hy] at h2
      have h3 : (2 : ℝ) ^ ((y - 1) / 2) ≤ (2 : ℝ) ^ (((h - k * d : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (((h - k * d : ℕ) : ℝ)) = (h : ℝ) - (k * d : ℕ) := by
          rw [Nat.cast_sub (by omega)]
        rw [this]
        have : (2 * ((k * d : ℕ) : ℝ)) ≤ h := by exact_mod_cast hkd
        linarith
      rw [Real.rpow_natCast] at h3
      have : (D t k : ℝ) < ((2 ^ (h - k * d) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    calc (exc f 0).card ≤ D t k * 2 ^ (k * d) := hexc
      _ < 2 ^ (h - k * d) * 2 ^ (k * d) := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ h := by rw [← pow_add]; congr 1; omega

end Quant.Ball
