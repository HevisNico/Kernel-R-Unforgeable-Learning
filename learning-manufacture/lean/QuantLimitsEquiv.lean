import QuantLimitsWalsh

/-! # The cost of unrestricted selection

The finite content of Theorem `equiv` (Section `prbpp` of the note).

First direction (selection from a promise oracle): for `F : 𝔽₂^r → {0,1,2}` with `r ≥ 2`,
label `1` is valid when `Pr[F = 0] > 1/4` and label `0` is valid when `Pr[F = 0] < 3/4`
(`valid_one`, `valid_zero`), so any answer of an oracle for "`Pr[F = 0] ≥ 3/4` versus `≤ 1/4`"
gives a valid label (`gap_answer`).

Proposition `first` (`first_reduction`): every valid label of the amplified first comparison
(plurality over an extractor of the energy estimator of `QuantLimitsWalsh`) is a valid label of
the original labelling, for `n ≥ 10`; the suffix construction is such an extractor
(`suffix_isExtractor`).

Second direction (derandomization from a selector), with `Ĉ(a) = E_x C(x)(-1)^{a·x}` and the
prefix energies `E_t(p) = ∑_{a extends p} Ĉ(a)²`:
* `En_le_one`, `En_split`, `En_child_le`, `hat_sq_le_En`: energies are at most one, split over
  the four two-bit children, never increase and dominate each coefficient below them;
* `dominant_identified`: a retained child with energy above `3E(p)/4` has the largest estimate
  when `E(p) ≥ γ²` and all estimates are within `γ²/16`; `selected_falls`: a child that is not
  such a dominant child has energy at most `3E(p)/4`;
* `descent`, `descent_prefix`: after `J = ⌈log_{4/3}(1/γ²)⌉ + 1` steps the energy is below
  `γ²`, so every completion `a` of the prefix has `|Ĉ(a)| < γ` (`hat_lt_of_En_lt`);
* `restrict_avg`: substituting `x₀ = ∑_{j>0} a_j x_j` (with `a₀ = 1`) changes the acceptance
  probability by exactly `Ĉ(a)`; `round_step` combines it with the descent;
* `drift`, `drift_decides`: at most `s` rounds with `|Ĉ(a)| < 1/(32s)` move the acceptance
  probability by at most `1/32`, which separates `2/3` from `1/3`;
* `two_pow_J_le`: the enumeration cost `2^{1+2J}` is at most `32·(1024 s²)^5` for `γ = 1/(32s)`.
-/

namespace Quant.Limits
open Finset

/-! ### Valid labels and the first direction -/

section valid
variable {r : ℕ} (F : (Fin r → F2) → Fin 3)

/-- A label is valid when it is missed on at least `2^{⌊√r⌋}` inputs. -/
def Valid (k : Fin 3) : Prop := 2 ^ Nat.sqrt r ≤ #{z | F z ≠ k}

theorem pow_sqrt_le : 2 ^ Nat.sqrt r ≤ 2 ^ (r - 2) + 1 := by
  rcases Nat.lt_or_ge r 4 with h4 | h4
  · have : Nat.sqrt r < 2 := Nat.sqrt_lt'.mpr (by omega)
    have h1 : 2 ^ Nat.sqrt r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    omega
  · have hq : Nat.sqrt r + 2 ≤ r := by
      have := Nat.sqrt_le r
      rcases Nat.lt_or_ge (Nat.sqrt r) 2 with h | h <;> nlinarith
    have : 2 ^ Nat.sqrt r ≤ 2 ^ (r - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- A label missed on more than a quarter of the inputs is valid. -/
theorem valid_of_large (hr : 2 ≤ r) {k : Fin 3} (h : 2 ^ r < 4 * #{z | F z ≠ k}) :
    Valid F k := by
  unfold Valid
  have h4 : 2 ^ r = 4 * 2 ^ (r - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have := pow_sqrt_le (r := r)
  omega

theorem card_ne_add (k : Fin 3) : #{z | F z = k} + #{z | F z ≠ k} = 2 ^ r :=
  (card_filter_add_card_filter_not (s := univ) (fun z => F z = k)).trans (by simp [ZMod.card])

/-- If `Pr[F = 0] > 1/4`, label `1` is valid. -/
theorem valid_one (hr : 2 ≤ r) (h : 2 ^ r < 4 * #{z | F z = 0}) : Valid F 1 := by
  apply valid_of_large F hr
  have : #{z | F z = 0} ≤ #{z | F z ≠ 1} := by
    apply card_le_card
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]; decide
  omega

/-- If `Pr[F = 0] < 3/4`, label `0` is valid. -/
theorem valid_zero (hr : 2 ≤ r) (h : 4 * #{z | F z = 0} < 3 * 2 ^ r) : Valid F 0 := by
  apply valid_of_large F hr
  have := card_ne_add F 0
  omega

/-- **First direction of Theorem `equiv`**: any answer `b` of a decision procedure for the promise
problem "`Pr[F = 0] ≥ 3/4` (answer `true`) versus `Pr[F = 0] ≤ 1/4` (answer `false`)", arbitrary in
the gap, yields a valid label: `1` for `true`, `0` for `false`. -/
theorem gap_answer (hr : 2 ≤ r) (b : Bool) (hhi : 3 * 2 ^ r ≤ 4 * #{z | F z = 0} → b = true)
    (hlo : 4 * #{z | F z = 0} ≤ 2 ^ r → b = false) : Valid F (if b then 1 else 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply valid_zero F hr
    by_contra h
    exact absurd (hhi (by omega)) (by simp)
  · simp only [↓reduceIte]
    apply valid_one F hr
    by_contra h
    exact absurd (hlo (by omega)) (by simp)

/-- Every labelling on `r ≥ 2` bits has a valid label. -/
theorem exists_valid (hr : 2 ≤ r) : ∃ k, Valid F k := by
  by_cases h : 2 ^ r < 4 * #{z | F z = 0}
  · exact ⟨1, valid_one F hr h⟩
  · exact ⟨0, valid_zero F hr (by have := Nat.one_le_two_pow (n := r); omega)⟩

end valid

/-! ### Proposition `first`: the reduction to amplified first comparisons -/

/-- `L` is an extractor with error `ε` for sources of maximum point mass `2^{-H}`: for every test
with values in `[0,1]`, the law of `L_J X` (`J` uniform) is within `ε` of uniform. -/
def IsExtractor {R : ℕ} {I U : Type*} [Fintype I] [Fintype U] (L : I → (Fin R → F2) → U)
    (H : ℕ) (ε : ℝ) : Prop :=
  ∀ f : U → ℝ, (∀ u, 0 ≤ f u) → (∀ u, f u ≤ 1) →
    ∀ μ : (Fin R → F2) → ℝ, (∀ w, 0 ≤ μ w) → ∑ w, μ w = 1 → (∀ w, μ w * 2 ^ H ≤ 1) →
      |∑ w, μ w * avg (fun j => f (L j w)) - avg f| ≤ ε

/-- The suffix construction of Section `ext` alone is an extractor with error
`1/32 + 2m(2^{2^j})^m/(ζ²2^H)`, `ζ = 1/(16m)`. -/
theorem suffix_isExtractor {R l D m j H : ℕ} (cb : (Fin R → F2) → (Fin l → F2) → F2)
    (S : Fin m → Fin l → Fin D) (hS : ∀ r, Function.Injective (S r))
    (hSj : ∀ i r : Fin m, i ≠ r → #(shared S i r) ≤ j) (ρ : ℝ)
    (hcorr : ∀ x x' : Fin R → F2, x ≠ x' →
      |∑ u, sgn (cb x u) * sgn (cb x' u)| ≤ ρ * Fintype.card (Fin l → F2))
    (hρ : 2 * ρ ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m) :
    IsExtractor (fun y w => ext cb S w y) H
      (1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H)) := by
  intro f hf0 hf1 μ h0 h1 hH
  refine (ext_close cb S hS f hf0 hf1 ρ hcorr hρ hm μ h0 h1 H hH).trans ?_
  have hfam : (#(fam S f) : ℝ) ≤ ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) := by
    exact_mod_cast card_fam_le S hSj f
  have hpos : (0 : ℝ) < (1 / (16 * m)) ^ 2 * 2 ^ H := by positivity
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfam (by norm_num : (0:ℝ) ≤ 2))
    hpos.le
  linarith

/-- **Proposition `first`, the reduction**: let `F : 𝔽₂^n → {0,1,2}` with `n ≥ 10`, let the
estimator use `N ≥ 10^5γ^{-4}` samples per child (`0 < γ ≤ 1`) and return a label of largest
average, let its coins be produced from an `R`-bit word by an extractor `L` with error
`ε < 0.49` for point mass `2^{-H}`, `H ≤ ⌊√R⌋`, and let `plur` be a plurality of the
estimator's answers over all maps of `L`. Then every valid label of the amplified circuit `plur`
is a valid label of `F`. -/
theorem first_reduction {n R H N : ℕ} (hn : 10 ≤ n) (F : (Fin n → F2) → Fin 3)
    (lam : Fin 3 → Fin 2 → F2) (hlam : Function.Injective lam) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hN : 10 ^ 5 * γ⁻¹ ^ 4 ≤ N) {I U : Type*} [Fintype I] [Nonempty I] [Fintype U]
    (e : U ≃ (Fin 3 → Fin N → Trip n)) (sel0 : (Fin 3 → Fin N → Trip n) → Fin 3)
    (hsel0 : ∀ ω k, estimate F lam ω k ≤ estimate F lam ω (sel0 ω))
    (L : I → (Fin R → F2) → U) {ε : ℝ} (hε : ε < 49 / 100) (hL : IsExtractor L H ε)
    (hHR : H ≤ Nat.sqrt R) (plur : (Fin R → F2) → Fin 3)
    (hplur : ∀ w k, #{j : I | sel0 (e (L j w)) = k} ≤ #{j : I | sel0 (e (L j w)) = plur w})
    {k : Fin 3} (hk : Valid plur k) : Valid F k := by
  classical
  by_contra hF
  unfold Valid at hF hk
  push Not at hF
  have hi := invalid_prob F hn hF
  have hpick := estimator_picks F lam hlam hi hγ hγ1 hN sel0 hsel0
  -- the probability of `k` under uniform coins of `U`
  have hA : 99 / 100 ≤ avg fun u : U => if sel0 (e u) = k then (1 : ℝ) else 0 := by
    have h1 : (avg fun u : U => if sel0 (e u) = k then (1 : ℝ) else 0) =
        (#{ω | sel0 ω = k} : ℝ) / Fintype.card (Fin 3 → Fin N → Trip n) := by
      unfold avg
      rw [Fintype.card_congr e, sum_boole]
      congr 2
      rw [← card_map e.toEmbedding]
      congr 1
      ext ω
      simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    rw [h1]; exact hpick
  have hloss := plurality_loses_few L (fun u => sel0 (e u)) k hε hA
    (fun μ h0 h1 hH => hL (fun u => if sel0 (e u) = k then (1 : ℝ) else 0)
      (fun u => by split_ifs <;> norm_num)
      (fun u => by split_ifs <;> norm_num) μ h0 h1 hH) plur hplur
  have : 2 ^ H ≤ 2 ^ Nat.sqrt R := Nat.pow_le_pow_right (by norm_num) hHR
  exact absurd hk (not_le.mpr (lt_of_lt_of_le hloss this))

/-! ### Prefix energies -/

section energy
variable {d : ℕ} (C : (Fin d → F2) → ℝ)

/-- The normalized Walsh coefficient `Ĉ(a) = E_x C(x)(-1)^{a·x}`. -/
noncomputable def hatF (a : Fin d → F2) : ℝ := avg fun x => C x * sgn (dot a x)

/-- `a` extends the prefix of length `t` of `p`. -/
def Ext (t : ℕ) (p a : Fin d → F2) : Prop := ∀ i : Fin d, i.val < t → a i = p i

instance (t : ℕ) (p : Fin d → F2) : DecidablePred (Ext t p) := fun a => by
  unfold Ext; infer_instance

/-- The energy `E_t(p)` of the frequencies extending the length-`t` prefix of `p`. -/
noncomputable def En (t : ℕ) (p : Fin d → F2) : ℝ := ∑ a ∈ univ.filter (Ext t p), hatF C a ^ 2

theorem En_nonneg (t : ℕ) (p : Fin d → F2) : 0 ≤ En C t p :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Parseval: the total energy is `E[C²]`. -/
theorem sum_hatF_sq : ∑ a, hatF C a ^ 2 = avg fun x => C x ^ 2 :=
  parseval_tail C

theorem En_le_one (hC : ∀ x, 0 ≤ C x ∧ C x ≤ 1) (t : ℕ) (p : Fin d → F2) : En C t p ≤ 1 := by
  calc En C t p ≤ ∑ a, hatF C a ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = avg fun x => C x ^ 2 := sum_hatF_sq C
    _ ≤ 1 := avg_le_of_le fun x => by nlinarith [hC x]

theorem hat_sq_le_En {t : ℕ} {p a : Fin d → F2} (h : Ext t p a) : hatF C a ^ 2 ≤ En C t p :=
  single_le_sum (f := fun a => hatF C a ^ 2) (fun _ _ => sq_nonneg _)
    (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- `|Ĉ(a)| < γ` for every `a` below a prefix of energy less than `γ²`. -/
theorem hat_lt_of_En_lt {t : ℕ} {p a : Fin d → F2} (h : Ext t p a) {γ : ℝ} (hγ : 0 ≤ γ)
    (hE : En C t p < γ ^ 2) : |hatF C a| < γ :=
  abs_lt_of_sq_lt_sq ((hat_sq_le_En C h).trans_lt hE) hγ

/-- The child of `p` obtained by setting positions `t` and `t+1` to `c`. -/
def child (p : Fin d → F2) (t : ℕ) (c : Fin 2 → F2) : Fin d → F2 :=
  fun i => if i.val = t then c 0 else if i.val = t + 1 then c 1 else p i

theorem ext_child_iff {t : ℕ} (ht : t + 2 ≤ d) (p a : Fin d → F2) (c : Fin 2 → F2) :
    Ext (t + 2) (child p t c) a ↔ Ext t p a ∧ ∀ e : Fin 2, a ⟨t + e, by omega⟩ = c e := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun e => ?_⟩
    · rw [h i (by omega)]
      simp [child, show i.val ≠ t by omega, show i.val ≠ t + 1 by omega]
    · rw [h ⟨t + e, by omega⟩ (by simp only; omega)]
      fin_cases e <;> simp [child]
  · rintro ⟨h1, h2⟩ i hi
    unfold child
    split_ifs with h3 h4
    · rw [← h2 0]; congr 1; ext; simp [h3]
    · rw [← h2 1]; congr 1; ext; simp [h4]
    · exact h1 i (by omega)

/-- **The four two-bit children split the energy**. -/
theorem En_split {t : ℕ} (ht : t + 2 ≤ d) (p : Fin d → F2) :
    En C t p = ∑ c : Fin 2 → F2, En C (t + 2) (child p t c) := by
  unfold En
  rw [← sum_fiberwise (univ.filter (Ext t p))
    (fun a (e : Fin 2) => a ⟨t + e, by omega⟩) (fun a => hatF C a ^ 2)]
  apply sum_congr rfl; intro c _
  rw [filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter, mem_univ, true_and, ext_child_iff ht, funext_iff]

theorem En_child_le {t : ℕ} (ht : t + 2 ≤ d) (p : Fin d → F2) (c : Fin 2 → F2) :
    En C (t + 2) (child p t c) ≤ En C t p := by
  rw [En_split C ht p]
  exact single_le_sum (f := fun c => En C (t + 2) (child p t c)) (fun _ _ => En_nonneg _ _ _)
    (mem_univ c)

end energy

/-! ### One step of the descent -/

/-- **A dominant retained child is identified**: let the children energies `E` (nonnegative, summing
to `E(p) ≥ γ²`) be estimated within `γ²/16` on three retained children. If a retained child
has energy above `3E(p)/4`, every maximizer of the estimates is that child. -/
theorem dominant_identified {κ : Type*} [Fintype κ] (E : κ → ℝ) (hE : ∀ c, 0 ≤ E c) {Ep γ : ℝ}
    (hsum : ∑ c, E c = Ep) (hγ : γ ^ 2 ≤ Ep) (ret : Fin 3 → κ) (hret : Function.Injective ret)
    (est : Fin 3 → ℝ) (hest : ∀ k, |est k - E (ret k)| ≤ γ ^ 2 / 16) {k : Fin 3}
    (hk : 3 / 4 * Ep < E (ret k)) {sel : Fin 3} (hsel : ∀ k', est k' ≤ est sel) : sel = k := by
  classical
  apply argmax_eq est (E ∘ ret) hest _ hsel
  intro k' hk'
  have hne : ret k' ≠ ret k := fun h => hk' (hret h)
  have hpair : E (ret k') + E (ret k) ≤ Ep := by
    rw [← hsum, ← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hE _)
  simp only [Function.comp]
  nlinarith [hE (ret k')]

/-- A selected child that is not a dominant child has energy at most `3E(p)/4`. -/
theorem selected_falls {κ : Type*} (E : κ → ℝ) {Ep : ℝ} (sel : κ)
    (havoid : ∀ c, 3 / 4 * Ep < E c → sel ≠ c) : E sel ≤ 3 / 4 * Ep := by
  by_contra h
  exact havoid sel (lt_of_not_ge h) rfl

/-- The number of two-bit steps, `J = ⌈log_{4/3}(1/γ²)⌉ + 1`. -/
noncomputable def Jsteps (γ : ℝ) : ℕ := ⌈Real.logb (4 / 3) (1 / γ ^ 2)⌉₊ + 1

/-- **The descent**: if `E_0 ≤ 1` and, during the first `J` steps, energies never increase and
fall by a factor `3/4` while at least `γ²`, then `E_J < γ²` for `J = ⌈log_{4/3}(1/γ²)⌉ + 1`. -/
theorem descent (E : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ) (h0 : E 0 ≤ 1)
    (hmono : ∀ t < Jsteps γ, E (t + 1) ≤ E t)
    (hfall : ∀ t < Jsteps γ, γ ^ 2 ≤ E t → E (t + 1) ≤ 3 / 4 * E t) :
    E (Jsteps γ) < γ ^ 2 := by
  set J := Jsteps γ
  have hγ2 : 0 < γ ^ 2 := by positivity
  -- `(3/4)^J < γ²`
  have hJ : (3 / 4 : ℝ) ^ J < γ ^ 2 := by
    have hx : Real.logb (4 / 3) (1 / γ ^ 2) < (J : ℝ) := by
      have := Nat.le_ceil (Real.logb (4 / 3) (1 / γ ^ 2))
      simp only [J, Jsteps]; push_cast; linarith
    have h1 : (4 / 3 : ℝ) ^ Real.logb (4 / 3) (1 / γ ^ 2) < (4 / 3 : ℝ) ^ (J : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hx
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
    have h2 : (3 / 4 : ℝ) ^ J * (4 / 3) ^ J = 1 := by rw [← mul_pow]; norm_num
    have h3 : (0 : ℝ) < (4 / 3) ^ J := by positivity
    rw [div_lt_iff₀ hγ2] at h1
    nlinarith
  have key : ∀ t ≤ J, γ ^ 2 ≤ E t → E t ≤ (3 / 4) ^ t := by
    intro t
    induction t with
    | zero => intro _ _; simpa using h0
    | succ t ih =>
      intro htJ ht
      have hprev : γ ^ 2 ≤ E t := ht.trans (hmono t (by omega))
      calc E (t + 1) ≤ 3 / 4 * E t := hfall t (by omega) hprev
        _ ≤ 3 / 4 * (3 / 4) ^ t := by have := ih (by omega) hprev; linarith
        _ = (3 / 4) ^ (t + 1) := by ring
  by_contra h
  push Not at h
  linarith [key J le_rfl h]

/-- **The descent along the prefix tree**: start from a prefix `p₀` of length `1`, and at step `k`
pass to the child `c_k` of `p_k` at positions `1+2k, 2+2k`, never choosing a child with energy
above `3/4` of its parent's while the parent's energy is at least `γ²` (the selector avoids the
dominant label). Then every frequency extending `p_J` at length `1+2J` has `|Ĉ(a)| < γ`. -/
theorem descent_prefix {d : ℕ} (C : (Fin d → F2) → ℝ) (hC : ∀ x, 0 ≤ C x ∧ C x ≤ 1) {γ : ℝ}
    (hγ : 0 < γ) (hd : 1 + 2 * Jsteps γ ≤ d) (p : ℕ → Fin d → F2) (c : ℕ → Fin 2 → F2)
    (hp : ∀ k, p (k + 1) = child (p k) (1 + 2 * k) (c k))
    (havoid : ∀ k < Jsteps γ, γ ^ 2 ≤ En C (1 + 2 * k) (p k) → ∀ c',
      3 / 4 * En C (1 + 2 * k) (p k) < En C (1 + 2 * k + 2) (child (p k) (1 + 2 * k) c') →
        c k ≠ c')
    {a : Fin d → F2} (ha : Ext (1 + 2 * Jsteps γ) (p (Jsteps γ)) a) : |hatF C a| < γ := by
  set E : ℕ → ℝ := fun k => En C (1 + 2 * k) (p k)
  have hstep : ∀ k, E (k + 1) = En C (1 + 2 * k + 2) (child (p k) (1 + 2 * k) (c k)) := by
    intro k; simp only [E, hp k]; congr 1
  have hE : E (Jsteps γ) < γ ^ 2 := by
    apply descent E hγ (En_le_one C hC _ _)
    · intro k hk
      rw [hstep k]
      exact En_child_le C (by omega) _ _
    · intro k hk h
      rw [hstep k]
      exact selected_falls (fun c' => En C (1 + 2 * k + 2) (child (p k) (1 + 2 * k) c')) (c k)
        (havoid k hk h)
  exact hat_lt_of_En_lt C ha hγ.le hE

/-! ### Restriction to a hyperplane -/

section restrict
variable {d : ℕ}

/-- Solving `a·x = 0` for the first bit (`a₀ = 1`): `x = (∑_{j>0} a_j y_j, y)`. -/
def sub (a : Fin (d + 1) → F2) (y : Fin d → F2) : Fin (d + 1) → F2 :=
  Fin.cons (dot (Fin.tail a) y) y

theorem dot_cons (a : Fin (d + 1) → F2) (s : F2) (y : Fin d → F2) :
    dot a (Fin.cons s y) = a 0 * s + dot (Fin.tail a) y := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]

theorem dot_sub {a : Fin (d + 1) → F2} (ha : a 0 = 1) (y : Fin d → F2) : dot a (sub a y) = 0 := by
  rw [sub, dot_cons, ha, one_mul]
  generalize dot (Fin.tail a) y = u
  revert u; decide

/-- The substitution is a bijection onto the hyperplane `a·x = 0`. -/
theorem sum_sub {a : Fin (d + 1) → F2} (ha : a 0 = 1) (g : (Fin (d + 1) → F2) → ℝ) :
    ∑ y, g (sub a y) = ∑ x ∈ univ.filter (fun x => dot a x = 0), g x := by
  apply sum_nbij' (sub a) Fin.tail
  · intro y _; simp [dot_sub ha]
  · intro x _; exact mem_univ _
  · intro y _; simp [sub]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hx' := hx
    rw [← Fin.cons_self_tail x, dot_cons, ha, one_mul] at hx'
    have h0 : x 0 = dot (Fin.tail a) (Fin.tail x) := by
      have : ∀ u v : F2, u + v = 0 → u = v := by decide
      exact this _ _ hx'
    rw [sub, ← h0]; exact Fin.cons_self_tail x
  · intro y _; rfl

/-- **Conditioning on `a·x = 0` changes acceptance by `Ĉ(a)`**: after the substitution for the
first bit (one fewer coin), the average of `C` is `E[C] + Ĉ(a)`. -/
theorem restrict_avg {a : Fin (d + 1) → F2} (ha : a 0 = 1) (C : (Fin (d + 1) → F2) → ℝ) :
    (avg fun y => C (sub a y)) = avg C + hatF C a := by
  have hind : ∀ x : Fin (d + 1) → F2,
      C x * (1 + sgn (dot a x)) = 2 * if dot a x = 0 then C x else 0 := by
    intro x
    rcases f2_cases (dot a x) with h | h
    · simp [h, sgn]; ring
    · simp [h, sgn]
  have hsum : ∑ x, C x + ∑ x, C x * sgn (dot a x) =
      2 * ∑ x ∈ univ.filter (fun x => dot a x = 0), C x := by
    rw [← sum_add_distrib, sum_filter, mul_sum]
    apply sum_congr rfl; intro x _
    rw [← hind]; ring
  unfold avg hatF avg
  rw [sum_sub ha]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← add_div, hsum]
  push_cast
  rw [pow_succ]
  field_simp

theorem child_zero {t : ℕ} (ht : 1 ≤ t) (p : Fin (d + 1) → F2) (c : Fin 2 → F2) :
    child p t c 0 = p 0 := by
  simp [child, show (0 : ℕ) ≠ t by omega]

/-- **One round of the derandomization**: with the descent of `descent_prefix` started from
`p₀` with first bit `1`, any completion `a` of `p_J` has `a₀ = 1`, and the substitution of the
first coin changes the acceptance probability by less than `γ`. -/
theorem round_step (C : (Fin (d + 1) → F2) → ℝ) (hC : ∀ x, 0 ≤ C x ∧ C x ≤ 1) {γ : ℝ}
    (hγ : 0 < γ) (hd : 1 + 2 * Jsteps γ ≤ d + 1) (p : ℕ → Fin (d + 1) → F2)
    (c : ℕ → Fin 2 → F2) (hp : ∀ k, p (k + 1) = child (p k) (1 + 2 * k) (c k))
    (havoid : ∀ k < Jsteps γ, γ ^ 2 ≤ En C (1 + 2 * k) (p k) → ∀ c',
      3 / 4 * En C (1 + 2 * k) (p k) < En C (1 + 2 * k + 2) (child (p k) (1 + 2 * k) c') →
        c k ≠ c')
    (hp0 : p 0 0 = 1) {a : Fin (d + 1) → F2} (ha : Ext (1 + 2 * Jsteps γ) (p (Jsteps γ)) a) :
    a 0 = 1 ∧ |(avg fun y => C (sub a y)) - avg C| < γ := by
  have hfirst : ∀ k, p k 0 = 1 := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k ih => rw [hp k, child_zero (by omega)]; exact ih
  have ha0 : a 0 = 1 := by rw [ha 0 (by simp), hfirst]
  refine ⟨ha0, ?_⟩
  rw [restrict_avg ha0, add_sub_cancel_left]
  exact descent_prefix C hC hγ hd p c hp havoid ha

end restrict

/-! ### Accounting -/

/-- **At most `s` rounds cost at most `1/32`**. -/
theorem drift (P : ℕ → ℝ) {m s : ℕ} (hm : m ≤ s) (hs : 0 < s)
    (hstep : ∀ k < m, |P (k + 1) - P k| < 1 / (32 * s)) : |P m - P 0| ≤ 1 / 32 := by
  have key : ∀ k ≤ m, |P k - P 0| ≤ k * (1 / (32 * s)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (hstep k (by omega)).le
      calc |P (k + 1) - P 0| = |(P (k + 1) - P k) + (P k - P 0)| := by ring_nf
        _ ≤ |P (k + 1) - P k| + |P k - P 0| := abs_add_le _ _
        _ ≤ 1 / (32 * s) + k * (1 / (32 * s)) := add_le_add h2 h1
        _ = ((k + 1 : ℕ) : ℝ) * (1 / (32 * s)) := by push_cast; ring
  refine (key m le_rfl).trans ?_
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hms : (m : ℝ) ≤ s := by exact_mod_cast hm
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- A drift of at most `1/32` separates the usual `2/3` versus `1/3` promise at threshold `1/2`. -/
theorem drift_decides {P P' : ℝ} (h : |P' - P| ≤ 1 / 32) :
    (2 / 3 ≤ P → 1 / 2 < P') ∧ (P ≤ 1 / 3 → P' < 1 / 2) := by
  rw [abs_le] at h
  constructor <;> intro _ <;> linarith [h.1, h.2]

/-- **The enumeration cost is polynomial**: for `γ = 1/(32s)` and
`J = ⌈log_{4/3}(1/γ²)⌉ + 1`, `2^{1+2J} ≤ 32·(1024 s²)^5`. -/
theorem two_pow_J_le {s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ (1 + 2 * Jsteps (1 / (32 * s))) ≤ 32 * (1024 * (s : ℝ) ^ 2) ^ 5 := by
  unfold Jsteps
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hy : 1 / (1 / (32 * s : ℝ)) ^ 2 = 1024 * (s : ℝ) ^ 2 := by field_simp; ring
  rw [hy]
  set y : ℝ := 1024 * (s : ℝ) ^ 2
  have hy1 : 1 ≤ y := by simp only [y]; nlinarith
  set x := Real.logb (4 / 3) y
  have hx0 : 0 ≤ x := Real.logb_nonneg (by norm_num) hy1
  have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  -- `2^{1+2J} ≤ 2^{5+2x} = 32·4^x`
  have h1 : (2 : ℝ) ^ (1 + 2 * (⌈x⌉₊ + 1)) ≤ (2 : ℝ) ^ ((5 : ℝ) + 2 * x) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have h2 : (2 : ℝ) ^ ((5 : ℝ) + 2 * x) = 32 * (4 : ℝ) ^ x := by
    rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num)]
    norm_num
  -- `4^x ≤ ((4/3)^5)^x = ((4/3)^x)^5 = y^5`
  have h3 : (4 : ℝ) ^ x ≤ ((4 / 3 : ℝ) ^ (5 : ℕ)) ^ x :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hx0
  have h4 : ((4 / 3 : ℝ) ^ (5 : ℕ)) ^ x = y ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
  calc (2 : ℝ) ^ (1 + 2 * (⌈x⌉₊ + 1)) ≤ 32 * (4 : ℝ) ^ x := h2 ▸ h1
    _ ≤ 32 * y ^ 5 := by rw [← h4]; linarith

end Quant.Limits
