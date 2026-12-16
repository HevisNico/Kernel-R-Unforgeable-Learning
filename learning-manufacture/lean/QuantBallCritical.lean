module

public import QuantBallBlocks

/-!
# Selection at the critical degree (binary parts)

Section "Selection at the critical degree" (label `critical`) of the note *Quantified
derandomization for polynomials and depth-three circuits*, and the binary case of the rank
estimates of section "Estimating the rank" that it uses.

* `finrank_V_image_le`: an image of `u` parameters under a map of degree at most `r` costs at
  most `D(u, rk)` dimensions (binary case of "Estimating the rank").
* `dense_decomposition`, `dense_rank_fraction`: the binary example with a dense polynomial part:
  flats of dimension at least `h` are absorbed into the polynomial, and the remaining union has
  rank fraction `ρ_k(B) ≤ cst k · n^{b - k(1-α)}` (so `O_k(n^{b-k/2})` for `h = ⌊√n⌋`).
* `RobustSampling`, `labels`: Corollary `labels`, assuming the conclusion of Theorem `robust` for
  the list as an explicit interface.
* `separation_terms`, `D_sixteenth_lt`, `separation_ratio`, `separation`: the explicit separation
  of representations: a parity of affine indicators computing the test "at most `l = ⌊m'/16⌋`
  ones in the first `m'` bits" needs at least `(16/9)^l/(l+1)` terms, for every `m' ≥ 16`.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## Images of polynomial maps -/

lemma prod_mem_degLE_mul {ι : Type*} (s : Finset ι) (f : ι → Cube n → ZMod 2) (r : ℕ)
    (hf : ∀ i ∈ s, f i ∈ degLE n r) : (∏ i ∈ s, f i) ∈ degLE n (r * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_degLE n 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_add, mul_one, add_comm]
    exact degLE_mul (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

/-- Evaluation rows transform linearly under substitution of a map of degree at most `r`. -/
lemma exists_rowMap_poly {u : ℕ} (k r : ℕ) (φ : Cube u → Cube n)
    (hφ : ∀ i, (fun t => φ t i) ∈ degLE u r) :
    ∃ Φ : (Mon u (r * k) → ZMod 2) →ₗ[ZMod 2] (Mon n k → ZMod 2),
      ∀ t, Φ (row (r * k) t) = row k (φ t) := by
  have hmem : ∀ S : Mon n k, mono S.1 ∘ φ ∈ degLE u (r * k) := by
    intro S
    have hS : mono S.1 ∘ φ = ∏ i ∈ S.1, fun t : Cube u => φ t i := by
      funext t; simp [mono, Finset.prod_apply]
    rw [hS]
    exact degLE_mono (Nat.mul_le_mul_left r S.2) (prod_mem_degLE_mul _ _ r fun i _ => hφ i)
  choose c hc using fun S => mem_degLE_iff.mp (hmem S)
  refine ⟨LinearMap.pi fun S => ∑ T, c S T • LinearMap.proj T, fun y => ?_⟩
  funext S
  have := hc S y
  simp only [Function.comp_apply] at this
  simp [row, this]

/-- **Images of polynomial maps.** If every coordinate of `φ : 𝔽₂ᵘ → 𝔽₂ⁿ` has degree at most
`r`, the image of `φ` costs at most `D(u, rk)` dimensions: `dim V_k(φ(𝔽₂ᵘ)) ≤ D(u, rk)`. -/
theorem finrank_V_image_le {u : ℕ} (k r : ℕ) (φ : Cube u → Cube n)
    (hφ : ∀ i, (fun t => φ t i) ∈ degLE u r) :
    finrank (ZMod 2) (V k (Set.range φ)) ≤ D u (r * k) := by
  obtain ⟨Φ, hΦ⟩ := exists_rowMap_poly k r φ hφ
  have hle : V k (Set.range φ) ≤ (V (r * k) (Set.univ : Set (Cube u))).map Φ := by
    rw [V, Submodule.span_le]
    rintro _ ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨row (r * k) t, Submodule.subset_span ⟨t, Set.mem_univ _, rfl⟩, hΦ t⟩
  calc finrank (ZMod 2) (V k (Set.range φ))
      ≤ finrank (ZMod 2) ((V (r * k) (Set.univ : Set (Cube u))).map Φ) := Submodule.finrank_mono hle
    _ ≤ finrank (ZMod 2) (V (r * k) (Set.univ : Set (Cube u))) := Submodule.finrank_map_le _ _
    _ ≤ D u (r * k) := finrank_V_le _ _

/-- The rank of a union of `m` images of maps of degree at most `r` on `u` parameters is at most
`m D(u, rk)`. -/
theorem finrank_V_images_le {m u : ℕ} (k r : ℕ) (φ : Fin m → Cube u → Cube n)
    (hφ : ∀ j i, (fun t => φ j t i) ∈ degLE u r) :
    finrank (ZMod 2) (V k (⋃ j ∈ (univ : Finset (Fin m)), Set.range (φ j))) ≤ m * D u (r * k) := by
  calc _ ≤ ∑ j ∈ (univ : Finset (Fin m)), finrank (ZMod 2) (V k (Set.range (φ j))) :=
        finrank_V_biUnion_le k _ _
    _ ≤ ∑ _j ∈ (univ : Finset (Fin m)), D u (r * k) :=
        Finset.sum_le_sum fun j _ => finrank_V_image_le k r (φ j) (hφ j)
    _ = m * D u (r * k) := by simp

/-! ## The binary example with a dense polynomial part -/

/-- **Absorbing the large flats.** Let `P` have degree at most `n - h + a` and let `A_j` be flats.
The flats of dimension at least `h` have indicators of degree at most `n - h` and are absorbed
into the polynomial part: `P + ∑_j 1[x ∈ A_j]` agrees outside the union `B` of the flats of
dimension `< h` with a polynomial `P'` of degree at most `n - h + a`, and
`dim V_k(B) ≤ m D(h-1, k)`. The values on `B` are irrelevant. -/
theorem dense_decomposition {m h a : ℕ} (P : Cube n → ZMod 2) (hP : P ∈ degLE n (n - h + a))
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (k : ℕ) :
    ∃ P' ∈ degLE n (n - h + a), (∀ x ∉ smallUnion A h, P x + ∑ i, flatInd (A i) x = P' x) ∧
      finrank (ZMod 2) (V k (smallUnion A h)) ≤ m * D (h - 1) k := by
  classical
  set large := univ.filter fun i => ¬ finrank (ZMod 2) (A i).direction < h
  refine ⟨P + ∑ i ∈ large, flatInd (A i), ?_, ?_, ?_⟩
  · refine Submodule.add_mem _ hP (Submodule.sum_mem _ fun i hi => ?_)
    have hi' : h ≤ finrank (ZMod 2) (A i).direction := by simpa [large] using hi
    exact degLE_mono (by omega) (flatInd_mem_degLE (A i))
  · intro x hx
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun i => ¬ finrank (ZMod 2) (A i).direction < h)]
    have : ∑ i ∈ univ.filter (fun i => ¬¬ finrank (ZMod 2) (A i).direction < h),
        flatInd (A i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => flatInd_of_notMem fun hxi => hx ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact Set.mem_biUnion (by simpa [small] using hi) hxi
    rw [this, add_zero]
  · calc finrank (ZMod 2) (V k (smallUnion A h))
        ≤ ∑ i ∈ small A h, D (finrank (ZMod 2) (A i).direction) k :=
          (finrank_V_biUnion_le k _ _).trans
            (Finset.sum_le_sum fun i _ => finrank_V_flat_le k (A i))
      _ ≤ ∑ _i ∈ small A h, D (h - 1) k := by
          refine Finset.sum_le_sum fun i hi => D_mono k ?_
          have : finrank (ZMod 2) (A i).direction < h := by simpa [small] using hi
          omega
      _ = (small A h).card * D (h - 1) k := by simp
      _ ≤ m * D (h - 1) k :=
          Nat.mul_le_mul_right _ ((Finset.card_le_univ (small A h)).trans (by simp))

/-- **The rank fraction of the small flats.** For `0 < α < 1`, `h = ⌊n^α⌋` and `m ≤ n^b` flats,
the union `B` of the flats of dimension `< h` has rank fraction
`ρ_k(B) = dim V_k(B) / D(n, k) ≤ cst k · n^{b - k(1-α)}`; for `α = 1/2` this is
`O_k(n^{b - k/2}) = o(1)` for any fixed integer `k > 2b`. -/
theorem dense_rank_fraction {b α : ℝ} (hα0 : 0 < α) (k : ℕ) :
    ∀ n ≥ max 1 (2 * k), ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ b →
      ∀ A : Fin m → AffineSubspace (ZMod 2) (Cube n),
        (finrank (ZMod 2) (V k (smallUnion A ⌊(n : ℝ) ^ α⌋₊)) : ℝ) / D n k ≤
          cst k * (n : ℝ) ^ (b - k * (1 - α)) := by
  intro n hn m hm A
  obtain ⟨P', -, -, hrank⟩ := dense_decomposition (a := 0) (0 : Cube n → ZMod 2)
    (Submodule.zero_mem _) A k
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hn2 : 2 * k ≤ n := le_of_max_le_right hn
  set h := ⌊(n : ℝ) ^ α⌋₊
  have key := ratio_le hα0 (k := k) (n := n) (m := m) (h := h) hn1 hn2 hm (by omega)
  have hDpos : (0 : ℝ) < D n k := by exact_mod_cast D_pos n k
  rw [div_le_iff₀ hDpos]
  calc (finrank (ZMod 2) (V k (smallUnion A h)) : ℝ) ≤ ((m * D (h - 1) k : ℕ) : ℝ) := by
        exact_mod_cast hrank
    _ ≤ ((m * D (h + k - 1) k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left _ (D_mono k (by omega))
    _ = (m : ℝ) * D (h + k - 1) k := by push_cast; ring
    _ ≤ _ := key

/-! ## Corollary `labels`, with Theorem `robust` as an interface -/

/-- The fraction of entries of a list satisfying a predicate. -/
noncomputable def listFrac {X : Type*} (S : List X) (p : X → Prop) [DecidablePred p] : ℝ :=
  ((S.filter fun x => decide (p x)).length : ℝ) / S.length

/-- **Interface: the conclusion of Theorem `robust` (sampling after changes)** for the list `S`
and the function `π ∘ F`, applied to `g = π ∘ F - (1 - b)` for both bits `b` (with `C = 1`): if
`{x : π(F(x)) = b}` has density at most `δ = q^{-d}`, the density on the list differs from the
true density by at most `ρ + 4ε`. (Theorem `robust` is proved in another part of the
formalization; the list has polynomial length by Theorem `sampler`.) -/
def RobustSampling {X : Type*} [Fintype X] (S : List X) (G : X → ZMod 2) (δ ρ ε : ℝ) : Prop :=
  ∀ b : ZMod 2, ((univ.filter fun x => G x = b).card : ℝ) ≤ δ * Fintype.card X →
    |listFrac S (fun x => G x = b) - ((univ.filter fun x => G x = b).card : ℝ) / Fintype.card X|
      ≤ ρ + 4 * ε

/-- A most frequent bit of `G` on the list `S`, counted with multiplicity. -/
def listMostFrequent {X : Type*} (S : List X) (G : X → ZMod 2) : ZMod 2 :=
  if S.length ≤ 2 * (S.filter fun x => decide (G x = 1)).length then 1 else 0

lemma listMostFrequent_spec {X : Type*} (S : List X) (G : X → ZMod 2) :
    S.length ≤ 2 * (S.filter fun x => decide (G x = listMostFrequent S G)).length := by
  unfold listMostFrequent
  split_ifs with h
  · exact h
  · have hsplit : (S.filter fun x => decide (G x = 1)).length +
        (S.filter fun x => decide (G x = 0)).length = S.length := by
      have := List.length_eq_length_filter_add (l := S) (f := fun x => decide (G x = 1))
      have h2 : (S.filter fun x => !decide (G x = 1)) = S.filter fun x => decide (G x = 0) := by
        refine List.filter_congr fun x _ => ?_
        rcases zmod2_cases (G x) with hx | hx <;> simp [hx]
      rw [h2] at this
      omega
    omega

/-- **Corollary `labels`.** Let `F : X → {0,1,2}` and `π` nonconstant, and suppose the list `S`
satisfies the conclusion of Theorem `robust` for `π ∘ F` with `ρ ≤ 1/8`, `ε = 1/64` and
`δ = q^{-d} ≤ 1/4`. Take a most frequent projected bit `b` on the list and return any label
mapping to `1 - b`. Then at least `δ |X|` inputs (that is `q^h` inputs) satisfy `F(x) ≠ i`. -/
theorem labels {X : Type*} [Fintype X] (F : X → Fin 3) {π : Fin 3 → ZMod 2}
    (hπ : ∃ i j, π i ≠ π j) (S : List X) (hS : S ≠ []) {δ ρ ε : ℝ} (hδ : δ ≤ 1 / 4)
    (hρ : ρ ≤ 1 / 8) (hε : ε = 1 / 64) (hrob : RobustSampling S (fun x => π (F x)) δ ρ ε) :
    δ * Fintype.card X ≤
      ((univ.filter fun x => F x ≠ otherLabel π (listMostFrequent S fun x => π (F x))).card : ℝ) := by
  set G : X → ZMod 2 := fun x => π (F x)
  set b := listMostFrequent S G
  have hb := listMostFrequent_spec S G
  have hlen : (0 : ℝ) < S.length := by
    exact_mod_cast List.length_pos_iff.mpr hS
  have hfrac : (1 / 2 : ℝ) ≤ listFrac S (fun x => G x = b) := by
    rw [listFrac, le_div_iff₀ hlen]
    have : (S.length : ℝ) ≤ 2 * ((S.filter fun x => decide (G x = b)).length : ℝ) := by
      exact_mod_cast hb
    linarith
  have hmany : δ * Fintype.card X ≤ ((univ.filter fun x => G x = b).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hX : (0 : ℝ) < Fintype.card X := by
      have : Nonempty X := ⟨S.head hS⟩
      exact_mod_cast Fintype.card_pos
    have h1 := hrob b hlt.le
    have h2 : ((univ.filter fun x => G x = b).card : ℝ) / Fintype.card X < δ := by
      rw [div_lt_iff₀ hX]; linarith
    have h3 := (abs_le.mp h1).2
    rw [hε] at h3
    linarith
  refine hmany.trans ?_
  have hsub : (univ.filter fun x => G x = b) ⊆ univ.filter fun x => F x ≠ otherLabel π b := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro hFx
    apply otherLabel_spec hπ b
    rw [← hFx]
    exact hx
  exact_mod_cast Finset.card_le_card hsub

/-! ## An explicit separation of representations -/

/-- The threshold test `[wt(x) ≤ l]`. -/
def threshold (l : ℕ) (x : Cube n) : ZMod 2 := if wt x ≤ l then 1 else 0

/-- **Terms needed for the threshold.** If `h' + l ≤ n` and `D(n, l) < 2^{h'}`, every
representation of `[wt(x) ≤ l]` as a constant plus the parity of `M` flat indicators has
`D(n, l) ≤ M D(h'+l-1, l)` (inequality (`bound`) for the radius-`l` ball). -/
theorem separation_terms {M h' l : ℕ} (hhl : h' + l ≤ n) (hV : D n l < 2 ^ h')
    (A : Fin M → AffineSubspace (ZMod 2) (Cube n)) (a : ZMod 2)
    (hrep : ∀ x, flatSum a A x = threshold l x) : D n l ≤ M * D (h' + l - 1) l := by
  have hexc : exc (flatSum a A) 0 = ball n l := by
    ext x
    simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and, hrep, threshold, mem_ball]
    split_ifs with h <;> simp [h]
  refine cover_cost hhl A a (by rw [hexc, card_ball]; exact hV) fun x hx => ?_
  rw [hrep, threshold, ite_eq_left (mem_ball.mp hx)]

lemma choose_le_choose_of_le_half {u j l : ℕ} (hjl : j ≤ l) (hl : l ≤ u / 2) :
    u.choose j ≤ u.choose l := by
  induction l, hjl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hjl ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma D_le_succ_mul_choose {u l : ℕ} (hl : l ≤ u / 2) : D u l ≤ (l + 1) * u.choose l := by
  calc D u l = ∑ j ∈ range (l + 1), u.choose j := rfl
    _ ≤ ∑ _j ∈ range (l + 1), u.choose l := Finset.sum_le_sum fun j hj =>
        choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hl
    _ = (l + 1) * u.choose l := by simp

lemma descFactorial_mul_pow_le {u m' : ℕ} (hu : u ≤ m') :
    ∀ l : ℕ, u.descFactorial l * m' ^ l ≤ m'.descFactorial l * u ^ l
  | 0 => by simp
  | l + 1 => by
    have ih := descFactorial_mul_pow_le hu l
    have hstep : (u - l) * m' ≤ (m' - l) * u := by
      rcases le_or_gt l u with hlu | hlu
      · have h1 : ((u - l : ℕ) : ℤ) * m' ≤ ((m' - l : ℕ) : ℤ) * u := by
          rw [Nat.cast_sub hlu, Nat.cast_sub (hlu.trans hu)]
          have : (u : ℤ) ≤ m' := by exact_mod_cast hu
          have : (0 : ℤ) ≤ l := by positivity
          nlinarith
        exact_mod_cast h1
      · rw [Nat.sub_eq_zero_of_le hlu.le, zero_mul]; exact Nat.zero_le _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (u - l) * u.descFactorial l * (m' ^ l * m')
        = (u.descFactorial l * m' ^ l) * ((u - l) * m') := by ring
      _ ≤ (m'.descFactorial l * u ^ l) * ((m' - l) * u) := Nat.mul_le_mul ih hstep
      _ = (m' - l) * m'.descFactorial l * (u ^ l * u) := by ring

/-- `C(m', l) / C(u, l) ≥ (m'/u)^l` for `u ≤ m'`. -/
lemma choose_mul_pow_le {u m' : ℕ} (hu : u ≤ m') (l : ℕ) :
    u.choose l * m' ^ l ≤ m'.choose l * u ^ l := by
  have h := descFactorial_mul_pow_le hu l
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf : 0 < l.factorial := Nat.factorial_pos l
  have : l.factorial * (u.choose l * m' ^ l) ≤ l.factorial * (m'.choose l * u ^ l) := by
    calc l.factorial * (u.choose l * m' ^ l) = l.factorial * u.choose l * m' ^ l := by ring
      _ ≤ l.factorial * m'.choose l * u ^ l := h
      _ = l.factorial * (m'.choose l * u ^ l) := by ring
  exact Nat.le_of_mul_le_mul_left this hf

/-- **The support is small.** For `m' ≥ 16` and `l = ⌊m'/16⌋`,
`V(m') = D(m', l) < 2^{⌊m'/2⌋}`. (The note states this "for large `m'`" via
`V(m') ≤ (e m'/l)^l`; it already holds for every `m' ≥ 16`, since `m' ≤ 31 l` gives
`D(m', l) ≤ (l+1)(31e)^l ≤ 186^l < 2^{8l}`.) -/
theorem D_sixteenth_lt {m' : ℕ} (hm : 16 ≤ m') : D m' (m' / 16) < 2 ^ (m' / 2) := by
  set l := m' / 16
  have hlm : l ≤ m' / 2 := by omega
  have hm31 : m' ≤ 31 * l := by omega
  have h8 : 8 * l ≤ m' / 2 := by omega
  have hD := D_le_succ_mul_choose hlm
  have hC : (m'.choose l : ℝ) ≤ (m' : ℝ) ^ l / l.factorial := Nat.choose_le_pow_div l m'
  have hfact : (l : ℝ) ^ l / l.factorial ≤ 3 ^ l := by
    calc (l : ℝ) ^ l / l.factorial ≤ Real.exp l := Real.pow_div_factorial_le_exp _ (by positivity) l
      _ = Real.exp 1 ^ l := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ l := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le l
  have hpow : (m' : ℝ) ^ l ≤ 31 ^ l * (l : ℝ) ^ l := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm31) l
  have hC' : (m'.choose l : ℝ) ≤ 93 ^ l := by
    calc (m'.choose l : ℝ) ≤ (m' : ℝ) ^ l / l.factorial := hC
      _ ≤ 31 ^ l * (l : ℝ) ^ l / l.factorial := by gcongr
      _ = 31 ^ l * ((l : ℝ) ^ l / l.factorial) := by ring
      _ ≤ 31 ^ l * 3 ^ l := by gcongr
      _ = 93 ^ l := by rw [← mul_pow]; norm_num
  have hl2 : ((l + 1 : ℕ) : ℝ) ≤ 2 ^ l := by
    have : l + 1 ≤ 2 ^ l := l.lt_two_pow_self
    exact_mod_cast this
  have key : (D m' l : ℝ) < 2 ^ (8 * l) := by
    calc (D m' l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * m'.choose l := by exact_mod_cast hD
      _ ≤ 2 ^ l * 93 ^ l := by gcongr
      _ = 186 ^ l := by rw [← mul_pow]; norm_num
      _ < 256 ^ l := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      _ = 2 ^ (8 * l) := by rw [pow_mul]; norm_num
  have : D m' l < 2 ^ (8 * l) := by exact_mod_cast key
  exact this.trans_le (Nat.pow_le_pow_right (by norm_num) h8)

/-- **The explicit separation on `𝔽₂^{m'}`.** Let `m' ≥ 16` and `l = ⌊m'/16⌋`. Every
representation of the test "at most `l` ones" on `𝔽₂^{m'}` as a constant plus the parity of `M`
flat indicators has `(16/9)^l ≤ (l+1) M`, i.e. needs at least `(16/9)^l/(l+1)` terms. -/
theorem separation_ratio {m' M : ℕ} (hm : 16 ≤ m')
    (A : Fin M → AffineSubspace (ZMod 2) (Cube m')) (a : ZMod 2)
    (hrep : ∀ x, flatSum a A x = threshold (m' / 16) x) :
    ((16 : ℝ) / 9) ^ (m' / 16) ≤ ((m' / 16 : ℕ) + 1) * M := by
  set l := m' / 16
  set h' := m' / 2
  set u := h' + l - 1
  have hterms := separation_terms (by omega) (D_sixteenth_lt hm) A a hrep
  have hlu : l ≤ u / 2 := by omega
  have hu9 : 16 * u ≤ 9 * m' := by omega
  have hum : u ≤ m' := by omega
  have hD := D_le_succ_mul_choose hlu
  have hC := choose_mul_pow_le hum l
  have hCm : m'.choose l ≤ D m' l :=
    Finset.single_le_sum (f := fun j => m'.choose j) (fun j _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self l))
  have hCu : 0 < u.choose l := Nat.choose_pos (by omega)
  have r1 : (u.choose l : ℝ) * (m' : ℝ) ^ l ≤ (m'.choose l : ℝ) * (u : ℝ) ^ l := by
    exact_mod_cast hC
  have r2 : (m'.choose l : ℝ) ≤ M * ((l + 1) * u.choose l) := by
    have : m'.choose l ≤ M * ((l + 1) * u.choose l) :=
      hCm.trans (hterms.trans (Nat.mul_le_mul_left _ hD))
    exact_mod_cast this
  have r3 : ((16 : ℝ) / 9) ^ l * (u : ℝ) ^ l ≤ (m' : ℝ) ^ l := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (16 * u : ℝ) ≤ 9 * m' := by exact_mod_cast hu9
    linarith
  have hCur : (0 : ℝ) < u.choose l := by exact_mod_cast hCu
  have hupow : (0 : ℝ) ≤ (u : ℝ) ^ l := by positivity
  have h' : ((16 : ℝ) / 9) ^ l * ((u : ℝ) ^ l * u.choose l) ≤
      ((l + 1) * M) * ((u : ℝ) ^ l * u.choose l) := by nlinarith
  have hpos : (0 : ℝ) < (u : ℝ) ^ l * u.choose l := by
    have : (0 : ℝ) < (u : ℝ) ^ l := pow_pos (by exact_mod_cast (show 0 < u by omega)) l
    positivity
  have := le_of_mul_le_mul_right h' hpos
  linarith

/-- Zero padding `𝔽₂^{m'} → 𝔽₂ⁿ`: the unused bits are fixed to zero. -/
def pad (m' : ℕ) : Cube m' →ₗ[ZMod 2] Cube n where
  toFun y i := if h : (i : ℕ) < m' then y ⟨i, h⟩ else 0
  map_add' y z := by funext i; by_cases h : (i : ℕ) < m' <;> simp [h]
  map_smul' c y := by funext i; by_cases h : (i : ℕ) < m' <;> simp [h]

/-- The first `m'` bits of `x ∈ 𝔽₂ⁿ`. -/
def prefixBits {m' : ℕ} (hmn : m' ≤ n) (x : Cube n) : Cube m' := fun i => x (Fin.castLE hmn i)

lemma prefixBits_pad {m' : ℕ} (hmn : m' ≤ n) (y : Cube m') :
    prefixBits hmn (pad m' y) = y := by
  funext i; simp [prefixBits, pad]

lemma flatInd_comap {m' : ℕ} (f : Cube m' →ᵃ[ZMod 2] Cube n) (A : AffineSubspace (ZMod 2) (Cube n))
    (y : Cube m') : flatInd (A.comap f) y = flatInd A (f y) := by
  by_cases hy : f y ∈ A
  · rw [flatInd_of_mem hy, flatInd_of_mem (AffineSubspace.mem_comap.mpr hy)]
  · rw [flatInd_of_notMem hy, flatInd_of_notMem (fun h => hy (AffineSubspace.mem_comap.mp h))]

/-- **An explicit separation of representations.** Let `16 ≤ m' ≤ n` (in the note `m' = n - h`)
and `l = ⌊m'/16⌋`. If a constant plus the parity of `M` flat indicators on `𝔽₂ⁿ` computes the
test "at most `l` ones in the first `m'` bits", then `M ≥ (16/9)^l/(l+1)`. Fixing the unused
bits to zero restricts each flat to a flat of `𝔽₂^{m'}` (possibly empty). -/
theorem separation {m' M : ℕ} (hmn : m' ≤ n) (hm : 16 ≤ m')
    (A : Fin M → AffineSubspace (ZMod 2) (Cube n)) (a : ZMod 2)
    (hrep : ∀ x, flatSum a A x = threshold (m' / 16) (prefixBits hmn x)) :
    ((16 : ℝ) / 9) ^ (m' / 16) ≤ ((m' / 16 : ℕ) + 1) * M := by
  refine separation_ratio hm (fun j => (A j).comap (pad (n := n) m').toAffineMap) a fun y => ?_
  have hy := hrep (pad m' y)
  rw [prefixBits_pad] at hy
  rw [← hy]
  simp only [flatSum, flatInd_comap]
  rfl

end Quant.Ball
