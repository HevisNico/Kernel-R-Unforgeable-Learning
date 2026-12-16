import QuantLimitsBins

/-! # Limits of voting: uniformity of linear seeds

Three uniformity facts used in Sections `vote` and `ext` of the note:

* a surjective additive map between finite groups has fibers of equal size, and an
  `𝔽₂`-linear map to `𝔽₂^ι` is surjective as soon as no nonzero parity of its outputs vanishes
  identically (`uniform_of_test`);
* **Toeplitz hashing** ("Hashing the support"): for a uniform binary `ℓ × d` Toeplitz matrix
  `A`, the image `A v` of a fixed nonzero `v` is uniform (`toep_uniform`). The note argues with
  the first one of `v` and a fresh diagonal bit; we use the dual form of the same triangularity:
  the extreme pair (last nonzero coefficient of the parity, first one of `v`) meets exactly one
  diagonal;
* **binary inner products** on a finite field `K ⊇ 𝔽₂`: the bits `⟨b,c_j⟩` of `F₂`-independent
  `c_j` are jointly uniform over `b` (`ip_uniform`).
-/

namespace Quant.Limits
open Finset

section general
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W] [DecidableEq W]

/-- A surjective additive map between finite groups has fibers of equal size. -/
theorem fiber_card_mul (f : V →+ W) (hf : Function.Surjective f) (w : W) :
    #{v | f v = w} * Fintype.card W = Fintype.card V := by
  have hfib : ∀ w, #{v | f v = w} = #{v | f v = 0} := by
    intro w
    obtain ⟨v0, rfl⟩ := hf w
    refine card_equiv (Equiv.subRight v0) ?_
    intro v
    simp [map_sub, sub_eq_zero]
  have htot : Fintype.card V = ∑ w : W, #{v | f v = w} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [htot, hfib w]
  simp only [hfib _ , sum_const, card_univ, smul_eq_mul]
  ring

end general

section dual
variable {V : Type*} [AddCommGroup V] [Module F2 V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If every nonzero parity `∑ φ_i y_i` of the outputs of an `𝔽₂`-linear map is not identically
zero, the map is onto. -/
theorem surj_of_test (f : V →ₗ[F2] (ι → F2))
    (h : ∀ φ : ι → F2, φ ≠ 0 → ∃ v, ∑ i, φ i * f v i ≠ 0) : Function.Surjective f := by
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro ψ hψ
  by_contra hne
  set φ : ι → F2 := fun i => ψ (Pi.single i 1)
  have hφ : φ ≠ 0 := by
    intro h0
    apply hne
    apply LinearMap.pi_ext
    intro i c
    have : (Pi.single i c : ι → F2) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul]
    have := congrFun h0 i
    simp only [φ, Pi.zero_apply] at this
    simp [this]
  obtain ⟨v, hv⟩ := h φ hφ
  apply hv
  have h1 : ψ (f v) = 0 := by
    have := LinearMap.congr_fun hψ v
    simpa using this
  rw [← h1]
  conv_rhs => rw [pi_eq_sum_univ (f v)]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  simp only [φ]
  congr 1
  ext j
  simp [Pi.single_apply, eq_comm]

/-- Uniformity of an `𝔽₂`-linear map with no vanishing nonzero parity. -/
theorem uniform_of_test [Fintype V] (f : V →ₗ[F2] (ι → F2))
    (h : ∀ φ : ι → F2, φ ≠ 0 → ∃ v, ∑ i, φ i * f v i ≠ 0) (w : ι → F2) :
    #{v | f v = w} * 2 ^ Fintype.card ι = Fintype.card V := by
  have := fiber_card_mul f.toAddMonoidHom (surj_of_test f h) w
  rw [Fintype.card_fun, ZMod.card] at this
  convert this using 3
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl

end dual

theorem f2_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  rcases f2_cases a with h' | h'
  · exact absurd h' h
  · exact h'

/-! ### Toeplitz hashing -/

/-- A binary `ℓ × d` Toeplitz matrix with diagonals `a` applied to `v`:
`(A v)_r = ∑_u a_{r+d-1-u} v_u`, so the entry in row `r` and column `u` depends only on `r - u`.
There are `2^(ℓ+d-1)` such matrices. -/
def toep {ℓ d : ℕ} (a : Fin (ℓ + d - 1) → F2) (v : Fin d → F2) : Fin ℓ → F2 :=
  fun r => ∑ u : Fin d, a ⟨r + (d - 1) - u, by omega⟩ * v u

/-- The Toeplitz product is linear in the diagonals. -/
def toepL {ℓ d : ℕ} (v : Fin d → F2) : (Fin (ℓ + d - 1) → F2) →ₗ[F2] (Fin ℓ → F2) where
  toFun a := toep a v
  map_add' a b := by ext r; simp [toep, add_mul, sum_add_distrib]
  map_smul' c a := by ext r; simp [toep, mul_sum, mul_assoc]

theorem toep_sub {ℓ d : ℕ} (a : Fin (ℓ + d - 1) → F2) (v w : Fin d → F2) :
    toep a (v - w) = toep a v - toep a w := by
  ext r; simp [toep, mul_sub, sum_sub_distrib]

/-- **Toeplitz hashing is uniform**: for nonzero `v`, the image `A v` under a uniform Toeplitz
matrix `A` is uniform on `𝔽₂^ℓ`. -/
theorem toep_uniform {ℓ d : ℕ} {v : Fin d → F2} (hv : v ≠ 0) (w : Fin ℓ → F2) :
    #{a : Fin (ℓ + d - 1) → F2 | toep a v = w} * 2 ^ ℓ = 2 ^ (ℓ + d - 1) := by
  have := uniform_of_test (toepL (ℓ := ℓ) v) ?_ w
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin] at this
    convert this using 3
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  intro φ hφ
  have hφs : (univ.filter fun r => φ r ≠ 0).Nonempty := by
    by_contra h0
    apply hφ
    ext r
    by_contra hr
    exact h0 ⟨r, by simpa using hr⟩
  have hvs : (univ.filter fun u => v u ≠ 0).Nonempty := by
    by_contra h0
    apply hv
    ext u
    by_contra hu
    exact h0 ⟨u, by simpa using hu⟩
  set R := (univ.filter fun r => φ r ≠ 0).max' hφs
  set U := (univ.filter fun u => v u ≠ 0).min' hvs
  have hR : φ R ≠ 0 := by
    have := max'_mem _ hφs; simpa using this
  have hU : v U ≠ 0 := by
    have := min'_mem _ hvs; simpa using this
  have hRle : ∀ r, φ r ≠ 0 → r ≤ R := fun r hr => le_max' _ r (by simp [hr])
  have hUle : ∀ u, v u ≠ 0 → U ≤ u := fun u hu => min'_le _ u (by simp [hu])
  let t : Fin (ℓ + d - 1) := ⟨R + (d - 1) - U, by have := R.2; have := U.2; omega⟩
  refine ⟨Pi.single t 1, ?_⟩
  simp only [toepL, LinearMap.coe_mk, AddHom.coe_mk, toep]
  rw [sum_eq_single R]
  · rw [sum_eq_single U]
    · simp [t, f2_ne_zero hR, f2_ne_zero hU]
    · intro u _ hu
      by_cases hvu : v u = 0
      · simp [hvu]
      · have h1 := hUle u hvu
        have h2 : (U : ℕ) < u := lt_of_le_of_ne h1 (fun h => hu (Fin.ext h.symm))
        have : (⟨R + (d - 1) - u, by omega⟩ : Fin (ℓ + d - 1)) ≠ t := by
          intro h; simp only [t, Fin.mk.injEq] at h; have := u.2; omega
        simp [this]
    · simp
  · intro r _ hr
    by_cases hφr : φ r = 0
    · simp [hφr]
    · have h1 := hRle r hφr
      have h2 : (r : ℕ) < R := lt_of_le_of_ne h1 (fun h => hr (Fin.ext h))
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro u _
      by_cases hvu : v u = 0
      · simp [hvu]
      · have h3 := hUle u hvu
        have : (⟨r + (d - 1) - u, by omega⟩ : Fin (ℓ + d - 1)) ≠ t := by
          intro h; simp only [t, Fin.mk.injEq] at h
          have := u.2; have : (U : ℕ) ≤ u := h3; omega
        simp [this]
  · simp

/-- The binary digits of an index. -/
def bits (d i : ℕ) : Fin d → F2 := fun u => if i.testBit u then 1 else 0

theorem bits_injective {d i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) (h : bits d i = bits d j) :
    i = j := by
  apply Nat.eq_of_testBit_eq
  intro u
  by_cases hu : u < d
  · have := congrFun h ⟨u, hu⟩
    simp only [bits] at this
    by_cases a : i.testBit u <;> by_cases b : j.testBit u <;> simp_all
  · push Not at hu
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right two_pos hu)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right two_pos hu))]

/-- The hash of an index: bin `A i + c`. -/
def hash {ℓ d : ℕ} (A : Fin (ℓ + d - 1) → F2) (c : Fin ℓ → F2) (i : ℕ) : Fin ℓ → F2 :=
  toep A (bits d i) + c

theorem sum_det {β : Type*} [Fintype β] [DecidableEq β] (x : β) (P Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (hQ : ∀ c, Q c ↔ c = x ∧ P c) :
    (∑ c, if Q c then 1 else 0 : ℕ) = if P x then 1 else 0 := by
  rw [sum_eq_single x]
  · by_cases h : P x <;> simp [hQ, h]
  · intro c _ hc; simp [hQ, hc]
  · simp

/-- Counting pairs by the first coordinate. -/
theorem card_prod_filter {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] : #{p | P p} = ∑ a, #{b | P (a, b)} := by
  simp only [card_filter, Fintype.sum_prod_type]

/-- Each label is uniform. -/
theorem hash_single {ℓ d : ℕ} (i : ℕ) (B : Fin ℓ → F2) :
    #{p : (Fin (ℓ + d - 1) → F2) × (Fin ℓ → F2) | hash p.1 p.2 i = B} = 2 ^ (ℓ + d - 1) := by
  rw [card_prod_filter]
  have : ∀ A : Fin (ℓ + d - 1) → F2, #{c : Fin ℓ → F2 | hash (A, c).1 (A, c).2 i = B} = 1 := by
    intro A
    rw [card_filter, sum_det (B - toep A (bits d i)) (fun _ => True)]
    · simp
    · intro c; simp only [hash, and_true]; exact eq_sub_iff_add_eq'.symm
  simp [this, ZMod.card]

/-- Distinct indices have independent uniform labels. -/
theorem hash_pair {ℓ d : ℕ} {i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hij : i ≠ j)
    (B B' : Fin ℓ → F2) :
    #{p : (Fin (ℓ + d - 1) → F2) × (Fin ℓ → F2) | hash p.1 p.2 i = B ∧ hash p.1 p.2 j = B'} *
      2 ^ ℓ = 2 ^ (ℓ + d - 1) := by
  have hv : bits d i - bits d j ≠ 0 := by
    intro h; exact hij (bits_injective hi hj (sub_eq_zero.mp h))
  rw [← toep_uniform hv (B - B'), card_prod_filter, card_filter]
  congr 1
  apply sum_congr rfl
  intro A _
  rw [card_filter, sum_det (B - toep A (bits d i))
    (fun c => hash A c j = B')]
  · simp only [hash, toep_sub]
    congr 1
    apply propext
    constructor
    · intro h; rw [← h]; abel
    · intro h
      rw [show B' = B - (toep A (bits d i) - toep A (bits d j)) by rw [h]; abel]; abel
  · intro c; simp only [hash]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; abel, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; abel, h2⟩

/-- Distinct indices collide with probability exactly `2^{-ℓ}`. -/
theorem hash_collide {ℓ d : ℕ} {i j : ℕ} (hi : i < 2 ^ d) (hj : j < 2 ^ d) (hij : i ≠ j) :
    #{p : (Fin (ℓ + d - 1) → F2) × (Fin ℓ → F2) | hash p.1 p.2 i = hash p.1 p.2 j} * 2 ^ ℓ =
      2 ^ (ℓ + d - 1) * 2 ^ ℓ := by
  have hv : bits d i - bits d j ≠ 0 := by
    intro h; exact hij (bits_injective hi hj (sub_eq_zero.mp h))
  rw [← toep_uniform hv 0, card_prod_filter]
  have : ∀ A : Fin (ℓ + d - 1) → F2,
      #{c : Fin ℓ → F2 | hash (A, c).1 (A, c).2 i = hash (A, c).1 (A, c).2 j} =
        if toep A (bits d i - bits d j) = 0 then 2 ^ ℓ else 0 := by
    intro A
    simp only [hash, add_left_inj, toep_sub, sub_eq_zero]
    split_ifs with h <;> simp [h, ZMod.card]
  simp only [this, ← sum_filter, sum_const, smul_eq_mul]

/-! ### Binary inner products on a finite field -/

section ip
variable {K : Type*} [Field K] [Algebra F2 K] {ι : Type*} [Fintype ι]

/-- The binary inner product in the coordinates of a basis of `K` over `𝔽₂`. -/
def ip (bK : Module.Basis ι F2 K) (b y : K) : F2 := ∑ j, bK.repr b j * bK.repr y j

/-- The inner product is linear in the first argument. -/
def ipL (bK : Module.Basis ι F2 K) (y : K) : K →ₗ[F2] F2 where
  toFun b := ip bK b y
  map_add' b b' := by simp [ip, add_mul, sum_add_distrib]
  map_smul' c b := by simp [ip, mul_sum, mul_assoc]

theorem ip_add_right (bK : Module.Basis ι F2 K) (b y y' : K) :
    ip bK b (y + y') = ip bK b y + ip bK b y' := by
  simp [ip, mul_add, sum_add_distrib]

theorem ip_smul_right (bK : Module.Basis ι F2 K) (b : K) (c : F2) (y : K) :
    ip bK b (c • y) = c * ip bK b y := by
  simp [ip, mul_sum]; apply sum_congr rfl; intros; ring

theorem ip_sum_right {J : Type*} (bK : Module.Basis ι F2 K) (b : K) (s : Finset J) (y : J → K) :
    ip bK b (∑ j ∈ s, y j) = ∑ j ∈ s, ip bK b (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, ip_add_right, ih]

/-- A nonzero element is detected by some inner product. -/
theorem ip_detect (bK : Module.Basis ι F2 K) {y : K} (hy : y ≠ 0) : ∃ b, ip bK b y ≠ 0 := by
  classical
  have : bK.repr y ≠ 0 := by
    intro h; apply hy; simpa using congrArg bK.repr.symm h
  obtain ⟨j, hj⟩ : ∃ j, bK.repr y j ≠ 0 := by
    by_contra h; push Not at h; exact this (Finsupp.ext h)
  refine ⟨bK j, ?_⟩
  simp only [ip, Module.Basis.repr_self]
  rw [sum_eq_single j]
  · simpa using hj
  · intro j' _ hj'; simp [Ne.symm hj']
  · simp

/-- **Full rank gives uniform bits**: if no nonzero `𝔽₂`-combination of the `c_j` vanishes,
the bits `⟨b, c_j⟩` are jointly uniform over `b`. -/
theorem ip_uniform [Fintype K] (bK : Module.Basis ι F2 K) {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → K) (hc : ∀ φ : J → F2, φ ≠ 0 → ∑ j, φ j • c j ≠ 0) (w : J → F2) :
    #{b : K | ∀ j, ip bK b (c j) = w j} * 2 ^ Fintype.card J = Fintype.card K := by
  let f : K →ₗ[F2] (J → F2) := LinearMap.pi fun j => ipL bK (c j)
  have := uniform_of_test f ?_ w
  · rw [← this]
    congr 2
  intro φ hφ
  obtain ⟨b, hb⟩ := ip_detect bK (hc φ hφ)
  refine ⟨b, ?_⟩
  rw [ip_sum_right] at hb
  simp only [ip_smul_right] at hb
  simp only [f, LinearMap.pi_apply, ipL, LinearMap.coe_mk]
  exact hb

end ip

end Quant.Limits
