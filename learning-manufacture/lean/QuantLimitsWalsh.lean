import QuantLimitsHybrid

/-! # What the first Walsh comparison can encode

Section `walsh` of the note (Proposition `first`) and the Walsh tools of Section `prbpp`.

* `parseval_tail`, `energy_eq` (Parseval on the tail): for `C(v,z)` with `v ∈ 𝔽₂^t`,
  `z ∈ 𝔽₂^r`, the energy `E(p) = ∑_b Ĉ(p,b)²` of the frequencies extending `p` equals
  `E_{z,v,v'} C(v,z) C(v',z) (-1)^{p·(v+v')}`;
* Proposition `first`: for a labelling `F : 𝔽₂^n → {0,1,2}` and distinct `λ_i ∈ 𝔽₂^2`, the test
  `C(v,z) = p_{F(z)}·v` with `p_i = (1,λ_i)` is linear in `v` (`first_linear`),
  `E_v C(v,z)(-1)^{p·v} = -½·[p_{F(z)} = p]` for `p ≠ 0` (`first_corr`),
  `E(p_i) = Pr[F = i]/4` (`first_energy`), the fourth child has energy `0`
  (`first_energy_other`) and the four children of the first bit sum to `1/4` (`first_total`);
* the estimator: Chebyshev for averages of independent samples with values in `[-1,1]`
  (`sample_mean`, `sample_child`); a sample is an unbiased estimate of its child's energy
  (`avg_sampleVal`); an invalid label has probability at least `0.99` once `n ≥ 10`
  (`invalid_prob`); with `⌈10^5 γ^{-4}⌉` samples per child the estimator returns such a label
  on at least `99%` of its coins (`estimator_picks`);
* the amplification: a label of probability `0.99` loses the plurality over the extractor maps on
  fewer than `2^H` words (`plurality_loses_few`, and `plurality_suffix` for the suffix
  construction of Section `ext`).
-/

namespace Quant.Limits
open Finset

/-- The binary dot product. -/
def dot {t : ℕ} (a v : Fin t → F2) : F2 := ∑ i, a i * v i

theorem dot_add_right {t : ℕ} (a v w : Fin t → F2) : dot a (v + w) = dot a v + dot a w := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_add_left {t : ℕ} (a b v : Fin t → F2) : dot (a + b) v = dot a v + dot b v := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_single {t : ℕ} (i : Fin t) (w : Fin t → F2) : dot (Pi.single i 1) w = w i := by
  simp [dot, Pi.single_apply]

theorem dot_comm {t : ℕ} (a v : Fin t → F2) : dot a v = dot v a := by
  simp [dot, mul_comm]

theorem vec_add_self {t : ℕ} (x : Fin t → F2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = a
  revert a; decide

theorem vec_add_eq_zero {t : ℕ} {x y : Fin t → F2} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [add_assoc, vec_add_self] using this
  · rintro rfl; exact vec_add_self x

/-- Character orthogonality on `𝔽₂^t`. -/
theorem sum_sgn_dot {t : ℕ} (w : Fin t → F2) :
    ∑ b : Fin t → F2, sgn (dot b w) = if w = 0 then (2 : ℝ) ^ t else 0 := by
  split_ifs with hw
  · subst hw; simp [dot, sgn, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw (funext h)
    have h1 : w i = 1 := f2_ne_zero hi
    have hflip : ∑ b : Fin t → F2, sgn (dot b w) = ∑ b : Fin t → F2, sgn (dot (b + Pi.single i 1) w) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun _ => rfl)).symm
    have : sgn 1 = -1 := by simp [sgn]
    simp only [dot_add_left, dot_single, h1, sgn_add, this, mul_neg, mul_one,
      sum_neg_distrib] at hflip
    linarith

/-- **Parseval on the tail**: `∑_b (E_z g(z)(-1)^{b·z})² = E_z g(z)²`. -/
theorem parseval_tail {r : ℕ} (g : (Fin r → F2) → ℝ) :
    ∑ b : Fin r → F2, (avg fun z => g z * sgn (dot b z)) ^ 2 = avg fun z => g z ^ 2 := by
  have hN : (Fintype.card (Fin r → F2) : ℝ) = 2 ^ r := by simp [ZMod.card]
  unfold avg
  rw [hN]
  have hexp : ∀ b : Fin r → F2, ((∑ z, g z * sgn (dot b z)) / 2 ^ r) ^ 2 =
      (∑ z, ∑ z', g z * g z' * sgn (dot b (z + z'))) / (2 ^ r) ^ 2 := by
    intro b
    rw [div_pow, sq, sum_mul_sum]
    congr 1
    apply sum_congr rfl; intro z _; apply sum_congr rfl; intro z' _
    rw [dot_add_right, sgn_add]; ring
  simp only [hexp, ← sum_div]
  rw [sum_comm]
  have : ∀ z : Fin r → F2, ∑ b : Fin r → F2, ∑ z', g z * g z' * sgn (dot b (z + z')) =
      g z ^ 2 * 2 ^ r := by
    intro z
    rw [sum_comm]
    simp only [← mul_sum]
    simp_rw [sum_sgn_dot]
    rw [sum_eq_single z]
    · simp [vec_add_self]; ring
    · intro z' _ hz'
      have : z + z' ≠ 0 := fun h => hz' (vec_add_eq_zero.mp h).symm
      simp [this]
    · simp
  rw [sum_congr rfl (fun z _ => this z), ← sum_mul]
  field_simp

section walshCoef
variable {t r : ℕ}

/-- Normalized Walsh coefficient of `C(v,z)` at frequency `(a,b)`. -/
noncomputable def hat (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2) (b : Fin r → F2) : ℝ :=
  avg fun p : (Fin t → F2) × (Fin r → F2) => C p.1 p.2 * sgn (dot a p.1 + dot b p.2)

/-- The energy of the frequencies extending the prefix `a`. -/
noncomputable def energy (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2) : ℝ :=
  ∑ b, hat C a b ^ 2

theorem hat_eq (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2) (b : Fin r → F2) :
    hat C a b = avg fun z => (avg fun v => C v z * sgn (dot a v)) * sgn (dot b z) := by
  unfold hat
  rw [avg_prod, avg_comm]
  apply avg_congr; intro z
  rw [mul_comm, ← avg_mul_left]
  apply avg_congr; intro v
  rw [sgn_add]; ring

/-- **The energy as a product of two independent copies** (Parseval on the tail):
`E(a) = E_z E_v E_{v'} C(v,z) C(v',z) (-1)^{a·(v+v')}`. -/
theorem energy_eq (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2) :
    energy C a = avg fun z => avg fun v => avg fun v' =>
      C v z * C v' z * sgn (dot a (v + v')) := by
  unfold energy
  simp_rw [hat_eq]
  rw [parseval_tail]
  apply avg_congr; intro z
  rw [sq]
  unfold avg
  rw [sum_div, sum_div, sum_mul_sum]
  simp only [sum_div]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro v' _
  rw [dot_add_right, sgn_add]
  field_simp

theorem energy_nonneg (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2) :
    0 ≤ energy C a := sum_nonneg fun _ _ => sq_nonneg _

/-- A single coefficient is bounded by the energy of any prefix it extends. -/
theorem hat_sq_le_energy (C : (Fin t → F2) → (Fin r → F2) → ℝ) (a : Fin t → F2)
    (b : Fin r → F2) : hat C a b ^ 2 ≤ energy C a :=
  single_le_sum (f := fun b => hat C a b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)

end walshCoef

/-! ### Proposition `first` -/

section first
variable {n : ℕ} (F : (Fin n → F2) → Fin 3) (lam : Fin 3 → Fin 2 → F2)

/-- The frequency `p = (1, c)`. -/
def pvec (c : Fin 2 → F2) : Fin 3 → F2 := Fin.cons 1 c

/-- The test `C(v,z) = p_{F(z)}·v` over `𝔽₂`. -/
def firstBit (v : Fin 3 → F2) (z : Fin n → F2) : F2 := dot (pvec (lam (F z))) v

/-- The same test as a real `0/1` value. -/
noncomputable def firstTest (v : Fin 3 → F2) (z : Fin n → F2) : ℝ :=
  if firstBit F lam v z = 1 then 1 else 0

/-- The test is linear in `v` for every tail. -/
theorem first_linear (v v' : Fin 3 → F2) (z : Fin n → F2) :
    firstBit F lam (v + v') z = firstBit F lam v z + firstBit F lam v' z :=
  dot_add_right _ _ _

theorem firstTest_eq (v : Fin 3 → F2) (z : Fin n → F2) :
    firstTest F lam v z = (1 - sgn (dot (pvec (lam (F z))) v)) / 2 := by
  unfold firstTest firstBit
  rcases f2_cases (dot (pvec (lam (F z))) v) with h | h <;> rw [h] <;> simp [sgn]

theorem avg_sgn_dot {t : ℕ} (p : Fin t → F2) :
    (avg fun v : Fin t → F2 => sgn (dot p v)) = if p = 0 then 1 else 0 := by
  unfold avg
  have : ∑ v : Fin t → F2, sgn (dot p v) = ∑ v : Fin t → F2, sgn (dot v p) := by
    simp_rw [dot_comm p]
  rw [this, sum_sgn_dot]
  split_ifs <;> simp [ZMod.card]

/-- `E_v C(v,z)(-1)^{p·v} = -½·[p_{F(z)} = p]` for `p ≠ 0`. -/
theorem first_corr (z : Fin n → F2) {p : Fin 3 → F2} (hp : p ≠ 0) :
    (avg fun v => firstTest F lam v z * sgn (dot p v)) =
      -(1 / 2) * if pvec (lam (F z)) = p then 1 else 0 := by
  set q := pvec (lam (F z))
  have : (fun v => firstTest F lam v z * sgn (dot p v)) =
      fun v => (1 / 2) * sgn (dot p v) - (1 / 2) * sgn (dot (q + p) v) := by
    funext v
    rw [firstTest_eq, dot_add_left, sgn_add]; ring
  rw [this, avg_sub, avg_mul_left, avg_mul_left, avg_sgn_dot, avg_sgn_dot, ite_eq_right hp]
  by_cases h : q = p
  · rw [ite_eq_left (vec_add_eq_zero.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (fun h' => h (vec_add_eq_zero.mp h')), ite_eq_right h]; ring

theorem pvec_ne_zero (c : Fin 2 → F2) : pvec c ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [pvec] at this

theorem energy_first_eq (c : Fin 2 → F2) :
    energy (firstTest F lam) (pvec c) =
      (1 / 4) * ((#{z : Fin n → F2 | pvec (lam (F z)) = pvec c} : ℝ) / 2 ^ n) := by
  unfold energy
  simp_rw [hat_eq, first_corr F lam _ (pvec_ne_zero c)]
  rw [parseval_tail]
  unfold avg
  have hN : (Fintype.card (Fin n → F2) : ℝ) = 2 ^ n := by simp [ZMod.card]
  rw [hN]
  have : ∀ z : Fin n → F2, (-(1 / 2) * (if pvec (lam (F z)) = pvec c then (1 : ℝ) else 0)) ^ 2 =
      (1 / 4) * if pvec (lam (F z)) = pvec c then 1 else 0 := by
    intro z; split_ifs <;> norm_num
  simp only [this, ← mul_sum, sum_boole]
  ring

theorem pvec_injective : Function.Injective pvec := by
  intro c c' h
  have := congrArg Fin.tail h
  simpa [pvec] using this

/-- `E(p_i) = Pr[F = i]/4` for distinct `λ_i`. -/
theorem first_energy (hlam : Function.Injective lam) (i : Fin 3) :
    energy (firstTest F lam) (pvec (lam i)) =
      (1 / 4) * ((#{z : Fin n → F2 | F z = i} : ℝ) / 2 ^ n) := by
  rw [energy_first_eq]
  congr 4
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => hlam (pvec_injective h), fun h => by rw [h]⟩

/-- The fourth child has zero energy. -/
theorem first_energy_other {c : Fin 2 → F2} (hc : ∀ i, lam i ≠ c) :
    energy (firstTest F lam) (pvec c) = 0 := by
  rw [energy_first_eq]
  have : (univ.filter fun z : Fin n → F2 => pvec (lam (F z)) = pvec c) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro z _ h; exact hc _ (pvec_injective h)
  simp [this]

/-- **The first-bit prefix energy is exactly `1/4`**: the four children `(1,c)` together. -/
theorem first_total :
    ∑ c : Fin 2 → F2, energy (firstTest F lam) (pvec c) = 1 / 4 := by
  simp only [energy_first_eq, ← mul_sum, ← sum_div]
  have : ∑ c : Fin 2 → F2, (#{z : Fin n → F2 | pvec (lam (F z)) = pvec c} : ℝ) = 2 ^ n := by
    rw [← Nat.cast_sum]
    have := (card_eq_sum_card_fiberwise (f := fun z : Fin n → F2 => lam (F z))
      (s := univ) (t := univ) (fun _ _ => mem_univ _)).symm
    simp only [card_univ] at this
    have e : ∀ c : Fin 2 → F2, #{z : Fin n → F2 | pvec (lam (F z)) = pvec c} =
        #{z ∈ (univ : Finset (Fin n → F2)) | lam (F z) = c} := by
      intro c; congr 1; ext z; simp [pvec_injective.eq_iff]
    simp only [e, this]
    simp [ZMod.card]
  rw [this]; field_simp

end first

/-! ### The estimator -/

section sampling
variable {Ω : Type*} [Fintype Ω]

/-- Splitting off one coordinate of a sample. -/
theorem sum_split_coord {N : ℕ} (k : Fin N) (G : Ω → ((j : {j // j ≠ k}) → Ω) → ℝ) :
    ∑ ω : Fin N → Ω, G (ω k) (fun j => ω j) = ∑ w : Ω, ∑ ρ : ((j : {j // j ≠ k}) → Ω), G w ρ :=
  by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piSplitAt k fun _ => Ω) _ _ (fun _ => rfl)

theorem sum_cross {N : ℕ} (Y : Ω → ℝ) (hY : ∑ w, Y w = 0) {k k' : Fin N} (hkk : k ≠ k') :
    ∑ ω : Fin N → Ω, Y (ω k) * Y (ω k') = 0 := by
  have := sum_split_coord k (fun w ρ => Y w * Y (ρ ⟨k', hkk.symm⟩))
  rw [this]
  simp_rw [← mul_sum, ← sum_mul, hY, zero_mul]

theorem card_rest {N : ℕ} (k : Fin N) :
    Fintype.card ({j // j ≠ k} → Ω) = Fintype.card Ω ^ (N - 1) := by
  rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

theorem sum_diag {N : ℕ} (Y : Ω → ℝ) (k : Fin N) :
    ∑ ω : Fin N → Ω, Y (ω k) ^ 2 = (∑ w, Y w ^ 2) * Fintype.card Ω ^ (N - 1) := by
  have := sum_split_coord k (fun w _ => Y w ^ 2)
  rw [this]
  have hc := card_rest (Ω := Ω) k
  calc ∑ w, ∑ _ρ : ({j // j ≠ k} → Ω), Y w ^ 2
      = ∑ w, (Fintype.card Ω ^ (N - 1) : ℝ) * Y w ^ 2 := by
        apply sum_congr rfl; intro w _
        rw [sum_const, card_univ, hc, nsmul_eq_mul]; push_cast; ring
    _ = (∑ w, Y w ^ 2) * Fintype.card Ω ^ (N - 1) := by rw [← mul_sum]; ring

/-- **Chebyshev for sample means**: for `|X| ≤ 1`, the fraction of `N`-samples whose mean is
`δ`-far from `E X` is at most `1/(Nδ²)`. -/
theorem sample_mean [Nonempty Ω] (X : Ω → ℝ) (hX : ∀ w, |X w| ≤ 1) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) :
    (#{ω : Fin N → Ω | δ ≤ |(∑ k, X (ω k)) / N - avg X|} : ℝ) * (N * δ ^ 2) ≤
      (Fintype.card Ω : ℝ) ^ N := by
  classical
  set μ := avg X
  set Y : Ω → ℝ := fun w => X w - μ
  set c := (Fintype.card Ω : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast Fintype.card_pos
  have hY : ∑ w, Y w = 0 := by
    simp only [Y, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, μ, avg]
    field_simp; ring
  have hY2 : ∑ w, Y w ^ 2 ≤ c := by
    have : ∑ w, Y w ^ 2 = ∑ w, X w ^ 2 - c * μ ^ 2 := by
      simp only [Y, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← sum_mul, ← mul_sum, μ, avg]
      field_simp; ring
    rw [this]
    have : ∑ w, X w ^ 2 ≤ c := by
      calc ∑ w, X w ^ 2 ≤ ∑ _w : Ω, (1 : ℝ) := by
            apply sum_le_sum; intro w _
            have := hX w
            nlinarith [abs_nonneg (X w), sq_abs (X w)]
        _ = c := by simp [c]
    nlinarith [sq_nonneg μ]
  have hsq : ∑ ω : Fin N → Ω, (∑ k, Y (ω k)) ^ 2 ≤ N * c ^ N := by
    have : ∑ ω : Fin N → Ω, (∑ k, Y (ω k)) ^ 2 =
        ∑ k : Fin N, ∑ k' : Fin N, ∑ ω : Fin N → Ω, Y (ω k) * Y (ω k') := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      rw [sum_comm]
    rw [this]
    calc ∑ k : Fin N, ∑ k' : Fin N, ∑ ω : Fin N → Ω, Y (ω k) * Y (ω k')
        = ∑ k : Fin N, (∑ w, Y w ^ 2) * c ^ (N - 1) := by
          apply sum_congr rfl; intro k _
          rw [sum_eq_single k]
          · rw [← sum_diag Y k]; simp [sq]
          · intro k' _ hk'; exact sum_cross Y hY (Ne.symm hk')
          · simp
      _ ≤ ∑ _k : Fin N, c * c ^ (N - 1) := by
          apply sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_right hY2 (by positivity)
      _ = N * c ^ N := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_succ',
            Nat.sub_add_cancel hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (#{ω : Fin N → Ω | δ ≤ |(∑ k, X (ω k)) / N - μ|} : ℝ) * (N * δ) ^ 2 ≤
      ∑ ω : Fin N → Ω, (∑ k, Y (ω k)) ^ 2 := by
    have hrw : ∀ ω : Fin N → Ω, (∑ k, X (ω k)) / N - μ = (∑ k, Y (ω k)) / N := by
      intro ω
      simp only [Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    calc (#{ω : Fin N → Ω | δ ≤ |(∑ k, X (ω k)) / N - μ|} : ℝ) * (N * δ) ^ 2
        = ∑ ω ∈ univ.filter (fun ω : Fin N → Ω => δ ≤ |(∑ k, X (ω k)) / N - μ|), (N * δ) ^ 2 := by
          simp
      _ ≤ ∑ ω ∈ univ.filter (fun ω : Fin N → Ω => δ ≤ |(∑ k, X (ω k)) / N - μ|),
            (∑ k, Y (ω k)) ^ 2 := by
          apply sum_le_sum; intro ω hω
          simp only [mem_filter, mem_univ, true_and, hrw, abs_div, abs_of_pos hNr,
            le_div_iff₀ hNr] at hω
          have : (N * δ) ≤ |∑ k, Y (ω k)| := by linarith
          calc (N * δ) ^ 2 ≤ |∑ k, Y (ω k)| ^ 2 := pow_le_pow_left₀ (by positivity) this 2
            _ = (∑ k, Y (ω k)) ^ 2 := sq_abs _
      _ ≤ ∑ ω : Fin N → Ω, (∑ k, Y (ω k)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have := hlow.trans hsq
  have e : (#{ω : Fin N → Ω | δ ≤ |(∑ k, X (ω k)) / N - μ|} : ℝ) * (N * δ) ^ 2 =
      ((#{ω : Fin N → Ω | δ ≤ |(∑ k, X (ω k)) / N - μ|} : ℝ) * (N * δ ^ 2)) * N := by ring
  rw [e] at this
  exact le_of_mul_le_mul_right (by linarith) hNr

/-- **The numbers of the note**: with `N ≥ 10^5 γ^{-4}` samples a child's estimate is off by at
least `γ²/16` with probability at most `256/10^5`; three children fail together with
probability at most `3·256/10^5 < 1/100`. -/
theorem sample_child [Nonempty Ω] (X : Ω → ℝ) (hX : ∀ w, |X w| ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    {N : ℕ} (hN : 10 ^ 5 * γ⁻¹ ^ 4 ≤ N) :
    (#{ω : Fin N → Ω | γ ^ 2 / 16 ≤ |(∑ k, X (ω k)) / N - avg X|} : ℝ) / Fintype.card Ω ^ N ≤
      256 / 10 ^ 5 := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN' : 0 < N := by exact_mod_cast hNpos
  have h := sample_mean X hX hN' (δ := γ ^ 2 / 16) (by positivity)
  have hc : (0 : ℝ) < Fintype.card Ω ^ N := by
    have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    positivity
  rw [div_le_iff₀ hc]
  have hkey : (256 / 10 ^ 5 : ℝ) * (N * (γ ^ 2 / 16) ^ 2) ≥ 1 := by
    have : (γ ^ 2 / 16) ^ 2 = γ ^ 4 / 256 := by ring
    rw [this]
    have h4 : 10 ^ 5 * γ⁻¹ ^ 4 * (γ ^ 4) = 10 ^ 5 := by
      rw [inv_pow]; field_simp
    have : (10 : ℝ) ^ 5 ≤ N * γ ^ 4 := by
      rw [← h4]; exact mul_le_mul_of_nonneg_right hN (by positivity)
    rw [ge_iff_le, show (256 / 10 ^ 5 : ℝ) * (N * (γ ^ 4 / 256)) = N * γ ^ 4 / 10 ^ 5 by ring,
      le_div_iff₀ (by positivity)]
    linarith
  set B := (#{ω : Fin N → Ω | γ ^ 2 / 16 ≤ |(∑ k, X (ω k)) / N - avg X|} : ℝ)
  have hB : 0 ≤ B := by positivity
  nlinarith

/-- Counting the samples whose `k`-th coordinate is bad. -/
theorem card_coord_filter {M : ℕ} (k : Fin M) (P : Ω → Prop) [DecidablePred P] :
    (#{ω : Fin M → Ω | P (ω k)} : ℝ) = #{w | P w} * Fintype.card Ω ^ (M - 1) := by
  have := sum_split_coord k (fun w _ => if P w then (1 : ℝ) else 0)
  rw [sum_boole] at this
  rw [this]
  simp only [sum_const, card_univ, card_rest, nsmul_eq_mul]
  rw [← mul_sum, sum_boole]
  push_cast; ring

end sampling

/-- **The largest estimate identifies a dominant child**: if all estimates are within `δ` and
the energy of `i` exceeds every other by more than `2δ`, any maximizer of the estimates is `i`. -/
theorem argmax_eq {ι : Type*} (est E : ι → ℝ) {δ : ℝ} (hest : ∀ k, |est k - E k| ≤ δ) {i : ι}
    (hdom : ∀ k, k ≠ i → E k + 2 * δ < E i) {sel : ι} (hsel : ∀ k, est k ≤ est sel) :
    sel = i := by
  by_contra hne
  have h1 := hest sel
  have h2 := hest i
  have h3 := hsel i
  have h4 := hdom sel hne
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- A label that is not the plurality has vote share at most one half. -/
theorem share_le_half {ι : Type*} [Fintype ι] (c : ι → ℕ) {sel i : ι}
    (hsel : ∀ k, c k ≤ c sel) (hne : sel ≠ i) : 2 * c i ≤ ∑ k, c k := by
  classical
  have h1 := hsel i
  have : c i + c sel ≤ ∑ k, c k := by
    rw [← sum_pair (f := c) (Ne.symm hne)]
    exact sum_le_sum_of_subset (subset_univ _)
  omega

/-! ### The estimator of Proposition `first` picks a dominant label -/

/-- A sample `(z, v, v')` of the estimator. -/
abbrev Trip (n : ℕ) : Type := (Fin n → F2) × (Fin 3 → F2) × (Fin 3 → F2)

section estimator
variable {n : ℕ} (F : (Fin n → F2) → Fin 3) (lam : Fin 3 → Fin 2 → F2)

/-- One sample `C(v,z)C(v',z)(-1)^{p_k·(v+v')}` for child `k`, at the triple `(z,v,v')`. -/
noncomputable def sampleVal (k : Fin 3) (ω : Trip n) : ℝ :=
  firstTest F lam ω.2.1 ω.1 * firstTest F lam ω.2.2 ω.1 * sgn (dot (pvec (lam k)) (ω.2.1 + ω.2.2))

/-- The average of `N` fresh samples for each child. -/
noncomputable def estimate {N : ℕ} (ω : Fin 3 → Fin N → Trip n) (k : Fin 3) : ℝ :=
  (∑ j, sampleVal F lam k (ω k j)) / N

/-- Conditioning on `z`: a sample is an unbiased estimate of the energy of its child. -/
theorem avg_sampleVal (k : Fin 3) :
    avg (sampleVal F lam k) = energy (firstTest F lam) (pvec (lam k)) := by
  rw [energy_eq, avg_prod]
  apply avg_congr; intro z
  rw [avg_prod]
  rfl

theorem abs_firstTest_le (v : Fin 3 → F2) (z : Fin n → F2) : |firstTest F lam v z| ≤ 1 := by
  unfold firstTest; split_ifs <;> norm_num

theorem abs_sampleVal_le (k : Fin 3) (ω) : |sampleVal F lam k ω| ≤ 1 := by
  unfold sampleVal
  rw [abs_mul, abs_mul, abs_sgn, mul_one]
  have h1 := abs_firstTest_le F lam ω.2.1 ω.1
  have h2 := abs_firstTest_le F lam ω.2.2 ω.1
  calc |firstTest F lam ω.2.1 ω.1| * |firstTest F lam ω.2.2 ω.1| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- An invalid label (missed on fewer than `2^{⌊√n⌋}` inputs) has probability at least `0.99`
once `n ≥ 10`. -/
theorem invalid_prob (hn : 10 ≤ n) {i : Fin 3} (h : #{z | F z ≠ i} < 2 ^ Nat.sqrt n) :
    99 / 100 ≤ (#{z | F z = i} : ℝ) / 2 ^ n := by
  have hq : Nat.sqrt n + 7 ≤ n := by
    have := Nat.sqrt_le n
    rcases Nat.lt_or_ge (Nat.sqrt n) 4 with h4 | h4 <;> nlinarith
  have hpow : 2 ^ Nat.sqrt n * 2 ^ 7 ≤ 2 ^ n := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hq
  have htot : #{z | F z = i} + #{z | F z ≠ i} = 2 ^ n := by
    exact (card_filter_add_card_filter_not (s := univ) (fun z => F z = i)).trans
      (by simp [ZMod.card])
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ h2n]
  have h1 : (#{z | F z = i} : ℝ) + #{z | F z ≠ i} = 2 ^ n := by exact_mod_cast htot
  have h2 : (#{z | F z ≠ i} : ℝ) * 128 ≤ 2 ^ n := by
    have : #{z | F z ≠ i} * 128 ≤ 2 ^ n := by
      calc #{z | F z ≠ i} * 128 ≤ 2 ^ Nat.sqrt n * 2 ^ 7 := by
            norm_num; exact h.le
        _ ≤ 2 ^ n := hpow
    exact_mod_cast this
  linarith

/-- With all three estimates within `γ²/16` of the energies, a label of probability at least
`0.99` has the largest estimate. -/
theorem first_picks (hlam : Function.Injective lam) {i : Fin 3}
    (hi : 99 / 100 ≤ (#{z | F z = i} : ℝ) / 2 ^ n) {γ : ℝ} (hγ1 : γ ^ 2 ≤ 1) (est : Fin 3 → ℝ)
    (hest : ∀ k, |est k - energy (firstTest F lam) (pvec (lam k))| ≤ γ ^ 2 / 16) {sel : Fin 3}
    (hsel : ∀ k, est k ≤ est sel) : sel = i := by
  apply argmax_eq est _ hest _ hsel
  intro k hk
  rw [first_energy F lam hlam, first_energy F lam hlam]
  have hdisj : #{z | F z = k} + #{z | F z = i} ≤ 2 ^ n := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun z _ h1 h2 => hk (h1.symm.trans h2))]
    calc _ ≤ #(univ : Finset (Fin n → F2)) := card_le_univ _
      _ = 2 ^ n := by simp [ZMod.card]
  have hd : (#{z | F z = k} : ℝ) + #{z | F z = i} ≤ 2 ^ n := by exact_mod_cast hdisj
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hi' := (le_div_iff₀ h2n).mp hi
  have hk' : (#{z | F z = k} : ℝ) / 2 ^ n ≤ 1 / 100 := by
    rw [div_le_iff₀ h2n]; linarith
  have : 99 / 100 ≤ (#{z | F z = i} : ℝ) / 2 ^ n := hi
  linarith

/-- **The estimator picks a dominant label with probability at least `0.99`**: with
`N ≥ 10^5 γ^{-4}` fresh samples per child (`0 < γ ≤ 1`), any rule returning a label of largest
average returns a label `i` of probability at least `0.99` on at least `99%` of the coins; the
failure probability is at most `3·256/10^5`. -/
theorem estimator_picks (hlam : Function.Injective lam) {i : Fin 3}
    (hi : 99 / 100 ≤ (#{z | F z = i} : ℝ) / 2 ^ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {N : ℕ}
    (hN : 10 ^ 5 * γ⁻¹ ^ 4 ≤ N)
    (sel : (Fin 3 → Fin N → Trip n) → Fin 3)
    (hsel : ∀ ω k, estimate F lam ω k ≤ estimate F lam ω (sel ω)) :
    99 / 100 ≤ (#{ω | sel ω = i} : ℝ) / Fintype.card (Fin 3 → Fin N → Trip n) := by
  classical
  set T : ℝ := ((Fintype.card (Fin N → Trip n) : ℕ) : ℝ)
  have hT : 0 < T := by simp only [T]; exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Fin 3 → Fin N → Trip n) : ℝ) = T ^ 3 := by
    simp only [T]; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hTN : T = (Fintype.card (Trip n) : ℝ) ^ N := by
    simp only [T]; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  let bad : Fin 3 → (Fin N → Trip n) → Prop := fun k x =>
    γ ^ 2 / 16 ≤ |(∑ j, sampleVal F lam k (x j)) / N - avg (sampleVal F lam k)|
  have hbad : ∀ k, (#{x | bad k x} : ℝ) ≤ 256 / 10 ^ 5 * T := by
    intro k
    have := sample_child (sampleVal F lam k) (abs_sampleVal_le F lam k) hγ hN
    rw [← hTN, div_le_iff₀ hT] at this
    exact this
  set B := univ.filter fun ω : Fin 3 → Fin N → Trip n => ∃ k, bad k (ω k)
  have hB : (#B : ℝ) ≤ 3 * (256 / 10 ^ 5 * T) * T ^ 2 := by
    have hsub : B ⊆ univ.biUnion fun k : Fin 3 => univ.filter fun ω : Fin 3 → Fin N → Trip n =>
        bad k (ω k) := by
      intro ω hω
      simp only [B, mem_filter, mem_univ, true_and] at hω
      obtain ⟨k, hk⟩ := hω
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨k, hk⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : (#B : ℝ) ≤ ∑ k : Fin 3, (#{ω : Fin 3 → Fin N → Trip n | bad k (ω k)} : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    calc ∑ k : Fin 3, (#{ω : Fin 3 → Fin N → Trip n | bad k (ω k)} : ℝ)
        = ∑ k : Fin 3, (#{x | bad k x} : ℝ) * T ^ 2 := by
          apply sum_congr rfl; intro k _
          rw [card_coord_filter k (bad k)]
      _ ≤ ∑ _k : Fin 3, (256 / 10 ^ 5 * T) * T ^ 2 := by
          apply sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_right (hbad k) (by positivity)
      _ = 3 * (256 / 10 ^ 5 * T) * T ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hgood : univ \ B ⊆ univ.filter fun ω => sel ω = i := by
    intro ω hω
    simp only [B, mem_sdiff, mem_univ, mem_filter, true_and, not_exists] at hω ⊢
    apply first_picks F lam hlam hi (pow_le_one₀ hγ.le hγ1) (estimate F lam ω) _ (hsel ω)
    intro k
    have := hω k
    simp only [bad, not_le] at this
    rw [← avg_sampleVal]
    exact this.le
  have h3 : (#(univ \ B) : ℝ) ≤ #{ω | sel ω = i} := by exact_mod_cast card_le_card hgood
  have h4 : (#(univ \ B) : ℝ) + #B = T ^ 3 := by
    rw [← hcard, ← card_univ]; exact_mod_cast card_sdiff_add_card_eq_card (subset_univ B)
  rw [hcard, le_div_iff₀ (by positivity)]
  nlinarith

end estimator

/-- **The plurality loses on few words** (Section `walsh`): let `A` be a randomized procedure
and `L_j` a list of maps from `R`-bit words to its coins such that, against every source of
maximum point mass `2^{-H}`, the probability of `A = i` under `L_J X` (`J` uniform) is within
`ε < 0.49` of its probability under uniform coins. If that probability is at least `0.99`, then
the plurality of `A(L_j w)` over `j` (any rule returning a label of maximal count, e.g. ties by
order) differs from `i` on fewer than `2^H` words `w`. -/
theorem plurality_loses_few {R H : ℕ} {I U : Type*} [Fintype I] [Nonempty I] [Fintype U]
    (L : I → (Fin R → F2) → U) (A : U → Fin 3) (i : Fin 3) {ε : ℝ} (hε : ε < 49 / 100)
    (hA : 99 / 100 ≤ avg fun u => if A u = i then (1 : ℝ) else 0)
    (hext : ∀ μ : (Fin R → F2) → ℝ, (∀ w, 0 ≤ μ w) → ∑ w, μ w = 1 → (∀ w, μ w * 2 ^ H ≤ 1) →
      |∑ w, μ w * avg (fun j => if A (L j w) = i then (1 : ℝ) else 0) -
        avg (fun u => if A u = i then (1 : ℝ) else 0)| ≤ ε)
    (sel : (Fin R → F2) → Fin 3)
    (hsel : ∀ w k, #{j : I | A (L j w) = k} ≤ #{j : I | A (L j w) = sel w}) :
    #{w : Fin R → F2 | sel w ≠ i} < 2 ^ H := by
  classical
  by_contra hcon
  push Not at hcon
  set G := univ.filter fun w : Fin R → F2 => sel w ≠ i
  have hG : (0 : ℝ) < #G := by
    have : 0 < #G := lt_of_lt_of_le (by positivity) hcon
    exact_mod_cast this
  let μ : (Fin R → F2) → ℝ := fun w => if w ∈ G then 1 / #G else 0
  have hμ0 : ∀ w, 0 ≤ μ w := by intro w; simp only [μ]; split_ifs <;> positivity
  have hμ1 : ∑ w, μ w = 1 := by
    simp only [μ, ← sum_filter]; simp only [filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul]; field_simp
  have hμH : ∀ w, μ w * 2 ^ H ≤ 1 := by
    intro w; simp only [μ]; split_ifs
    · rw [div_mul_eq_mul_div, one_mul, div_le_one hG]; exact_mod_cast hcon
    · simp
  have h := hext μ hμ0 hμ1 hμH
  -- off the plurality, the share of `i` is at most one half
  have hshare : ∑ w, μ w * avg (fun j => if A (L j w) = i then (1 : ℝ) else 0) ≤ 1 / 2 := by
    have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    calc ∑ w, μ w * avg (fun j => if A (L j w) = i then (1 : ℝ) else 0)
        ≤ ∑ w, μ w * (1 / 2) := by
          apply sum_le_sum; intro w _
          by_cases hw : w ∈ G
          · apply mul_le_mul_of_nonneg_left _ (hμ0 w)
            have hne : sel w ≠ i := by simpa [G] using hw
            have := share_le_half (fun k => #{j : I | A (L j w) = k}) (hsel w) hne
            have htot : ∑ k : Fin 3, #{j : I | A (L j w) = k} = Fintype.card I := by
              rw [← card_univ]
              exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
            rw [htot] at this
            unfold avg
            rw [sum_boole, div_le_iff₀ hI]
            have : (2 : ℝ) * #{j : I | A (L j w) = i} ≤ Fintype.card I := by exact_mod_cast this
            linarith
          · simp [μ, hw]
      _ = 1 / 2 := by rw [← sum_mul, hμ1, one_mul]
  rw [abs_le] at h
  linarith [h.1]

/-- **Plurality over the suffix extractor** (Section `walsh`, with the suffix construction of
Section `ext` alone): for a code `cb` with pairwise correlations at most `ρ`, a design `S` with
intersections at most `j` and `1/32 + 2m(2^{2^j})^m/(ζ² 2^H) < 0.49` where `ζ = 1/(16m)`, a
label `i` of probability at least `0.99` under `A` loses the plurality of `A(ext(w,y))` over all
seeds `y` on fewer than `2^H` words. -/
theorem plurality_suffix {R l D m j H : ℕ} (cb : (Fin R → F2) → (Fin l → F2) → F2)
    (S : Fin m → Fin l → Fin D) (hS : ∀ r, Function.Injective (S r))
    (hSj : ∀ i r : Fin m, i ≠ r → #(shared S i r) ≤ j) (ρ : ℝ)
    (hcorr : ∀ x x' : Fin R → F2, x ≠ x' →
      |∑ u, sgn (cb x u) * sgn (cb x' u)| ≤ ρ * Fintype.card (Fin l → F2))
    (hρ : 2 * ρ ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m)
    (hsmall : 1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H) <
      49 / 100)
    (A : (Fin m → F2) → Fin 3) (i : Fin 3)
    (hA : 99 / 100 ≤ avg fun u => if A u = i then (1 : ℝ) else 0)
    (sel : (Fin R → F2) → Fin 3)
    (hsel : ∀ w k, #{y : Fin D → F2 | A (ext cb S w y) = k} ≤
      #{y : Fin D → F2 | A (ext cb S w y) = sel w}) :
    #{w : Fin R → F2 | sel w ≠ i} < 2 ^ H := by
  classical
  refine plurality_loses_few (fun y w => ext cb S w y) A i hsmall hA ?_ sel hsel
  intro μ h0 h1 hH
  have hf0 : ∀ u, (0 : ℝ) ≤ if A u = i then 1 else 0 := by intro u; split_ifs <;> norm_num
  have hf1 : ∀ u, (if A u = i then (1 : ℝ) else 0) ≤ 1 := by intro u; split_ifs <;> norm_num
  have h := ext_close cb S hS (fun u => if A u = i then (1 : ℝ) else 0) hf0 hf1 ρ hcorr hρ hm
    μ h0 h1 H hH
  refine h.trans ?_
  have hfam : (#(fam S fun u => if A u = i then (1 : ℝ) else 0) : ℝ) ≤
      ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) := by exact_mod_cast card_fam_le S hSj _
  have hpos : (0 : ℝ) < (1 / (16 * m)) ^ 2 * 2 ^ H := by positivity
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfam (by norm_num : (0:ℝ) ≤ 2))
    hpos.le
  linarith

end Quant.Limits
