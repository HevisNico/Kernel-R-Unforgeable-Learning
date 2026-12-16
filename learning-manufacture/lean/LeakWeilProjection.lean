module

public import LeakWeilIndex

/-! Projections `D = A((x')⁷)` of the cubic power. Every nonzero output
character of `D` is the trace phase for a nonzero multiplier. The power map is
a permutation exactly when `3 ∤ n'`, and then `D` is uniform. Fourier inversion
with the read vector retained reduces both total variation distances of the
paper to the signed densities of the nonzero characters. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical ProbeBounds.Sampling

open Exposure

/-! ### When is `y ↦ y⁷` a permutation? -/

theorem prime_seven : Nat.Prime 7 := Nat.prime_seven

theorem seven_dvd_iff (m : ℕ) : 7 ∣ 2^m - 1 ↔ 3 ∣ m := by
  have h8 : 2^m % 7 = 2^(m%3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod m 3,pow_add,pow_mul]
    rw [Nat.mul_mod,Nat.pow_mod]
    norm_num
  have hpos : 1 ≤ 2^m := Nat.one_le_two_pow
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : m % 3 <;> norm_num at h8 <;> omega

section Power
variable {K : Type} [Field K] [Fintype K]

theorem seven_injective {m : ℕ} (hK : Fintype.card K = 2^m) (h3 : ¬ 3 ∣ m) :
    Function.Injective (fun y : K => y^7) := by
  intro x y hxy
  simp only at hxy
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by norm_num)] at hxy
    exact pow_eq_zero_iff (by norm_num) |>.mp hxy
  have hx : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by norm_num)] at hxy
    exact hy (pow_eq_zero_iff (by norm_num) |>.mp hxy.symm)
  have h7 : (x/y)^7 = 1 := by rw [div_pow,hxy,div_self (pow_ne_zero _ hy)]
  have hq : (x/y)^(Fintype.card K - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hx hy)
  have hc : Nat.Coprime 7 (Fintype.card K - 1) := by
    rw [hK]
    exact (Nat.Prime.coprime_iff_not_dvd prime_seven).mpr (fun h => h3 ((seven_dvd_iff m).mp h))
  have h1 := pow_gcd_eq_one.mpr ⟨h7,hq⟩
  rw [hc,pow_one,div_eq_one_iff_eq hy] at h1
  exact h1

/-- `y ↦ y⁷` permutes a field with `2^m` elements iff `3 ∤ m`
(equivalently `gcd(7, 2^m - 1) = 1`). -/
theorem seven_bijective_iff {m : ℕ} (hK : Fintype.card K = 2^m) :
    Function.Bijective (fun y : K => y^7) ↔ ¬ 3 ∣ m := by
  constructor
  · intro hb h3
    have : Fact (Nat.Prime 7) := ⟨prime_seven⟩
    have hd : 7 ∣ Fintype.card Kˣ := by
      rw [Fintype.card_units,hK]
      exact (seven_dvd_iff m).mpr h3
    obtain ⟨ζ,hζ⟩ := exists_prime_orderOf_dvd_card 7 hd
    have he : ((ζ:K))^7 = (1:K)^7 := by
      rw [one_pow,← Units.val_pow_eq_pow_val,← hζ,pow_orderOf_eq_one,Units.val_one]
    have h1 : ζ = 1 := Units.ext (hb.1 he)
    rw [h1,orderOf_one] at hζ
    norm_num at hζ
  intro h3
  exact Finite.injective_iff_bijective.mp (seven_injective hK h3)

end Power

/-! ### Output characters of the projection -/

section Projection
variable {V K Y : Type} [AddCommGroup V] [Module F V] [Fintype V]
  [Field K] [Fintype K] [Algebra F K] [AddCommGroup Y] [Module F Y] [Fintype Y]

/-- The projection `D = A((x')⁷)`. -/
def cubeProjection (π : V →ₗ[F] K) (A : K →ₗ[F] Y) (x : V) : Y := A ((π x)^7)

omit [Fintype V] [Fintype Y] in
/-- Nondegeneracy of the trace pairing: every nonzero output character of `D`
is the phase `g` for a nonzero multiplier `λ`. -/
theorem projection_character (π : V →ₗ[F] K) {A : K →ₗ[F] Y} (hA : Function.Surjective A)
    {χ : Mask Y} (hχ : χ ≠ 0) :
    ∃ l : K, l ≠ 0 ∧ ∀ x, sign (χ (cubeProjection π A x)) = indexPhase π l x := by
  have hψ : χ.comp A ≠ 0 := by
    intro h
    apply hχ
    ext y
    obtain ⟨z,rfl⟩ := hA y
    exact DFunLike.congr_fun h z
  obtain ⟨l,hl,ht⟩ := Arithmetic.BinarySum.mask_trace hψ
  exact ⟨l,hl,fun x => by rw [cubeProjection,indexPhase,phase7,← ht]; rfl⟩

omit [Fintype K] [Fintype V] [Fintype Y] in
/-- The zero character is the constant one. -/
theorem projection_zero (π : V →ₗ[F] K) (A : K →ₗ[F] Y) (x : V) :
    sign ((0 : Mask Y) (cubeProjection π A x)) = 1 := by
  simp [sign_zero]

/-- If `3 ∤ n'`, the projection `D` is uniform. -/
theorem projection_uniform {π : V →ₗ[F] K} (hπ : Function.Surjective π) {A : K →ₗ[F] Y}
    (hA : Function.Surjective A) {m : ℕ} (hK : Fintype.card K = 2^m) (h3 : ¬ 3 ∣ m) (a : Y) :
    𝔼 x, (if cubeProjection π A x = a then (1:ℝ) else 0) = 1 / Fintype.card Y := by
  have hb := (seven_bijective_iff hK).mpr h3
  refine (expect_surjective hπ (fun y => if A (y^7) = a then (1:ℝ) else 0)).trans ?_
  refine (Fintype.expect_bijective (fun y : K => y^7) hb (fun y => if A (y^7) = a then (1:ℝ) else 0)
    (fun y => if A y = a then (1:ℝ) else 0) (fun _ => rfl)).trans ?_
  refine (expect_surjective hA (fun y => if y = a then (1:ℝ) else 0)).trans ?_
  rw [Fintype.expect_eq_sum_div_card,sum_ite_eq']
  simp

end Projection

/-! ### Fourier inversion with the read vector retained -/

section Inversion
variable {Ω Z Y : Type} [Fintype Ω] [Fintype Z]
  [AddCommGroup Y] [Module F Y] [Fintype Y]

/-- `Pr[D = a, Z = z]` for the uniform law on the sample space. -/
def jointLaw (D : Ω → Y) (R : Ω → Z) (a : Y) (z : Z) : ℝ :=
  𝔼 ω, if D ω = a ∧ R ω = z then (1:ℝ) else 0

/-- `Pr[Z = z]`. -/
def readLaw (R : Ω → Z) (z : Z) : ℝ := 𝔼 ω, if R ω = z then (1:ℝ) else 0

/-- `Pr[D = a]`. -/
def outLaw (D : Ω → Y) (a : Y) : ℝ := 𝔼 ω, if D ω = a then (1:ℝ) else 0

/-- `E[(-1)^{χ(D)} 1_{Z=z}]`, the signed measure of a character on the reads. -/
def corr (D : Ω → Y) (R : Ω → Z) (χ : Mask Y) (z : Z) : ℝ :=
  𝔼 ω, sign (χ (D ω)) * if R ω = z then (1:ℝ) else 0

/-- `TV((D,Z),(U,Z))` with `U` uniform on the output space and independent of `Z`. -/
def tvJoint (D : Ω → Y) (R : Ω → Z) : ℝ :=
  (1/2) * ∑ a, ∑ z, |jointLaw D R a z - readLaw R z / Fintype.card Y|

/-- `TV(L(Z | D = a), L(Z))`. -/
def tvFiber (D : Ω → Y) (R : Ω → Z) (a : Y) : ℝ :=
  (1/2) * ∑ z, |jointLaw D R a z / outLaw D a - readLaw R z|

theorem sign_sub_bits (x y : F) : sign (x - y) = sign x * sign y := by
  rw [sub_eq_add_neg,sign_add,show -y = y from (cases_bit y).elim (fun h => by rw [h]; rfl)
    (fun h => by rw [h]; rfl)]

omit [Fintype Ω] [Fintype Z] in
theorem indicator_fourier (b a : Y) :
    (if b = a then (1:ℝ) else 0) =
      (1 / Fintype.card Y) * ∑ χ : Mask Y, sign (χ b) * sign (χ a) := by
  have h := orthogonal (b - a)
  rw [Fintype.expect_eq_sum_div_card,mask_count] at h
  simp only [map_sub,sign_sub_bits,sub_eq_zero] at h
  rw [← h]
  ring

omit [Fintype Z] in
/-- Fourier inversion: `Pr[D=a, Z=z] - 2^{-j} Pr[Z=z] = 2^{-j} ∑_{χ≠0} (-1)^{χ(a)} E[(-1)^{χ(D)} 1_{Z=z}]`. -/
theorem inversion (D : Ω → Y) (R : Ω → Z) (a : Y) (z : Z) :
    jointLaw D R a z - readLaw R z / Fintype.card Y =
      (1 / Fintype.card Y) * ∑ χ ∈ univ.erase 0, sign (χ a) * corr D R χ z := by
  have hj : jointLaw D R a z =
      (1 / Fintype.card Y) * ∑ χ : Mask Y, sign (χ a) * corr D R χ z := by
    have hp (ω : Ω) : (if D ω = a ∧ R ω = z then (1:ℝ) else 0) =
        (1 / Fintype.card Y) * ∑ χ : Mask Y, sign (χ a) *
          (sign (χ (D ω)) * if R ω = z then (1:ℝ) else 0) := by
      have e1 : (if D ω = a ∧ R ω = z then (1:ℝ) else 0) =
          (if D ω = a then (1:ℝ) else 0) * (if R ω = z then (1:ℝ) else 0) := by
        by_cases h1 : D ω = a <;> by_cases h2 : R ω = z <;> simp [h1,h2]
      rw [e1,indicator_fourier (D ω) a,mul_assoc,sum_mul]
      congr 1
      exact sum_congr rfl fun χ _ => by ring
    simp only [jointLaw,hp,corr]
    rw [← mul_expect]
    congr 1
    rw [expect_sum_comm]
    exact sum_congr rfl fun χ _ => by rw [mul_expect]
  have h0 : corr D R 0 z = readLaw R z := by simp [corr,readLaw,Exposure.sign_zero]
  rw [hj,← add_sum_erase _ _ (mem_univ (0 : Mask Y)),LinearMap.zero_apply,Exposure.sign_zero,one_mul,h0]
  ring

theorem parseval (S : Finset (Mask Y)) (f : Mask Y → ℝ) :
    ∑ a : Y, (∑ χ ∈ S, sign (χ a) * f χ)^2 = Fintype.card Y * ∑ χ ∈ S, f χ ^ 2 := by
  have hs (ψ : Mask Y) : ∑ a : Y, sign (ψ a) = if ψ = 0 then (Fintype.card Y : ℝ) else 0 := by
    by_cases h : ψ = 0
    · simp [h,sign_zero]
    have := cancel_mask h
    rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at this
    rw [ite_eq_right h]
    exact this.resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  have hadd (χ ψ : Mask Y) : χ + ψ = 0 ↔ ψ = χ := by
    constructor
    · intro h
      ext y
      have := DFunLike.congr_fun h y
      simp only [LinearMap.add_apply,LinearMap.zero_apply] at this
      rcases cases_bit (χ y) with h1 | h1 <;> rcases cases_bit (ψ y) with h2 | h2 <;>
        simp_all
    · rintro rfl
      ext y
      simp [double_zero]
  calc
    _ = ∑ a : Y, ∑ χ ∈ S, ∑ ψ ∈ S, f χ * f ψ * sign ((χ + ψ) a) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sq,sum_mul_sum]
      exact sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => by
        rw [LinearMap.add_apply,sign_add]; ring
    _ = ∑ χ ∈ S, ∑ ψ ∈ S, f χ * f ψ * ∑ a : Y, sign ((χ + ψ) a) := by
      rw [sum_comm]
      refine sum_congr rfl fun χ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun ψ _ => by rw [mul_sum]
    _ = ∑ χ ∈ S, f χ * f χ * Fintype.card Y := by
      refine sum_congr rfl fun χ hχ => ?_
      simp only [hs,hadd,mul_ite,mul_zero]
      rw [sum_ite_eq' S χ,ite_eq_left hχ]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun χ _ => by ring

omit [AddCommGroup Y] [Module F Y] [Fintype Y] in
theorem sum_abs_le_sqrt {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, |g i| ≤ Real.sqrt (s.card * ∑ i ∈ s, g i ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |g i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  exact h

omit [AddCommGroup Y] [Module F Y] [Fintype Y] in
/-- Weighted Cauchy–Schwarz for a probability vector. -/
theorem weighted_sqrt {ι : Type} (s : Finset ι) (ρ φ : ι → ℝ) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hφ : ∀ i ∈ s, 0 ≤ φ i) (h1 : ∑ i ∈ s, ρ i = 1) :
    ∑ i ∈ s, ρ i * Real.sqrt (φ i) ≤ Real.sqrt (∑ i ∈ s, ρ i * φ i) := by
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ρ i))
    (fun i => Real.sqrt (ρ i) * Real.sqrt (φ i))
  have e1 : ∑ i ∈ s, Real.sqrt (ρ i) * (Real.sqrt (ρ i) * Real.sqrt (φ i)) =
      ∑ i ∈ s, ρ i * Real.sqrt (φ i) :=
    sum_congr rfl fun i hi => by rw [← mul_assoc,Real.mul_self_sqrt (hρ i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (ρ i) ^ 2 = 1 := by
    rw [← h1]; exact sum_congr rfl fun i hi => Real.sq_sqrt (hρ i hi)
  have e3 : ∑ i ∈ s, (Real.sqrt (ρ i) * Real.sqrt (φ i))^2 = ∑ i ∈ s, ρ i * φ i :=
    sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hρ i hi),Real.sq_sqrt (hφ i hi)]
  rw [e1,e2,e3,one_mul] at h
  exact h

/-- **Total variation with the reads retained (the paper's (multi)).** If for every
nonzero character the signed density relative to a reference law `ρ` splits as
`F + R`, then `TV((D,Z),(U,Z)) ≤ ½ (∑_χ ‖F_χ‖²_{2,ρ})^{1/2} + ½ ∑_χ ‖R_χ‖_{1,ρ}`. -/
theorem tv_joint_le (D : Ω → Y) (R : Ω → Z) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hρ1 : ∑ z, ρ z = 1) (Fc Rc : Mask Y → Z → ℝ)
    (hdec : ∀ χ ∈ univ.erase (0 : Mask Y), ∀ z, corr D R χ z = ρ z * (Fc χ z + Rc χ z)) :
    tvJoint D R ≤ (1/2) * Real.sqrt (∑ χ ∈ univ.erase 0, ∑ z, ρ z * Fc χ z ^ 2) +
      (1/2) * ∑ χ ∈ univ.erase 0, ∑ z, ρ z * |Rc χ z| := by
  set S := univ.erase (0 : Mask Y)
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hpt (a : Y) (z : Z) : |jointLaw D R a z - readLaw R z / Fintype.card Y| ≤
      ρ z / Fintype.card Y * |∑ χ ∈ S, sign (χ a) * Fc χ z| +
        ρ z / Fintype.card Y * ∑ χ ∈ S, |Rc χ z| := by
    rw [inversion]
    have he : (1 / Fintype.card Y : ℝ) * ∑ χ ∈ S, sign (χ a) * corr D R χ z =
        ρ z / Fintype.card Y * (∑ χ ∈ S, sign (χ a) * Fc χ z) +
          ρ z / Fintype.card Y * (∑ χ ∈ S, sign (χ a) * Rc χ z) := by
      rw [← mul_add,← sum_add_distrib,mul_sum,mul_sum]
      exact sum_congr rfl fun χ hχ => by rw [hdec χ hχ z]; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (div_nonneg (hρ z) hY.le)]
    · rw [abs_mul,abs_of_nonneg (div_nonneg (hρ z) hY.le)]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq ?_)
        (div_nonneg (hρ z) hY.le)
      exact sum_congr rfl fun χ _ => by rw [abs_mul,abs_sign,one_mul]
  have hF (z : Z) : ∑ a : Y, |∑ χ ∈ S, sign (χ a) * Fc χ z| ≤
      Fintype.card Y * Real.sqrt (∑ χ ∈ S, Fc χ z ^ 2) := by
    refine (sum_abs_le_sqrt univ _).trans_eq ?_
    rw [parseval,card_univ,← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_mul_self hY.le]
  have hφ : ∑ z, ρ z * Real.sqrt (∑ χ ∈ S, Fc χ z ^ 2) ≤
      Real.sqrt (∑ χ ∈ S, ∑ z, ρ z * Fc χ z ^ 2) := by
    refine (weighted_sqrt univ ρ _ (fun z _ => hρ z) (fun z _ => by positivity) hρ1).trans_eq ?_
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by rw [mul_sum]
  unfold tvJoint
  rw [sum_comm]
  calc
    (1/2) * ∑ z, ∑ a, |jointLaw D R a z - readLaw R z / Fintype.card Y|
      ≤ (1/2) * ∑ z, ∑ a : Y, (ρ z / Fintype.card Y * |∑ χ ∈ S, sign (χ a) * Fc χ z| +
          ρ z / Fintype.card Y * ∑ χ ∈ S, |Rc χ z|) := by
        gcongr with z _ a _
        exact hpt a z
    _ = (1/2) * ∑ z, (ρ z / Fintype.card Y * ∑ a : Y, |∑ χ ∈ S, sign (χ a) * Fc χ z| +
          ρ z * ∑ χ ∈ S, |Rc χ z|) := by
        congr 1
        refine sum_congr rfl fun z _ => ?_
        rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
        field_simp
    _ ≤ (1/2) * ∑ z, (ρ z * Real.sqrt (∑ χ ∈ S, Fc χ z ^ 2) + ρ z * ∑ χ ∈ S, |Rc χ z|) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => add_le_add ?_ le_rfl)
          (by norm_num)
        calc
          ρ z / Fintype.card Y * ∑ a : Y, |∑ χ ∈ S, sign (χ a) * Fc χ z|
            ≤ ρ z / Fintype.card Y * (Fintype.card Y * Real.sqrt (∑ χ ∈ S, Fc χ z ^ 2)) :=
              mul_le_mul_of_nonneg_left (hF z) (div_nonneg (hρ z) hY.le)
          _ = _ := by field_simp
    _ = (1/2) * ∑ z, ρ z * Real.sqrt (∑ χ ∈ S, Fc χ z ^ 2) +
          (1/2) * ∑ χ ∈ S, ∑ z, ρ z * |Rc χ z| := by
        rw [sum_add_distrib,mul_add]
        congr 2
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [mul_sum]
    _ ≤ _ := by gcongr

/-- **Prescribed values (the paper's (fiber)).** If `D` is uniform, then
`TV(L(Z | D=a), L(Z)) ≤ ½ ∑_χ (‖F_χ‖_{2,ρ} + ‖R_χ‖_{1,ρ})`. -/
theorem tv_fiber_le (D : Ω → Y) (R : Ω → Z) (a : Y)
    (hD : outLaw D a = 1 / Fintype.card Y) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hρ1 : ∑ z, ρ z = 1) (Fc Rc : Mask Y → Z → ℝ)
    (hdec : ∀ χ ∈ univ.erase (0 : Mask Y), ∀ z, corr D R χ z = ρ z * (Fc χ z + Rc χ z)) :
    tvFiber D R a ≤ (1/2) * ∑ χ ∈ univ.erase 0,
      (Real.sqrt (∑ z, ρ z * Fc χ z ^ 2) + ∑ z, ρ z * |Rc χ z|) := by
  set S := univ.erase (0 : Mask Y)
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hpt (z : Z) : |jointLaw D R a z / outLaw D a - readLaw R z| ≤
      ∑ χ ∈ S, (ρ z * |Fc χ z| + ρ z * |Rc χ z|) := by
    have he : jointLaw D R a z / outLaw D a - readLaw R z =
        ∑ χ ∈ S, sign (χ a) * corr D R χ z := by
      have hi := inversion D R a z
      rw [hD,div_div_eq_mul_div,div_one]
      field_simp at hi ⊢
      linarith
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ hχ => ?_)
    rw [abs_mul,abs_sign,one_mul,hdec χ hχ z,abs_mul,abs_of_nonneg (hρ z),← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hρ z)
  have hF (χ : Mask Y) : ∑ z, ρ z * |Fc χ z| ≤ Real.sqrt (∑ z, ρ z * Fc χ z ^ 2) := by
    have h := weighted_sqrt univ ρ (fun z => Fc χ z ^ 2) (fun z _ => hρ z)
      (fun z _ => by positivity) hρ1
    simpa only [Real.sqrt_sq_eq_abs] using h
  unfold tvFiber
  calc
    (1/2) * ∑ z, |jointLaw D R a z / outLaw D a - readLaw R z|
      ≤ (1/2) * ∑ z, ∑ χ ∈ S, (ρ z * |Fc χ z| + ρ z * |Rc χ z|) := by
        gcongr with z _
        exact hpt z
    _ = (1/2) * ∑ χ ∈ S, (∑ z, ρ z * |Fc χ z| + ∑ z, ρ z * |Rc χ z|) := by
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun χ _ => sum_add_distrib
    _ ≤ _ := by
        gcongr with χ _
        exact hF χ

/-- Uniform per-character bounds: `TV((D,Z),(U,Z)) ≤ ½ √(2^j - 1) ε + ½ (2^j - 1) δ`. -/
theorem tv_joint_uniform (D : Ω → Y) (R : Ω → Z) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hρ1 : ∑ z, ρ z = 1) {ε δ : ℝ}
    (hdec : ∀ χ : Mask Y, χ ≠ 0 → ∃ Fc Rc : Z → ℝ,
      (∀ z, corr D R χ z = ρ z * (Fc z + Rc z)) ∧
      ∑ z, ρ z * Fc z ^ 2 ≤ ε^2 ∧ ∑ z, ρ z * |Rc z| ≤ δ) :
    tvJoint D R ≤ (1/2) * Real.sqrt (Fintype.card Y - 1) * |ε| +
      (1/2) * (Fintype.card Y - 1) * δ := by
  choose! Fc Rc hd hF hR using hdec
  have hS : ((univ.erase (0 : Mask Y)).card : ℝ) = Fintype.card Y - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,mask_count,
      Nat.cast_sub (Fintype.card_pos (α := Y))]
    simp
  have h := tv_joint_le D R ρ hρ hρ1 Fc Rc (fun χ hχ => hd χ (ne_of_mem_erase hχ))
  refine h.trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (by rw [← hS]; positivity)]
    apply Real.sqrt_le_sqrt
    rw [← hS,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun χ hχ => hF χ (ne_of_mem_erase hχ)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← hS,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun χ hχ => hR χ (ne_of_mem_erase hχ)

/-- Uniform per-character bounds for a uniform `D`: `TV(L(Z|D=a), L(Z)) ≤ ½ (2^j - 1)(|ε| + δ)`. -/
theorem tv_fiber_uniform (D : Ω → Y) (R : Ω → Z) (a : Y)
    (hD : outLaw D a = 1 / Fintype.card Y) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z)
    (hρ1 : ∑ z, ρ z = 1) {ε δ : ℝ}
    (hdec : ∀ χ : Mask Y, χ ≠ 0 → ∃ Fc Rc : Z → ℝ,
      (∀ z, corr D R χ z = ρ z * (Fc z + Rc z)) ∧
      ∑ z, ρ z * Fc z ^ 2 ≤ ε^2 ∧ ∑ z, ρ z * |Rc z| ≤ δ) :
    tvFiber D R a ≤ (1/2) * (Fintype.card Y - 1) * (|ε| + δ) := by
  choose! Fc Rc hd hF hR using hdec
  have hS : ((univ.erase (0 : Mask Y)).card : ℝ) = Fintype.card Y - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,mask_count,
      Nat.cast_sub (Fintype.card_pos (α := Y))]
    simp
  have h := tv_fiber_le D R a hD ρ hρ hρ1 Fc Rc (fun χ hχ => hd χ (ne_of_mem_erase hχ))
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← hS,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun χ hχ => add_le_add ?_ (hR χ (ne_of_mem_erase hχ))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hF χ (ne_of_mem_erase hχ))

end Inversion

/-! ### The reduction to the trace phases -/

theorem expect_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    𝔼 p : A × B, f p.1 = 𝔼 a, f a := by
  have hB : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.card_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  rw [← mul_sum,mul_comm (Fintype.card A : ℝ),mul_div_mul_left _ _ hB.ne']

section Reduction
variable {Ω Z V K Y : Type} [Fintype Ω] [Fintype Z] [AddCommGroup V] [Module F V] [Fintype V]
  [Field K] [Fintype K] [Algebra F K] [AddCommGroup Y] [Module F Y] [Fintype Y]

omit [Fintype Z] [Fintype V] [Fintype Y] in
/-- The signed measure of every nonzero output character of `D = A((x')⁷)` on the reads
is that of a phase `g(x) = (-1)^{Tr(λ (x')⁷)}` with `λ ≠ 0`. -/
theorem corr_phase (π : V →ₗ[F] K) {A : K →ₗ[F] Y} (hA : Function.Surjective A)
    (X : Ω → V) (R : Ω → Z) {χ : Mask Y} (hχ : χ ≠ 0) :
    ∃ l : K, l ≠ 0 ∧ ∀ z, corr (fun ω => cubeProjection π A (X ω)) R χ z =
      𝔼 ω, indexPhase π l (X ω) * if R ω = z then (1:ℝ) else 0 := by
  obtain ⟨l,hl,he⟩ := projection_character π hA hχ
  exact ⟨l,hl,fun z => by simp only [corr,he]⟩

omit [Fintype V] in
/-- The paper's (multi) from estimates uniform in `λ`: if for every nonzero `λ` the signed
density of `g_λ` against `ρ` splits as `F + R` with `‖F‖_{2,ρ} ≤ ε` and `‖R‖_{1,ρ} ≤ δ`, then
`TV((D,Z),(U_j,Z)) ≤ ½ √(2^j-1) ε + ½ (2^j-1) δ`. -/
theorem tv_cube (π : V →ₗ[F] K) {A : K →ₗ[F] Y} (hA : Function.Surjective A)
    (X : Ω → V) (R : Ω → Z) (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z) (hρ1 : ∑ z, ρ z = 1) {ε δ : ℝ}
    (hdec : ∀ l : K, l ≠ 0 → ∃ Fc Rc : Z → ℝ,
      (∀ z, 𝔼 ω, indexPhase π l (X ω) * (if R ω = z then (1:ℝ) else 0) =
        ρ z * (Fc z + Rc z)) ∧
      ∑ z, ρ z * Fc z ^ 2 ≤ ε^2 ∧ ∑ z, ρ z * |Rc z| ≤ δ) :
    tvJoint (fun ω => cubeProjection π A (X ω)) R ≤
      (1/2) * Real.sqrt (Fintype.card Y - 1) * |ε| + (1/2) * (Fintype.card Y - 1) * δ := by
  refine tv_joint_uniform _ R ρ hρ hρ1 fun χ hχ => ?_
  obtain ⟨l,hl,he⟩ := corr_phase π hA X R hχ
  obtain ⟨Fc,Rc,hd,hF,hR⟩ := hdec l hl
  exact ⟨Fc,Rc,fun z => by rw [he,hd],hF,hR⟩

/-- The paper's (fiber) from estimates uniform in `λ`, when `3 ∤ n'`. -/
theorem tv_cube_fiber {π : V →ₗ[F] K} (hπ : Function.Surjective π) {A : K →ₗ[F] Y}
    (hA : Function.Surjective A) {m : ℕ} (hK : Fintype.card K = 2^m) (h3 : ¬ 3 ∣ m)
    (U : Type) [Fintype U] [Nonempty U] (R : V × U → Z) (a : Y)
    (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z) (hρ1 : ∑ z, ρ z = 1) {ε δ : ℝ}
    (hdec : ∀ l : K, l ≠ 0 → ∃ Fc Rc : Z → ℝ,
      (∀ z, 𝔼 ω, indexPhase π l (ω : V × U).1 * (if R ω = z then (1:ℝ) else 0) =
        ρ z * (Fc z + Rc z)) ∧
      ∑ z, ρ z * Fc z ^ 2 ≤ ε^2 ∧ ∑ z, ρ z * |Rc z| ≤ δ) :
    tvFiber (fun ω : V × U => cubeProjection π A ω.1) R a ≤
      (1/2) * (Fintype.card Y - 1) * (|ε| + δ) := by
  have hD : outLaw (fun ω : V × U => cubeProjection π A ω.1) a = 1 / Fintype.card Y := by
    have hu := projection_uniform hπ hA hK h3 a
    rw [outLaw,← hu]
    exact expect_fst (fun x => if cubeProjection π A x = a then (1:ℝ) else 0)
  refine tv_fiber_uniform _ R a hD ρ hρ hρ1 fun χ hχ => ?_
  obtain ⟨l,hl,he⟩ := corr_phase π hA Prod.fst R hχ
  obtain ⟨Fc,Rc,hd,hF,hR⟩ := hdec l hl
  exact ⟨Fc,Rc,fun z => by rw [he,hd],hF,hR⟩

end Reduction

end Leak.Weil
