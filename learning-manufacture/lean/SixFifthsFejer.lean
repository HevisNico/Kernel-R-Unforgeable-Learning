module

public import SixFifthsChar

/-! The Fejér reduction of the section "A common second-moment problem". For a
family of products `z_i` (one for each pattern of the varying digits) the mean
of the Fejér kernel at `(z_i - z₀)/N` is `1 + Σ_{0<|h|<H} c_h M_h` with
`|c_h| ≤ 1`. If every product misses the target, either the error term has
squared modulus at least `1/4`, or the mass at distance at least `K` from `z₀`
is at least `1/2`; the uniform mean of that tail is at most `N/(HK)`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset Real
open scoped BigOperators ComplexConjugate

/-- The Fejér kernel `Φ_H(θ) = H⁻¹ |Σ_{j<H} e(jθ)|²`. -/
def fejer (H : ℕ) (θ : ℝ) : ℝ := ‖∑ j ∈ range H, e (j * θ)‖^2 / H

theorem fejer_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejer H θ := by unfold fejer; positivity

theorem fejer_add_int (H : ℕ) (θ : ℝ) (m : ℤ) : fejer H (θ + m) = fejer H θ := by
  unfold fejer
  congr 3
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add,show (j:ℝ) * m = ((j * m : ℤ) : ℝ) by push_cast; ring,e_add_int]

/-- The weight of frequency `h`: the proportion of pairs `(j,k)` with `j - k = h`. -/
def fejW (H : ℕ) (h : ℤ) : ℝ :=
  ((range H ×ˢ range H).filter fun q => (q.1 : ℤ) - q.2 = h).card / H

theorem fejW_nonneg (H : ℕ) (h : ℤ) : 0 ≤ fejW H h := by unfold fejW; positivity

theorem fejW_le_one (H : ℕ) (h : ℤ) : fejW H h ≤ 1 := by
  unfold fejW
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  rw [div_le_one (by exact_mod_cast hH)]
  have : ((range H ×ˢ range H).filter fun q => (q.1 : ℤ) - q.2 = h).card ≤ (range H).card := by
    refine card_le_card_of_injOn (fun q => q.2) (fun q hq => (mem_product.mp (mem_filter.mp hq).1).2)
      ?_
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only at hab
    ext
    · omega
    · exact hab
  rw [card_range] at this
  exact_mod_cast this

theorem fejW_zero {H : ℕ} (hH : 0 < H) : fejW H 0 = 1 := by
  unfold fejW
  have : ((range H ×ˢ range H).filter fun q => (q.1 : ℤ) - q.2 = 0) =
      (range H).image fun k => (k,k) := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,_⟩,h⟩; exact ⟨a,ha,rfl,by omega⟩
    · rintro ⟨k,hk,rfl,rfl⟩; exact ⟨⟨hk,hk⟩,by omega⟩
  rw [this,card_image_of_injective _ fun a b h => (Prod.mk.inj h).1,card_range]
  field_simp

/-- The Fourier expansion `Φ_H(θ) = Σ_{|h|<H} w_h e(hθ)`, with `w_h = (1-|h|/H)`
written as a proportion of pairs. -/
theorem fejer_expand (H : ℕ) (θ : ℝ) :
    (fejer H θ : ℂ) = ∑ h ∈ Ioo (-(H:ℤ)) H, (fejW H h : ℂ) * e (h * θ) := by
  unfold fejer fejW
  have hS : ((‖∑ j ∈ range H, e (j * θ)‖^2 : ℝ) : ℂ) =
      ∑ q ∈ range H ×ˢ range H, e (((q.1 : ℤ) - q.2 : ℤ) * θ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul_sum,sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [conj_e,← e_add]
    congr 1; push_cast; ring
  rw [Complex.ofReal_div,hS,Complex.ofReal_natCast,
    ← sum_fiberwise_of_maps_to (t := Ioo (-(H:ℤ)) H) (g := fun q => (q.1 : ℤ) - q.2),sum_div]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2],sum_const,nsmul_eq_mul]
    push_cast
    ring
  · intro q hq
    have := mem_product.mp hq
    simp only [mem_range] at this
    exact mem_Ioo.mpr ⟨by omega,by omega⟩

/-- `e(jθ) = e(θ)^j`. -/
theorem e_nat_mul (j : ℕ) (θ : ℝ) : e (j * θ) = e θ ^ j := by
  induction j with
  | zero => simp [e_zero]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,e_add,ih,pow_succ]

theorem norm_e_sub_one (θ : ℝ) : ‖e θ - 1‖ = 2 * |sin (π * θ)| := by
  have h1 : e (θ + 1/2) = - e θ := by
    rw [e_add,show (1/2 : ℝ) = ((1:ℤ):ℝ)/2 by norm_num,e_odd_half odd_one]; ring
  have h2 := norm_one_add_e (θ + 1/2)
  rw [h1,← sub_eq_add_neg,norm_sub_rev] at h2
  rw [h2,mul_add,show π * (1/2) = π/2 by ring,cos_add_pi_div_two,abs_neg]

/-- `Φ_H(θ) ≤ 1/(4Hθ²)` for `0 < |θ| ≤ 1/2`. -/
theorem fejer_le {H : ℕ} (hH : 0 < H) {θ : ℝ} (h : |θ| ≤ 1/2) (h0 : θ ≠ 0) :
    fejer H θ ≤ 1 / (4 * H * θ^2) := by
  unfold fejer
  set S := ∑ j ∈ range H, e (j * θ)
  have hgeo : S * (e θ - 1) = e θ ^ H - 1 := by
    simp only [S,e_nat_mul]; exact geom_sum_mul _ _
  have hθ : 0 < |θ| := abs_pos.mpr h0
  have hsin : 4 * |θ| ≤ ‖e θ - 1‖ := by
    rw [norm_e_sub_one]; have := abs_sin_pi_ge h; linarith
  have hnum : ‖e θ ^ H - 1‖ ≤ 2 := by
    calc ‖e θ ^ H - 1‖ ≤ ‖e θ ^ H‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow,norm_e,one_pow,norm_one]; norm_num
  have hS : ‖S‖ * (4 * |θ|) ≤ 2 := by
    calc ‖S‖ * (4 * |θ|) ≤ ‖S‖ * ‖e θ - 1‖ := mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
      _ = ‖e θ ^ H - 1‖ := by rw [← norm_mul,hgeo]
      _ ≤ 2 := hnum
  have hS' : ‖S‖ ≤ 1 / (2 * |θ|) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hS2 : ‖S‖^2 ≤ (1 / (2 * |θ|))^2 := pow_le_pow_left₀ (norm_nonneg _) hS' 2
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  rw [div_le_div_iff₀ hH' (by positivity)]
  calc ‖S‖^2 * (4 * H * θ^2) ≤ (1 / (2 * |θ|))^2 * (4 * H * θ^2) :=
        mul_le_mul_of_nonneg_right hS2 (by positivity)
    _ = 1 * H := by
        rw [← sq_abs θ]; field_simp; ring

theorem ite_pos' {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem ite_neg' {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

/-! ### The mean of the kernel at a family of products -/

variable {N : ℕ} [NeZero N]

/-- The cyclic distance to zero in `ZMod N`. -/
def zdist (x : ZMod N) : ℕ := min x.val (N - x.val)

/-- `M_h`: the average of `e(h z_i / N)` over the patterns. -/
def Mfam {ι : Type*} (s : Finset ι) (z : ι → ZMod N) (h : ℤ) : ℂ :=
  𝔼 i ∈ s, e (h * (z i).val / N)

/-- The coefficient `c_h = w_h e(-h z₀/N)`. -/
def coef (H : ℕ) (z0 : ZMod N) (h : ℤ) : ℂ := (fejW H h : ℂ) * e (-(h * z0.val / N))

omit [NeZero N] in
theorem norm_coef_le (H : ℕ) (z0 : ZMod N) (h : ℤ) : ‖coef H z0 h‖ ≤ 1 := by
  unfold coef
  rw [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fejW_nonneg _ _)]
  exact fejW_le_one _ _

theorem val_sub_eq (x y : ZMod N) : ∃ k : ℤ, ((x - y).val : ℝ) = x.val - y.val + N * k := by
  have h : ((((x - y).val : ℤ) - (x.val - y.val) : ℤ) : ZMod N) = 0 := by
    push_cast; simp
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  refine ⟨k,?_⟩
  have := congrArg (fun t : ℤ => (t : ℝ)) hk
  push_cast at this
  linarith

theorem e_sub_phase (h : ℤ) (x y : ZMod N) :
    e (h * ((x - y).val / N)) = e (h * x.val / N) * e (-(h * y.val / N)) := by
  obtain ⟨k,hk⟩ := val_sub_eq x y
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [hk,← e_add]
  rw [show (h:ℝ) * ((x.val - y.val + N * k) / N) = h * x.val / N + -(h * y.val / N) + ((h * k : ℤ) : ℝ)
    by push_cast; field_simp; ring,e_add_int]

/-- The mean of `Φ_H((z_i - z₀)/N)` is `1 + Σ_{0<|h|<H} c_h M_h`. -/
theorem fejer_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {H : ℕ} (hH : 0 < H)
    (z : ι → ZMod N) (z0 : ZMod N) :
    ((𝔼 i ∈ s, fejer H ((z i - z0).val / N) : ℝ) : ℂ) =
      1 + ∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H z0 h * Mfam s z h := by
  rw [Complex.ofReal_expect]
  simp_rw [fejer_expand,e_sub_phase]
  rw [expect_sum_comm]
  have h0 : (0:ℤ) ∈ Ioo (-(H:ℤ)) H := mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [← add_sum_erase _ _ h0]
  congr 1
  · simp only [Int.cast_zero,zero_mul,zero_div,neg_zero,e_zero,mul_one,fejW_zero hH,
      Complex.ofReal_one]
    exact expect_const hs 1
  · refine sum_congr rfl fun h _ => ?_
    unfold coef Mfam
    rw [mul_expect]
    refine expect_congr rfl fun i _ => ?_
    ring

/-- On a miss, either the error term of the Fejér mean is large, or the kernel
mass at distance at least `K` is at least one half. -/
theorem fejer_dichotomy {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {H : ℕ} (hH : 0 < H)
    (z : ι → ZMod N) (z0 : ZMod N) (K : ℕ) (hmiss : ∀ i ∈ s, K ≤ zdist (z i - z0)) :
    1/4 ≤ ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H z0 h * Mfam s z h‖^2 ∨
      1/2 ≤ 𝔼 i ∈ s, fejer H ((z i - z0).val / N) *
        (if K ≤ zdist (z i - z0) then 1 else 0) := by
  set m := 𝔼 i ∈ s, fejer H ((z i - z0).val / N)
  have htail : 𝔼 i ∈ s, fejer H ((z i - z0).val / N) *
      (if K ≤ zdist (z i - z0) then 1 else 0) = m :=
    expect_congr rfl fun i hi => by rw [ite_pos' (hmiss i hi),mul_one]
  rw [htail]
  by_cases hm : 1/2 ≤ m
  · exact Or.inr hm
  left
  have hm0 : 0 ≤ m := expect_nonneg fun i _ => fejer_nonneg _ _
  have he : ∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H z0 h * Mfam s z h = ((m - 1 : ℝ) : ℂ) := by
    have := fejer_mean hs hH z z0
    push_cast
    rw [this]; ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  nlinarith

/-! ### The tail of the kernel -/

theorem sum_inv_sq_tail {K : ℕ} (hK : 0 < K) (M : ℕ) :
    ∑ k ∈ range M, (if K ≤ k then 1 / (k:ℝ)^2 else 0) ≤ 2 / K - 2 / ((max M K : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    by_cases hMK : K ≤ M
    · rw [ite_pos' hMK,max_eq_left (by omega : K ≤ M + 1)]
      rw [max_eq_left hMK] at ih
      have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have key : 1 / (M:ℝ)^2 ≤ 2 / M - 2 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
        nlinarith
      linarith
    · rw [ite_neg' hMK,add_zero,max_eq_right (by omega : M + 1 ≤ K)]
      rwa [max_eq_right (by omega : M ≤ K)] at ih

theorem sum_inv_sq_le {K : ℕ} (hK : 0 < K) (M : ℕ) :
    ∑ k ∈ range M, (if K ≤ k then 1 / (k:ℝ)^2 else 0) ≤ 2 / (K:ℝ) := by
  refine (sum_inv_sq_tail hK M).trans ?_
  have : (0:ℝ) ≤ 2 / ((max M K : ℕ) : ℝ) := by positivity
  linarith

/-- The uniform mean of the kernel at distance at least `K ≥ 1` from `z₀` is at
most `N/(HK)`; with `H = 2^{p-C}`, `K = W/2`, `W = 2^{n-p+2C}` this is
`2^{1-C}`. -/
theorem fejer_tail {H K : ℕ} (hH : 0 < H) (hK : 0 < K) (z0 : ZMod N) :
    𝔼 x ∈ (univ : Finset (ZMod N)), fejer H ((x - z0).val / N) *
      (if K ≤ zdist (x - z0) then 1 else 0) ≤ N / (H * K) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set A : ℕ → ℝ := fun k => if K ≤ k then 1 / (k:ℝ)^2 else 0 with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by simp only [hA]; split_ifs <;> positivity
  -- pointwise bound in terms of the value `v = x.val`
  have hpt : ∀ x : ZMod N, fejer H (x.val / N) * (if K ≤ zdist x then 1 else 0) ≤
      N^2 / (4 * H) * (A x.val + A (N - x.val)) := by
    intro x
    have hv := ZMod.val_lt x
    split_ifs with hd
    · rw [mul_one]
      have h1 : K ≤ x.val := (le_min_iff.mp hd).1
      have h2 : K ≤ N - x.val := (le_min_iff.mp hd).2
      have hA1 : A x.val = 1 / (x.val:ℝ)^2 := by simp only [hA]; rw [ite_pos' h1]
      have hA2 : A (N - x.val) = 1 / ((N - x.val : ℕ):ℝ)^2 := by simp only [hA]; rw [ite_pos' h2]
      have hvpos : (0:ℝ) < x.val := by exact_mod_cast (show 0 < x.val by omega)
      have hwpos : (0:ℝ) < ((N - x.val : ℕ):ℝ) := by exact_mod_cast (show 0 < N - x.val by omega)
      have hcast : ((N - x.val : ℕ):ℝ) = N - x.val := by push_cast [hv.le]; ring
      rcases le_total (2 * x.val) N with hle | hle
      · have hθ : |(x.val:ℝ) / N| ≤ 1/2 := by
          rw [abs_of_nonneg (by positivity),div_le_iff₀ hN]
          have : (2 * x.val : ℝ) ≤ N := by exact_mod_cast hle
          linarith
        have := fejer_le hH hθ (by positivity)
        calc fejer H (x.val / N) ≤ 1 / (4 * H * ((x.val:ℝ) / N)^2) := this
          _ = N^2 / (4 * H) * A x.val := by rw [hA1]; field_simp
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hA0 (N - x.val)]
      · have hvN : (x.val : ℝ) < N := by exact_mod_cast hv
        have hq1 : (1:ℝ)/2 ≤ x.val / N := by
          rw [div_le_div_iff₀ (by norm_num) hN]
          have : (N : ℝ) ≤ 2 * x.val := by exact_mod_cast hle
          linarith
        have hq2 : (x.val:ℝ) / N < 1 := by rw [div_lt_one hN]; exact hvN
        have hθ : |(x.val:ℝ) / N + ((-1 : ℤ) : ℝ)| ≤ 1/2 := by
          rw [abs_le]; push_cast; constructor <;> linarith
        have hne : (x.val:ℝ) / N + ((-1 : ℤ) : ℝ) ≠ 0 := by
          push_cast; intro h; linarith
        have := fejer_le hH hθ hne
        rw [fejer_add_int] at this
        calc fejer H (x.val / N) ≤ 1 / (4 * H * ((x.val:ℝ) / N + ((-1 : ℤ) : ℝ))^2) := this
          _ = N^2 / (4 * H) * A (N - x.val) := by
            have hw' : (N:ℝ) - x.val ≠ 0 := by rw [← hcast]; exact hwpos.ne'
            have h' : (x.val:ℝ) / N + ((-1:ℤ):ℝ) = -(((N:ℝ) - x.val) / N) := by
              push_cast; field_simp; ring
            rw [h',neg_sq,hA2,hcast]
            field_simp
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hA0 x.val]
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (add_nonneg (hA0 _) (hA0 _))
  -- reindex by `x ↦ x - z₀`
  have hre : ∑ x : ZMod N, fejer H ((x - z0).val / N) * (if K ≤ zdist (x - z0) then 1 else 0) =
      ∑ x : ZMod N, fejer H (x.val / N) * (if K ≤ zdist x then 1 else 0) :=
    Equiv.sum_comp (Equiv.subRight z0) (fun x => fejer H (x.val / N) *
      (if K ≤ zdist x then 1 else 0))
  -- sum over values
  have hval : ∑ x : ZMod N, (A x.val + A (N - x.val)) ≤ ∑ v ∈ range N, (A v + A (N - v)) := by
    rw [← sum_image (f := fun v => A v + A (N - v)) (fun a _ b _ h => ZMod.val_injective N h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => add_nonneg (hA0 _) (hA0 _)
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (ZMod.val_lt x)
  have hrefl : ∑ v ∈ range N, A (N - v) ≤ 2 / K := by
    have : ∑ v ∈ range N, A (N - v) = ∑ v ∈ range N, A (v + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun v hv => ?_
      congr 1; have := mem_range.mp hv; omega
    rw [this]
    have h2 := sum_inv_sq_le hK (N + 1)
    rw [sum_range_succ'] at h2
    have h3 : (∑ v ∈ range N, A (v + 1)) + A 0 ≤ 2 / K := h2
    linarith [hA0 0]
  have hsum := sum_inv_sq_le hK N
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,hre,div_le_div_iff₀ hN (by positivity)]
  calc (∑ x : ZMod N, fejer H (x.val / N) * (if K ≤ zdist x then 1 else 0)) * (H * K)
      ≤ (∑ x : ZMod N, N^2 / (4 * H) * (A x.val + A (N - x.val))) * (H * K) := by
        exact mul_le_mul_of_nonneg_right (sum_le_sum fun x _ => hpt x) (by positivity)
    _ ≤ (N^2 / (4 * H) * (2 / K + 2 / K)) * (H * K) := by
        rw [← mul_sum]
        gcongr
        refine hval.trans ?_
        rw [sum_add_distrib]
        exact add_le_add hsum hrefl
    _ = N * N := by field_simp; ring

/-! ### Reduction to the second moment (9) -/

/-- The miss probability splits into the discarded part of `𝒱`, the second
moment (9) on `𝒱 ∩ 𝒢` (with Markov factor four) and the kernel tail on `𝒱`
(with Markov factor two). -/
theorem fejer_reduction {Ω ι : Type*} (Ωs : Finset Ω) {s : Finset ι} (hs : s.Nonempty)
    {H : ℕ} (hH : 0 < H) (z : Ω → ι → ZMod N) (z0 : ZMod N) (K : ℕ)
    (V G : Ω → Prop) [DecidablePred V] [DecidablePred G] :
    ((Ωs.filter fun ω => V ω ∧ ∀ i ∈ s, K ≤ zdist (z ω i - z0)).card : ℝ) / Ωs.card ≤
      ((Ωs.filter fun ω => V ω ∧ ¬ G ω).card : ℝ) / Ωs.card +
      4 * 𝔼 ω ∈ Ωs, (if V ω ∧ G ω then
        ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H z0 h * Mfam s (z ω) h‖^2 else 0) +
      2 * 𝔼 ω ∈ Ωs, (if V ω then 𝔼 i ∈ s, fejer H ((z ω i - z0).val / N) *
        (if K ≤ zdist (z ω i - z0) then 1 else 0) else 0) := by
  classical
  set E : Ω → ℝ := fun ω =>
    ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H z0 h * Mfam s (z ω) h‖^2
  set T : Ω → ℝ := fun ω => 𝔼 i ∈ s, fejer H ((z ω i - z0).val / N) *
    (if K ≤ zdist (z ω i - z0) then 1 else 0)
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => expect_nonneg fun i _ =>
    mul_nonneg (fejer_nonneg _ _) (by split_ifs <;> norm_num)
  have hpt : ∀ ω, (if V ω ∧ ∀ i ∈ s, K ≤ zdist (z ω i - z0) then (1:ℝ) else 0) ≤
      (if V ω ∧ ¬ G ω then 1 else 0) + 4 * (if V ω ∧ G ω then E ω else 0) +
        2 * (if V ω then T ω else 0) := by
    intro ω
    by_cases hmiss : V ω ∧ ∀ i ∈ s, K ≤ zdist (z ω i - z0)
    · rw [ite_pos' hmiss,ite_pos' hmiss.1]
      by_cases hG : G ω
      · rw [ite_neg' (fun h => h.2 hG),ite_pos' ⟨hmiss.1,hG⟩]
        rcases fejer_dichotomy hs hH (z ω) z0 K hmiss.2 with h | h
        · have := hT0 ω; simp only [E] at h ⊢; linarith
        · have : 0 ≤ E ω := sq_nonneg _
          simp only [T] at h ⊢; linarith
      · rw [ite_pos' ⟨hmiss.1,hG⟩,ite_neg' (fun h => hG h.2)]
        have := hT0 ω; linarith
    · rw [ite_neg' hmiss]
      have h1 : (0:ℝ) ≤ if V ω ∧ ¬ G ω then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0:ℝ) ≤ if V ω ∧ G ω then E ω else 0 := by split_ifs <;> positivity
      have h3 : (0:ℝ) ≤ if V ω then T ω else 0 := by split_ifs <;> [exact hT0 ω; exact le_refl 0]
      linarith
  have hcard (P : Ω → Prop) [DecidablePred P] :
      ((Ωs.filter P).card : ℝ) / Ωs.card = 𝔼 ω ∈ Ωs, (if P ω then (1:ℝ) else 0) := by
    rw [expect_eq_sum_div_card,sum_boole]
  rw [hcard,hcard,mul_expect,mul_expect,← expect_add_distrib,← expect_add_distrib]
  exact expect_le_expect fun ω _ => hpt ω

end SixFifths
