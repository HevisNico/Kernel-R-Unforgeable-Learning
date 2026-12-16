module

public import SixFifthsGrid
public import MiddleBitWords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.PSeries

/-! Characters `e(θ) = exp(2πiθ)` averaged over binary words. The average
of `e(c · x)` over the words supported on `T` is the product of
`(1 + e(c 2^i))/2`, whose modulus is `cosProd T c`. We prove orthogonality
for uniform multipliers, the kernel bound (12) and the comparison of
`x₀` with `J - J'` used in the diagonal estimate. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset Real MiddleBit
open scoped BigOperators ComplexConjugate

/-- `e(θ) = exp(2πiθ)`. -/
def e (θ : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * θ)

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_intCast (m : ℤ) : e m = 1 := by
  unfold e
  rw [show 2 * (π:ℂ) * Complex.I * ((m : ℝ) : ℂ) = m * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem e_add_int (θ : ℝ) (m : ℤ) : e (θ + m) = e θ := by rw [e_add,e_intCast,mul_one]

theorem norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e
  rw [show 2 * (π:ℂ) * Complex.I * (θ:ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem conj_e (θ : ℝ) : conj (e θ) = e (-θ) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  push_cast
  ring

theorem e_odd_half {m : ℤ} (hm : Odd m) : e (m / 2) = -1 := by
  obtain ⟨k,rfl⟩ := hm
  rw [show (((2*k+1 : ℤ) : ℝ) / 2) = 1/2 + (k : ℤ) by push_cast; ring,e_add_int]
  unfold e
  rw [show 2 * (π:ℂ) * Complex.I * ((1/2 : ℝ) : ℂ) = π * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem norm_one_add_e (θ : ℝ) : ‖1 + e θ‖ = 2 * |cos (π * θ)| := by
  have h : 1 + e θ = e (θ/2) * (2 * Complex.cos (π * θ)) := by
    rw [Complex.two_cos]
    unfold e
    rw [mul_add,← Complex.exp_add,← Complex.exp_add,
      show 2 * (π:ℂ) * Complex.I * ((θ/2 : ℝ) : ℂ) + (π * θ : ℂ) * Complex.I =
        2 * π * Complex.I * θ by push_cast; ring,
      show 2 * (π:ℂ) * Complex.I * ((θ/2 : ℝ) : ℂ) + -(π * θ : ℂ) * Complex.I = 0 by
        push_cast; ring,
      Complex.exp_zero]
    ring
  rw [h,norm_mul,norm_e,one_mul,← Complex.ofReal_mul,← Complex.ofReal_cos,
    show (2:ℂ) * ((cos (π * θ) : ℝ) : ℂ) = ((2 * cos (π * θ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_two]

theorem conj_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    conj (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, conj (f i) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

/-- Expansion of the squared modulus of an average. -/
theorem sq_norm_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖^2 = (𝔼 i ∈ s, 𝔼 j ∈ s, f i * conj (f j)).re := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,conj_expect,
    expect_mul_expect]

theorem re_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (𝔼 i ∈ s, f i).re = 𝔼 i ∈ s, (f i).re := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum]

theorem sq_norm_expect_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖^2 ≤ 𝔼 i ∈ s, ‖f i‖^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := RCLike.norm_expect_le (K := ℝ) (s := s) (f := f)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have := expect_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,expect_const hs] at this
  simpa using this

/-! ### Averages over words -/

/-- The average of `e(c · x)` over the words `x` supported on `T`. -/
def avgE (T : Finset ℕ) (c : ℝ) : ℂ := 𝔼 a ∈ T.powerset, e (c * num a)

theorem e_num (c : ℝ) (a : Finset ℕ) : e (c * num a) = ∏ i ∈ a, e (c * 2^i) := by
  unfold e num
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum,mul_sum]

theorem avgE_prod (T : Finset ℕ) (c : ℝ) :
    avgE T c = ∏ i ∈ T, ((1 + e (c * 2^i)) / 2) := by
  unfold avgE
  rw [expect_eq_sum_div_card,card_powerset]
  simp_rw [e_num]
  rw [← prod_one_add,prod_div_distrib,prod_const]
  congr 1
  norm_num

theorem norm_avgE (T : Finset ℕ) (c : ℝ) : ‖avgE T c‖ = cosProd T c := by
  rw [avgE_prod,norm_prod]
  unfold cosProd
  refine prod_congr rfl fun i _ => ?_
  rw [norm_div,norm_one_add_e]
  simp only [Complex.norm_ofNat]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  ring_nf

theorem cosProd_neg (T : Finset ℕ) (c : ℝ) : cosProd T (-c) = cosProd T c := by
  unfold cosProd
  refine prod_congr rfl fun i _ => ?_
  rw [mul_neg,cos_neg]

/-- The average over a disjoint union of digit sets splits. -/
theorem expect_union {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {A B : Finset ℕ}
    (hAB : Disjoint A B) (f : Finset ℕ → M) :
    𝔼 s ∈ (A ∪ B).powerset, f s = 𝔼 a ∈ A.powerset, 𝔼 b ∈ B.powerset, f (a ∪ b) := by
  rw [← expect_product']
  refine expect_bij' (fun s _ => (s ∩ A,s ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro s _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro s hs
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr (mem_powerset.mp hs)
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    have h1 : b ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_of_subset_left hb' hAB.symm)
    have h2 : a ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_of_subset_left ha' hAB)
    simp only [union_inter_distrib_right,inter_eq_left.mpr ha',inter_eq_left.mpr hb',h1,h2,
      union_empty,empty_union]
  · intro s hs
    congr 1
    rw [← inter_union_distrib_left]
    exact (inter_eq_left.mpr (mem_powerset.mp hs)).symm

theorem num_union_of_disjoint {a b : Finset ℕ} (h : Disjoint a b) :
    (num (a ∪ b) : ℝ) = num a + num b := by
  rw [num_union h]; push_cast; rfl

/-! ### Orthogonality -/

/-- Two words agreeing below `j` and differing at `j` differ by `2^j` times an odd
integer. -/
theorem num_sub_of_low {a a' : Finset ℕ} {j : ℕ} (hlow : a ∩ range j = a' ∩ range j)
    (ha : j ∈ a) (ha' : j ∉ a') :
    ∃ m : ℤ, Odd m ∧ (num a : ℤ) - num a' = 2^j * m := by
  have h1 : num a % 2^j = num a' % 2^j := by rw [low_num,low_num,hlow]
  have b1 : num a / 2^j % 2 = 1 := by
    have := (num_bit a j).mpr ha
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simpa using this
  have b2 : num a' / 2^j % 2 = 0 := by
    have h := (num_bit a' j).not.mpr ha'
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    simp only [decide_eq_true_eq] at h
    omega
  refine ⟨(num a / 2^j : ℕ) - (num a' / 2^j : ℕ),?_,?_⟩
  · rw [Int.odd_sub]
    constructor
    · intro _
      exact Int.even_coe_nat _ |>.mpr (Nat.even_iff.mpr b2)
    · intro _
      exact Int.odd_coe_nat _ |>.mpr (Nat.odd_iff.mpr b1)
  · have e1 := Nat.mod_add_div (num a) (2^j)
    have e2 := Nat.mod_add_div (num a') (2^j)
    rw [h1] at e1
    have : (num a : ℤ) - num a' = 2^j * (num a / 2^j : ℕ) - 2^j * (num a' / 2^j : ℕ) := by
      have e1' : ((num a' % 2^j : ℕ) : ℤ) + 2^j * (num a / 2^j : ℕ) = num a := by
        exact_mod_cast e1
      have e2' : ((num a' % 2^j : ℕ) : ℤ) + 2^j * (num a' / 2^j : ℕ) = num a' := by
        exact_mod_cast e2
      linarith
    rw [this]
    ring

theorem num_sub_odd {a a' : Finset ℕ} (hne : a ≠ a') :
    ∃ j ∈ symmDiff a a', (∀ i ∈ symmDiff a a', j ≤ i) ∧
      ∃ m : ℤ, Odd m ∧ (num a : ℤ) - num a' = 2^j * m := by
  have hD : (symmDiff a a').Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    exact hne ((symmDiff_eq_bot (a := a) (b := a')).mp h)
  set j := (symmDiff a a').min' hD with hj
  have hjm : j ∈ symmDiff a a' := min'_mem _ _
  have hlow : a ∩ range j = a' ∩ range j := by
    ext i
    simp only [mem_inter,mem_range]
    constructor
    · rintro ⟨hi,hij⟩
      by_contra hn
      have : i ∈ symmDiff a a' := mem_symmDiff.mpr (Or.inl ⟨hi,fun h => hn ⟨h,hij⟩⟩)
      have := min'_le _ _ this
      omega
    · rintro ⟨hi,hij⟩
      by_contra hn
      have : i ∈ symmDiff a a' := mem_symmDiff.mpr (Or.inr ⟨hi,fun h => hn ⟨h,hij⟩⟩)
      have := min'_le _ _ this
      omega
  refine ⟨j,hjm,fun i hi => min'_le _ _ hi,?_⟩
  rcases mem_symmDiff.mp hjm with ⟨ha,ha'⟩ | ⟨ha',ha⟩
  · exact num_sub_of_low hlow ha ha'
  · obtain ⟨m,hm,he⟩ := num_sub_of_low hlow.symm ha' ha
    exact ⟨-m,hm.neg,by rw [mul_neg,← he]; ring⟩

/-- The multiplier `h/N` with `h = 2^v h'`. -/
def freq (n v : ℕ) (h' : ℤ) : ℝ := (2^v * h' : ℝ) / 2^n

theorem freq_pow {n v : ℕ} (h' : ℤ) {k : ℕ} (hk : n ≤ v + k) :
    freq n v h' * 2^k = ((h' * 2^(v+k-n) : ℤ) : ℝ) := by
  unfold freq
  have : (2:ℝ)^(v+k) = 2^n * 2^(v+k-n) := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [div_mul_eq_mul_div,mul_comm (2^v : ℝ),mul_assoc,← pow_add,this]
  field_simp

theorem avgE_eq_zero {Yb : Finset ℕ} {n v j : ℕ} {h' m : ℤ} (hodd : Odd h') (hm : Odd m)
    (hj : j + v < n) (hY : n - 1 - v - j ∈ Yb) :
    avgE Yb (freq n v h' * ((2^j * m : ℤ) : ℝ)) = 0 := by
  rw [avgE_prod]
  apply prod_eq_zero hY
  have hp : (2:ℝ)^v * 2^j * 2^(n-1-v-j) * 2 = 2^n := by
    rw [← pow_add,← pow_add,← pow_succ]; congr 1; omega
  have : freq n v h' * ((2^j * m : ℤ) : ℝ) * 2^(n-1-v-j) = ((h' * m : ℤ) : ℝ) / 2 := by
    unfold freq
    push_cast
    rw [← hp]
    field_simp
  rw [this,e_odd_half (hodd.mul hm)]
  ring

/-- Orthogonality: averaging over the digits `Yb` of the multiplier, the squared
modulus of the average over `T` is `2^{-|T|}`, as soon as every position of `T`
is reached by a digit of `Yb`. -/
theorem orth {T Yb : Finset ℕ} {n v : ℕ} {h' : ℤ} (hodd : Odd h')
    (hT : ∀ j ∈ T, j + v < n ∧ n - 1 - v - j ∈ Yb) (y0 : ℝ) :
    𝔼 Y ∈ Yb.powerset, cosProd T (freq n v h' * (y0 + num Y))^2 = 1 / 2^T.card := by
  set ω := freq n v h'
  have hsq (c : ℝ) : cosProd T c ^ 2 =
      (𝔼 a ∈ T.powerset, 𝔼 a' ∈ T.powerset, e (c * ((num a : ℝ) - num a'))).re := by
    rw [← norm_avgE,avgE,sq_norm_expect]
    congr 1
    refine expect_congr rfl fun a _ => expect_congr rfl fun a' _ => ?_
    rw [conj_e,← e_add]
    ring_nf
  simp_rw [hsq]
  rw [← re_expect]
  have hkey (a a' : Finset ℕ) (ha : a ⊆ T) (ha' : a' ⊆ T) :
      𝔼 Y ∈ Yb.powerset, e ((ω * (y0 + num Y)) * ((num a : ℝ) - num a')) =
        if a = a' then 1 else 0 := by
    have hsplit (Y : Finset ℕ) : e ((ω * (y0 + num Y)) * ((num a : ℝ) - num a')) =
        e (ω * y0 * ((num a : ℝ) - num a')) * e ((ω * ((num a : ℝ) - num a')) * num Y) := by
      rw [← e_add]; ring_nf
    simp_rw [hsplit]
    rw [← mul_expect]
    change _ * avgE Yb _ = _
    split_ifs with he
    · subst he
      simp only [sub_self,mul_zero,zero_mul,e_zero,one_mul,avgE]
      exact expect_const (powerset_nonempty _) _
    · obtain ⟨j,hjD,-,m,hm,hΔ⟩ := num_sub_odd he
      have hjT : j ∈ T := by
        rcases mem_symmDiff.mp hjD with ⟨h,_⟩ | ⟨h,_⟩
        · exact ha h
        · exact ha' h
      obtain ⟨hj1,hj2⟩ := hT j hjT
      have hcast : ((num a : ℝ) - num a') = ((2^j * m : ℤ) : ℝ) := by
        rw [← hΔ]; push_cast; ring
      rw [hcast,avgE_eq_zero hodd hm hj1 hj2,mul_zero]
  rw [expect_comm]
  rw [expect_congr rfl fun a ha => (expect_comm _ _ _)]
  rw [expect_congr rfl fun a ha => expect_congr rfl fun a' ha' =>
    hkey a a' (mem_powerset.mp ha) (mem_powerset.mp ha')]
  have hc : ∀ a ∈ T.powerset, (𝔼 a' ∈ T.powerset, (if a = a' then (1:ℂ) else 0)) =
      ((1 / 2^T.card : ℝ) : ℂ) := by
    intro a ha
    rw [expect_eq_sum_div_card,sum_ite_eq]
    simp only [ha,↓reduceIte,card_powerset]
    push_cast
    ring
  rw [expect_congr rfl hc,expect_const (powerset_nonempty T),Complex.ofReal_re]

/-- Positions reaching beyond the top do not contribute. -/
theorem cosProd_top {T : Finset ℕ} {n v : ℕ} (h' : ℤ) (hT : ∀ j ∈ T, n ≤ v + j) (y : ℤ) :
    cosProd T (freq n v h' * y) = 1 := by
  unfold cosProd
  refine prod_eq_one fun j hj => ?_
  have := freq_pow h' (hT j hj)
  rw [show π * 2^j * (freq n v h' * y) = 0 + ((h' * 2^(v+j-n) * y : ℤ) : ℝ) * π by
    push_cast at this ⊢; rw [← this]; ring,abs_cos_shift,cos_zero,abs_one]

/-- Positions reached only by the low `M` digits of the multiplier ignore the rest. -/
theorem cosProd_shift {T : Finset ℕ} {n v M : ℕ} (h' : ℤ) (hT : ∀ j ∈ T, n ≤ v + j + M)
    (y : ℝ) (q : ℤ) : cosProd T (freq n v h' * (y + 2^M * q)) = cosProd T (freq n v h' * y) := by
  unfold cosProd
  refine prod_congr rfl fun j hj => ?_
  have := freq_pow (n := n) (v := v) (k := j + M) h' (by have := hT j hj; omega)
  rw [show π * 2^j * (freq n v h' * (y + 2^M * q)) =
      π * 2^j * (freq n v h' * y) + ((h' * 2^(v+(j+M)-n) * q : ℤ) : ℝ) * π by
    push_cast at this ⊢
    rw [← this,pow_add]
    ring,abs_cos_shift]

/-! ### The smoothing kernel -/

/-- The kernel `K` of (12), at `θ = d/N`. -/
def kern (R : ℕ) (θ : ℝ) : ℝ := cosProd (range (R+1)) θ ^ 2

theorem kern_nonneg (R : ℕ) (θ : ℝ) : 0 ≤ kern R θ := sq_nonneg _

theorem kern_le_one (R : ℕ) (θ : ℝ) : kern R θ ≤ 1 := by
  unfold kern
  have := cosProd_le_one (range (R+1)) θ
  have := cosProd_nonneg (range (R+1)) θ
  nlinarith

theorem kern_neg (R : ℕ) (θ : ℝ) : kern R (-θ) = kern R θ := by
  unfold kern; rw [cosProd_neg]

theorem kern_avg (R : ℕ) (θ : ℝ) :
    𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
      e (θ * ((num J : ℝ) - num J')) = (kern R θ : ℂ) := by
  have h : ∀ J J' : Finset ℕ, e (θ * ((num J : ℝ) - num J')) =
      e (θ * num J) * conj (e (θ * num J')) := by
    intro J J'
    rw [conj_e,← e_add]; ring_nf
  simp_rw [h]
  rw [← expect_mul_expect,← conj_expect,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ((‖avgE (range (R+1)) θ‖^2 : ℝ) : ℂ) = _
  rw [norm_avgE]
  rfl

theorem abs_sin_pi_ge {θ : ℝ} (h : |θ| ≤ 1/2) : 2 * |θ| ≤ |sin (π * θ)| := by
  have h0 := abs_nonneg θ
  have hs := sin_pi_lower h0 (by linarith)
  rw [min_eq_left (by linarith)] at hs
  rcases le_total 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ] at hs ⊢
    exact hs.trans (le_abs_self _)
  · rw [abs_of_nonpos hθ] at hs ⊢
    rw [show π * θ = -(π * -θ) by ring,sin_neg,abs_neg]
    exact hs.trans (le_abs_self _)

/-- Equation (12): `K ≤ min(1, 2^{2(n-R)}/|d|_N^2)`, here with the sharper
constant `2^{-4}` and for `θ = d/N` with `|θ| ≤ 1/2`. -/
theorem kern_le {R : ℕ} {θ : ℝ} (h : |θ| ≤ 1/2) (h0 : θ ≠ 0) :
    kern R θ ≤ 1 / (2^(2*R+4) * θ^2) := by
  have hrun := run_mul_sin (R+1) θ
  have hs := abs_sin_pi_ge h
  have hθ : 0 < |θ| := abs_pos.mpr h0
  have hc := cosProd_nonneg (range (R+1)) θ
  have hP : (0:ℝ) < 2^(R+1) := by positivity
  have hb : cosProd (range (R+1)) θ * (2^(R+1) * (2 * |θ|)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hP.le) hc) hrun
  have hb' : cosProd (range (R+1)) θ ≤ 1 / (2^(R+2) * |θ|) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = cosProd (range (R+1)) θ * (2^(R+1) * (2 * |θ|)) := by ring
      _ ≤ 1 := hb
  unfold kern
  calc
    _ ≤ (1 / (2^(R+2) * |θ|))^2 := pow_le_pow_left₀ hc hb' 2
    _ = 1 / (2^(2*R+4) * θ^2) := by
      rw [div_pow,mul_pow,sq_abs,← pow_mul]
      ring_nf

/-! ### Row sums of the kernel -/

theorem card_fibre_le_two {S : Finset ℝ} {M : ℝ} (hM : 0 < M)
    (hS : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → M ≤ |z - z'|) (z0 : ℝ) (j : ℕ) :
    (S.filter fun z => ⌊|z - z0| / M⌋₊ = j).card ≤ 2 := by
  set F := S.filter fun z => ⌊|z - z0| / M⌋₊ = j
  have hside : ∀ z ∈ F, ∀ z' ∈ F, (z0 ≤ z ↔ z0 ≤ z') → z = z' := by
    intro z hz z' hz' hsg
    obtain ⟨hzS,hzj⟩ := mem_filter.mp hz
    obtain ⟨hzS',hzj'⟩ := mem_filter.mp hz'
    by_contra hne
    have hd := hS z hzS z' hzS' hne
    have l1 := Nat.floor_le (div_nonneg (abs_nonneg (z - z0)) hM.le)
    have u1 := Nat.lt_floor_add_one (|z - z0| / M)
    have l2 := Nat.floor_le (div_nonneg (abs_nonneg (z' - z0)) hM.le)
    have u2 := Nat.lt_floor_add_one (|z' - z0| / M)
    rw [hzj] at l1 u1
    rw [hzj'] at l2 u2
    rw [le_div_iff₀ hM] at l1 l2
    rw [div_lt_iff₀ hM] at u1 u2
    by_cases hz0 : z0 ≤ z
    · have hz0' := hsg.mp hz0
      rw [abs_of_nonneg (by linarith)] at l1 u1
      rw [abs_of_nonneg (by linarith)] at l2 u2
      exact (abs_lt.mpr ⟨by linarith,by linarith⟩).not_ge hd
    · have hz0' : ¬ z0 ≤ z' := fun h => hz0 (hsg.mpr h)
      rw [abs_of_neg (by linarith)] at l1 u1
      rw [abs_of_neg (by linarith)] at l2 u2
      exact (abs_lt.mpr ⟨by linarith,by linarith⟩).not_ge hd
  have hsplit := card_filter_add_card_filter_not (s := F) (fun z => z0 ≤ z)
  have h1 : (F.filter fun z => z0 ≤ z).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact hside a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (iff_of_true (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have h2 : (F.filter fun z => ¬ z0 ≤ z).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact hside a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      (iff_of_false (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  omega

/-- Points with pairwise distance at least `M` have bounded inverse-square sums. -/
theorem row_sum {S : Finset ℝ} {M : ℝ} (hM : 0 < M)
    (hS : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → M ≤ |z - z'|) (z0 : ℝ) :
    ∑ z ∈ S, min 1 (M^2 / (z - z0)^2) ≤ 6 := by
  let jf := fun z : ℝ => ⌊|z - z0| / M⌋₊
  let w := fun j : ℕ => if j = 0 then (1:ℝ) else ((j:ℝ)^2)⁻¹
  have hw0 (j : ℕ) : 0 ≤ w j := by
    simp only [w]; split <;> positivity
  have hterm (z : ℝ) : min 1 (M^2 / (z - z0)^2) ≤ w (jf z) := by
    by_cases hj : jf z = 0
    · simp only [w,hj,↓reduceIte]; exact min_le_left _ _
    simp only [w,hj,↓reduceIte]
    refine (min_le_right _ _).trans ?_
    have hl := Nat.floor_le (div_nonneg (abs_nonneg (z - z0)) hM.le)
    change (jf z : ℝ) ≤ _ at hl
    have hjp : (0:ℝ) < jf z := by exact_mod_cast Nat.pos_of_ne_zero hj
    rw [le_div_iff₀ hM] at hl
    have hsq : ((jf z : ℝ) * M)^2 ≤ (z - z0)^2 := by
      rw [← sq_abs (z - z0)]
      exact pow_le_pow_left₀ (by positivity) hl 2
    have hpos : (0:ℝ) < (jf z * M)^2 := by positivity
    calc M^2 / (z - z0)^2 ≤ M^2 / (jf z * M)^2 :=
          div_le_div_of_nonneg_left (sq_nonneg M) hpos hsq
      _ = ((jf z : ℝ)^2)⁻¹ := by field_simp
  calc
    _ ≤ ∑ z ∈ S, w (jf z) := sum_le_sum fun z _ => hterm z
    _ = ∑ j ∈ S.image jf, (S.filter fun z => jf z = j).card • w j := sum_comp w jf
    _ ≤ ∑ j ∈ S.image jf, 2 * w j := by
      refine sum_le_sum fun j _ => ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fibre_le_two hM hS z0 j) (hw0 j)
    _ ≤ ∑ j ∈ range ((S.image jf).sup id + 1), 2 * w j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by have := hw0 j; positivity
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
    _ ≤ 6 := by
      rw [← mul_sum]
      set K := (S.image jf).sup id + 1
      have hsplit : ∑ j ∈ range K, w j =
          ∑ j ∈ range K, (if j = 0 then (1:ℝ) else 0) +
            ∑ j ∈ (range K).filter (· ≠ 0), ((j:ℝ)^2)⁻¹ := by
        rw [sum_filter,← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [w]; split <;> simp_all
      have hf : (range K).filter (· ≠ 0) = Ioo 0 K := by
        ext j; simp only [mem_filter,mem_range,mem_Ioo]; omega
      have h1 : ∑ j ∈ range K, (if j = 0 then (1:ℝ) else 0) ≤ 1 := by
        rw [sum_ite_eq']; split <;> norm_num
      have h2 := sum_Ioo_inv_sq_le (α := ℝ) 0 K
      rw [hsplit,hf]
      norm_num at h2
      linarith

/-! ### Words as integers -/

theorem image_num (k : ℕ) : (range k).powerset.image num = range (2^k) := by
  apply eq_of_subset_of_card_le
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (num_lt (mem_powerset.mp hx))
  · rw [card_image_of_injective _ num_inj,card_powerset,card_range,card_range]

theorem sum_powerset_num {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∑ x ∈ (range k).powerset, g (num x) = ∑ m ∈ range (2^k), g m := by
  rw [← image_num,sum_image fun x _ y _ h => num_inj h]

theorem expect_powerset_num (k : ℕ) (g : ℕ → ℝ) :
    𝔼 x ∈ (range k).powerset, g (num x) = (∑ m ∈ range (2^k), g m) / 2^k := by
  rw [expect_eq_sum_div_card,card_powerset,card_range,sum_powerset_num]
  push_cast
  rfl

/-- Replacing a uniform `x₀ ∈ [0,2^R)` by `J - J'` with `J, J'` uniform in
`[0,2^{R+1})` loses at most a factor four for a nonnegative quantity. -/
theorem smooth_le {F : ℤ → ℝ} (hF : ∀ m, 0 ≤ F m) (R : ℕ) :
    𝔼 x ∈ (range R).powerset, F (num x) ≤
      4 * 𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
        F ((num J : ℤ) - num J') := by
  have e1 : 𝔼 x ∈ (range R).powerset, F (num x) = (∑ m ∈ range (2^R), F m) / 2^R :=
    expect_powerset_num R (fun m => F m)
  have e2 : 𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
      F ((num J : ℤ) - num J') =
      (∑ j ∈ range (2^(R+1)), ∑ j' ∈ range (2^(R+1)), F ((j : ℤ) - j')) / 2^(R+1) / 2^(R+1) := by
    have hi : ∀ J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
        F ((num J : ℤ) - num J') = (∑ j' ∈ range (2^(R+1)), F ((num J : ℤ) - j')) / 2^(R+1) :=
      fun J _ => expect_powerset_num (R+1) (fun j' => F ((num J : ℤ) - j'))
    rw [expect_congr rfl hi]
    have ho := expect_powerset_num (R+1)
      (fun j => (∑ j' ∈ range (2^(R+1)), F ((j : ℤ) - j')) / 2^(R+1))
    rw [ho,← sum_div]
  have hlow : (2^R : ℝ) * ∑ m ∈ range (2^R), F m ≤
      ∑ j ∈ range (2^(R+1)), ∑ j' ∈ range (2^(R+1)), F ((j : ℤ) - j') := by
    rw [sum_comm]
    calc
      _ = ∑ j' ∈ range (2^R), ∑ m ∈ range (2^R), F m := by
        rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ j' ∈ range (2^R), ∑ j ∈ range (2^(R+1)), F ((j : ℤ) - j') := by
        refine sum_le_sum fun j' hj' => ?_
        have hj := mem_range.mp hj'
        calc
          _ = ∑ j ∈ (range (2^R)).image (· + j'), F ((j : ℤ) - j') := by
            rw [sum_image fun a _ b _ h => by simpa using h]
            refine sum_congr rfl fun m _ => ?_
            congr 1; push_cast; ring
          _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hF _
            intro j hjm
            obtain ⟨m,hm,rfl⟩ := mem_image.mp hjm
            have := mem_range.mp hm
            exact mem_range.mpr (by rw [pow_succ]; omega)
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          sum_nonneg fun _ _ => hF _
        intro j hj
        exact mem_range.mpr ((mem_range.mp hj).trans (Nat.pow_lt_pow_right (by norm_num)
          (Nat.lt_succ_self R)))
  have hP : (0:ℝ) < 2^R := by positivity
  rw [e1,e2]
  set S2 := ∑ j ∈ range (2^(R+1)), ∑ j' ∈ range (2^(R+1)), F ((j : ℤ) - j')
  have h4 : 4 * (S2 / 2^(R+1) / 2^(R+1)) = S2 / 2^R / 2^R := by
    rw [pow_succ]; field_simp; ring
  rw [h4,div_le_div_iff_of_pos_right hP,le_div_iff₀ hP]
  linarith

/-- An odd multiplier permutes a dyadic grid. -/
theorem gridSum_odd (t : ℕ) (V : Finset ℕ) {h' : ℤ} (hodd : Odd h') (c : ℝ) :
    ∑ j ∈ range (2^t), cosProd V (h' * (j + c) / 2^t) = gridSum t V (h' * c / 2^t) := by
  have hP : (0:ℤ) < 2^t := by positivity
  let σ : ℕ → ℕ := fun j => ((h' * j) % 2^t).toNat
  have hσ (j : ℕ) : ((σ j : ℕ) : ℤ) = (h' * j) % 2^t := Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne')
  have hmaps (j : ℕ) : σ j < 2^t := by
    have h1 := Int.emod_lt_of_pos (h' * j) hP
    have : ((σ j : ℕ) : ℤ) < ((2^t : ℕ) : ℤ) := by push_cast; rw [hσ]; exact h1
    exact_mod_cast this
  have hcop : IsCoprime h' (2^t) := hodd.isCoprime_two.pow_right
  have hinj : Set.InjOn σ (range (2^t)) := by
    intro a ha b hb hab
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have he : (h' * a) % 2^t = (h' * b) % 2^t := by rw [← hσ,← hσ,hab]
    have hd : (2:ℤ)^t ∣ h' * ((a:ℤ) - b) := by
      rw [mul_sub]; exact Int.ModEq.dvd he.symm
    have hd' := hcop.symm.dvd_of_dvd_mul_left hd
    have ha'' : (a:ℤ) < 2^t := by exact_mod_cast ha'
    have hb'' : (b:ℤ) < 2^t := by exact_mod_cast hb'
    have hlt : |((a:ℤ) - b)| < 2^t := by
      rw [abs_lt]; constructor <;> linarith [(Nat.cast_nonneg a : (0:ℤ) ≤ a),
        (Nat.cast_nonneg b : (0:ℤ) ≤ b)]
    have := Int.eq_zero_of_abs_lt_dvd hd' hlt
    omega
  have himg : (range (2^t)).image σ = range (2^t) := by
    apply eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j,_,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr (hmaps j)
    · rw [card_image_of_injOn hinj]
  unfold gridSum
  conv_rhs => rw [← himg]
  rw [sum_image hinj]
  refine sum_congr rfl fun j _ => ?_
  have hdiv := Int.mul_ediv_add_emod (h' * j) (2^t)
  rw [← hσ] at hdiv
  have : (h' : ℝ) * (j + c) / 2^t = h' * c / 2^t + (σ j : ℝ) / 2^t + (((h' * j) / 2^t : ℤ) : ℝ) := by
    have hd : 2^t * (((h' * j) / 2^t : ℤ) : ℝ) + ((σ j : ℤ) : ℝ) = h' * j := by
      exact_mod_cast hdiv
    field_simp
    push_cast at hd ⊢
    linarith
  rw [this,cosProd_add_int]

end SixFifths
