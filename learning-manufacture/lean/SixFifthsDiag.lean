module

public import SixFifthsChar

/-! Lemma (Diagonal estimate) of the high-digit section. The frequency is
`h = 2^v h'` with `h'` odd, the varying digits of `x` form `VA ⊆ [R,n)` and
those of `y` form `VB ⊆ [W₀,L₀)`. The low `R` digits of `x` are replaced by
`J - J'` with `J, J'` uniform in `[0,2^{R+1})`, at the cost of a factor four. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset Real MiddleBit
open scoped BigOperators ComplexConjugate

/-- `M_h` at fixed common digits: `x = x₀ + x_c + x_A`, `y = y_c + y_B`,
averaged over the varying words `x_A ⊆ VA`, `y_B ⊆ VB`. The low part `x₀` of `x`
is any integer, so that the same formula can be evaluated at `x₀ = J - J'`. -/
def Mh (n v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) : ℂ :=
  𝔼 a ∈ VA.powerset, 𝔼 b ∈ VB.powerset,
    e (freq n v h' * ((x0 : ℝ) + num xc + num a) * ((num yc : ℝ) + num b))

/-- The mean square of `M_h` over uniform reference words: `x₀ ⊆ [0,R)`,
`x_c ⊆ [R,n) \ VA`, `y_c ⊆ [0,n) \ VB`. -/
def Eraw (n R v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) : ℝ :=
  𝔼 x0 ∈ (range R).powerset, 𝔼 xc ∈ (Ico R n \ VA).powerset,
    𝔼 yc ∈ (range n \ VB).powerset, ‖Mh n v h' VA VB (num x0) xc yc‖^2

/-- The smoothed mean square `E_sm |M_h|^2`, with `x₀` replaced by `J - J'`. -/
def Esm (n R v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) : ℝ :=
  𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
    𝔼 xc ∈ (Ico R n \ VA).powerset, 𝔼 yc ∈ (range n \ VB).powerset,
      ‖Mh n v h' VA VB ((num J : ℤ) - num J') xc yc‖^2

theorem expect_comm3 {α β γ M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (f : α → β → γ → M) :
    𝔼 a ∈ s, 𝔼 b ∈ t, 𝔼 c ∈ u, f a b c = 𝔼 b ∈ t, 𝔼 c ∈ u, 𝔼 a ∈ s, f a b c := by
  rw [expect_comm]
  exact expect_congr rfl fun b _ => expect_comm _ _ _

/-- The smoothing step of the lemma: every point of `[0,2^R)` keeps a quarter
of its mass under the law of `J - J'`. -/
theorem eraw_le (n R v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) :
    Eraw n R v h' VA VB ≤ 4 * Esm n R v h' VA VB :=
  smooth_le (F := fun m => 𝔼 xc ∈ (Ico R n \ VA).powerset,
    𝔼 yc ∈ (range n \ VB).powerset, ‖Mh n v h' VA VB m xc yc‖^2)
    (fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) R

/-! ### Expanding the square -/

theorem mh_eq (n v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) :
    Mh n v h' VA VB x0 xc yc = 𝔼 b ∈ VB.powerset,
      e (freq n v h' * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b)) *
        avgE VA (freq n v h' * ((num yc : ℝ) + num b)) := by
  unfold Mh avgE
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [← e_add]
  ring_nf

theorem sq_norm_mh (n v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) :
    ‖Mh n v h' VA VB x0 xc yc‖^2 = (𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
      e (freq n v h' * ((x0 : ℝ) + num xc) * ((num b : ℝ) - num b')) *
        (avgE VA (freq n v h' * ((num yc : ℝ) + num b)) *
          conj (avgE VA (freq n v h' * ((num yc : ℝ) + num b'))))).re := by
  rw [mh_eq,sq_norm_expect]
  congr 1
  refine expect_congr rfl fun b _ => expect_congr rfl fun b' _ => ?_
  rw [map_mul,conj_e]
  have : e (freq n v h' * ((x0 : ℝ) + num xc) * ((num b : ℝ) - num b')) =
      e (freq n v h' * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b)) *
        e (-(freq n v h' * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b'))) := by
    rw [← e_add]; ring_nf
  rw [this]
  ring

theorem expect_re_pair {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (F : ι → κ → κ → ℂ) (T : κ → κ → ℂ) :
    𝔼 i ∈ s, (𝔼 b ∈ u, 𝔼 b' ∈ u, F i b b' * T b b').re =
      (𝔼 b ∈ u, 𝔼 b' ∈ u, (𝔼 i ∈ s, F i b b') * T b b').re := by
  rw [← re_expect]
  congr 1
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun b' _ => ?_
  rw [expect_mul]

/-- The averaged phase: the kernel `K` from `J - J'` times the average over
the common digits `C` of `x`. -/
theorem phase_avg (R : ℕ) (C : Finset ℕ) (θ : ℝ) :
    𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset, 𝔼 xc ∈ C.powerset,
      e (θ * ((((num J : ℤ) - num J' : ℤ) : ℝ) + num xc)) = (kern R θ : ℂ) * avgE C θ := by
  have h (J J' xc : Finset ℕ) : e (θ * ((((num J : ℤ) - num J' : ℤ) : ℝ) + num xc)) =
      e (θ * ((num J : ℝ) - num J')) * e (θ * num xc) := by
    rw [← e_add]; push_cast; ring_nf
  simp_rw [h,← mul_expect]
  change 𝔼 J ∈ _, 𝔼 J' ∈ _, e _ * avgE C θ = _
  simp_rw [← expect_mul]
  rw [kern_avg]

/-- The pair bound: after smoothing, the mean square is at most the average over
pairs of `y` patterns of the kernel, the modulus of the average over the common
digits of `x`, and the moduli of the two `x` averages. -/
theorem esm_le_pair (n R v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) :
    Esm n R v h' VA VB ≤ 𝔼 yc ∈ (range n \ VB).powerset,
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        kern R (freq n v h' * ((num b : ℝ) - num b')) *
          cosProd (Ico R n \ VA) (freq n v h' * ((num b : ℝ) - num b')) *
            cosProd VA (freq n v h' * ((num yc : ℝ) + num b)) *
              cosProd VA (freq n v h' * ((num yc : ℝ) + num b')) := by
  unfold Esm
  rw [expect_congr rfl fun J _ => expect_comm3 _ _ _ _,expect_comm3]
  rw [expect_comm]
  refine expect_le_expect fun yc _ => ?_
  simp_rw [sq_norm_mh]
  rw [expect_congr rfl fun J _ => expect_congr rfl fun J' _ => expect_re_pair _ _ _ _]
  rw [expect_congr rfl fun J _ => expect_re_pair _ _ _ _,expect_re_pair]
  have hph (b b' : Finset ℕ) :
      (𝔼 xc ∈ (Ico R n \ VA).powerset, 𝔼 J ∈ (range (R+1)).powerset,
        𝔼 J' ∈ (range (R+1)).powerset,
        e (freq n v h' * ((((num J : ℤ) - num J' : ℤ) : ℝ) + num xc) * ((num b : ℝ) - num b'))) =
        (kern R (freq n v h' * ((num b : ℝ) - num b')) : ℂ) *
          avgE (Ico R n \ VA) (freq n v h' * ((num b : ℝ) - num b')) := by
    rw [← phase_avg,expect_comm3]
    refine expect_congr rfl fun J _ => expect_congr rfl fun J' _ =>
      expect_congr rfl fun xc _ => ?_
    congr 1; ring
  simp_rw [hph]
  refine (Complex.re_le_norm _).trans ?_
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun b _ => ?_)
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun b' _ => ?_)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,norm_avgE,norm_avgE,norm_avgE,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kern_nonneg _ _)]
  ring_nf
  exact le_refl _

/-! ### Row sums over patterns of `y` -/

/-- The inverse-square majorant of the kernel at distance `Δ`, with scale `M`. -/
def psi (M Δ : ℝ) : ℝ := if Δ = 0 then 1 else min 1 (M^2 / Δ^2)

theorem psi_nonneg (M Δ : ℝ) : 0 ≤ psi M Δ := by
  unfold psi; split
  · norm_num
  · exact le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem psi_neg (M Δ : ℝ) : psi M (-Δ) = psi M Δ := by
  unfold psi; simp [neg_eq_zero]

theorem row_sum_psi {S : Finset ℝ} {M : ℝ} (hM : 0 < M)
    (hS : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → M ≤ |z - z'|) (z0 : ℝ) :
    ∑ z ∈ S, psi M (z - z0) ≤ 7 := by
  have hle (z : ℝ) : psi M (z - z0) ≤ min 1 (M^2 / (z - z0)^2) + if z = z0 then 1 else 0 := by
    unfold psi
    by_cases h : z = z0
    · simp only [h,sub_self,↓reduceIte,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,div_zero]
      norm_num
    · have : z - z0 ≠ 0 := sub_ne_zero.mpr h
      simp [this,h]
  calc
    _ ≤ ∑ z ∈ S, (min 1 (M^2 / (z - z0)^2) + if z = z0 then 1 else 0) := sum_le_sum fun z _ => hle z
    _ ≤ 6 + 1 := by
      rw [sum_add_distrib]
      refine add_le_add (row_sum hM hS z0) ?_
      rw [sum_ite_eq']
      split <;> norm_num
    _ = 7 := by norm_num

theorem pow_dvd_num {s : Finset ℕ} {m : ℕ} (hs : ∀ i ∈ s, m ≤ i) : 2^m ∣ num s :=
  dvd_sum fun i hi => pow_dvd_pow 2 (hs i hi)

/-- Patterns supported at or above `m` are `2^m`-separated, so the kernel rows
over them are bounded. -/
theorem row_patterns {H : Finset ℕ} {m : ℕ} (hH : ∀ i ∈ H, m ≤ i) (c : ℝ) :
    ∑ b ∈ H.powerset, psi (2^m) (c - num b) ≤ 7 := by
  set S := H.powerset.image fun b => (num b : ℝ)
  have hinj : Set.InjOn (fun b => (num b : ℝ)) H.powerset := by
    intro a _ b _ hab
    have hab' : (num a : ℝ) = num b := hab
    exact num_inj (by exact_mod_cast hab')
  rw [← sum_image (f := fun z => psi (2^m) (c - z)) hinj]
  have hsep : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → (2:ℝ)^m ≤ |z - z'| := by
    intro z hz z' hz' hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hz'
    have hne' : a ≠ a' := fun h => hne (by rw [h])
    obtain ⟨j,hj,-,q,hq,he⟩ := num_sub_odd hne'
    have hjm : m ≤ j := by
      rcases mem_symmDiff.mp hj with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact hH j (mem_powerset.mp ha h1)
      · exact hH j (mem_powerset.mp ha' h1)
    have hq1 : (1:ℝ) ≤ |(q:ℝ)| := by
      have : q ≠ 0 := fun h => by rw [h] at hq; exact (Int.not_odd_zero hq)
      exact_mod_cast Int.one_le_abs this
    have he' : ((num a : ℝ) - num a') = 2^j * q := by exact_mod_cast he
    rw [he',abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
    calc (2:ℝ)^m ≤ 2^j := pow_le_pow_right₀ (by norm_num) hjm
      _ ≤ 2^j * |(q:ℝ)| := le_mul_of_one_le_right (by positivity) hq1
  calc
    _ = ∑ z ∈ S, psi (2^m) (z - c) := sum_congr rfl fun z _ => by rw [← psi_neg]; ring_nf
    _ ≤ 7 := row_sum_psi (by positivity) hsep c

/-- The patterns of a digit set split along a threshold `m`. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (V : Finset ℕ) (m : ℕ) (f : Finset ℕ → M) :
    ∑ b ∈ V.powerset, f b = ∑ b1 ∈ (V.filter (· < m)).powerset,
      ∑ b2 ∈ (V.filter (m ≤ ·)).powerset, f (b1 ∪ b2) := by
  rw [← sum_product']
  refine sum_bij' (fun b _ => (b.filter (· < m),b.filter (m ≤ ·))) (fun p _ => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hb)),
      mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hb))⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp ha).trans (filter_subset _ _))
      ((mem_powerset.mp hb).trans (filter_subset _ _)))
  · intro b _
    ext i; simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    · intro h
      by_cases hm : i < m
      · exact Or.inl ⟨h,hm⟩
      · exact Or.inr ⟨h,by omega⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    have h1 : ∀ i ∈ a, i < m := fun i hi => (mem_filter.mp (ha' hi)).2
    have h2 : ∀ i ∈ b, m ≤ i := fun i hi => (mem_filter.mp (hb' hi)).2
    simp only [Prod.mk.injEq]
    constructor
    · ext i; simp only [mem_filter,mem_union]
      constructor
      · rintro ⟨h | h,hi⟩
        · exact h
        · exact absurd (h2 i h) (by omega)
      · intro h; exact ⟨Or.inl h,h1 i h⟩
    · ext i; simp only [mem_filter,mem_union]
      constructor
      · rintro ⟨h | h,hi⟩
        · exact absurd (h1 i h) (by omega)
        · exact h
      · intro h; exact ⟨Or.inr h,h2 i h⟩
  · intro b _
    congr 1
    ext i; simp only [mem_union,mem_filter]
    constructor
    · intro h
      by_cases hm : i < m
      · exact Or.inl ⟨h,hm⟩
      · exact Or.inr ⟨h,by omega⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h

/-- Schur's test with a weight: for a symmetric nonnegative kernel. -/
theorem schur {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ) (hk : ∀ i j, k i j = k j i)
    (hk0 : ∀ i j, 0 ≤ k i j) (α β : ι → ℝ) (hα : ∀ i, 0 ≤ α i) :
    ∑ i ∈ s, ∑ j ∈ s, k i j * (α i * β i) * (α j * β j) ≤
      ∑ i ∈ s, α i * β i^2 * ∑ j ∈ s, k i j * α j := by
  have h1 : ∀ i j, k i j * (α i * β i) * (α j * β j) ≤
      (k i j * α i * α j * β i^2 + k i j * α j * α i * β j^2) / 2 := by
    intro i j
    have hp : 0 ≤ k i j * α i * α j := mul_nonneg (mul_nonneg (hk0 i j) (hα i)) (hα j)
    have hb : β i * β j ≤ (β i^2 + β j^2) / 2 := by nlinarith [sq_nonneg (β i - β j)]
    calc k i j * (α i * β i) * (α j * β j) = (k i j * α i * α j) * (β i * β j) := by ring
      _ ≤ (k i j * α i * α j) * ((β i^2 + β j^2) / 2) := mul_le_mul_of_nonneg_left hb hp
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (k i j * α i * α j * β i^2 + k i j * α j * α i * β j^2) / 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = ∑ i ∈ s, ∑ j ∈ s, k i j * α i * α j * β i^2 := by
      simp_rw [add_div,sum_add_distrib]
      have hs : ∑ i ∈ s, ∑ j ∈ s, k i j * α j * α i * β j^2 / 2 =
          ∑ i ∈ s, ∑ j ∈ s, k i j * α i * α j * β i^2 / 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hk]
      rw [hs,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring

/-- Schur's test with a uniform row bound, in averaged form. -/
theorem schur_avg {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ) (hk : ∀ i j, k i j = k j i)
    (hk0 : ∀ i j, 0 ≤ k i j) (u : ι → ℝ) {ρ : ℝ} (hρ : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ ρ) :
    𝔼 i ∈ s, 𝔼 j ∈ s, k i j * u i * u j ≤ ρ / s.card * 𝔼 i ∈ s, u i^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := schur s k hk hk0 (fun _ => 1) u (fun _ => zero_le_one)
  simp only [one_mul,mul_one] at h
  simp only [expect_eq_sum_div_card]
  rw [← sum_div]
  rw [div_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ i ∈ s, u i^2 * ∑ j ∈ s, k i j := by
      refine h.trans_eq' ?_
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ ∑ i ∈ s, u i^2 * ρ := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hρ i hi) (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      field_simp

/-! ### Hypotheses and the kernel majorant -/

/-- Hypotheses of the diagonal estimate: `VA ⊆ [R,n)`, `VB ⊆ [W₀,L₀)`,
`h = 2^v h'` with `h'` odd and `2^s ≤ |h| < 2^{s+1}`, and no wrap,
`|h| 2^{L₀} ≤ N/4`. -/
structure DiagHyp (n R W0 L0 v s : ℕ) (h' : ℤ) (VA VB : Finset ℕ) : Prop where
  hVA : VA ⊆ Ico R n
  hVB : VB ⊆ Ico W0 L0
  hodd : Odd h'
  hlow : (2:ℝ)^s ≤ 2^v * |(h':ℝ)|
  hhigh : (2:ℝ)^v * |(h':ℝ)| < 2^(s+1)
  hwrap : s + L0 + 2 ≤ n

namespace DiagHyp
variable {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}

theorem one_le_abs (H : DiagHyp n R W0 L0 v s h' VA VB) : (1:ℝ) ≤ |(h':ℝ)| := by
  have : h' ≠ 0 := fun h => by rw [h] at H; exact Int.not_odd_zero H.hodd
  exact_mod_cast Int.one_le_abs this

theorem v_le_s (H : DiagHyp n R W0 L0 v s h' VA VB) : v ≤ s := by
  have h1 := H.one_le_abs
  have : (2:ℝ)^v < 2^(s+1) :=
    lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) h1) H.hhigh
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
  omega

theorem VA_range (H : DiagHyp n R W0 L0 v s h' VA VB) : VA ⊆ range n := fun _ hj =>
  mem_range.mpr (mem_Ico.mp (H.hVA hj)).2

theorem VB_range (H : DiagHyp n R W0 L0 v s h' VA VB) : VB ⊆ range n := fun _ hj => by
  have := mem_Ico.mp (H.hVB hj); have := H.hwrap; exact mem_range.mpr (by omega)

theorem VB_ge (H : DiagHyp n R W0 L0 v s h' VA VB) {b : Finset ℕ} (hb : b ⊆ VB) :
    ∀ i ∈ b, W0 ≤ i := fun _ hi => (mem_Ico.mp (H.hVB (hb hi))).1

theorem num_lt_L0 (H : DiagHyp n R W0 L0 v s h' VA VB) {b : Finset ℕ} (hb : b ⊆ VB) :
    (num b : ℝ) < 2^L0 := by
  have : num b < 2^L0 := num_lt fun i hi => mem_range.mpr (mem_Ico.mp (H.hVB (hb hi))).2
  exact_mod_cast this

/-- The kernel (12) is majorized by the inverse square at scale `2^{W₀+t}`. -/
theorem kern_le_psi (H : DiagHyp n R W0 L0 v s h' VA VB) {b b' : Finset ℕ}
    (hb : b ⊆ VB) (hb' : b' ⊆ VB) :
    kern R (freq n v h' * ((num b : ℝ) - num b')) ≤
      psi (2^(W0 + (n - R - W0 - s))) ((num b : ℝ) - num b') := by
  set Δ := (num b : ℝ) - num b'
  set M : ℝ := 2^(W0 + (n - R - W0 - s))
  unfold psi
  split_ifs with h0
  · exact kern_le_one _ _
  refine le_min (kern_le_one _ _) ?_
  have hb1 := H.num_lt_L0 hb
  have hb2 := H.num_lt_L0 hb'
  have hΔ : |Δ| < 2^L0 := by
    rw [abs_lt]; constructor <;> linarith [(Nat.cast_nonneg (num b) : (0:ℝ) ≤ num b),
      (Nat.cast_nonneg (num b') : (0:ℝ) ≤ num b')]
  have h1 := H.one_le_abs
  have hω : |freq n v h'| = 2^v * |(h':ℝ)| / 2^n := by
    unfold freq; rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^v),
      abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  have hsmall : |freq n v h' * Δ| ≤ 1/2 := by
    rw [abs_mul,hω]
    have hn : (2:ℝ)^(s+1) * 2^L0 * 2 ≤ 2^n := by
      rw [← pow_add,← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by have := H.hwrap; omega)
    have hpos : (0:ℝ) < 2^n := by positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    nlinarith [H.hhigh,abs_nonneg Δ,mul_le_mul H.hhigh.le hΔ.le (abs_nonneg Δ) (by positivity)]
  have hne : freq n v h' * Δ ≠ 0 := by
    refine mul_ne_zero ?_ h0
    unfold freq
    have : (h':ℝ) ≠ 0 := fun h => by rw [h,abs_zero] at h1; linarith
    positivity
  refine (kern_le hsmall hne).trans ?_
  have hΔ0 : 0 < Δ^2 := by positivity
  have hnM : (2:ℝ)^n ≤ M * 2^R * 2^s := by
    unfold M; rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hωsq : (2:ℝ)^s / 2^n ≤ |freq n v h'| := by
    rw [hω]; exact div_le_div_of_nonneg_right H.hlow (by positivity)
  rw [div_le_div_iff₀ (by positivity) hΔ0,one_mul,mul_pow]
  have key : 1 ≤ M^2 * (2^(2*R+4) * (freq n v h')^2) := by
    have hfs : ((2:ℝ)^s / 2^n)^2 ≤ (freq n v h')^2 := by
      rw [← sq_abs (freq n v h')]; exact pow_le_pow_left₀ (by positivity) hωsq 2
    have h2 : 1 ≤ M^2 * (2^(2*R) * ((2:ℝ)^s / 2^n)^2) := by
      have hM : (0:ℝ) < M := by positivity
      rw [div_pow,← mul_div_assoc,mul_div_assoc',le_div_iff₀ (by positivity),one_mul]
      have : ((2:ℝ)^n)^2 ≤ (M * 2^R * 2^s)^2 := pow_le_pow_left₀ (by positivity) hnM 2
      calc ((2:ℝ)^n)^2 ≤ (M * 2^R * 2^s)^2 := this
        _ = M^2 * (2^(2*R) * (2^s)^2) := by rw [pow_mul']; ring
    calc (1:ℝ) ≤ M^2 * (2^(2*R) * ((2:ℝ)^s / 2^n)^2) := h2
      _ ≤ M^2 * (2^(2*R) * (freq n v h')^2) := by gcongr
      _ ≤ M^2 * (2^(2*R+4) * (freq n v h')^2) := by
        gcongr
        · norm_num
        · omega
  nlinarith

end DiagHyp

/-! ### Freezing varying digits of `x` (Jensen) -/

theorem mh_split {n v : ℕ} {h' : ℤ} {VA T : Finset ℕ} (VB : Finset ℕ) (hT : T ⊆ VA)
    (x0 : ℤ) {xc : Finset ℕ} (hxc : Disjoint xc VA) (yc : Finset ℕ) :
    Mh n v h' VA VB x0 xc yc = 𝔼 a1 ∈ T.powerset, Mh n v h' (VA \ T) VB x0 (xc ∪ a1) yc := by
  unfold Mh
  conv_lhs => rw [← union_sdiff_of_subset hT]
  rw [expect_union disjoint_sdiff]
  refine expect_congr rfl fun a1 ha1 => expect_congr rfl fun a2 ha2 => ?_
  have hd1 : Disjoint a1 a2 := disjoint_of_subset_left (mem_powerset.mp ha1)
    (disjoint_of_subset_right (mem_powerset.mp ha2) disjoint_sdiff)
  have hd2 : Disjoint xc a1 := disjoint_of_subset_right ((mem_powerset.mp ha1).trans hT) hxc
  refine expect_congr rfl fun b _ => ?_
  rw [num_union_of_disjoint hd1,num_union_of_disjoint hd2]
  ring_nf

/-- Making some varying digits of `x` common can only increase the mean square. -/
theorem esm_mono (n R v : ℕ) (h' : ℤ) {VA T : Finset ℕ} (VB : Finset ℕ) (hT : T ⊆ VA)
    (hVA : VA ⊆ Ico R n) : Esm n R v h' VA VB ≤ Esm n R v h' (VA \ T) VB := by
  unfold Esm
  refine expect_le_expect fun J _ => expect_le_expect fun J' _ => ?_
  have hC : Ico R n \ (VA \ T) = (Ico R n \ VA) ∪ T := by
    ext i; simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨h1,h2⟩
      by_cases hi : i ∈ VA
      · exact Or.inr (by by_contra h; exact h2 ⟨hi,h⟩)
      · exact Or.inl ⟨h1,hi⟩
    · rintro (⟨h1,h2⟩ | h)
      · exact ⟨h1,fun h => h2 h.1⟩
      · exact ⟨mem_Ico.mpr (mem_Ico.mp (hVA (hT h))),fun h' => h'.2 h⟩
  have hdis : Disjoint (Ico R n \ VA) T :=
    disjoint_of_subset_right hT sdiff_disjoint
  rw [hC,expect_union hdis]
  refine expect_le_expect fun xc hxc => ?_
  have hxc' : Disjoint xc VA :=
    disjoint_of_subset_left (mem_powerset.mp hxc) sdiff_disjoint
  rw [expect_comm]
  refine expect_le_expect fun yc _ => ?_
  rw [mh_split VB hT _ hxc' yc]
  exact sq_norm_expect_le _ _

/-! ### Orthogonality for the full word -/

theorem cosProd_filter (V : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (θ : ℝ) :
    cosProd V θ = cosProd (V.filter p) θ * cosProd (V.filter fun j => ¬ p j) θ := by
  unfold cosProd; rw [prod_filter_mul_prod_filter_not]

theorem expect_yc_b {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {n : ℕ} {VB : Finset ℕ}
    (hVB : VB ⊆ range n) (f : ℝ → M) :
    𝔼 yc ∈ (range n \ VB).powerset, 𝔼 b ∈ VB.powerset, f ((num yc : ℝ) + num b) =
      𝔼 y ∈ (range n).powerset, f (num y) := by
  conv_rhs => rw [← sdiff_union_of_subset hVB]
  rw [expect_union sdiff_disjoint]
  refine expect_congr rfl fun yc hyc => expect_congr rfl fun b hb => ?_
  rw [num_union_of_disjoint (disjoint_of_subset_left (mem_powerset.mp hyc) sdiff_disjoint |>.mono_right
    (mem_powerset.mp hb))]

/-- `E_y |P(hy)|^2 = 2^{-A + D_v}` for uniform `y`. -/
theorem orth_full {n v : ℕ} {h' : ℤ} (hodd : Odd h') (VA : Finset ℕ) {VB : Finset ℕ}
    (hVB : VB ⊆ range n) :
    𝔼 yc ∈ (range n \ VB).powerset, 𝔼 b ∈ VB.powerset,
      cosProd VA (freq n v h' * ((num yc : ℝ) + num b))^2 =
        2^(VA.filter fun j => n ≤ j + v).card / 2^VA.card := by
  rw [expect_yc_b hVB (fun y => cosProd VA (freq n v h' * y)^2)]
  have hsplit (y : Finset ℕ) : cosProd VA (freq n v h' * num y) =
      cosProd (VA.filter fun j => j + v < n) (freq n v h' * (0 + num y)) := by
    rw [cosProd_filter VA (fun j => j + v < n),zero_add]
    have : cosProd (VA.filter fun j => ¬ j + v < n) (freq n v h' * num y) = 1 := by
      have := cosProd_top (T := VA.filter fun j => ¬ j + v < n) (n := n) (v := v) h'
        (fun j hj => by have := (mem_filter.mp hj).2; omega) (num y)
      simpa using this
    rw [this,mul_one]
  simp_rw [hsplit]
  rw [orth hodd (fun j hj => by
    have := (mem_filter.mp hj).2
    exact ⟨this,mem_range.mpr (by omega)⟩) 0]
  have hc := card_filter_add_card_filter_not (s := VA) (fun j => j + v < n)
  have he : (VA.filter fun j => ¬ j + v < n) = VA.filter fun j => n ≤ j + v := by
    ext j; simp only [mem_filter,not_lt]
  rw [he] at hc
  rw [← hc,pow_add]
  field_simp

/-! ### The pair kernel and Schur's test over `y` patterns -/

/-- The kernel produced by the smoothed low digits and the common digits of `x`
at a pair of `y` patterns. -/
def kp (n R v : ℕ) (h' : ℤ) (C b b' : Finset ℕ) : ℝ :=
  kern R (freq n v h' * ((num b : ℝ) - num b')) *
    cosProd C (freq n v h' * ((num b : ℝ) - num b'))

theorem kp_symm (n R v : ℕ) (h' : ℤ) (C b b' : Finset ℕ) :
    kp n R v h' C b b' = kp n R v h' C b' b := by
  unfold kp
  have : (num b' : ℝ) - num b = -((num b : ℝ) - num b') := by ring
  rw [this,mul_neg,kern_neg,cosProd_neg]

theorem kp_nonneg (n R v : ℕ) (h' : ℤ) (C b b' : Finset ℕ) : 0 ≤ kp n R v h' C b b' :=
  mul_nonneg (kern_nonneg _ _) (cosProd_nonneg _ _)

theorem kp_le_psi {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}
    (H : DiagHyp n R W0 L0 v s h' VA VB) (C : Finset ℕ) {b b' : Finset ℕ}
    (hb : b ⊆ VB) (hb' : b' ⊆ VB) :
    kp n R v h' C b b' ≤ psi (2^(W0 + (n - R - W0 - s))) ((num b : ℝ) - num b') := by
  unfold kp
  calc _ ≤ kern R (freq n v h' * ((num b : ℝ) - num b')) * 1 :=
        mul_le_mul_of_nonneg_left (cosProd_le_one _ _) (kern_nonneg _ _)
    _ ≤ _ := by rw [mul_one]; exact H.kern_le_psi hb hb'

theorem pair_schur (VB : Finset ℕ) (k : Finset ℕ → Finset ℕ → ℝ) (hk : ∀ b b', k b b' = k b' b)
    (hk0 : ∀ b b', 0 ≤ k b b') (α β : Finset ℕ → ℝ) (hα : ∀ b, 0 ≤ α b) {ρ : ℝ}
    (hρ : ∀ b ∈ VB.powerset, ∑ b' ∈ VB.powerset, k b b' * α b' ≤ ρ) :
    𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset, k b b' * (α b * β b) * (α b' * β b') ≤
      ρ / 2^VB.card * 𝔼 b ∈ VB.powerset, α b * β b^2 := by
  have h := schur VB.powerset k hk hk0 α β hα
  simp only [expect_eq_sum_div_card,card_powerset]
  push_cast
  rw [← sum_div,div_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ b ∈ VB.powerset, α b * β b^2 * ∑ b' ∈ VB.powerset, k b b' * α b' := h
    _ ≤ ∑ b ∈ VB.powerset, α b * β b^2 * ρ := sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hρ b hb) (mul_nonneg (hα b) (sq_nonneg _))
    _ = _ := by
      rw [← sum_mul]
      field_simp

/-! ### Cancellation from the block `J₀` of common `x` digits -/

/-- If two `y` patterns differ below `W₀+t`, the least differing position `i`
has its partner `n-1-v-i` in `J₀ = [n-W₀-t-v, n-W₀-v)`, and the average over a
common uniform digit there vanishes. -/
theorem cancel {n v W0 t : ℕ} {h' : ℤ} (hodd : Odd h') (hn : 0 < t → W0 + t + v ≤ n)
    {C : Finset ℕ} (hC : ∀ j, n ≤ j + v + W0 + t → j + v + W0 < n → j ∈ C)
    {b b' : Finset ℕ} (hb : ∀ i ∈ b, W0 ≤ i) (hb' : ∀ i ∈ b', W0 ≤ i)
    (hne : b.filter (· < W0 + t) ≠ b'.filter (· < W0 + t)) :
    cosProd C (freq n v h' * ((num b : ℝ) - num b')) = 0 := by
  have hbb : b ≠ b' := fun h => hne (by rw [h])
  obtain ⟨j,hj,hmin,m,hm,he⟩ := num_sub_odd hbb
  have hex : ∃ i ∈ symmDiff b b', i < W0 + t := by
    by_contra hcon
    simp only [not_exists,not_and,not_lt] at hcon
    apply hne
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨h1,h2⟩
      by_contra h3
      have := hcon i (mem_symmDiff.mpr (Or.inl ⟨h1,fun h => h3 ⟨h,h2⟩⟩))
      omega
    · rintro ⟨h1,h2⟩
      by_contra h3
      have := hcon i (mem_symmDiff.mpr (Or.inr ⟨h1,fun h => h3 ⟨h,h2⟩⟩))
      omega
  obtain ⟨i,hi,hit⟩ := hex
  have hji : j ≤ i := hmin i hi
  have hjW : W0 ≤ j := by
    rcases mem_symmDiff.mp hj with ⟨h1,_⟩ | ⟨h1,_⟩
    · exact hb j h1
    · exact hb' j h1
  have hn' := hn (by omega)
  have he' : ((num b : ℝ) - num b') = ((2^j * m : ℤ) : ℝ) := by exact_mod_cast he
  rw [he',← norm_avgE,avgE_eq_zero hodd hm (by omega) (hC _ (by omega) (by omega)),norm_zero]

/-! ### The middle factor and `Q_t` -/

theorem sum_mid_le {n v W0 t : ℕ} {h' : ℤ} (hodd : Odd h') (hn : W0 + t + v ≤ n)
    {Mi : Finset ℕ} (hMi : ∀ j ∈ Mi, n ≤ j + v + W0 + t ∧ j + v + W0 < n)
    {Vm : Finset ℕ} (hVm : Vm ⊆ Ico W0 (W0 + t)) (z : ℝ) :
    ∑ w ∈ Vm.powerset, cosProd Mi (freq n v h' * (z + num w)) ≤ Qbound t (t - Mi.card) := by
  set c := n - W0 - t - v with hc
  set V' := Mi.image (· - c) with hV'
  have hinj : Set.InjOn (· - c) (Mi : Set ℕ) := by
    intro a ha b hb hab
    have := (hMi a ha).1; have := (hMi b hb).1
    simp only at hab
    omega
  have hcard : V'.card = Mi.card := card_image_of_injOn hinj
  have hV'r : V' ⊆ range t := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have := hMi j hj
    exact mem_range.mpr (by omega)
  -- reindexing the middle positions from zero
  have hre (y : ℝ) : cosProd Mi (freq n v h' * y) = cosProd V' (h' * y / 2^(W0 + t)) := by
    rw [hV']
    unfold cosProd
    rw [prod_image hinj]
    refine prod_congr rfl fun j hj => ?_
    have hj' := hMi j hj
    have hexp : j - c + n = j + v + (W0 + t) := by omega
    have h2 : (2:ℝ)^(j - c) * 2^n = 2^j * 2^v * 2^(W0 + t) := by
      rw [← pow_add,← pow_add,← pow_add,hexp]
    have h3 : (2:ℝ)^(j - c) = 2^j * 2^v * 2^(W0 + t) / 2^n := by
      rw [eq_div_iff (by positivity),h2]
    have h4 : π * 2^j * (freq n v h' * y) = π * 2^(j - c) * (h' * y / 2^(W0 + t)) := by
      unfold freq; rw [h3]; field_simp
    rw [h4]
  -- patterns of `Vm` are multiples of `2^W₀` below `2^{W₀+t}`
  let φ : Finset ℕ → ℕ := fun w => num w / 2^W0
  have hφ (w : Finset ℕ) (hw : w ⊆ Vm) : num w = 2^W0 * φ w := by
    have : 2^W0 ∣ num w := pow_dvd_num fun i hi => (mem_Ico.mp (hVm (hw hi))).1
    exact (Nat.mul_div_cancel' this).symm
  have hφlt (w : Finset ℕ) (hw : w ⊆ Vm) : φ w < 2^t := by
    have h1 : num w < 2^(W0 + t) :=
      num_lt fun i hi => mem_range.mpr (mem_Ico.mp (hVm (hw hi))).2
    rw [hφ w hw,pow_add] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hφinj : Set.InjOn φ (Vm.powerset : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_powerset.mp ha; have hb' := mem_powerset.mp hb
    apply num_inj
    rw [hφ a ha',hφ b hb',hab]
  let g : ℕ → ℝ := fun q => cosProd V' (h' * ((q : ℝ) + z / 2^W0) / 2^t)
  have hg (w : Finset ℕ) (hw : w ∈ Vm.powerset) :
      cosProd Mi (freq n v h' * (z + num w)) = g (φ w) := by
    rw [hre]
    congr 1
    have : (num w : ℝ) = 2^W0 * (φ w : ℝ) := by exact_mod_cast hφ w (mem_powerset.mp hw)
    rw [this,pow_add]
    field_simp
    ring
  calc
    _ = ∑ w ∈ Vm.powerset, g (φ w) := sum_congr rfl hg
    _ = ∑ q ∈ Vm.powerset.image φ, g q := (sum_image hφinj).symm
    _ ≤ ∑ q ∈ range (2^t), g q := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => cosProd_nonneg _ _
      intro q hq
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
      exact mem_range.mpr (hφlt w (mem_powerset.mp hw))
    _ = gridSum t V' (h' * (z / 2^W0) / 2^t) := gridSum_odd t V' hodd _
    _ ≤ Qbound t (t - V'.card) := gridSum_le_Q hV'r _
    _ = _ := by rw [hcard]

/-! ### The four position classes of `x` -/

/-- Varying `x` positions below `J₀`. -/
def loSet (n v W0 t : ℕ) (VA : Finset ℕ) : Finset ℕ := VA.filter fun j => j + v + W0 + t < n
/-- Varying `x` positions in `J₀`. -/
def midSet (n v W0 t : ℕ) (VA : Finset ℕ) : Finset ℕ :=
  VA.filter fun j => n ≤ j + v + W0 + t ∧ j + v + W0 < n
/-- Varying `x` positions above `J₀` and below the top `v`. -/
def hiSet (n v W0 : ℕ) (VA : Finset ℕ) : Finset ℕ :=
  VA.filter fun j => n ≤ j + v + W0 ∧ j + v < n
/-- The top `v` positions, which are inactive: `D_v` is their number. -/
def topSet (n v : ℕ) (VA : Finset ℕ) : Finset ℕ := VA.filter fun j => n ≤ j + v

theorem cosProd_four (n v W0 t : ℕ) (VA : Finset ℕ) (θ : ℝ) :
    cosProd VA θ = cosProd (midSet n v W0 t VA) θ * (cosProd (loSet n v W0 t VA) θ *
      cosProd (hiSet n v W0 VA) θ * cosProd (topSet n v VA) θ) := by
  unfold cosProd midSet loSet hiSet topSet
  simp only [prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp

theorem card_four (n v W0 t : ℕ) (VA : Finset ℕ) :
    (loSet n v W0 t VA).card + (midSet n v W0 t VA).card + (hiSet n v W0 VA).card +
      (topSet n v VA).card = VA.card := by
  unfold midSet loSet hiSet topSet
  simp only [card_eq_sum_ones,sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

theorem filter_union_lo {b1 b2 : Finset ℕ} {m : ℕ} (h1 : ∀ i ∈ b1, i < m)
    (h2 : ∀ i ∈ b2, m ≤ i) : (b1 ∪ b2).filter (· < m) = b1 := by
  ext i; simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨h | h,hi⟩
    · exact h
    · exact absurd (h2 i h) (by omega)
  · intro h; exact ⟨Or.inl h,h1 i h⟩

theorem disjoint_lo_hi {b1 b2 : Finset ℕ} {m : ℕ} (h1 : ∀ i ∈ b1, i < m)
    (h2 : ∀ i ∈ b2, m ≤ i) : Disjoint b1 b2 :=
  disjoint_left.mpr fun {i} hi hi' => absurd (h2 i hi') (by have := h1 i hi; omega)

/-! ### First case: few varying `x` digits in `J₀` (Jensen freezing) -/

/-- If the varying digits of `x` in `J₀` are frozen, any two `y` patterns that
differ below `W₀+t` cancel, and the remaining rows are bounded. Result:
`E_sm |M_h|^2 ≤ 7 · 2^{-S + D_v + a_t}`. -/
theorem caseA {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}
    (H : DiagHyp n R W0 L0 v s h' VA VB) :
    Esm n R v h' VA VB ≤ 7 * 2^(topSet n v VA).card *
      2^(midSet n v W0 (n - R - W0 - s) VA).card / (2^VB.card * 2^VA.card) := by
  set t := n - R - W0 - s with ht
  set Mi := midSet n v W0 t VA with hMidef
  have hMiVA : Mi ⊆ VA := filter_subset _ _
  set VA' := VA \ Mi with hVA'
  set C := Ico R n \ VA' with hCdef
  have hv := H.v_le_s
  have hC : ∀ j, n ≤ j + v + W0 + t → j + v + W0 < n → j ∈ C := by
    intro j h1 h2
    refine mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun hj => ?_⟩
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h1,h2⟩)
  have hn : 0 < t → W0 + t + v ≤ n := by intro; omega
  have hrow : ∀ b ∈ VB.powerset,
      ∑ b' ∈ VB.powerset, kp n R v h' C b b' * (fun _ => (1:ℝ)) b' ≤ 7 := by
    intro b hb
    have hb' := mem_powerset.mp hb
    simp only [mul_one]
    rw [sum_split VB (W0 + t)]
    set blo := b.filter (· < W0 + t) with hblodef
    have hblo : blo ∈ (VB.filter (· < W0 + t)).powerset :=
      mem_powerset.mpr (filter_subset_filter _ hb')
    rw [sum_eq_single_of_mem blo hblo]
    · have hlo : ∀ i ∈ blo, i < W0 + t := fun i hi => (mem_filter.mp hi).2
      calc ∑ b2 ∈ (VB.filter (W0 + t ≤ ·)).powerset, kp n R v h' C b (blo ∪ b2)
          ≤ ∑ b2 ∈ (VB.filter (W0 + t ≤ ·)).powerset,
              psi (2^(W0 + t)) (((num b : ℝ) - num blo) - num b2) := by
            refine sum_le_sum fun b2 hb2 => ?_
            have hb2' := mem_powerset.mp hb2
            have hhi : ∀ i ∈ b2, W0 + t ≤ i := fun i hi => (mem_filter.mp (hb2' hi)).2
            have := kp_le_psi H C hb' (b' := blo ∪ b2)
              (union_subset ((filter_subset _ b).trans hb') (hb2'.trans (filter_subset _ VB)))
            rwa [num_union_of_disjoint (disjoint_lo_hi hlo hhi),← sub_sub] at this
        _ ≤ 7 := row_patterns (fun i hi => (mem_filter.mp hi).2) _
    · intro b1 hb1 hne
      refine sum_eq_zero fun b2 hb2 => ?_
      have hb1' := mem_powerset.mp hb1
      have hb2' := mem_powerset.mp hb2
      have h1 : ∀ i ∈ b1, i < W0 + t := fun i hi => (mem_filter.mp (hb1' hi)).2
      have h2 : ∀ i ∈ b2, W0 + t ≤ i := fun i hi => (mem_filter.mp (hb2' hi)).2
      have hsub : b1 ∪ b2 ⊆ VB :=
        union_subset (hb1'.trans (filter_subset _ _)) (hb2'.trans (filter_subset _ _))
      unfold kp
      rw [cancel H.hodd hn hC (H.VB_ge hb') (H.VB_ge hsub)
        (by rw [filter_union_lo h1 h2]; exact fun h => hne h.symm),mul_zero]
  have hyc : ∀ yc : Finset ℕ,
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset, kp n R v h' C b b' *
        cosProd VA' (freq n v h' * ((num yc : ℝ) + num b)) *
          cosProd VA' (freq n v h' * ((num yc : ℝ) + num b')) ≤
        7 / 2^VB.card * 𝔼 b ∈ VB.powerset, cosProd VA' (freq n v h' * ((num yc : ℝ) + num b))^2 := by
    intro yc
    have := pair_schur VB (kp n R v h' C) (kp_symm n R v h' C) (kp_nonneg n R v h' C)
      (fun _ => 1) (fun b => cosProd VA' (freq n v h' * ((num yc : ℝ) + num b)))
      (fun _ => zero_le_one) hrow
    simpa only [one_mul] using this
  have htop : VA'.filter (fun j => n ≤ j + v) = topSet n v VA := by
    ext j
    simp only [hVA',hMidef,midSet,topSet,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨h1,_⟩,h2⟩; exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩; exact ⟨⟨h1,fun ⟨_,_,h⟩ => by omega⟩,h2⟩
  have hcardA : VA'.card + Mi.card = VA.card := card_sdiff_add_card_eq_card hMiVA
  calc Esm n R v h' VA VB ≤ Esm n R v h' VA' VB := esm_mono n R v h' VB hMiVA H.hVA
    _ ≤ _ := esm_le_pair n R v h' VA' VB
    _ ≤ 𝔼 yc ∈ (range n \ VB).powerset, 7 / 2^VB.card *
          𝔼 b ∈ VB.powerset, cosProd VA' (freq n v h' * ((num yc : ℝ) + num b))^2 :=
        expect_le_expect fun yc _ => hyc yc
    _ = 7 / 2^VB.card * (2^(VA'.filter fun j => n ≤ j + v).card / 2^VA'.card) := by
        rw [← mul_expect,orth_full H.hodd VA' H.VB_range]
    _ = _ := by
        rw [htop,← hcardA,pow_add]
        field_simp

/-! ### Second case: both counts large, via `Q_t` -/

theorem num_mul_pow {w : Finset ℕ} {m : ℕ} (hw : ∀ i ∈ w, m ≤ i) :
    ∃ q : ℤ, (num w : ℝ) = 2^m * q := by
  obtain ⟨q,hq⟩ := pow_dvd_num hw
  exact ⟨q,by rw [hq]; push_cast; ring⟩

/-- Over uniform `y`, the product of the middle factor and the squares of the
lower and upper factors averages to at most `Q_t 2^{-t-a_- -a_+}`. -/
theorem caseB_avg {n v W0 t : ℕ} {h' : ℤ} (hodd : Odd h') (hn : W0 + t + v ≤ n)
    (VA : Finset ℕ) :
    𝔼 y ∈ (range n).powerset, cosProd (midSet n v W0 t VA) (freq n v h' * num y) *
      (cosProd (loSet n v W0 t VA) (freq n v h' * num y) *
        cosProd (hiSet n v W0 VA) (freq n v h' * num y) *
          cosProd (topSet n v VA) (freq n v h' * num y))^2 ≤
      Qbound t (t - (midSet n v W0 t VA).card) /
        (2^t * 2^(loSet n v W0 t VA).card * 2^(hiSet n v W0 VA).card) := by
  set Mi := midSet n v W0 t VA
  set Lo := loSet n v W0 t VA
  set Hi := hiSet n v W0 VA
  set To := topSet n v VA
  set m := W0 + t with hm
  have hTo : ∀ z : ℕ, cosProd To (freq n v h' * (z : ℝ)) = 1 := by
    intro z
    have := cosProd_top (T := To) (n := n) (v := v) h'
      (fun j hj => by have := (mem_filter.mp hj).2; omega) (z : ℤ)
    simpa using this
  have hMs : ∀ (y : ℝ) (w : Finset ℕ), (∀ i ∈ w, m ≤ i) →
      cosProd Mi (freq n v h' * (y + num w)) = cosProd Mi (freq n v h' * y) := by
    intro y w hw
    obtain ⟨q,hq⟩ := num_mul_pow hw
    rw [hq]
    exact cosProd_shift h' (fun j hj => by have := (mem_filter.mp hj).2; omega) y q
  have hHs : ∀ (y : ℝ) (w : Finset ℕ), (∀ i ∈ w, W0 ≤ i) →
      cosProd Hi (freq n v h' * (y + num w)) = cosProd Hi (freq n v h' * y) := by
    intro y w hw
    obtain ⟨q,hq⟩ := num_mul_pow hw
    rw [hq]
    exact cosProd_shift h' (fun j hj => by have := (mem_filter.mp hj).2; omega) y q
  have hMi : ∀ j ∈ Mi, n ≤ j + v + W0 + t ∧ j + v + W0 < n := fun j hj => (mem_filter.mp hj).2
  simp only [hTo,mul_one]
  have hsplit : range n = range m ∪ Ico m n := by
    rw [range_eq_Ico,range_eq_Ico,Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdisj : Disjoint (range m) (Ico m n) := by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit,expect_union hdisj]
  -- integrate the high digits of `y` against the lower factor
  have hstep1 : ∀ y1 ∈ (range m).powerset,
      𝔼 y2 ∈ (Ico m n).powerset, cosProd Mi (freq n v h' * (num (y1 ∪ y2) : ℝ)) *
        (cosProd Lo (freq n v h' * (num (y1 ∪ y2) : ℝ)) *
          cosProd Hi (freq n v h' * (num (y1 ∪ y2) : ℝ)))^2 =
      cosProd Mi (freq n v h' * (num y1 : ℝ)) * cosProd Hi (freq n v h' * (num y1 : ℝ))^2 *
        (1 / 2^Lo.card) := by
    intro y1 hy1
    have hy1' : ∀ i ∈ y1, i < m := fun i hi => mem_range.mp (mem_powerset.mp hy1 hi)
    have hc : ∀ y2 ∈ (Ico m n).powerset,
        cosProd Mi (freq n v h' * (num (y1 ∪ y2) : ℝ)) *
          (cosProd Lo (freq n v h' * (num (y1 ∪ y2) : ℝ)) *
            cosProd Hi (freq n v h' * (num (y1 ∪ y2) : ℝ)))^2 =
        cosProd Mi (freq n v h' * (num y1 : ℝ)) * cosProd Hi (freq n v h' * (num y1 : ℝ))^2 *
          cosProd Lo (freq n v h' * ((num y1 : ℝ) + num y2))^2 := by
      intro y2 hy2
      have hy2' : ∀ i ∈ y2, m ≤ i := fun i hi => (mem_Ico.mp (mem_powerset.mp hy2 hi)).1
      rw [num_union_of_disjoint (disjoint_lo_hi hy1' hy2'),hMs _ _ hy2',
        hHs _ _ fun i hi => by have := hy2' i hi; omega]
      ring
    rw [expect_congr rfl hc,← mul_expect,orth hodd (fun j hj => by
      have := (mem_filter.mp hj).2
      exact ⟨by omega,mem_Ico.mpr ⟨by omega,by omega⟩⟩)]
  rw [expect_congr rfl hstep1,← expect_mul]
  -- split the remaining digits at `W₀`
  have hsplit2 : range m = range W0 ∪ Ico W0 m := by
    rw [range_eq_Ico,range_eq_Ico,Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hdisj2 : Disjoint (range W0) (Ico W0 m) := by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit2,expect_union hdisj2]
  have hstep2 : ∀ z ∈ (range W0).powerset,
      𝔼 w ∈ (Ico W0 m).powerset, cosProd Mi (freq n v h' * (num (z ∪ w) : ℝ)) *
        cosProd Hi (freq n v h' * (num (z ∪ w) : ℝ))^2 ≤
      cosProd Hi (freq n v h' * (0 + num z))^2 * (Qbound t (t - Mi.card) / 2^t) := by
    intro z hz
    have hz' : ∀ i ∈ z, i < W0 := fun i hi => mem_range.mp (mem_powerset.mp hz hi)
    have hc : ∀ w ∈ (Ico W0 m).powerset,
        cosProd Mi (freq n v h' * (num (z ∪ w) : ℝ)) *
          cosProd Hi (freq n v h' * (num (z ∪ w) : ℝ))^2 =
        cosProd Hi (freq n v h' * (0 + num z))^2 *
          cosProd Mi (freq n v h' * ((num z : ℝ) + num w)) := by
      intro w hw
      have hw' : ∀ i ∈ w, W0 ≤ i := fun i hi => (mem_Ico.mp (mem_powerset.mp hw hi)).1
      rw [num_union_of_disjoint (disjoint_lo_hi hz' hw'),hHs _ _ hw',zero_add]
      ring
    rw [expect_congr rfl hc,← mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [expect_eq_sum_div_card,card_powerset,Nat.card_Ico]
    have : m - W0 = t := by omega
    rw [this]
    push_cast
    exact div_le_div_of_nonneg_right (sum_mid_le hodd hn hMi (subset_refl _) _) (by positivity)
  calc
    _ ≤ (𝔼 z ∈ (range W0).powerset, cosProd Hi (freq n v h' * (0 + num z))^2 *
          (Qbound t (t - Mi.card) / 2^t)) * (1 / 2^Lo.card) := by
        refine mul_le_mul_of_nonneg_right (expect_le_expect hstep2) (by positivity)
    _ = 1 / 2^Hi.card * (Qbound t (t - Mi.card) / 2^t) * (1 / 2^Lo.card) := by
        rw [← expect_mul,orth hodd (fun j hj => by
          have := (mem_filter.mp hj).2
          exact ⟨by omega,mem_range.mpr (by omega)⟩)]
    _ = _ := by field_simp

/-- When both counts are large: `E_sm |M_h|^2 ≤ 7 Q_t^2 2^{-S + D_v + a_t - t}`. -/
theorem caseB {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}
    (H : DiagHyp n R W0 L0 v s h' VA VB) (ht0 : 0 < n - R - W0 - s) :
    Esm n R v h' VA VB ≤
      7 * Qbound (n - R - W0 - s) ((n - R - W0 - s) -
          (midSet n v W0 (n - R - W0 - s) VA).card)^2 *
        2^(topSet n v VA).card * 2^(midSet n v W0 (n - R - W0 - s) VA).card /
          (2^VB.card * 2^VA.card * 2^(n - R - W0 - s)) := by
  set t := n - R - W0 - s with ht
  have hv := H.v_le_s
  have hn : W0 + t + v ≤ n := by omega
  set Mi := midSet n v W0 t VA with hMidef
  set Lo := loSet n v W0 t VA
  set Hi := hiSet n v W0 VA
  set To := topSet n v VA
  set Q := Qbound t (t - Mi.card) with hQ
  set C := Ico R n \ VA
  have hMi : ∀ j ∈ Mi, n ≤ j + v + W0 + t ∧ j + v + W0 < n := fun j hj => (mem_filter.mp hj).2
  have hMs : ∀ (y : ℝ) (w : Finset ℕ), (∀ i ∈ w, W0 + t ≤ i) →
      cosProd Mi (freq n v h' * (y + num w)) = cosProd Mi (freq n v h' * y) := by
    intro y w hw
    obtain ⟨q,hq⟩ := num_mul_pow hw
    rw [hq]
    exact cosProd_shift h' (fun j hj => by have := hMi j hj; omega) y q
  have hrow : ∀ yc : Finset ℕ, ∀ b ∈ VB.powerset, ∑ b' ∈ VB.powerset, kp n R v h' C b b' *
      (fun b => cosProd Mi (freq n v h' * ((num yc : ℝ) + num b))) b' ≤ 7 * Q := by
    intro yc b hb
    have hb' := mem_powerset.mp hb
    simp only
    calc _ ≤ ∑ b' ∈ VB.powerset, psi (2^(W0 + t)) ((num b : ℝ) - num b') *
            cosProd Mi (freq n v h' * ((num yc : ℝ) + num b')) :=
          sum_le_sum fun b' hb'' => mul_le_mul_of_nonneg_right
            (kp_le_psi H C hb' (mem_powerset.mp hb'')) (cosProd_nonneg _ _)
      _ = ∑ b1 ∈ (VB.filter (· < W0 + t)).powerset,
            cosProd Mi (freq n v h' * ((num yc : ℝ) + num b1)) *
              ∑ b2 ∈ (VB.filter (W0 + t ≤ ·)).powerset,
                psi (2^(W0 + t)) (((num b : ℝ) - num b1) - num b2) := by
          rw [sum_split VB (W0 + t)]
          refine sum_congr rfl fun b1 hb1 => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b2 hb2 => ?_
          have h1 : ∀ i ∈ b1, i < W0 + t := fun i hi => (mem_filter.mp (mem_powerset.mp hb1 hi)).2
          have h2 : ∀ i ∈ b2, W0 + t ≤ i := fun i hi => (mem_filter.mp (mem_powerset.mp hb2 hi)).2
          rw [num_union_of_disjoint (disjoint_lo_hi h1 h2),← sub_sub,← add_assoc,hMs _ _ h2]
          ring
      _ ≤ ∑ b1 ∈ (VB.filter (· < W0 + t)).powerset,
            cosProd Mi (freq n v h' * ((num yc : ℝ) + num b1)) * 7 :=
          sum_le_sum fun b1 _ => mul_le_mul_of_nonneg_left
            (row_patterns (fun i hi => (mem_filter.mp hi).2) _) (cosProd_nonneg _ _)
      _ = 7 * ∑ b1 ∈ (VB.filter (· < W0 + t)).powerset,
            cosProd Mi (freq n v h' * ((num yc : ℝ) + num b1)) := by
          rw [← sum_mul,mul_comm]
      _ ≤ 7 * Q := by
          refine mul_le_mul_of_nonneg_left (sum_mid_le H.hodd hn hMi ?_ _) (by norm_num)
          intro i hi
          have := mem_filter.mp hi
          exact mem_Ico.mpr ⟨(mem_Ico.mp (H.hVB this.1)).1,this.2⟩
  have hyc : ∀ yc : Finset ℕ,
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset, kp n R v h' C b b' *
        cosProd VA (freq n v h' * ((num yc : ℝ) + num b)) *
          cosProd VA (freq n v h' * ((num yc : ℝ) + num b')) ≤
        7 * Q / 2^VB.card * 𝔼 b ∈ VB.powerset,
          cosProd Mi (freq n v h' * ((num yc : ℝ) + num b)) *
            (cosProd Lo (freq n v h' * ((num yc : ℝ) + num b)) *
              cosProd Hi (freq n v h' * ((num yc : ℝ) + num b)) *
                cosProd To (freq n v h' * ((num yc : ℝ) + num b)))^2 := by
    intro yc
    have := pair_schur VB (kp n R v h' C) (kp_symm n R v h' C) (kp_nonneg n R v h' C)
      (fun b => cosProd Mi (freq n v h' * ((num yc : ℝ) + num b)))
      (fun b => cosProd Lo (freq n v h' * ((num yc : ℝ) + num b)) *
              cosProd Hi (freq n v h' * ((num yc : ℝ) + num b)) *
                cosProd To (freq n v h' * ((num yc : ℝ) + num b)))
      (fun _ => cosProd_nonneg _ _) (hrow yc)
    simp only [cosProd_four n v W0 t VA]
    exact this
  have hcard : Lo.card + Mi.card + Hi.card + To.card = VA.card := card_four n v W0 t VA
  have hQ0 : 0 ≤ Q := by rw [hQ]; unfold Qbound; positivity
  calc Esm n R v h' VA VB ≤ _ := esm_le_pair n R v h' VA VB
    _ ≤ 𝔼 yc ∈ (range n \ VB).powerset, 7 * Q / 2^VB.card * 𝔼 b ∈ VB.powerset,
          cosProd Mi (freq n v h' * ((num yc : ℝ) + num b)) *
            (cosProd Lo (freq n v h' * ((num yc : ℝ) + num b)) *
              cosProd Hi (freq n v h' * ((num yc : ℝ) + num b)) *
                cosProd To (freq n v h' * ((num yc : ℝ) + num b)))^2 :=
        expect_le_expect fun yc _ => hyc yc
    _ = 7 * Q / 2^VB.card * 𝔼 y ∈ (range n).powerset,
          cosProd Mi (freq n v h' * (num y : ℝ)) *
            (cosProd Lo (freq n v h' * (num y : ℝ)) * cosProd Hi (freq n v h' * (num y : ℝ)) *
              cosProd To (freq n v h' * (num y : ℝ)))^2 := by
        rw [← mul_expect]
        congr 1
        exact expect_yc_b H.VB_range (fun y => cosProd Mi (freq n v h' * y) *
          (cosProd Lo (freq n v h' * y) * cosProd Hi (freq n v h' * y) *
            cosProd To (freq n v h' * y))^2)
    _ ≤ 7 * Q / 2^VB.card * (Q / (2^t * 2^Lo.card * 2^Hi.card)) :=
        mul_le_mul_of_nonneg_left (caseB_avg H.hodd hn VA) (by positivity)
    _ = _ := by
        rw [← hcard]
        simp only [pow_add]
        field_simp

/-! ### Lemma (Diagonal estimate), equation (11) -/

theorem card_mid_le (n v W0 t : ℕ) (VA : Finset ℕ) : (midSet n v W0 t VA).card ≤ t := by
  have h : midSet n v W0 t VA ⊆ Ico (n - W0 - t - v) (n - W0 - v) := by
    intro j hj
    have := (mem_filter.mp hj).2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have := card_le_card h
  rw [Nat.card_Ico] at this
  omega

theorem rpow_split (D t A B : ℕ) :
    (2:ℝ)^((D : ℝ) + (1 - 1/100) * t - ((A : ℝ) + B)) =
      2^D * 2^((1 - 1/100) * (t : ℝ)) / (2^B * 2^A) := by
  rw [Real.rpow_sub (by norm_num),Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),
    Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast,mul_comm ((2:ℝ)^A)]

/-- **Lemma (Diagonal estimate)**, equation (11) with `δ = 1/100`: for
`h = 2^v h'` with `h'` odd and `2^s ≤ |h| < 2^{s+1}`, `t = (n-R-W₀-s)_+`, the
smoothed mean square satisfies
`E_sm |M_h|^2 ≤ 75712 · 2^{-S + D_v + (1-δ) t}` with `S = |VA| + |VB|` and
`D_v = |VA ∩ [n-v,n)|`. -/
theorem diag_estimate {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}
    (H : DiagHyp n R W0 L0 v s h' VA VB) :
    Esm n R v h' VA VB ≤ 75712 * (2:ℝ)^(((topSet n v VA).card : ℝ) +
      (1 - 1/100) * ((n - R - W0 - s : ℕ) : ℝ) - ((VA.card : ℝ) + VB.card)) := by
  set t := n - R - W0 - s with ht
  set a := (midSet n v W0 t VA).card with ha
  set D := (topSet n v VA).card
  have hat : a ≤ t := card_mid_le n v W0 t VA
  rw [rpow_split]
  have hP : (0:ℝ) < 2^VB.card * 2^VA.card := by positivity
  by_cases hB : 0 < t ∧ 100 * (t - a) ≤ t
  · have h1 := caseB H hB.1
    have hQ := Qbound_small hB.2
    have hQ0 : 0 ≤ Qbound t (t - a) := by unfold Qbound; positivity
    have h2 : Qbound t (t - a)^2 ≤ 104^2 * (2:ℝ)^((22/100 : ℝ) * t) := by
      calc Qbound t (t - a)^2 ≤ (104 * (2:ℝ)^((11/100 : ℝ) * t))^2 :=
            pow_le_pow_left₀ hQ0 hQ 2
        _ = 104^2 * (2:ℝ)^((22/100 : ℝ) * t) := by
            rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
            congr 2; push_cast; ring
    have h3 : (2:ℝ)^a ≤ 2^t := pow_le_pow_right₀ (by norm_num) hat
    have h4 : (2:ℝ)^((22/100 : ℝ) * t) ≤ 2^((1 - 1/100) * (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0:ℝ) ≤ t := Nat.cast_nonneg t
        nlinarith)
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h5 : 7 * Qbound t (t - a)^2 * 2^D * 2^a ≤
        75712 * 2^D * 2^((1 - 1/100) * (t : ℝ)) * 2^t := by
      calc 7 * Qbound t (t - a)^2 * 2^D * 2^a
          ≤ 7 * (104^2 * (2:ℝ)^((22/100 : ℝ) * t)) * 2^D * 2^t := by gcongr
        _ ≤ 7 * (104^2 * (2:ℝ)^((1 - 1/100) * (t : ℝ))) * 2^D * 2^t := by gcongr
        _ = _ := by ring
    calc 7 * Qbound t (t - a)^2 * 2^D * 2^a
        ≤ 75712 * 2^D * 2^((1 - 1/100) * (t : ℝ)) * 2^t := h5
      _ = 75712 * (2^D * 2^((1 - 1/100) * (t : ℝ)) / (2^VB.card * 2^VA.card)) *
            (2^VB.card * 2^VA.card * 2^t) := by
          field_simp
  · have h1 := caseA H
    have hat' : (a : ℝ) ≤ (1 - 1/100) * t := by
      have : 100 * a ≤ 99 * t := by
        by_cases ht0 : t = 0
        · omega
        · have : ¬ 100 * (t - a) ≤ t := fun h => hB ⟨by omega,h⟩
          omega
      have : (100 * a : ℝ) ≤ 99 * t := by exact_mod_cast this
      linarith
    have h3 : (2:ℝ)^a ≤ 2^((1 - 1/100) * (t : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hat'
    refine h1.trans ?_
    rw [div_le_iff₀ hP]
    calc 7 * (2:ℝ)^D * 2^a ≤ 7 * 2^D * 2^((1 - 1/100) * (t : ℝ)) := by gcongr
      _ ≤ 75712 * 2^D * 2^((1 - 1/100) * (t : ℝ)) := by gcongr; norm_num
      _ = _ := by field_simp

/-- Lemma (Diagonal estimate) for the original mean square: the smoothing of
the low digits costs a factor four. -/
theorem diag_estimate_raw {n R W0 L0 v s : ℕ} {h' : ℤ} {VA VB : Finset ℕ}
    (H : DiagHyp n R W0 L0 v s h' VA VB) :
    Eraw n R v h' VA VB ≤ 4 * 75712 * (2:ℝ)^(((topSet n v VA).card : ℝ) +
      (1 - 1/100) * ((n - R - W0 - s : ℕ) : ℝ) - ((VA.card : ℝ) + VB.card)) := by
  rw [mul_assoc]
  exact (eraw_le n R v h' VA VB).trans
    (mul_le_mul_of_nonneg_left (diag_estimate H) (by norm_num))

end SixFifths
