module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.MeanInequalities

/-! Sums of products of `|cos(π 2^i θ)|` over translated dyadic grids.
This is the bound on `Q_t` in the diagonal estimate: a full run of `k`
positions costs `k+2` on a grid of `2^k` points, a missing position costs
two, and the arithmetic-geometric mean inequality collects the runs. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset Real
open scoped BigOperators

/-- Modulus of the average of `e(x θ)` over the uniform words supported on `V`. -/
def cosProd (V : Finset ℕ) (θ : ℝ) : ℝ := ∏ i ∈ V, |cos (π * 2^i * θ)|

/-- Sum over the translated grid `β + j 2^{-t}`, `0 ≤ j < 2^t`. -/
def gridSum (t : ℕ) (V : Finset ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ range (2^t), cosProd V (β + j / 2^t)

theorem cosProd_nonneg (V : Finset ℕ) (θ : ℝ) : 0 ≤ cosProd V θ :=
  prod_nonneg fun _ _ => abs_nonneg _

theorem cosProd_le_one (V : Finset ℕ) (θ : ℝ) : cosProd V θ ≤ 1 :=
  prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _

theorem gridSum_nonneg (t : ℕ) (V : Finset ℕ) (β : ℝ) : 0 ≤ gridSum t V β :=
  sum_nonneg fun _ _ => cosProd_nonneg _ _

theorem abs_cos_shift (x : ℝ) (m : ℤ) : |cos (x + m * π)| = |cos x| := by
  rw [cos_add_int_mul_pi,abs_mul,abs_neg_one_zpow,one_mul]

theorem cosProd_add_int (V : Finset ℕ) (θ : ℝ) (m : ℤ) :
    cosProd V (θ + m) = cosProd V θ := by
  unfold cosProd
  refine prod_congr rfl fun i _ => ?_
  rw [show π * 2^i * (θ + m) = π * 2^i * θ + ((2^i * m : ℤ) : ℝ) * π by push_cast; ring,
    abs_cos_shift]

theorem gridSum_step (t : ℕ) (V : Finset ℕ) (β : ℝ) :
    gridSum t V (β + 1/2^t) = gridSum t V β := by
  unfold gridSum
  have hM : (2:ℝ)^t ≠ 0 := by positivity
  have h := sum_range_succ' (fun j : ℕ => cosProd V (β + j/2^t)) (2^t)
  rw [sum_range_succ] at h
  have e1 : cosProd V (β + ((2^t : ℕ) : ℝ)/2^t) = cosProd V (β + ((0:ℕ):ℝ)/2^t) := by
    push_cast
    rw [div_self hM,zero_div,add_zero]
    simpa using cosProd_add_int V β 1
  have e2 : ∀ j : ℕ, cosProd V (β + 1/2^t + j/2^t) =
      cosProd V (β + ((j+1 : ℕ) : ℝ)/2^t) := by
    intro j; congr 1; push_cast; ring
  simp_rw [e2]
  linarith

theorem gridSum_shift_nat (t : ℕ) (V : Finset ℕ) (β : ℝ) (b : ℕ) :
    gridSum t V (β + b/2^t) = gridSum t V β := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show β + ((b+1 : ℕ) : ℝ)/2^t = (β + b/2^t) + 1/2^t by push_cast; ring,
      gridSum_step,ih]

theorem gridSum_shift (t : ℕ) (V : Finset ℕ) (β : ℝ) (b : ℤ) :
    gridSum t V (β + b/2^t) = gridSum t V β := by
  obtain ⟨b,rfl | rfl⟩ := Int.eq_nat_or_neg b
  · rw [Int.cast_natCast]
    exact gridSum_shift_nat t V β b
  · have h := gridSum_shift_nat t V (β + ((-(b:ℤ) : ℤ) : ℝ)/2^t) b
    rw [← h]
    congr 1
    push_cast
    ring

/-! ### A full run -/

theorem sin_two_pow_mul (x : ℝ) (k : ℕ) :
    sin (2^k * x) = 2^k * sin x * ∏ l ∈ range k, cos (2^l * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,pow_succ,mul_comm (2^k : ℝ) 2,mul_assoc,sin_two_mul,ih]
    ring

theorem run_mul_sin (k : ℕ) (θ : ℝ) :
    cosProd (range k) θ * (2^k * |sin (π * θ)|) ≤ 1 := by
  have h := sin_two_pow_mul (π * θ) k
  have hc : cosProd (range k) θ = |∏ l ∈ range k, cos (2^l * (π * θ))| := by
    unfold cosProd
    rw [abs_prod]
    refine prod_congr rfl fun l _ => ?_
    ring_nf
  rw [hc]
  calc
    _ = |sin (2^k * (π * θ))| := by
      rw [h,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
      ring
    _ ≤ 1 := abs_sin_le_one _

theorem sin_pi_lower {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    2 * min θ (1 - θ) ≤ sin (π * θ) := by
  rcases le_total θ (1/2) with h | h
  · have hs := mul_le_sin (x := π * θ) (by positivity) (by nlinarith [pi_pos])
    have : 2 / π * (π * θ) = 2 * θ := by field_simp
    rw [this] at hs
    exact le_trans (by nlinarith [min_le_left θ (1-θ)]) hs
  · have hs := mul_le_sin (x := π * (1 - θ)) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    have : 2 / π * (π * (1 - θ)) = 2 * (1 - θ) := by field_simp
    rw [this,show π * (1 - θ) = π - π * θ by ring,sin_pi_sub] at hs
    exact le_trans (by nlinarith [min_le_right θ (1-θ)]) hs

/-- Weights of the two points nearest zero and of the reciprocal distances. -/
def hw (u : ℕ) : ℝ := if u = 0 then 1 else 1 / (2 * u)

theorem hw_nonneg (u : ℕ) : 0 ≤ hw u := by
  unfold hw; split <;> positivity

theorem hw_sum (k : ℕ) : ∑ u ∈ range (2^k), hw u ≤ 1 + k / 2 := by
  induction k with
  | zero => simp [hw]
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have hb : ∑ x ∈ range (2^k), hw (2^k + x) ≤ 1/2 := by
      calc
        _ ≤ ∑ x ∈ range (2^k), (1 / (2 * 2^k) : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          have hp : (0:ℝ) < 2^k := by positivity
          have hne : 2^k + x ≠ 0 := by positivity
          simp only [hw,hne,ite_false]
          push_cast
          gcongr
          linarith [(Nat.cast_nonneg x : (0:ℝ) ≤ x)]
        _ = 1/2 := by
          rw [sum_const,card_range,nsmul_eq_mul]
          push_cast
          field_simp
    push_cast
    linarith

theorem run_term {k m : ℕ} (hm : m < 2^k) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    cosProd (range k) ((m + φ) / 2^k) ≤ hw m + hw (2^k - 1 - m) := by
  have hle := cosProd_le_one (range k) ((m + φ) / 2^k)
  have hn0 := hw_nonneg m
  have hn1 := hw_nonneg (2^k - 1 - m)
  have hw0 : hw 0 = 1 := by simp [hw]
  by_cases hm0 : m = 0
  · subst hm0; linarith
  by_cases hm1 : 2^k - 1 - m = 0
  · rw [hm1]; linarith
  -- interior point: 1 ≤ m ≤ 2^k - 2
  have hP : (0:ℝ) < 2^k := by positivity
  have hmk : ((2^k - 1 - m : ℕ) : ℝ) = 2^k - 1 - m := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  set θ := (m + φ) / 2^k with hθ
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  have hcr : (1:ℝ) ≤ ((2^k - 1 - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm1
  rw [hmk] at hcr
  have hθ0 : m / 2^k ≤ θ := by rw [hθ]; gcongr; linarith
  have hθ1 : (2^k - 1 - m) / 2^k ≤ 1 - θ := by
    rw [hθ,le_sub_iff_add_le,← add_div,div_le_one hP]
    linarith
  have ha : 0 ≤ θ := le_trans (by positivity) hθ0
  have hb : θ ≤ 1 := by
    have : (0:ℝ) ≤ (2^k - 1 - (m:ℝ)) / 2^k := div_nonneg (by linarith) hP.le
    linarith
  have hs := sin_pi_lower ha hb
  have hrun := run_mul_sin k θ
  -- the reciprocal-distance bound
  have key : ∀ c : ℝ, 1 ≤ c → c / 2^k ≤ min θ (1 - θ) →
      cosProd (range k) θ ≤ 1 / (2 * c) := by
    intro c hc hmin
    have hsin : 2 * c ≤ 2^k * |sin (π * θ)| := by
      have h2 : 2 * (c / 2^k) ≤ |sin (π * θ)| :=
        le_trans (by linarith) (hs.trans (le_abs_self _))
      have : 2 * c = 2^k * (2 * (c / 2^k)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 hP.le
    rw [le_div_iff₀ (by linarith)]
    calc
      _ ≤ cosProd (range k) θ * (2^k * |sin (π * θ)|) :=
        mul_le_mul_of_nonneg_left hsin (cosProd_nonneg _ _)
      _ ≤ 1 := hrun
  rcases le_total θ (1 - θ) with hl | hl
  · have hb' := key m hmr (by rw [min_eq_left hl]; exact hθ0)
    have : hw m = 1 / (2 * m) := by simp [hw,hm0]
    linarith
  · have hb' := key (2^k - 1 - m) hcr (by rw [min_eq_right hl]; exact hθ1)
    have : hw (2^k - 1 - m) = 1 / (2 * (2^k - 1 - m)) := by
      simp only [hw,hm1,ite_false,hmk]
    linarith

/-- On any translated grid of `2^k` points a full run of `k` digits sums to
at most `k+2`. -/
theorem run_sum (k : ℕ) (β : ℝ) : gridSum k (range k) β ≤ k + 2 := by
  set q := ⌊2^k * β⌋ with hq
  set φ := 2^k * β - q with hφ
  have h0 : 0 ≤ φ := by rw [hφ]; linarith [Int.floor_le (2^k * β)]
  have h1 : φ < 1 := by rw [hφ]; linarith [Int.lt_floor_add_one (2^k * β)]
  have hP : (0:ℝ) < 2^k := by positivity
  have hβ : β = φ / 2^k + (q:ℝ) / 2^k := by
    rw [hφ]; field_simp; ring
  rw [hβ,gridSum_shift]
  unfold gridSum
  calc
    _ = ∑ j ∈ range (2^k), cosProd (range k) ((j + φ) / 2^k) := by
      refine sum_congr rfl fun j _ => ?_
      congr 1; ring
    _ ≤ ∑ j ∈ range (2^k), (hw j + hw (2^k - 1 - j)) :=
      sum_le_sum fun j hj => run_term (mem_range.mp hj) h0 h1
    _ = 2 * ∑ j ∈ range (2^k), hw j := by
      rw [sum_add_distrib,sum_range_reflect (fun j => hw j) (2^k)]
      ring
    _ ≤ 2 * (1 + k/2) := by gcongr; exact hw_sum k
    _ = k + 2 := by ring

/-! ### Splitting the word into a lower and an upper block -/

theorem sum_range_mul_split (g : ℕ → ℝ) (K M : ℕ) :
    ∑ j ∈ range (K * M), g j = ∑ r ∈ range K, ∑ s ∈ range M, g (r + K * s) := by
  conv_rhs => rw [sum_comm]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl fun r _ => by rw [add_comm]

theorem cosProd_split (V : Finset ℕ) (a : ℕ) (θ : ℝ) :
    cosProd V θ = cosProd (V.filter (a ≤ ·)) θ * cosProd (V.filter (· < a)) θ := by
  unfold cosProd
  rw [← prod_filter_mul_prod_filter_not V (a ≤ ·)]
  congr 1
  exact prod_congr (by ext i; simp) fun _ _ => rfl

theorem cosProd_high_shift (V : Finset ℕ) (a s : ℕ) (θ : ℝ) :
    cosProd (V.filter (a ≤ ·)) (θ + s / 2^a) = cosProd (V.filter (a ≤ ·)) θ := by
  unfold cosProd
  refine prod_congr rfl fun i hi => ?_
  have ha : a ≤ i := (mem_filter.mp hi).2
  have h2 : (2:ℝ)^i = 2^a * 2^(i-a) := by rw [← pow_add,Nat.add_sub_cancel' ha]
  have : π * 2^i * (θ + s/2^a) = π * 2^i * θ + ((2^(i-a) * s : ℕ) : ℤ) * π := by
    push_cast
    rw [h2]
    field_simp
  rw [this,abs_cos_shift]

/-- The lower `a` positions see a grid of mesh `2^{-a}` at each fixed value of
the upper residue `r`; the upper positions only see `r`. -/
theorem gridSum_split (V : Finset ℕ) (a k : ℕ) (β : ℝ) :
    gridSum (a + k) V β = ∑ r ∈ range (2^k),
      cosProd (V.filter (a ≤ ·)) (β + r / 2^(a+k)) *
        gridSum a (V.filter (· < a)) (β + r / 2^(a+k)) := by
  unfold gridSum
  rw [show (2:ℕ)^(a+k) = 2^k * 2^a by rw [pow_add,mul_comm],sum_range_mul_split]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have e : β + ((r + 2^k * s : ℕ) : ℝ) / 2^(a+k) = (β + r / 2^(a+k)) + s / 2^a := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [e,cosProd_split V a,cosProd_high_shift]

theorem high_run_sum (a k : ℕ) (β : ℝ) :
    ∑ r ∈ range (2^k), cosProd (Ico a (a+k)) (β + r / 2^(a+k)) =
      gridSum k (range k) (2^a * β) := by
  unfold gridSum
  refine sum_congr rfl fun r _ => ?_
  unfold cosProd
  rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
  refine prod_congr rfl fun l _ => ?_
  congr 2
  rw [pow_add,pow_add]
  field_simp

/-- Peeling the top run of length `k` and the missing digit below it. -/
theorem gridSum_peel {μ k : ℕ} {V : Finset ℕ} (hV : V ⊆ range (μ + 1 + k)) (hμV : μ ∉ V)
    (htop : Ico (μ+1) (μ+1+k) ⊆ V) {A : ℝ}
    (hA : ∀ β, gridSum μ (V.filter (· < μ)) β ≤ A) (β : ℝ) :
    gridSum (μ + 1 + k) V β ≤ (k + 2) * (2 * A) := by
  have hA0 : 0 ≤ A := (gridSum_nonneg _ _ 0).trans (hA 0)
  have hhi : V.filter (μ + 1 ≤ ·) = Ico (μ+1) (μ+1+k) := by
    ext i
    simp only [mem_filter,mem_Ico]
    constructor
    · rintro ⟨hi,hle⟩
      exact ⟨hle,mem_range.mp (hV hi)⟩
    · intro hi
      exact ⟨htop (mem_Ico.mpr hi),hi.1⟩
  have hlo (β' : ℝ) : gridSum (μ + 1) (V.filter (· < μ + 1)) β' ≤ 2 * A := by
    rw [gridSum_split]
    have he : (V.filter (· < μ + 1)).filter (μ ≤ ·) = ∅ := by
      ext i
      simp only [mem_filter,notMem_empty,iff_false,not_and]
      intro hi h1
      have : i = μ := by omega
      exact hμV (this ▸ hi.1)
    have hl : (V.filter (· < μ + 1)).filter (· < μ) = V.filter (· < μ) := by
      ext i; simp only [mem_filter]; constructor
      · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
    rw [he,hl]
    calc
      _ ≤ ∑ r ∈ range (2^1), A := by
        refine sum_le_sum fun r _ => ?_
        simp only [cosProd,prod_empty,one_mul]
        exact hA _
      _ = 2 * A := by simp
  rw [gridSum_split,hhi]
  calc
    _ ≤ ∑ r ∈ range (2^k), cosProd (Ico (μ+1) (μ+1+k)) (β + r / 2^(μ+1+k)) * (2 * A) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hlo _) (cosProd_nonneg _ _)
    _ = gridSum k (range k) (2^(μ+1) * β) * (2 * A) := by rw [← sum_mul,high_run_sum]
    _ ≤ (k + 2) * (2 * A) := mul_le_mul_of_nonneg_right (run_sum k _) (by positivity)

/-! ### Collecting the runs -/

theorem amgm_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ) (hpq : 0 < p + q) :
    a^p * b^q ≤ ((p * a + q * b) / (p + q))^(p + q) := by
  have hs : (0:ℝ) < p + q := by exact_mod_cast hpq
  have h := geom_mean_le_arith_mean2_weighted (w₁ := p/(p+q)) (w₂ := q/(p+q)) (p₁ := a)
    (p₂ := b) (by positivity) (by positivity) ha hb (by field_simp)
  have e1 : (p:ℝ)/(p+q) * ((p+q : ℕ) : ℝ) = (p : ℕ) := by push_cast; field_simp
  have e2 : (q:ℝ)/(p+q) * ((p+q : ℕ) : ℝ) = (q : ℕ) := by push_cast; field_simp
  calc
    a^p * b^q = (a^((p:ℝ)/(p+q)) * b^((q:ℝ)/(p+q)))^(p+q) := by
      rw [mul_pow,← rpow_mul_natCast ha,← rpow_mul_natCast hb,e1,e2,rpow_natCast,rpow_natCast]
    _ ≤ ((p:ℝ)/(p+q) * a + (q:ℝ)/(p+q) * b)^(p+q) :=
      pow_le_pow_left₀ (by positivity) h _
    _ = ((p * a + q * b) / (p + q))^(p + q) := by
      congr 1
      field_simp

/-- The bound by runs: `d` missing positions split the varying positions into at
most `d+1` runs; each missing position costs two and the run lengths are
collected by the arithmetic-geometric mean inequality. -/
theorem gridSum_runs : ∀ (d t : ℕ) (V : Finset ℕ), V ⊆ range t → t = V.card + d → ∀ β,
    gridSum t V β ≤ 2^d * (4 + V.card / (d + 1 : ℝ))^(d+1) := by
  intro d
  induction d with
  | zero =>
    intro t V hV ht β
    have hE : V = range t := eq_of_subset_of_card_le hV (by rw [card_range]; omega)
    subst hE
    rw [card_range]
    have := run_sum t β
    simp only [pow_zero,one_mul,zero_add,pow_one]
    linarith
  | succ d ih =>
    intro t V hV ht β
    have hne : (range t \ V).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have := card_le_card (sdiff_eq_empty_iff_subset.mp h)
      rw [card_range] at this
      omega
    set μ := (range t \ V).max' hne with hμdef
    have hμmem := max'_mem _ hne
    rw [← hμdef,mem_sdiff,mem_range] at hμmem
    obtain ⟨hμt,hμV⟩ := hμmem
    have htop : Ico (μ+1) t ⊆ V := by
      intro i hi
      rw [mem_Ico] at hi
      by_contra hiV
      have : i ≤ μ := le_max' _ i (mem_sdiff.mpr ⟨mem_range.mpr hi.2,hiV⟩)
      omega
    obtain ⟨k,hk⟩ : ∃ k, t = μ + 1 + k := ⟨t - (μ + 1),by omega⟩
    clear_value μ
    clear hμdef hne
    subst hk
    obtain ⟨W,hW⟩ : ∃ W, W = V.filter (· < μ) := ⟨_,rfl⟩
    have hWsub : W ⊆ range μ := by
      intro i hi
      rw [hW,mem_filter] at hi
      exact mem_range.mpr hi.2
    have hcard : V.card = W.card + k := by
      have hsplit := card_filter_add_card_filter_not (s := V) (· < μ)
      have hhi : V.filter (fun i => ¬ i < μ) = Ico (μ+1) (μ+1+k) := by
        ext i
        simp only [mem_filter,mem_Ico,not_lt]
        constructor
        · rintro ⟨hi,hle⟩
          have := mem_range.mp (hV hi)
          have : i ≠ μ := fun h => hμV (h ▸ hi)
          omega
        · intro hi
          exact ⟨htop (mem_Ico.mpr hi),by omega⟩
      rw [hhi,Nat.card_Ico,← hW] at hsplit
      omega
    have hμ : μ = W.card + d := by omega
    have hA := ih μ W hWsub hμ
    rw [hW] at hA
    have hpeel := gridSum_peel hV hμV htop hA β
    rw [← hW] at hpeel
    have hW0 : (0:ℝ) ≤ 4 + W.card / (d + 1 : ℝ) :=
      add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]))
    have hamgm := amgm_two (a := 4 + k) (b := 4 + W.card / (d + 1 : ℝ)) (by positivity) hW0
      1 (d+1) (by omega)
    have hmean : ((1:ℕ) * (4 + k : ℝ) + ((d+1 : ℕ) : ℝ) * (4 + W.card / (d + 1 : ℝ))) /
        ((1:ℕ) + ((d+1 : ℕ) : ℝ)) = 4 + V.card / ((d + 1 : ℕ) + 1 : ℝ) := by
      rw [hcard]
      push_cast
      field_simp
      ring
    rw [hmean,show 1 + (d + 1) = d + 1 + 1 by ring,pow_one] at hamgm
    calc
      _ ≤ (k + 2) * (2 * (2^d * (4 + W.card / (d + 1 : ℝ))^(d+1))) := hpeel
      _ ≤ 2^(d+1) * ((4 + k) * (4 + W.card / (d + 1 : ℝ))^(d+1)) := by
        rw [show (2:ℝ)^(d+1) = 2 * 2^d by ring]
        have : (0:ℝ) ≤ 2^d * (4 + W.card / (d + 1 : ℝ))^(d+1) :=
          mul_nonneg (by norm_num) (pow_nonneg hW0 _)
        nlinarith
      _ ≤ 2^(d+1) * (4 + V.card / ((d + 1 : ℕ) + 1 : ℝ))^(d+1+1) := by gcongr

/-- The quantity `Q_t` of the paper, with `d` missing positions. -/
def Qbound (t d : ℕ) : ℝ := 2^d * (4 + t / (d + 1 : ℝ))^(d+1)

/-- Equation (13), first part: on a translated grid of mesh `2^{-t}`, the sum of
the product over the varying positions `V ⊆ [0,t)` is at most `Q_t`, with
`d = t - |V|` missing positions. -/
theorem gridSum_le_Q {t : ℕ} {V : Finset ℕ} (hV : V ⊆ range t) (β : ℝ) :
    gridSum t V β ≤ Qbound t (t - V.card) := by
  have hc : V.card ≤ t := by simpa using card_le_card hV
  refine (gridSum_runs (t - V.card) t V hV (by omega) β).trans ?_
  unfold Qbound
  have : (V.card : ℝ) ≤ t := by exact_mod_cast hc
  gcongr

/-- Equation (13), second part: `Q_t ≪ 2^{0.11 t}` when `d ≤ t/100`. -/
theorem Qbound_small {t d : ℕ} (h : 100 * d ≤ t) :
    Qbound t d ≤ 104 * (2:ℝ)^((11/100 : ℝ) * t) := by
  set q := t / 100 with hq
  have hdq : d ≤ q := by rw [hq,Nat.le_div_iff_mul_le (by norm_num)]; omega
  have htq : t < 100 * (q + 1) := by rw [hq]; omega
  have hpad := amgm_two (a := 4 + t / (d + 1 : ℝ)) (b := 4) (by positivity) (by norm_num)
    (d + 1) (q - d) (by omega)
  have hX : ((d + 1 : ℕ) : ℝ) + ((q - d : ℕ) : ℝ) = q + 1 := by
    rw [Nat.cast_sub hdq]; push_cast; ring
  have hmean : ((d + 1 : ℕ) * (4 + t / (d + 1 : ℝ)) + ((q - d : ℕ) : ℝ) * 4) /
      (((d + 1 : ℕ) : ℝ) + ((q - d : ℕ) : ℝ)) ≤ 104 := by
    rw [hX,div_le_iff₀ (by positivity),Nat.cast_sub hdq]
    have : (t:ℝ) < 100 * (q + 1) := by exact_mod_cast htq
    push_cast
    field_simp
    nlinarith
  have hexp : d + 1 + (q - d) = q + 1 := by omega
  rw [hexp] at hpad
  have h4 : (1:ℝ) ≤ 4^(q - d) := one_le_pow₀ (by norm_num)
  have hbase : (4 + t / (d + 1 : ℝ))^(d+1) ≤ 104^(q+1) := by
    have hp : 0 ≤ (4 + t / (d + 1 : ℝ))^(d+1) := by positivity
    calc
      _ ≤ (4 + t / (d + 1 : ℝ))^(d+1) * 4^(q - d) := le_mul_of_one_le_right hp h4
      _ ≤ _ := hpad
      _ ≤ 104^(q+1) := pow_le_pow_left₀ (by positivity) hmean _
  have h2 : (2:ℝ)^d ≤ 2^q := pow_le_pow_right₀ (by norm_num) hdq
  have hr : (2:ℝ)^(11 * q) ≤ (2:ℝ)^((11/100 : ℝ) * t) := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have : (100 * q : ℝ) ≤ t := by
      have : 100 * q ≤ t := by rw [hq]; exact Nat.mul_div_le t 100
      exact_mod_cast this
    push_cast
    linarith
  unfold Qbound
  calc
    _ ≤ (2:ℝ)^q * 104^(q+1) := mul_le_mul h2 hbase (by positivity) (by positivity)
    _ = 104 * 208^q := by rw [pow_succ,show (208:ℝ) = 2 * 104 by norm_num,mul_pow]; ring
    _ ≤ 104 * 2048^q := by gcongr; norm_num
    _ = 104 * 2^(11 * q) := by rw [pow_mul]; norm_num
    _ ≤ _ := by gcongr

theorem gridSum_small {t : ℕ} {V : Finset ℕ} (hV : V ⊆ range t) (h : 100 * (t - V.card) ≤ t)
    (β : ℝ) : gridSum t V β ≤ 104 * (2:ℝ)^((11/100 : ℝ) * t) :=
  (gridSum_le_Q hV β).trans (Qbound_small h)

end SixFifths
