module

public import SixFifthsTestHBase

/-! Separating different frequencies, at a fixed reference (proof of test H).
Averaging the top common digits of `y` turns the square of `Σ_h c_h M_h` into a
sum of squares over classes of frequencies modulo `2^{R-e_x}` (`classSq`).
After smoothing `x₀` into `J - J'`, the diagonal terms are the smoothed mean
squares of the single `M_h`, and the cross terms carry the kernel (12) at the
points `h y - h' y'`. If these points are separated by `D` on the circle, the
rows of this kernel are bounded by `O(N^2/(2^{2R} D^2))`, and Schur's test
bounds the cross terms by the orthogonality sums `E_b |P(h y_b)|^2`. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators ComplexConjugate

/-! ### Class squares -/

/-- The sum of the class squares modulo `2^m`, written as the mean square of a
trigonometric sum over `m` uniform digits. -/
def classSq (n m : ℕ) (F : Finset ℤ) (c : ℤ → ℂ) (VA VB : Finset ℕ) (x0 : ℤ)
    (xc yc : Finset ℕ) : ℝ :=
  𝔼 Y ∈ (range m).powerset,
    ‖∑ h ∈ F, (c h * Mz n h VA VB x0 xc yc) * e (h * ((num Y : ℝ) / 2^m))‖^2

theorem classSq_nonneg (n m : ℕ) (F : Finset ℤ) (c : ℤ → ℂ) (VA VB : Finset ℕ) (x0 : ℤ)
    (xc yc : Finset ℕ) : 0 ≤ classSq n m F c VA VB x0 xc yc :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem avg_range (m : ℕ) (k : ℤ) :
    𝔼 Y ∈ (range m).powerset, e (k * ((num Y : ℝ) / 2^m)) = if (2:ℤ)^m ∣ k then 1 else 0 := by
  have h := avg_block 0 m k
  rw [zero_add,← range_eq_Ico] at h
  rw [← h]
  refine expect_congr rfl fun Y _ => ?_
  congr 1; ring

/-- Expansion of the class squares. -/
theorem classSq_eq (n m : ℕ) (F : Finset ℤ) (c : ℤ → ℂ) (VA VB : Finset ℕ) (x0 : ℤ)
    (xc yc : Finset ℕ) : classSq n m F c VA VB x0 xc yc =
      (∑ h ∈ F, ∑ h' ∈ F, (c h * Mz n h VA VB x0 xc yc) * conj (c h' * Mz n h' VA VB x0 xc yc) *
        (if (2:ℤ)^m ∣ h - h' then 1 else 0)).re := by
  unfold classSq
  rw [expect_sq_sum]
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
  rw [← avg_range m (h - h')]
  congr 1
  refine expect_congr rfl fun Y _ => ?_
  push_cast; rfl

/-- Averaging the top `R` digits of `y` against the common phase `e(h x₀ Y/N)`,
with `x₀ = 2^{e_x} o`, `o` odd, gives the class squares modulo `2^{R-e_x}`. -/
theorem top_avg {n R ex : ℕ} (hRn : R ≤ n) (hex : ex ≤ R) {x0 o : ℤ} (ho : Odd o)
    (hx : x0 = 2^ex * o) (F : Finset ℤ) (a : ℤ → ℂ) :
    𝔼 yt ∈ (Ico (n - R) n).powerset, ‖∑ h ∈ F, a h * e (h * ((x0 : ℝ) * num yt / 2^n))‖^2 =
      𝔼 Y ∈ (range (R - ex)).powerset, ‖∑ h ∈ F, a h * e (h * ((num Y : ℝ) / 2^(R - ex)))‖^2 := by
  rw [expect_sq_sum,expect_sq_sum]
  congr 1
  refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
  have h1 := avg_block (n - R) R ((h - h') * x0)
  rw [show n - R + R = n by omega] at h1
  have e1 : 𝔼 t ∈ (Ico (n - R) n).powerset, e (((h:ℝ) - h') * ((x0 : ℝ) * num t / 2^n)) =
      if (2:ℤ)^R ∣ (h - h') * x0 then 1 else 0 := by
    rw [← h1]; refine expect_congr rfl fun Y _ => ?_; congr 1; push_cast; ring
  have e2 : 𝔼 t ∈ (range (R - ex)).powerset, e (((h:ℝ) - h') * ((num t : ℝ) / 2^(R - ex))) =
      if (2:ℤ)^(R - ex) ∣ (h - h') then 1 else 0 := by
    rw [← avg_range]; refine expect_congr rfl fun Y _ => ?_; congr 1; push_cast; ring
  rw [e1,e2,hx]
  simp only [pow_dvd_mul_odd hex ho]

/-! ### The pair expansion after smoothing -/

/-- `y_b = y_c + b` as a real number. -/
def yb (yc b : Finset ℕ) : ℝ := (num yc : ℝ) + num b

/-- The modulus of the inner `x` average, `|P(h y_b)|`. -/
def uP (n : ℕ) (VA : Finset ℕ) (h : ℤ) (yc b : Finset ℕ) : ℝ := cosProd VA (h * yb yc b / 2^n)

theorem uP_nonneg (n : ℕ) (VA : Finset ℕ) (h : ℤ) (yc b : Finset ℕ) : 0 ≤ uP n VA h yc b :=
  cosProd_nonneg _ _

theorem mz_mul_conj (n : ℕ) (h h' : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) :
    Mz n h VA VB x0 xc yc * conj (Mz n h' VA VB x0 xc yc) =
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        e (((x0 : ℝ) + num xc) * (h * yb yc b - h' * yb yc b') / 2^n) *
          (avgE VA (h * yb yc b / 2^n) * conj (avgE VA (h' * yb yc b' / 2^n))) := by
  rw [Mz_expand,Mz_expand,conj_expect,expect_mul_expect]
  refine expect_congr rfl fun b _ => expect_congr rfl fun b' _ => ?_
  rw [map_mul,conj_e]
  have : e (h * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b) / 2^n) *
      e (-(h' * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b') / 2^n)) =
      e (((x0 : ℝ) + num xc) * (h * yb yc b - h' * yb yc b') / 2^n) := by
    rw [← e_add]; unfold yb; congr 1; ring
  rw [← this]
  unfold yb
  ring

/-- The smoothed product of two `M_h` is bounded by the kernel (12) at the
points `h y_b - h' y_{b'}`. -/
theorem pair_le (n R : ℕ) (h h' : ℤ) (VA VB : Finset ℕ) (xc yc : Finset ℕ) :
    ‖𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
      Mz n h VA VB ((num J : ℤ) - num J') xc yc *
        conj (Mz n h' VA VB ((num J : ℤ) - num J') xc yc)‖ ≤
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        kern R ((h * yb yc b - h' * yb yc b') / 2^n) * uP n VA h yc b * uP n VA h' yc b' := by
  simp_rw [mz_mul_conj]
  have hswap : 𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        e (((((num J : ℤ) - num J' : ℤ) : ℝ) + num xc) * (h * yb yc b - h' * yb yc b') / 2^n) *
          (avgE VA (h * yb yc b / 2^n) * conj (avgE VA (h' * yb yc b' / 2^n))) =
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        ((kern R ((h * yb yc b - h' * yb yc b') / 2^n) : ℂ) *
          e (num xc * ((h * yb yc b - h' * yb yc b') / 2^n))) *
          (avgE VA (h * yb yc b / 2^n) * conj (avgE VA (h' * yb yc b' / 2^n))) := by
    rw [expect_congr rfl fun J _ => expect_comm3 _ _ _ _,expect_comm3]
    refine expect_congr rfl fun b _ => expect_congr rfl fun b' _ => ?_
    simp_rw [← expect_mul]
    congr 1
    set θ := (h * yb yc b - h' * yb yc b') / 2^n
    have hs (J J' : Finset ℕ) : e (((((num J : ℤ) - num J' : ℤ) : ℝ) + num xc) *
        (h * yb yc b - h' * yb yc b') / 2^n) =
        e (θ * ((num J : ℝ) - num J')) * e (num xc * θ) := by
      rw [← e_add]; push_cast; congr 1; unfold θ; ring
    simp_rw [hs,← expect_mul,kern_avg]
  rw [hswap]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun b _ => ?_)
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun b' _ => ?_)
  simp only [norm_mul]
  rw [Complex.norm_conj,norm_avgE,norm_avgE,norm_e,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kern_nonneg _ _)]
  unfold uP
  ring_nf
  exact le_refl _

/-! ### Rows of the kernel on the circle -/

theorem kern_add_int (R : ℕ) (θ : ℝ) (k : ℤ) : kern R (θ + k) = kern R θ := by
  unfold kern; rw [cosProd_add_int]

/-- Inverse-square row sums of the kernel (12) at points separated by `D` on
the circle of length `N`, all at distance at least `D` from the row point. -/
theorem circle_row {N : ℕ} [NeZero N] (R : ℕ) {D : ℕ} (hD : 0 < D) (S : Finset ℤ) (z0 : ℤ)
    (w : ℤ → ℤ) (h1 : ∀ x ∈ S, D ≤ icd N (z0 - w x))
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D ≤ icd N (w x - w y)) :
    ∑ x ∈ S, kern R (((z0 - w x : ℤ) : ℝ) / N) ≤ 6 * (N : ℝ)^2 / (2^(2*R+4) * (D : ℝ)^2) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  let r : ℤ → ℤ := fun x => ((z0 - w x : ℤ) : ZMod N).valMinAbs
  have hr (x : ℤ) : ∃ k : ℤ, z0 - w x = r x + k * N := by
    have h : ((r x : ℤ) : ZMod N) = ((z0 - w x : ℤ) : ZMod N) := ZMod.coe_valMinAbs _
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by linarith⟩
  have hrabs (x : ℤ) : (r x).natAbs = icd N (z0 - w x) := rfl
  have hrhalf (x : ℤ) : 2 * (r x).natAbs ≤ N := by
    have := ZMod.natAbs_valMinAbs_le ((z0 - w x : ℤ) : ZMod N)
    change 2 * (((z0 - w x : ℤ) : ZMod N).valMinAbs).natAbs ≤ N
    omega
  have hrD (x : ℤ) (hx : x ∈ S) : (D : ℝ) ≤ |(r x : ℝ)| := by
    have := h1 x hx
    rw [← hrabs] at this
    rw [← Int.cast_abs,Int.abs_eq_natAbs]
    exact_mod_cast this
  have hsep (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) (hxy : x ≠ y) :
      (D : ℝ) ≤ |(r x : ℝ) - r y| := by
    have hc : icd N (r x - r y) = icd N (w y - w x) := by
      apply icd_congr
      have e1 : ((r x : ℤ) : ZMod N) = ((z0 - w x : ℤ) : ZMod N) := ZMod.coe_valMinAbs _
      have e2 : ((r y : ℤ) : ZMod N) = ((z0 - w y : ℤ) : ZMod N) := ZMod.coe_valMinAbs _
      push_cast at e1 e2 ⊢
      rw [e1,e2]; ring
    have := h2 y hy x hx (Ne.symm hxy)
    rw [← hc] at this
    have h3 := icd_le_natAbs (M := N) (r x - r y)
    rw [← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs]
    exact_mod_cast this.trans h3
  have hinj : Set.InjOn (fun x => (r x : ℝ)) S := by
    intro x hx y hy hxy
    by_contra hne
    have := hsep x hx y hy hne
    simp only at hxy
    rw [hxy,sub_self,abs_zero] at this
    linarith
  have hterm (x : ℤ) (hx : x ∈ S) : kern R (((z0 - w x : ℤ) : ℝ) / N) ≤
      (N : ℝ)^2 / (2^(2*R+4) * (D : ℝ)^2) * min 1 ((D : ℝ)^2 / ((r x : ℝ) - 0)^2) := by
    obtain ⟨k,hk⟩ := hr x
    have hθ : ((z0 - w x : ℤ) : ℝ) / N = (r x : ℝ) / N + k := by
      rw [hk]; push_cast; field_simp
    rw [hθ,kern_add_int]
    have hrx := hrD x hx
    have hr0 : (r x : ℝ) ≠ 0 := fun h0 => by rw [h0,abs_zero] at hrx; linarith
    have hhalf : |(r x : ℝ) / N| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
      have : (2 * (r x).natAbs : ℝ) ≤ N := by exact_mod_cast hrhalf x
      rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      linarith
    refine (kern_le hhalf (div_ne_zero hr0 hN.ne')).trans (le_of_eq ?_)
    have hm : min 1 ((D : ℝ)^2 / ((r x : ℝ) - 0)^2) = (D : ℝ)^2 / (r x : ℝ)^2 := by
      rw [sub_zero]
      apply min_eq_right
      rw [div_le_one (by positivity)]
      rw [← sq_abs (r x : ℝ)]
      exact pow_le_pow_left₀ hD'.le hrx 2
    rw [hm]
    field_simp
  calc ∑ x ∈ S, kern R (((z0 - w x : ℤ) : ℝ) / N)
      ≤ ∑ x ∈ S, (N : ℝ)^2 / (2^(2*R+4) * (D : ℝ)^2) * min 1 ((D : ℝ)^2 / ((r x : ℝ) - 0)^2) :=
        sum_le_sum hterm
    _ = (N : ℝ)^2 / (2^(2*R+4) * (D : ℝ)^2) *
          ∑ z ∈ S.image (fun x => (r x : ℝ)), min 1 ((D : ℝ)^2 / (z - 0)^2) := by
        rw [mul_sum,sum_image hinj]
    _ ≤ (N : ℝ)^2 / (2^(2*R+4) * (D : ℝ)^2) * 6 := by
        refine mul_le_mul_of_nonneg_left (row_sum hD' ?_ 0) (by positivity)
        intro z hz z' hz' hne
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
        exact hsep x hx y hy fun h => hne (by rw [h])
    _ = _ := by ring

/-! ### Schur's test over frequencies and patterns -/

theorem schur_pairs {F : Finset ℤ} {B : Finset (Finset ℕ)} (hB : B.Nonempty)
    (k : ℤ → Finset ℕ → ℤ → Finset ℕ → ℝ) (hk : ∀ h b h' b', k h b h' b' = k h' b' h b)
    (hk0 : ∀ h b h' b', 0 ≤ k h b h' b') (u : ℤ → Finset ℕ → ℝ) {κ : ℝ}
    (hrow : ∀ h ∈ F, ∀ b ∈ B, ∑ h' ∈ F, ∑ b' ∈ B, k h b h' b' ≤ B.card * κ) :
    ∑ h ∈ F, ∑ h' ∈ F, 𝔼 b ∈ B, 𝔼 b' ∈ B, k h b h' b' * u h b * u h' b' ≤
      κ * ∑ h ∈ F, 𝔼 b ∈ B, u h b^2 := by
  have hc : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h := schur (F ×ˢ B) (fun i j => k i.1 i.2 j.1 j.2) (fun i j => hk _ _ _ _)
    (fun i j => hk0 _ _ _ _) (fun _ => 1) (fun i => u i.1 i.2) (fun _ => zero_le_one)
  simp only [one_mul,mul_one] at h
  have lhs : ∑ h ∈ F, ∑ h' ∈ F, 𝔼 b ∈ B, 𝔼 b' ∈ B, k h b h' b' * u h b * u h' b' =
      (∑ i ∈ F ×ˢ B, ∑ j ∈ F ×ˢ B, k i.1 i.2 j.1 j.2 * u i.1 i.2 * u j.1 j.2) / B.card^2 := by
    simp only [expect_eq_sum_div_card,sum_product,sum_div]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun h' _ => sum_congr rfl fun b' _ => ?_
    rw [div_div,sq]
  have rhs : ∑ i ∈ F ×ˢ B, u i.1 i.2^2 * ∑ j ∈ F ×ˢ B, k i.1 i.2 j.1 j.2 ≤
      ∑ i ∈ F ×ˢ B, u i.1 i.2^2 * (B.card * κ) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    obtain ⟨h1,h2⟩ := mem_product.mp hi
    rw [sum_product]
    exact hrow i.1 h1 i.2 h2
  rw [lhs,div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ i ∈ F ×ˢ B, u i.1 i.2^2 * ∑ j ∈ F ×ˢ B, k i.1 i.2 j.1 j.2 := by
        refine h.trans_eq' ?_
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
    _ ≤ _ := rhs
    _ = (∑ h ∈ F, ∑ b ∈ B, u h b^2) * (B.card * κ) := by rw [← sum_mul,sum_product]
    _ = κ * (∑ h ∈ F, 𝔼 b ∈ B, u h b^2) * B.card^2 := by
        simp only [expect_eq_sum_div_card,← sum_div]
        field_simp

/-! ### The bound at a fixed reference -/

/-- **Separating different frequencies** at a fixed reference: if for two
distinct frequencies of `F` in one class modulo `2^m` and any two patterns the
products `h y_b`, `h' y_{b'}` are at distance at least `D` modulo `N`, then the
smoothed class squares are at most the diagonal smoothed squares plus
`6 N^2/(2^{2R+4} D^2)` times the orthogonality sums. -/
theorem classSq_le {n R m D : ℕ} (hD : 0 < D) {F : Finset ℤ} {c : ℤ → ℂ}
    (hc : ∀ h, ‖c h‖ ≤ 1) {VA VB : Finset ℕ} (xc yc : Finset ℕ)
    (hsep : ∀ h1 ∈ F, ∀ h2 ∈ F, h1 ≠ h2 → (2:ℤ)^m ∣ h1 - h2 → ∀ b1 ⊆ VB, ∀ b2 ⊆ VB,
      D ≤ icd (2^n) (h1 * ((num yc : ℤ) + num b1) - h2 * ((num yc : ℤ) + num b2))) :
    𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
      classSq n m F c VA VB ((num J : ℤ) - num J') xc yc ≤
    ∑ h ∈ F, 𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
        ‖Mz n h VA VB ((num J : ℤ) - num J') xc yc‖^2 +
      6 * 2^(2*n) / (2^(2*R+4) * (D : ℝ)^2) *
        ∑ h ∈ F, 𝔼 b ∈ VB.powerset, uP n VA h yc b^2 := by
  set JJ := (range (R+1)).powerset
  set Q : ℤ → ℤ → ℂ := fun h h' => 𝔼 J ∈ JJ, 𝔼 J' ∈ JJ,
    Mz n h VA VB ((num J : ℤ) - num J') xc yc * conj (Mz n h' VA VB ((num J : ℤ) - num J') xc yc)
  set ind : ℤ → ℤ → ℝ := fun h h' => if (2:ℤ)^m ∣ h - h' then 1 else 0
  -- expansion of the class squares and their smoothed mean
  have hexp : 𝔼 J ∈ JJ, 𝔼 J' ∈ JJ, classSq n m F c VA VB ((num J : ℤ) - num J') xc yc =
      (∑ h ∈ F, ∑ h' ∈ F, c h * conj (c h') * Q h h' * (ind h h' : ℂ)).re := by
    simp_rw [classSq_eq]
    rw [expect_congr rfl fun J _ => (re_expect _ _).symm,← re_expect]
    congr 1
    simp_rw [expect_sum_comm]
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    simp only [Q,ind]
    rw [mul_expect,expect_mul]
    refine expect_congr rfl fun J _ => ?_
    rw [mul_expect,expect_mul]
    refine expect_congr rfl fun J' _ => ?_
    split_ifs <;> simp only [map_mul,Complex.ofReal_one,Complex.ofReal_zero] <;> ring
  -- bound by absolute values
  have habs : (∑ h ∈ F, ∑ h' ∈ F, c h * conj (c h') * Q h h' * (ind h h' : ℂ)).re ≤
      ∑ h ∈ F, ∑ h' ∈ F, ind h h' * ‖Q h h'‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum fun h' _ => ?_)
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    have hi : 0 ≤ ind h h' := by simp only [ind]; split_ifs <;> norm_num
    rw [abs_of_nonneg hi]
    have h1 := hc h
    have h2 := hc h'
    have h3 := norm_nonneg (Q h h')
    have h4 : ‖c h‖ * ‖c h'‖ ≤ 1 := by nlinarith [norm_nonneg (c h),norm_nonneg (c h')]
    have := mul_nonneg (mul_nonneg (sub_nonneg.mpr h4) h3) hi
    nlinarith [this]
  -- split the diagonal
  have hsplit : ∑ h ∈ F, ∑ h' ∈ F, ind h h' * ‖Q h h'‖ =
      ∑ h ∈ F, ‖Q h h‖ + ∑ h ∈ F, ∑ h' ∈ F.erase h, ind h h' * ‖Q h h'‖ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun h hh => ?_
    rw [← add_sum_erase _ _ hh]
    simp only [ind,sub_self,dvd_zero,↓reduceIte,one_mul]
  have hdiag : ∀ h ∈ F, ‖Q h h‖ = 𝔼 J ∈ JJ, 𝔼 J' ∈ JJ,
      ‖Mz n h VA VB ((num J : ℤ) - num J') xc yc‖^2 := by
    intro h _
    have : Q h h = ((𝔼 J ∈ JJ, 𝔼 J' ∈ JJ, ‖Mz n h VA VB ((num J : ℤ) - num J') xc yc‖^2 : ℝ) : ℂ) := by
      simp only [Q]
      push_cast
      refine expect_congr rfl fun J _ => expect_congr rfl fun J' _ => ?_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [this,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _)]
  -- the cross terms by Schur's test
  set κ : ℝ := 6 * 2^(2*n) / (2^(2*R+4) * (D : ℝ)^2)
  set Yz : Finset ℕ → ℤ := fun b => (num yc : ℤ) + num b
  set kk : ℤ → Finset ℕ → ℤ → Finset ℕ → ℝ := fun h b h' b' =>
    if h ≠ h' ∧ (2:ℤ)^m ∣ h - h' then kern R (((h * Yz b - h' * Yz b' : ℤ) : ℝ) / (2^n : ℕ)) else 0
  have hkk_symm : ∀ h b h' b', kk h b h' b' = kk h' b' h b := by
    intro h b h' b'
    simp only [kk]
    have e1 : (h ≠ h' ∧ (2:ℤ)^m ∣ h - h') ↔ (h' ≠ h ∧ (2:ℤ)^m ∣ h' - h) := by
      rw [ne_comm,← dvd_neg (b := h' - h),neg_sub]
    by_cases hc' : h ≠ h' ∧ (2:ℤ)^m ∣ h - h'
    · rw [ite_pos' hc',ite_pos' (e1.mp hc')]
      rw [show (((h' * Yz b' - h * Yz b : ℤ) : ℝ) / (2^n : ℕ)) =
        -(((h * Yz b - h' * Yz b' : ℤ) : ℝ) / (2^n : ℕ)) by push_cast; ring,kern_neg]
    · rw [ite_neg' hc',ite_neg' (fun h2 => hc' (e1.mpr h2))]
  have hkk0 : ∀ h b h' b', 0 ≤ kk h b h' b' := by
    intro h b h' b'; simp only [kk]; split_ifs
    · exact kern_nonneg _ _
    · exact le_refl _
  have hcross : ∀ h ∈ F, ∀ h' ∈ F.erase h, ind h h' * ‖Q h h'‖ ≤
      𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset, kk h b h' b' * uP n VA h yc b * uP n VA h' yc b' := by
    intro h _ h' hh'
    have hne : h' ≠ h := ne_of_mem_erase hh'
    simp only [ind]
    split_ifs with hd
    · rw [one_mul]
      refine (pair_le n R h h' VA VB xc yc).trans (le_of_eq ?_)
      refine expect_congr rfl fun b _ => expect_congr rfl fun b' _ => ?_
      simp only [kk,ite_pos' (And.intro (Ne.symm hne) hd)]
      congr 2
      simp only [Yz,yb]; push_cast; ring
    · rw [zero_mul]
      refine expect_nonneg fun b _ => expect_nonneg fun b' _ => ?_
      simp only [kk,ite_neg' (fun h2 : h ≠ h' ∧ (2:ℤ)^m ∣ h - h' => hd h2.2)]
      simp
  have hcross' : ∑ h ∈ F, ∑ h' ∈ F.erase h, ind h h' * ‖Q h h'‖ ≤
      ∑ h ∈ F, ∑ h' ∈ F, 𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset,
        kk h b h' b' * uP n VA h yc b * uP n VA h' yc b' := by
    refine sum_le_sum fun h hh => ?_
    refine (sum_le_sum (hcross h hh)).trans ?_
    rw [← add_sum_erase F _ hh]
    have : 𝔼 b ∈ VB.powerset, 𝔼 b' ∈ VB.powerset, kk h b h b' * uP n VA h yc b * uP n VA h yc b' = 0 := by
      refine expect_eq_zero fun b _ => expect_eq_zero fun b' _ => ?_
      simp [kk]
    rw [this,zero_add]
  have hrow : ∀ h ∈ F, ∀ b ∈ VB.powerset, ∑ h' ∈ F, ∑ b' ∈ VB.powerset, kk h b h' b' ≤
      (VB.powerset.card : ℝ) * κ := by
    intro h hh b hb
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun b' hb' => ?_
    have hfilt : ∑ h' ∈ F, kk h b h' b' = ∑ h' ∈ F.filter (fun h' => h ≠ h' ∧ (2:ℤ)^m ∣ h - h'),
        kern R (((h * Yz b - h' * Yz b' : ℤ) : ℝ) / (2^n : ℕ)) := by
      rw [sum_filter]
    rw [hfilt]
    have := circle_row (N := 2^n) R hD (F.filter (fun h' => h ≠ h' ∧ (2:ℤ)^m ∣ h - h'))
      (h * Yz b) (fun h' => h' * Yz b') (fun h' hh' => by
        obtain ⟨hh'F,hne,hd⟩ := mem_filter.mp hh'
        exact hsep h hh h' hh'F hne hd b (mem_powerset.mp hb) b' (mem_powerset.mp hb'))
      (fun x hx y hy hxy => by
        obtain ⟨hxF,-,hdx⟩ := mem_filter.mp hx
        obtain ⟨hyF,-,hdy⟩ := mem_filter.mp hy
        have hd : (2:ℤ)^m ∣ x - y := by
          have := dvd_sub hdy hdx
          rwa [show h - y - (h - x) = x - y by ring] at this
        have := hsep x hxF y hyF hxy hd b' (mem_powerset.mp hb') b' (mem_powerset.mp hb')
        exact this)
    refine this.trans (le_of_eq ?_)
    simp only [κ]; push_cast; ring
  have hschur := schur_pairs (F := F) (B := VB.powerset) (powerset_nonempty _) kk hkk_symm hkk0
    (fun h b => uP n VA h yc b) hrow
  rw [hexp]
  refine habs.trans ?_
  rw [hsplit]
  refine add_le_add (le_of_eq (sum_congr rfl hdiag)) (hcross'.trans hschur)

end SixFifths.HTest
