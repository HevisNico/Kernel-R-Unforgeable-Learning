import QuantLimitsUniform

/-! # Completing the linear extractor: the code and the counting bound

Section "A suffix with a shorter seed" and "How many inputs can bias one test?" (label `ext`).

* `code`: the sign word `C_x(a,b) = (-1)^{⟨b, P_x(a)⟩}`, `P_x(a) = ∑ x_i a^i`, indexed by
  `(a,b) ∈ K × K` for a finite field `K ⊇ 𝔽₂` (the note's `𝔽_{Q'}`);
* `code_corr_le`: distinct words have inner product at most `(n-1)·|K| ≤ n·|K|`, i.e. normalized
  inner product at most `n/Q'` (average over `b`, then count roots);
* `johnson`: for any `W` with `|W| ≤ 1` and `ζ > 0` with `2ρ ≤ ζ²`, at most `2/ζ²` sign words
  with pairwise normalized inner products at most `ρ` have normalized correlation above `ζ` with
  `W` in absolute value (orientation and Cauchy–Schwarz: `A²ζ² < A + A²ρ`).
-/

namespace Quant.Limits
open Finset Polynomial

/-- The real sign `(-1)^z` of a bit. -/
def sgn (z : F2) : ℝ := if z = 0 then 1 else -1

theorem sgn_add (z w : F2) : sgn (z + w) = sgn z * sgn w := by
  rcases f2_cases z with rfl | rfl <;> rcases f2_cases w with rfl | rfl
  · simp [sgn]
  · simp [sgn]
  · simp [sgn]
  · rw [show (1 : F2) + 1 = 0 from rfl]; simp [sgn]

theorem sgn_sq (z : F2) : sgn z ^ 2 = 1 := by
  rcases f2_cases z with rfl | rfl <;> simp [sgn]

theorem abs_sgn (z : F2) : |sgn z| = 1 := by
  rcases f2_cases z with rfl | rfl <;> simp [sgn]

section field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K]
  {ι : Type*} [Fintype ι] (bK : Module.Basis ι F2 K)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem ipL_apply (y b : K) : ipL bK y b = ip bK b y := rfl

omit [Fintype K] [DecidableEq K] in
theorem ip_add_left (b b' y : K) : ip bK (b + b') y = ip bK b y + ip bK b' y := by
  rw [← ipL_apply, map_add]; rfl

/-- Orthogonality of the characters `b ↦ (-1)^{⟨b,y⟩}`. -/
theorem sum_sgn_ip (y : K) : ∑ b : K, sgn (ip bK b y) = if y = 0 then (Fintype.card K : ℝ) else 0 := by
  split_ifs with hy
  · subst hy; simp [ip, sgn]
  · obtain ⟨b₀, hb₀⟩ := ip_detect bK hy
    have h1 : ip bK b₀ y = 1 := f2_ne_zero hb₀
    have hflip : ∑ b : K, sgn (ip bK b y) = ∑ b : K, sgn (ip bK (b + b₀) y) :=
      (Fintype.sum_equiv (Equiv.addRight b₀) _ _ (fun _ => rfl)).symm
    have : sgn 1 = -1 := by simp [sgn]
    simp only [ip_add_left, h1, sgn_add, this, mul_neg, mul_one, sum_neg_distrib] at hflip
    linarith

/-- The message polynomial `P_x(a) = ∑ x_i a^i`. -/
def msg {n : ℕ} (x : Fin n → F2) (a : K) : K := ∑ i : Fin n, x i • a ^ (i : ℕ)

/-- The code bit at index `(a,b)`: `⟨b, P_x(a)⟩`. -/
def codeBit {n : ℕ} (x : Fin n → F2) (u : K × K) : F2 := ip bK u.2 (msg x u.1)

theorem card_msg_eq {n : ℕ} {x x' : Fin n → F2} (hxx : x ≠ x') :
    #{a : K | msg x a = msg x' a} ≤ n := by
  classical
  set P : K[X] := ∑ i : Fin n, C (algebraMap F2 K (x i - x' i)) * X ^ (i : ℕ)
  have hP : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ x' i := by
      by_contra h; push Not at h; exact hxx (funext h)
    intro h0
    have := congrArg (fun Q : K[X] => Q.coeff i₀) h0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [sum_eq_single i₀] at this
    · simp only [ite_true] at this
      have h1 : x i₀ - x' i₀ = 1 := f2_ne_zero (sub_ne_zero.mpr hi₀)
      rw [h1] at this; simp at this
    · intro i _ hi; apply ite_eq_right; intro he; exact hi (Fin.ext he.symm)
    · simp
  have heval : ∀ a, P.eval a = msg x a - msg x' a := by
    intro a
    simp only [P, eval_finsetSum, msg, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    simp [Algebra.smul_def, sub_mul]
  have hdeg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans i.2.le
  calc #{a : K | msg x a = msg x' a}
      ≤ #P.roots.toFinset := by
        apply card_le_card
        intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, heval, ha, sub_self]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _
    _ ≤ n := hdeg

/-- **Distinct code words are nearly orthogonal**: `|∑_{a,b} C_x C_{x'}| ≤ n·|K|`. -/
theorem code_corr_le {n : ℕ} {x x' : Fin n → F2} (hxx : x ≠ x') :
    |∑ u : K × K, sgn (codeBit bK x u) * sgn (codeBit bK x' u)| ≤ n * Fintype.card K := by
  have : ∑ u : K × K, sgn (codeBit bK x u) * sgn (codeBit bK x' u) =
      (Fintype.card K : ℝ) * #{a : K | msg x a = msg x' a} := by
    rw [Fintype.sum_prod_type]
    simp only [codeBit, ← sgn_add]
    have : ∀ a b : K, ip bK b (msg x a) + ip bK b (msg x' a) = ip bK b (msg x a - msg x' a) := by
      intro a b
      have h := ip_add_right bK b (msg x a - msg x' a) (msg x' a)
      rw [sub_add_cancel] at h
      rw [h, add_assoc, ← two_mul, show (2 : F2) = 0 from rfl, zero_mul, add_zero]
    simp only [this, sum_sgn_ip, sub_eq_zero]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [this, abs_of_nonneg (by positivity), mul_comm]
  gcongr
  exact_mod_cast card_msg_eq (K := K) hxx

end field

/-! ### The counting bound -/

/-- **How many words can correlate with one test** (Cauchy–Schwarz after orientation): if the
`±1` words `c_x` over an index set of size `N` have pairwise inner products at most `ρN` in
absolute value, then for `|W| ≤ 1`, `ζ > 0` and `2ρ ≤ ζ²`, fewer than `2/ζ²` words have
`|⟨c_x, W⟩| > ζN`. -/
theorem johnson {X U : Type*} [Fintype U] (A : Finset X) (c : X → U → ℝ) (W : U → ℝ)
    (ρ ζ : ℝ) (hc : ∀ x u, c x u ^ 2 = 1)
    (hcorr : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → |∑ u, c x u * c x' u| ≤ ρ * Fintype.card U)
    (hW : ∀ u, |W u| ≤ 1) (hζ : 0 < ζ) (hρ : 2 * ρ ≤ ζ ^ 2)
    (hA : ∀ x ∈ A, ζ * Fintype.card U < |∑ u, c x u * W u|) :
    (#A : ℝ) * ζ ^ 2 ≤ 2 := by
  classical
  set N := (Fintype.card U : ℝ)
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · simp [hAe]
  have hN : 0 < N := by
    obtain ⟨x, hx⟩ := hAne
    have := hA x hx
    by_contra h
    push Not at h
    have hN0 : N = 0 := le_antisymm h (by positivity)
    have hU : Fintype.card U = 0 := by simp only [N] at hN0; exact_mod_cast hN0
    rw [Fintype.card_eq_zero_iff] at hU
    simp [hN0, Finset.univ_eq_empty] at this
  -- orientation
  set σ : X → ℝ := fun x => if 0 ≤ ∑ u, c x u * W u then 1 else -1
  have hσ : ∀ x, σ x * ∑ u, c x u * W u = |∑ u, c x u * W u| := by
    intro x; simp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hσsq : ∀ x, σ x ^ 2 = 1 := by intro x; simp only [σ]; split_ifs <;> norm_num
  set f : U → ℝ := fun u => ∑ x ∈ A, σ x * c x u
  have hlin : ∑ u, f u * W u = ∑ x ∈ A, |∑ u, c x u * W u| := by
    simp only [f, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    rw [← hσ x, mul_sum]; apply sum_congr rfl; intro u _; ring
  have hlow : (#A : ℝ) * (ζ * N) < ∑ u, f u * W u := by
    rw [hlin]
    calc (#A : ℝ) * (ζ * N) = ∑ _x ∈ A, ζ * N := by simp
      _ < ∑ x ∈ A, |∑ u, c x u * W u| := sum_lt_sum_of_nonempty hAne hA
  have hW2 : ∑ u, W u ^ 2 ≤ N := by
    calc ∑ u, W u ^ 2 ≤ ∑ _u : U, (1 : ℝ) := by
          apply sum_le_sum; intro u _
          have := hW u
          nlinarith [abs_nonneg (W u), sq_abs (W u)]
      _ = N := by simp [N]
  have hf2 : ∑ u, f u ^ 2 ≤ #A * N + (#A : ℝ) * (#A - 1) * (ρ * N) := by
    have : ∑ u, f u ^ 2 = ∑ x ∈ A, ∑ x' ∈ A, σ x * σ x' * ∑ u, c x u * c x' u := by
      simp only [f, sq, sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      apply sum_congr rfl; intro x' _
      rw [mul_sum]; apply sum_congr rfl; intro u _; ring
    rw [this]
    calc ∑ x ∈ A, ∑ x' ∈ A, σ x * σ x' * ∑ u, c x u * c x' u
        ≤ ∑ x ∈ A, (N + (#A - 1) * (ρ * N)) := by
          apply sum_le_sum; intro x hx
          rw [← add_sum_erase A _ hx]
          have hdiag : σ x * σ x * ∑ u, c x u * c x u = N := by
            have : σ x * σ x = 1 := by rw [← sq]; exact hσsq x
            rw [this, one_mul]
            simp only [← sq, hc, sum_const, card_univ, nsmul_eq_mul, mul_one, N]
          rw [hdiag]
          gcongr
          calc ∑ x' ∈ A.erase x, σ x * σ x' * ∑ u, c x u * c x' u
              ≤ ∑ _x' ∈ A.erase x, ρ * N := by
                apply sum_le_sum; intro x' hx'
                have h1 := hcorr x hx x' (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm
                have h2 : |σ x * σ x'| = 1 := by
                  simp only [σ]; split_ifs <;> norm_num
                calc σ x * σ x' * ∑ u, c x u * c x' u
                    ≤ |σ x * σ x' * ∑ u, c x u * c x' u| := le_abs_self _
                  _ = |∑ u, c x u * c x' u| := by rw [abs_mul, h2, one_mul]
                  _ ≤ ρ * N := h1
            _ = (#A - 1) * (ρ * N) := by
                rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul]
                have : 1 ≤ #A := card_pos.mpr ⟨x, hx⟩
                push_cast [this]; ring
      _ = #A * N + (#A : ℝ) * (#A - 1) * (ρ * N) := by simp; ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ f W
  have hpos : 0 < (#A : ℝ) * (ζ * N) := by
    have : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr hAne
    positivity
  have key : ((#A : ℝ) * (ζ * N)) ^ 2 < (#A * N + (#A : ℝ) * (#A - 1) * (ρ * N)) * N := by
    calc ((#A : ℝ) * (ζ * N)) ^ 2 < (∑ u, f u * W u) ^ 2 := by
          exact pow_lt_pow_left₀ hlow hpos.le two_ne_zero
      _ ≤ (∑ u, f u ^ 2) * ∑ u, W u ^ 2 := hcs
      _ ≤ (#A * N + (#A : ℝ) * (#A - 1) * (ρ * N)) * N := by
          apply mul_le_mul hf2 hW2 (sum_nonneg fun _ _ => sq_nonneg _)
          have := sum_nonneg (fun u (_ : u ∈ univ) => sq_nonneg (f u)); linarith
  -- divide by `#A·N²`
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr hAne
  have : (#A : ℝ) * ζ ^ 2 < 1 + (#A - 1) * ρ := by
    have hAN : 0 < (#A : ℝ) * N ^ 2 := by positivity
    have e : ((#A : ℝ) * (ζ * N)) ^ 2 = (#A * ζ ^ 2) * (#A * N ^ 2) := by ring
    have e2 : (#A * N + (#A : ℝ) * (#A - 1) * (ρ * N)) * N = (1 + (#A - 1) * ρ) * (#A * N ^ 2) := by
      ring
    rw [e, e2] at key
    exact lt_of_mul_lt_mul_right key hAN.le
  have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast card_pos.mpr hAne
  by_cases hρs : ρ ≤ 0
  · have : (#A - 1 : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hρs
    linarith
  · push Not at hρs
    have h1 : (#A - 1 : ℝ) * ρ ≤ #A * ρ := by nlinarith
    have h2 : (#A : ℝ) * (2 * ρ) ≤ #A * ζ ^ 2 := mul_le_mul_of_nonneg_left hρ hA0.le
    nlinarith

end Quant.Limits
