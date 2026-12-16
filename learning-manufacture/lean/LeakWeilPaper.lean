module

public import LeakWeilProjection

/-! Paper-facing statements for the trace phase of the shifted-table paper.
The index `x ∈ F₂ⁿ` is read through its first `n' ∈ {n-1, n}` bits in an
arbitrary binary basis of a field with `2^{n'}` elements; such a field and
basis exist for every `n' ≥ 1`. The odd-power bound for sums of odd monomials
is also recorded in the form used for the recovery construction. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical ProbeBounds.Sampling

open Exposure Polynomial

/-! ### Odd monomials -/

section OddSums
variable {K : Type} [Field K] [Fintype K] [Algebra F K]

/-- `∑_{j<m} c_j X^{2j+1}`. -/
def oddPoly (m : ℕ) (c : ℕ → K) : K[X] := ∑ j ∈ range m, C (c j) * X^(2*j+1)

omit [Fintype K] [Algebra F K] in
theorem oddPoly_coeff (m : ℕ) (c : ℕ → K) (n : ℕ) :
    (oddPoly m c).coeff n = ∑ j ∈ range m, if n = 2*j+1 then c j else 0 := by
  rw [oddPoly,finsetSum_coeff]
  exact sum_congr rfl fun j _ => coeff_C_mul_X_pow _ _ _

omit [Fintype K] [Algebra F K] in
theorem oddPoly_coeff_odd (m : ℕ) (c : ℕ → K) {i : ℕ} (hi : i < m) :
    (oddPoly m c).coeff (2*i+1) = c i := by
  rw [oddPoly_coeff,sum_eq_single i]
  · simp
  · intro j _ hj; rw [ite_eq_right (by omega)]
  · intro h; exact absurd (mem_range.mpr hi) h

omit [Fintype K] [Algebra F K] in
theorem oddPoly_coeff_even (m : ℕ) (c : ℕ → K) (i : ℕ) : (oddPoly m c).coeff (2*i) = 0 := by
  rw [oddPoly_coeff]
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- **Odd-power Weil bound for sums of odd monomials.** If some `c_j ≠ 0` with `j < m`, then
`|∑_z (-1)^{Tr(∑_{j<m} c_j z^{2j+1})}| ≤ (2m-2)√q`. -/
theorem odd_sum_weil {m : ℕ} (c : ℕ → K) (hc : ∃ j < m, c j ≠ 0) :
    |∑ z : K, sign (Algebra.trace F K (∑ j ∈ range m, c j * z^(2*j+1)))| ≤
      (2*(m:ℝ) - 2) * Real.sqrt (Fintype.card K) := by
  obtain ⟨i,hi,hci⟩ := hc
  have hne : oddPoly m c ≠ 0 := by
    intro h
    have := oddPoly_coeff_odd m c hi
    rw [h,coeff_zero] at this
    exact hci this.symm
  have hodd : Odd (oddPoly m c).natDegree := by
    rcases Nat.even_or_odd (oddPoly m c).natDegree with ⟨r,hr⟩ | h
    · have := oddPoly_coeff_even m c r
      rw [two_mul,← hr] at this
      exact absurd (leadingCoeff_eq_zero.mp this) hne
    exact h
  have hdeg : (oddPoly m c).natDegree ≤ 2*m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have := mem_range.mp hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h := odd_weil hodd
  have he (z : K) : (oddPoly m c).eval z = ∑ j ∈ range m, c j * z^(2*j+1) := by
    simp [oddPoly,eval_finsetSum]
  simp only [he] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : 1 ≤ m := by omega
  have h2 : ((oddPoly m c).natDegree : ℝ) ≤ 2*m - 1 := by
    have : ((2*m-1 : ℕ) : ℝ) = 2*m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hdeg
  linarith

end OddSums

/-! ### Existence of the field and of a binary basis -/

/-- For every `n' ≥ 1` there is a finite field with `2^{n'}` elements over `F₂`
and a binary basis identifying `F₂^{n'}` with it. -/
theorem exists_field (n' : ℕ) (hn : n' ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Fintype.card K = 2^n' ∧ Nonempty ((Fin n' → F) ≃ₗ[F] K) := by
  let : Fintype (GaloisField 2 n') := Fintype.ofFinite _
  refine ⟨GaloisField 2 n',inferInstance,inferInstance,inferInstance,?_,?_⟩
  · rw [Fintype.card_eq_nat_card,GaloisField.card 2 n' hn]
  · refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    rw [Module.finrank_fin_fun,GaloisField.finrank 2 hn]

/-- At least one of `n` and `n-1` is not divisible by three when `n ≥ 1`. -/
theorem exists_width (n : ℕ) (hn : 1 ≤ n) : ¬ 3 ∣ n ∨ ¬ 3 ∣ (n-1) := by
  omega

/-! ### All estimates on the trace phase -/

/-- **The trace phases of the paper.** Let `n' ∈ {n-1, n}`, `K` a field with `2^{n'}` elements,
`e` any binary basis and `g(x) = (-1)^{Tr(λ (x')⁷)}` with `λ ≠ 0` on `x ∈ F₂ⁿ`. Then every
binary Walsh coefficient satisfies `|ĝ| ≤ 6/√N'` and `|ĝ|² ≤ 72/N`, the mean satisfies
`|E g| ≤ 6√(2/N)`, the coefficient vanishes on every frequency meeting an ignored bit, and
`η(g) ≤ 17/N' ≤ 34/N`. -/
theorem phase_bounds {K : Type} [Field K] [Fintype K] [Algebra F K] {n n' : ℕ}
    (hK : Fintype.card K = 2^n') (h1 : n' ≤ n) (h2 : n ≤ n' + 1)
    (e : (Fin n' → F) ≃ₗ[F] K) {l : K} (hl : l ≠ 0) :
    (∀ χ : Mask (Fin n → F),
      |𝔼 x, indexPhase (readIndex h1 e) l x * sign (χ x)| ≤ 6 / Real.sqrt (2^n') ∧
      |𝔼 x, indexPhase (readIndex h1 e) l x * sign (χ x)|^2 ≤ 72 / 2^n) ∧
    (∀ χ : Mask (Fin n → F), (∃ u, readIndex h1 e u = 0 ∧ χ u ≠ 0) →
      𝔼 x, indexPhase (readIndex h1 e) l x * sign (χ x) = 0) ∧
    |𝔼 x, indexPhase (readIndex h1 e) l x| ≤ 6 * Real.sqrt (2 / 2^n) ∧
    eta (indexPhase (readIndex h1 e) l) ≤ 17 / 2^n' ∧
    eta (indexPhase (readIndex h1 e) l) ≤ 34 / 2^n := by
  have hπ := readIndex_surjective h1 e
  have hc := card_index_le (n := n) hK h2
  have hV : ((Fintype.card (Fin n → F) : ℕ) : ℝ) = 2^n := by rw [card_index]; push_cast; ring
  have hK' : ((Fintype.card K : ℕ) : ℝ) = 2^n' := by rw [hK]; push_cast; ring
  refine ⟨fun χ => ⟨?_,?_⟩,fun χ ⟨u,hu,hχ⟩ => index_walsh_ignored _ l χ hu hχ,?_,?_,?_⟩
  · have := index_walsh hπ hl χ
    rwa [hK'] at this
  · have := index_walsh_sq hπ hl hc χ
    rwa [hV] at this
  · have := index_mean_N hπ hl hc
    rwa [hV] at this
  · have := index_eta hπ hl
    rwa [hK'] at this
  · have := index_eta_N hπ hl hc
    rwa [hV] at this

/-- The binary Walsh character `x ↦ a·x` on `F₂ⁿ`. -/
def dotMask {n : ℕ} (a : Fin n → F) : Mask (Fin n → F) where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- `|ĝ(a)| = |E_x (-1)^{Tr(λ (x')⁷) + a·x}| ≤ 6/√N'` for every frequency `a ∈ F₂ⁿ`. -/
theorem phase_walsh_dot {K : Type} [Field K] [Fintype K] [Algebra F K] {n n' : ℕ}
    (hK : Fintype.card K = 2^n') (h1 : n' ≤ n) (e : (Fin n' → F) ≃ₗ[F] K) {l : K} (hl : l ≠ 0)
    (a : Fin n → F) :
    |𝔼 x, indexPhase (readIndex h1 e) l x * sign (∑ i, a i * x i)| ≤ 6 / Real.sqrt (2^n') := by
  have h := index_walsh (readIndex_surjective h1 e) hl (dotMask a)
  have hK' : ((Fintype.card K : ℕ) : ℝ) = 2^n' := by rw [hK]; push_cast; ring
  rw [hK'] at h
  exact h

end Leak.Weil
