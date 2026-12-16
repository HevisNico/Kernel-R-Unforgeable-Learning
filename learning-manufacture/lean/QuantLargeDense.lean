module

public import QuantLargeMoment
public import QuantLargeExponents

/-!
# An explicit list for bounded-degree minors

This file formalizes the subsection "An explicit list for bounded-degree minors" of the note
"Quantified derandomization for polynomials and depth-three circuits": an explicit list `S` in
`F^n` such that every nonzero polynomial `P` of total degree at most `D` vanishes on at most an
`η` fraction of `S` (property `(dense)`), as soon as `q ≥ 2D/η`.

* The curve `z ↦ (z^{e_1}, …, z^{e_n})` with the exponents of `QuantLargeExponents` turns `P`
  into a nonzero univariate polynomial of degree at most `W = D max_i e_i` (`curvePoly`).
* If `q ≥ N = ⌈2W/η⌉ + 1`, evaluate the curve on `N` distinct field elements (`listA`).
* Otherwise take an extension `K` of degree `r` with `Q = q^r ≥ N`, write the curve point in a
  basis `λ_1, …, λ_r` of `K` over `F` as `∑_j λ_j v_j(z)` and output `∑_j u_j v_j(z)` for all
  `z ∈ K` and `u ∈ F^r` (`listB`). The curve fails with probability at most `W/Q`; otherwise
  the polynomial in `u` is nonzero (its value at `u = λ` is nonzero) and fails with probability
  at most `D/q` by Schwartz–Zippel.
-/

@[expose] public section

namespace Quant.Large

open MvPolynomial Finset

section Lists

/-- The number of entries of a list satisfying a predicate is the number of indices whose entry
satisfies it. -/
theorem countP_ofFn {α : Type*} (p : α → Bool) :
    ∀ {m : ℕ} (f : Fin m → α), (List.ofFn f).countP p = #{i | p (f i)}
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn p (fun i => f i.succ),
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    split_ifs <;> simp [add_comm]

theorem countP_ofFn_equiv {α ι : Type*} [Fintype ι] (p : α → Bool) (f : ι → α) {m : ℕ}
    (e : ι ≃ Fin m) : (List.ofFn (f ∘ e.symm)).countP p = #{i | p (f i)} := by
  rw [countP_ofFn, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp e.symm (fun i => if p (f i) then 1 else 0)

end Lists

section Curve

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The bound `W = D max_i e_i` on the degree of the restriction to the curve. -/
def curveDeg (D n : ℕ) : ℕ := D * (Finset.univ : Finset (Fin n)).sup (expo D n)

/-- The restriction `P(z^{e_1}, …, z^{e_n})` of `P` to the curve, as a univariate polynomial
over `K`. -/
noncomputable def curvePoly (D : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) F) : Polynomial K :=
  ∑ α ∈ P.support, Polynomial.C (algebraMap F K (P.coeff α)) *
    Polynomial.X ^ (∑ i, α i * expo D n i)

theorem eval_curvePoly (D : ℕ) {n : ℕ} (P : MvPolynomial (Fin n) F) (z : K) :
    (curvePoly D P : Polynomial K).eval z = aeval (fun i => z ^ expo D n i) P := by
  rw [aeval_def, eval₂_eq', curvePoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

theorem coeff_curvePoly {D n : ℕ} (P : MvPolynomial (Fin n) F) (hP : P.totalDegree ≤ D)
    {α₀ : Fin n →₀ ℕ} (hα₀ : α₀ ∈ P.support) :
    (curvePoly D P : Polynomial K).coeff (∑ i, α₀ i * expo D n i) =
      algebraMap F K (P.coeff α₀) := by
  rw [curvePoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single α₀]
  · simp
  · intro α hα hne
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      exact hne (expo_injective α α₀ ((le_totalDegree hα).trans hP)
      ((le_totalDegree hα₀).trans hP) h.symm)
    · rfl
  · intro h
    exact absurd hα₀ h

theorem curvePoly_ne_zero {D n : ℕ} (P : MvPolynomial (Fin n) F) (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ D) : (curvePoly D P : Polynomial K) ≠ 0 := by
  obtain ⟨α₀, hα₀'⟩ := ne_zero_iff.mp hP0
  have hα₀ : α₀ ∈ P.support := mem_support_iff.mpr hα₀'
  intro h
  have := coeff_curvePoly (K := K) P hP hα₀
  rw [h, Polynomial.coeff_zero, eq_comm, map_eq_zero_iff _ (algebraMap F K).injective] at this
  exact (mem_support_iff.mp hα₀) this

theorem natDegree_curvePoly_le {D n : ℕ} (P : MvPolynomial (Fin n) F) (hP : P.totalDegree ≤ D) :
    (curvePoly D P : Polynomial K).natDegree ≤ curveDeg D n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hdeg : ∑ i, α i ≤ D := by
    rw [← deg_eq_sum]
    exact (le_totalDegree hα).trans hP
  calc ∑ i, α i * expo D n i ≤ ∑ i, α i * (Finset.univ : Finset (Fin n)).sup (expo D n) :=
        Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_left _ (Finset.le_sup (f := expo D n) (Finset.mem_univ i))
    _ = (∑ i, α i) * (Finset.univ : Finset (Fin n)).sup (expo D n) := by rw [Finset.sum_mul]
    _ ≤ curveDeg D n := Nat.mul_le_mul_right _ hdeg

/-- **The curve fails rarely.** A nonzero `P` of degree at most `D` vanishes at at most
`W = curveDeg D n` points of the curve. -/
theorem card_curve_roots_le [DecidableEq K] {D n : ℕ} (P : MvPolynomial (Fin n) F) (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ D) (Z : Finset K) :
    #{z ∈ Z | aeval (fun i => z ^ expo D n i) P = 0} ≤ curveDeg D n := by
  refine le_trans ?_ (natDegree_curvePoly_le (K := K) P hP)
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  rw [Finset.mem_val, Finset.mem_filter] at hz
  rw [Polynomial.mem_roots (curvePoly_ne_zero P hP0 hP), Polynomial.IsRoot, eval_curvePoly]
  exact hz.2

end Curve

section Dense

variable {F : Type*} [Field F] [Fintype F]

/-- Property `(dense)` of the note for a list: every nonzero polynomial of total degree at most
`D` vanishes on at most an `η` fraction of the entries. -/
def DenseList [DecidableEq F] {n : ℕ} (D : ℕ) (η : ℝ) (S : List (Fin n → F)) : Prop :=
  ∀ P : MvPolynomial (Fin n) F, P ≠ 0 → P.totalDegree ≤ D →
    (S.countP (fun x => eval x P = 0) : ℝ) ≤ η * S.length

/-- Schwartz–Zippel over the whole field, in real form. -/
theorem card_zeros_le [DecidableEq F] {m : ℕ} (P : MvPolynomial (Fin m) F) (hP : P ≠ 0) :
    (#{u : Fin m → F | eval u P = 0} : ℝ) ≤
      P.totalDegree / Fintype.card F * (Fintype.card F : ℝ) ^ m := by
  have h := schwartz_zippel_totalDegree hP (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at h
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have h' := (NNRat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [div_le_iff₀ hq] at h'
  exact_mod_cast h'

/-- Case `q ≥ N`: the curve evaluated at `N` distinct field elements. -/
noncomputable def listA (D n N : ℕ) (hN : N ≤ Fintype.card F) : List (Fin n → F) :=
  List.ofFn fun k : Fin N => fun i => ((Fintype.equivFin F).symm (Fin.castLE hN k)) ^ expo D n i

theorem listA_length (D n N : ℕ) (hN : N ≤ Fintype.card F) :
    (listA (F := F) D n N hN).length = N := by
  simp [listA]

theorem listA_dense [DecidableEq F] {D n N : ℕ} (hN : N ≤ Fintype.card F) (P : MvPolynomial (Fin n) F)
    (hP0 : P ≠ 0) (hP : P.totalDegree ≤ D) :
    (listA D n N hN).countP (fun x => eval x P = 0) ≤ curveDeg D n := by
  rw [listA, countP_ofFn]
  set z : Fin N → F := fun k => (Fintype.equivFin F).symm (Fin.castLE hN k)
  have hz : Function.Injective z := by
    intro k l hkl
    have := (Fintype.equivFin F).symm.injective hkl
    exact Fin.castLE_injective hN this
  calc #{k : Fin N | decide (eval (fun i => z k ^ expo D n i) P = 0) = true}
      = #({z' ∈ Finset.univ.map ⟨z, hz⟩ | aeval (fun i => z' ^ expo D n i) P = 0}) := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1
    _ ≤ curveDeg D n := card_curve_roots_le P hP0 hP _

/-- Case `q < N`: the curve over an extension `K` of degree `r`, projected to the base field
through a basis `λ`. The entry for `(z, u) ∈ K × F^r` is `∑_j u_j v_j(z)`, where
`z^{e_i} = ∑_j (v_j(z))_i λ_j`. -/
noncomputable def ptB (D n : ℕ) {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) (w : K × (Fin r → F)) : Fin n → F :=
  fun i => ∑ j, w.2 j * bas.repr (w.1 ^ expo D n i) j

noncomputable def listB (D n : ℕ) (K : Type*) [Field K] [Fintype K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) : List (Fin n → F) :=
  List.ofFn (ptB D n bas ∘ (Fintype.equivFin (K × (Fin r → F))).symm)

theorem listB_length (D n : ℕ) (K : Type*) [Field K] [Fintype K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) :
    (listB D n K bas).length = Fintype.card K * Fintype.card F ^ r := by
  simp [listB, Fintype.card_prod]

/-- The polynomial in `u` obtained by substituting `x_i = ∑_j u_j (v_j(z))_i`. -/
noncomputable def liftPoly (D : ℕ) {n : ℕ} {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) (z : K) (P : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin r) F :=
  bind₁ (fun i => ∑ j, C (bas.repr (z ^ expo D n i) j) * X j) P

omit [Fintype F] in
theorem eval_liftPoly (D : ℕ) {n : ℕ} {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) (z : K) (P : MvPolynomial (Fin n) F) (u : Fin r → F) :
    eval u (liftPoly D bas z P) = eval (ptB D n bas (z, u)) P := by
  change eval₂Hom (RingHom.id F) u (bind₁ _ P) = _
  rw [eval₂Hom_bind₁]
  change eval _ P = _
  congr 2
  funext i
  simp [ptB, mul_comm]

omit [Fintype F] in
theorem aeval_liftPoly (D : ℕ) {n : ℕ} {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) (z : K) (P : MvPolynomial (Fin n) F) :
    aeval (fun j => bas j) (liftPoly D bas z P) = aeval (fun i => z ^ expo D n i) P := by
  rw [liftPoly, aeval_bind₁]
  congr 2
  funext i
  conv_rhs => rw [← bas.sum_repr (z ^ expo D n i)]
  simp [Algebra.smul_def]

omit [Fintype F] in
theorem totalDegree_liftPoly_le (D : ℕ) {n : ℕ} {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (bas : Module.Basis (Fin r) F K) (z : K) (P : MvPolynomial (Fin n) F) :
    (liftPoly D bas z P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_bind₁_le _ (fun i => ?_) P
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_X _).le

theorem listB_dense [DecidableEq F] {D n : ℕ} (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
    {r : ℕ} (bas : Module.Basis (Fin r) F K) (P : MvPolynomial (Fin n) F)
    (hP0 : P ≠ 0) (hP : P.totalDegree ≤ D) :
    ((listB D n K bas).countP (fun x => eval x P = 0) : ℝ) ≤
      (curveDeg D n / Fintype.card K + D / Fintype.card F) *
        (Fintype.card K * (Fintype.card F : ℝ) ^ r) := by
  rw [listB, countP_ofFn_equiv]
  set Q : ℝ := (Fintype.card K : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqr : (Fintype.card (Fin r → F) : ℝ) = q ^ r := by simp [q]
  -- split over `z`
  have hsplit : (#{w : K × (Fin r → F) | decide (eval (ptB D n bas w) P = 0) = true} : ℝ) =
      ∑ z : K, (#{u : Fin r → F | eval u (liftPoly D bas z P) = 0} : ℝ) := by
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [eval_liftPoly]
  -- bound for each `z`
  have hz : ∀ z : K, (#{u : Fin r → F | eval u (liftPoly D bas z P) = 0} : ℝ) ≤
      (if aeval (fun i => z ^ expo D n i) P = 0 then q ^ r else 0) + D / q * q ^ r := by
    intro z
    split_ifs with hroot
    · have : (#{u : Fin r → F | eval u (liftPoly D bas z P) = 0} : ℝ) ≤ q ^ r := by
        rw [← hqr]
        exact_mod_cast Finset.card_filter_le _ _
      have : (0 : ℝ) ≤ D / q * q ^ r := by positivity
      linarith
    · have hne : liftPoly D bas z P ≠ 0 := by
        intro h0
        apply hroot
        rw [← aeval_liftPoly D bas z P, h0, map_zero]
      rw [zero_add]
      refine (card_zeros_le _ hne).trans ?_
      gcongr
      exact_mod_cast (totalDegree_liftPoly_le D bas z P).trans hP
  have hroots : (#{z : K | aeval (fun i => z ^ expo D n i) P = 0} : ℝ) ≤ curveDeg D n := by
    exact_mod_cast card_curve_roots_le (K := K) P hP0 hP Finset.univ
  rw [hsplit]
  calc ∑ z : K, (#{u : Fin r → F | eval u (liftPoly D bas z P) = 0} : ℝ)
      ≤ ∑ z : K, ((if aeval (fun i => z ^ expo D n i) P = 0 then q ^ r else 0) +
          D / q * q ^ r) := Finset.sum_le_sum fun z _ => hz z
    _ = (#{z : K | aeval (fun i => z ^ expo D n i) P = 0} : ℝ) * q ^ r +
          Q * (D / q * q ^ r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.natCast_card_filter, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
    _ ≤ (curveDeg D n : ℝ) * q ^ r + Q * (D / q * q ^ r) := by gcongr
    _ = (curveDeg D n / Q + D / q) * (Q * q ^ r) := by
        field_simp

end Dense

section FinalList

/-- `N = ⌈2W/η⌉ + 1`, with `W = curveDeg D n`. -/
noncomputable def denseN (D : ℕ) (η : ℝ) (n : ℕ) : ℕ := ⌈2 * (curveDeg D n : ℝ) / η⌉₊ + 1

/-- The smallest `r` with `q^r ≥ N`. -/
noncomputable def extDeg (q N : ℕ) (hq : 1 < q) : ℕ :=
  Nat.find (⟨N, (Nat.lt_pow_self hq).le⟩ : ∃ r, N ≤ q ^ r)

theorem extDeg_spec (q N : ℕ) (hq : 1 < q) : N ≤ q ^ extDeg q N hq :=
  Nat.find_spec (⟨N, (Nat.lt_pow_self hq).le⟩ : ∃ r, N ≤ q ^ r)

theorem extDeg_ne_zero {q N : ℕ} (hq : 1 < q) (hN : ¬ N ≤ q) : extDeg q N hq ≠ 0 := by
  intro h0
  have := extDeg_spec q N hq
  rw [h0, pow_zero] at this
  omega

theorem pow_extDeg_lt {q N : ℕ} (hq : 1 < q) (hN : ¬ N ≤ q) :
    q ^ extDeg q N hq < N * N := by
  have hr := extDeg_ne_zero hq hN
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hmin : ¬ N ≤ q ^ s := Nat.find_min (⟨N, (Nat.lt_pow_self hq).le⟩ : ∃ r, N ≤ q ^ r)
    (by
      change s < extDeg q N hq
      omega)
  rw [hs, pow_succ]
  push Not at hN hmin
  exact Nat.mul_lt_mul'' hmin hN

variable (F : Type*) [Field F] [Fintype F]

/-- **The explicit list for bounded-degree minors.** If `q ≥ N` the curve on `N` distinct field
elements; otherwise the projected curve over the extension `FiniteField.Extension F p r` of degree
`r = extDeg q N` (with `p` the characteristic), in the basis given by
`Module.finBasisOfFinrankEq`. -/
noncomputable def denseList (D : ℕ) (η : ℝ) (n : ℕ) : List (Fin n → F) :=
  if h : denseN D η n ≤ Fintype.card F then listA D n (denseN D η n) h
  else
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have : NeZero (extDeg (Fintype.card F) (denseN D η n) hq) := ⟨extDeg_ne_zero hq h⟩
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    letI : Fintype (FiniteField.Extension F (ringChar F) (extDeg (Fintype.card F)
      (denseN D η n) hq)) := Fintype.ofFinite _
    listB D n (FiniteField.Extension F (ringChar F) (extDeg (Fintype.card F) (denseN D η n) hq))
      (Module.finBasisOfFinrankEq F _ (FiniteField.finrank_extension F (ringChar F) _))

variable {F}

theorem curveDeg_le_denseN (D : ℕ) (η : ℝ) (n : ℕ) :
    2 * (curveDeg D n : ℝ) / η ≤ denseN D η n := by
  rw [denseN, Nat.cast_add, Nat.cast_one]
  have := Nat.le_ceil (2 * (curveDeg D n : ℝ) / η)
  linarith

/-- **Property `(dense)` and the size of the explicit list.** For `q ≥ 2D/η` the list is
nonempty, has at most `N^4` entries, and every nonzero polynomial of total degree at most `D`
vanishes on at most an `η` fraction of it. -/
theorem denseList_spec [DecidableEq F] (D : ℕ) {η : ℝ} (hη : 0 < η) (n : ℕ)
    (hq : 2 * (D : ℝ) / η ≤ Fintype.card F) :
    DenseList D η (denseList F D η n) ∧ 0 < (denseList F D η n).length ∧
      (denseList F D η n).length ≤ denseN D η n ^ 4 := by
  have hNpos : 0 < denseN D η n := Nat.succ_pos _
  have hW := curveDeg_le_denseN D η n
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  unfold denseList
  split_ifs with h
  · refine ⟨fun P hP0 hP => ?_, ?_, ?_⟩
    · rw [listA_length]
      refine (Nat.cast_le.mpr (listA_dense h P hP0 hP)).trans ?_
      rw [div_le_iff₀ hη] at hW
      nlinarith
    · rw [listA_length]
      exact hNpos
    · rw [listA_length]
      calc denseN D η n = denseN D η n ^ 1 := (pow_one _).symm
        _ ≤ denseN D η n ^ 4 := Nat.pow_le_pow_right hNpos (by norm_num)
  · have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have : NeZero (extDeg (Fintype.card F) (denseN D η n) hq1) := ⟨extDeg_ne_zero hq1 h⟩
    have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    set r := extDeg (Fintype.card F) (denseN D η n) hq1 with hr
    set K := FiniteField.Extension F (ringChar F) r
    let : Fintype K := Fintype.ofFinite K
    classical
    have hK : Fintype.card K = Fintype.card F ^ r := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
    have hKN : denseN D η n ≤ Fintype.card K := by
      rw [hK]
      exact extDeg_spec _ _ hq1
    have hKlt : Fintype.card K < denseN D η n * denseN D η n := by
      rw [hK]
      exact pow_extDeg_lt hq1 h
    refine ⟨fun P hP0 hP => ?_, ?_, ?_⟩
    · rw [listB_length]
      refine (listB_dense K _ P hP0 hP).trans ?_
      have hKpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
      have h1 : (curveDeg D n : ℝ) / Fintype.card K ≤ η / 2 := by
        rw [div_le_iff₀ hKpos]
        have : (denseN D η n : ℝ) ≤ Fintype.card K := by exact_mod_cast hKN
        rw [div_le_iff₀ hη] at hW
        nlinarith
      have h2 : (D : ℝ) / Fintype.card F ≤ η / 2 := by
        rw [div_le_iff₀ hqpos]
        rw [div_le_iff₀ hη] at hq
        nlinarith
      have hpos : (0 : ℝ) ≤ Fintype.card K * (Fintype.card F : ℝ) ^ r := by positivity
      push_cast
      nlinarith
    · rw [listB_length]
      exact Nat.mul_pos Fintype.card_pos (Nat.pow_pos Fintype.card_pos)
    · rw [listB_length, ← hK]
      calc Fintype.card K * Fintype.card K ≤ (denseN D η n * denseN D η n) *
            (denseN D η n * denseN D η n) := Nat.mul_le_mul hKlt.le hKlt.le
        _ = denseN D η n ^ 4 := by ring

/-- The exponents have magnitude `(n+1)^{O_D(1)}`. -/
theorem expo_le (D n : ℕ) (i : Fin n) :
    expo D n i ≤ 2 * D * (D + 1) ^ (2 * D) * (n + 1) ^ ((2 * D + 1) * (2 * D)) := by
  have hB : digitBase D n ≤ (D + 1) * (n + 1) ^ (2 * D) := by
    rw [digitBase]
    have : n ^ (2 * D) ≤ (n + 1) ^ (2 * D) := Nat.pow_le_pow_left (Nat.le_succ n) _
    have : 1 ≤ (n + 1) ^ (2 * D) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hbase : 1 ≤ (D + 1) * (n + 1) ^ (2 * D + 1) := by
    have : 1 ≤ (n + 1) ^ (2 * D + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hterm : ∀ j ∈ range (2 * D), ((i : ℕ) + 1) ^ j * digitBase D n ^ j ≤
      ((D + 1) * (n + 1) ^ (2 * D + 1)) ^ (2 * D) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← mul_pow]
    calc (((i : ℕ) + 1) * digitBase D n) ^ j ≤ ((D + 1) * (n + 1) ^ (2 * D + 1)) ^ j := by
          apply Nat.pow_le_pow_left
          calc ((i : ℕ) + 1) * digitBase D n ≤ (n + 1) * ((D + 1) * (n + 1) ^ (2 * D)) :=
                Nat.mul_le_mul (by omega) hB
            _ = (D + 1) * (n + 1) ^ (2 * D + 1) := by ring
      _ ≤ ((D + 1) * (n + 1) ^ (2 * D + 1)) ^ (2 * D) := Nat.pow_le_pow_right hbase hj.le
  calc expo D n i ≤ ∑ _j ∈ range (2 * D), ((D + 1) * (n + 1) ^ (2 * D + 1)) ^ (2 * D) :=
        Finset.sum_le_sum hterm
    _ = 2 * D * (D + 1) ^ (2 * D) * (n + 1) ^ ((2 * D + 1) * (2 * D)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_pow, ← pow_mul]
        ring

/-- **Polynomial size.** `N ≤ (n+1)^k` for a `k` depending only on `D` and `η`. -/
theorem denseN_le (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ n : ℕ, denseN D η n ≤ (n + 1) ^ k := by
  set c : ℕ := D * (2 * D * (D + 1) ^ (2 * D))
  set k₁ : ℕ := (2 * D + 1) * (2 * D)
  have hW : ∀ n, curveDeg D n ≤ c * (n + 1) ^ k₁ := by
    intro n
    rw [curveDeg, show c * (n + 1) ^ k₁ = D * (2 * D * (D + 1) ^ (2 * D) * (n + 1) ^ k₁) by
      simp only [c]; ring]
    exact Nat.mul_le_mul_left _ (Finset.sup_le fun i _ => expo_le D n i)
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 * (c : ℝ) / η + 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k₀ + k₁, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : curveDeg D 0 = 0 := by simp [curveDeg]
    simp [denseN, this]
  have hcast : (denseN D η n : ℝ) ≤ 2 * (curveDeg D n : ℝ) / η + 2 := by
    rw [denseN, Nat.cast_add, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (curveDeg D n : ℝ) / η by positivity)
    linarith
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k₁ := one_le_pow₀ (by linarith)
  have hWr : (curveDeg D n : ℝ) ≤ c * ((n : ℝ) + 1) ^ k₁ := by exact_mod_cast hW n
  have h2 : (2 : ℝ) ^ k₀ ≤ ((n : ℝ) + 1) ^ k₀ := pow_le_pow_left₀ (by norm_num) hn1 k₀
  have : (denseN D η n : ℝ) ≤ ((n : ℝ) + 1) ^ (k₀ + k₁) := by
    calc (denseN D η n : ℝ) ≤ 2 * (curveDeg D n : ℝ) / η + 2 := hcast
      _ ≤ 2 * (c * ((n : ℝ) + 1) ^ k₁) / η + 2 * ((n : ℝ) + 1) ^ k₁ := by
          gcongr
          linarith
      _ = (2 * (c : ℝ) / η + 2) * ((n : ℝ) + 1) ^ k₁ := by ring
      _ ≤ (2 : ℝ) ^ k₀ * ((n : ℝ) + 1) ^ k₁ := by gcongr
      _ ≤ ((n : ℝ) + 1) ^ k₀ * ((n : ℝ) + 1) ^ k₁ := by gcongr
      _ = ((n : ℝ) + 1) ^ (k₀ + k₁) := by rw [pow_add]
  exact_mod_cast this

end FinalList

end Quant.Large
