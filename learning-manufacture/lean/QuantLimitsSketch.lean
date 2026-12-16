import QuantLimitsUniform

/-! # Limits of voting: a linear sketch in each bin

Section "A linear sketch in each bin" of the note. For a field `K ⊇ 𝔽₂` (the note's `𝔽_Q`),
an assignment `h` of indices to bins, and `x ∈ 𝔽₂^n`, bit `t < s` of bin `B` has field
coefficient `c_{B,t}(a) = ∑_{h(i)=B} x_i a^{si+t}`, and the prefix bit is `⟨b, c_{B,t}(a)⟩`.

* `combo_poly_ne_zero`: a nonempty `𝔽₂`-combination of coefficients of occupied bins is a nonzero
  polynomial in `a`, because the exponents `si+t` are distinct;
* `card_bad_le`: the set of `a` for which the coefficients of a family `J` of occupied
  (bin, bit) pairs are `𝔽₂`-dependent has at most `2^{|J|}·(sn)` elements (root bound and union
  bound over the `2^{|J|}` combinations);
* `sketch_uniform`: outside that set the bits are jointly uniform over `b`.
-/

namespace Quant.Limits
open Finset Polynomial

section sketch
variable {K : Type*} [Field K] [Algebra F2 K] {β : Type*} [DecidableEq β]

/-- The field coefficient of bit `t` of bin `B`: `c_{B,t}(a) = ∑_{h(i)=B} x_i a^{si+t}`. -/
def coef {n : ℕ} (h : ℕ → β) (s : ℕ) (x : Fin n → F2) (a : K) (B : β) (t : ℕ) : K :=
  ∑ i : Fin n, if h i = B then x i • a ^ (s * i + t) else 0

theorem exps_inj {s i i' t t' : ℕ} (ht : t < s) (ht' : t' < s) (h : s * i + t = s * i' + t') :
    i = i' ∧ t = t' := by
  have hs : 0 < s := by omega
  have h1 := congrArg (· / s) h
  have h2 := congrArg (· % s) h
  simp only [Nat.mul_add_div hs, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt ht', add_zero] at h1
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h2
  exact ⟨h1, h2⟩

/-- The polynomial whose value at `a` is the combination `∑_{j ∈ J} φ_j c_j(a)`. -/
noncomputable def comboPoly {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s))
    (φ : J → F2) : K[X] :=
  ∑ j : J, ∑ i : Fin n,
    if h i = j.1.1 then C (algebraMap F2 K (φ j * x i)) * X ^ (s * i + j.1.2) else 0

theorem comboPoly_eval {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s))
    (φ : J → F2) (a : K) :
    (comboPoly h x J φ).eval a = ∑ j : J, φ j • coef h s x a j.1.1 j.1.2 := by
  simp only [comboPoly, eval_finsetSum, coef, smul_sum]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  split_ifs
  · simp [Algebra.smul_def, mul_assoc]
  · simp

theorem comboPoly_natDegree {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s))
    (φ : J → F2) : (comboPoly (K := K) h x J φ).natDegree ≤ s * n := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_sum_le_of_forall_le
  intro i _
  split_ifs
  · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := i.2; have := j.1.2.2
    nlinarith
  · simp

/-- A bin is occupied by `x` under `h` if it contains an index where `x` is one. -/
def Occupied {n : ℕ} (h : ℕ → β) (x : Fin n → F2) (B : β) : Prop := ∃ i : Fin n, h i = B ∧ x i ≠ 0

/-- **Distinct exponents**: a nonempty combination of coefficients of occupied bins is a nonzero
polynomial. -/
theorem comboPoly_ne_zero {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s))
    (hJ : ∀ j ∈ J, Occupied h x j.1) (φ : J → F2) (hφ : φ ≠ 0) :
    comboPoly (K := K) h x J φ ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, φ j₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hφ (funext hc)
  obtain ⟨i₀, hi₀, hx₀⟩ := hJ j₀.1 j₀.2
  intro h0
  have hc := congrArg (fun P : K[X] => P.coeff (s * i₀ + j₀.1.2)) h0
  simp only [comboPoly, finsetSum_coeff, coeff_zero] at hc
  rw [sum_eq_single j₀] at hc
  · rw [sum_eq_single i₀] at hc
    · simp [hi₀, f2_ne_zero hj₀, f2_ne_zero hx₀] at hc
    · intro i _ hi
      split_ifs
      · rw [coeff_C_mul_X_pow]
        apply ite_eq_right
        intro he
        exact hi (Fin.ext (exps_inj j₀.1.2.2 j₀.1.2.2 he.symm).1)
      · simp
    · simp
  · intro j _ hj
    apply sum_eq_zero
    intro i _
    split_ifs with hij
    · rw [coeff_C_mul_X_pow]
      apply ite_eq_right
      intro he
      obtain ⟨e1, e2⟩ := exps_inj j₀.1.2.2 j.1.2.2 he
      apply hj
      apply Subtype.ext
      apply Prod.ext
      · rw [← hij, ← hi₀, Fin.ext e1]
      · exact Fin.ext e2.symm
    · simp
  · simp

variable [Fintype K] [DecidableEq K]

/-- The values of `a` for which the coefficients indexed by `J` are `𝔽₂`-dependent. -/
noncomputable def bad {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s)) : Finset K :=
  {a | ∃ φ : J → F2, φ ≠ 0 ∧ ∑ j : J, φ j • coef h s x a j.1.1 j.1.2 = 0}

/-- **Rank loss is rare**: at most `2^{|J|}·(sn)` values of `a` give dependent coefficients. -/
theorem card_bad_le {n s : ℕ} (h : ℕ → β) (x : Fin n → F2) (J : Finset (β × Fin s))
    (hJ : ∀ j ∈ J, Occupied h x j.1) : #(bad (K := K) h x J) ≤ 2 ^ #J * (s * n) := by
  classical
  have hsub : bad (K := K) h x J ⊆ (univ.filter fun φ : J → F2 => φ ≠ 0).biUnion
      fun φ => (comboPoly (K := K) h x J φ).roots.toFinset := by
    intro a ha
    simp only [bad, mem_filter, mem_univ, true_and] at ha
    obtain ⟨φ, hφ, h0⟩ := ha
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Multiset.mem_toFinset]
    refine ⟨φ, hφ, (mem_roots (comboPoly_ne_zero h x J hJ φ hφ)).mpr ?_⟩
    rw [IsRoot.def, comboPoly_eval]; exact h0
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ φ ∈ univ.filter (fun φ : J → F2 => φ ≠ 0),
        #((comboPoly (K := K) h x J φ).roots.toFinset)
      ≤ ∑ _φ ∈ univ.filter (fun φ : J → F2 => φ ≠ 0), s * n := by
        apply sum_le_sum; intro φ _
        exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (comboPoly_natDegree _ _ _ _))
    _ ≤ ∑ _φ : J → F2, s * n := sum_le_sum_of_subset (filter_subset _ _)
    _ = 2 ^ #J * (s * n) := by simp [ZMod.card]

/-- **Full rank gives uniform sketches**: outside `bad`, the bits `⟨b, c_j(a)⟩`, `j ∈ J`, are
jointly uniform over `b`. -/
theorem sketch_uniform {ι : Type*} [Fintype ι] (bK : Module.Basis ι F2 K) {n s : ℕ} (h : ℕ → β)
    (x : Fin n → F2) (J : Finset (β × Fin s)) {a : K} (ha : a ∉ bad h x J) (w : J → F2) :
    #{b : K | ∀ j : J, ip bK b (coef h s x a j.1.1 j.1.2) = w j} * 2 ^ #J = Fintype.card K := by
  have := ip_uniform bK (fun j : J => coef h s x a j.1.1 j.1.2) ?_ w
  · simpa using this
  intro φ hφ h0
  apply ha
  simp only [bad, mem_filter, mem_univ, true_and]
  exact ⟨φ, hφ, h0⟩

end sketch

end Quant.Limits
