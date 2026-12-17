import IrrevCapUpperConst

/-! # Chain rules over sites for kernels with a two-sided noise floor

For a positive kernel `P` with the noise floor (2) at level `η` (in model (1), `η = p`), every
further site has conditional probability in `[η, 1 - η]` given the input and any set of other
outputs. Writing `c_C(y) = Pr[Y_C = y_C | X = x] = cylMass P x C y`:

* `cylMass_insert_le`, `cylMass_union_le`: `c_{C ∪ T} ≤ (1-η)^{|T|} c_C` (with the first-wave
  `cylMass_union_ge`, `η^{|T|} c_C ≤ c_{C ∪ T}`).
* `sum_cylMass_eq`: `∑_y c_C(y) = 2^{|Cᶜ|}`; `sum_kernel_mul_local`: expectations of functions of
  `y_C` are computed from `c_C`.
* `shannonGap_le`: `∑_y c_{C'∪D} log₂ (c_{C'∪D}/c_{C'}) ≤ -2^{|(C'∪D)ᶜ|} |D| H_b(η)`, i.e. the
  conditional entropy of `Y_D` given `X = x, Y_{C'}` is at least `|D| H_b(η)`.
* `renyiGap_le` (`α ≥ 1`), `le_renyiGap` (`0 ≤ α ≤ 1`): the conditional power sums
  `∑_y c_{C'∪D}^α c_{C'}^{1-α}` are at most (resp. at least) `2^{|(C'∪D)ᶜ|} (η^α + (1-η)^α)^{|D|}`.

These are the Rényi entropy bounds "at least `|M| H_α(p)`" of Section "Upper bounds from one
missing region". The paper derives them from the mixture-of-translates form of the conditional
law; here they follow from the two-sided floor alone, applied one site at a time.
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Config V → Config V → ℝ}

omit [Fintype V] in
theorem agree_flipAt {C : Finset V} {v : V} (hv : v ∉ C) (y : Config V) :
    Agree C (flipAt y v) y :=
  fun _ hw => flipAt_ne y (fun h => hv (h ▸ hw))

theorem cylMass_pos (hP : ∀ x y, 0 < P x y) (x : Config V) (C : Finset V) (y : Config V) :
    0 < cylMass P x C y := by
  refine lt_of_lt_of_le (hP x y) ?_
  rw [← cylMass_univ (P := P) x y]
  exact cylMass_anti (fun x y => (hP x y).le) (subset_univ _) x y

theorem cylMass_flipAt {C : Finset V} {v : V} (hv : v ∉ C) (x y : Config V) :
    cylMass P x C (flipAt y v) = cylMass P x C y :=
  cylMass_congr (agree_flipAt hv y)

/-- The upper half of the chain step: a further site keeps at most a fraction `1 - η`. -/
theorem cylMass_insert_le {η : ℝ} (hη : NoiseBound η P) (x : Config V) {C : Finset V} {v : V}
    (hv : v ∉ C) (y : Config V) : cylMass P x (insert v C) y ≤ (1 - η) * cylMass P x C y := by
  have h1 := cylMass_split (P := P) x hv y
  have h2 := cylMass_insert_ge hη x hv (flipAt y v)
  rw [cylMass_flipAt hv] at h2
  linarith

/-- `c_{C ∪ T} ≤ (1-η)^{|T|} c_C`. -/
theorem cylMass_union_le {η : ℝ} (hη : NoiseBound η P) (hη1 : η ≤ 1) (x : Config V)
    (C : Finset V) {T : Finset V} (hCT : Disjoint C T) (y : Config V) :
    cylMass P x (C ∪ T) y ≤ (1 - η) ^ T.card * cylMass P x C y := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hCT' : Disjoint C T := disjoint_of_subset_right (subset_insert a T) hCT
    have haC : a ∉ C := fun h => disjoint_left.1 hCT h (mem_insert_self a T)
    have haCT : a ∉ C ∪ T := by simp [haC, ha]
    rw [card_insert_of_notMem ha, union_insert, pow_succ, mul_comm ((1 - η) ^ T.card) (1 - η),
      mul_assoc]
    exact (cylMass_insert_le hη x haCT y).trans
      (mul_le_mul_of_nonneg_left (ih hCT') (by linarith))

theorem sum_cylMass_eq (hsum : ∀ x, ∑ y, P x y = 1) (x : Config V) (C : Finset V) :
    ∑ y, cylMass P x C y = 2 ^ #Cᶜ := by
  have h := sum_cylMass_union (P := P) x C (T := Cᶜ) disjoint_compl_right
  rw [union_compl] at h
  simp only [cylMass_univ, hsum, mul_one] at h
  exact h

theorem cylMass_empty_eq (hsum : ∀ x, ∑ y, P x y = 1) (x y : Config V) :
    cylMass P x ∅ y = 1 := by
  rw [cylMass_empty, hsum]

/-- The number of configurations agreeing with `y'` on `C` is `2^{|Cᶜ|}`. -/
theorem sum_agree_one (C : Finset V) (y' : Config V) :
    ∑ y, (if Agree C y' y then (1 : ℝ) else 0) = 2 ^ #Cᶜ := by
  let P₀ : Config V → Config V → ℝ := fun _ y => if y = y' then 1 else 0
  have h := sum_cylMass_eq (P := P₀) (fun _ => by simp [P₀]) y' C
  have e : ∀ y, cylMass P₀ y' C y = if Agree C y' y then 1 else 0 := by
    intro y
    unfold cylMass
    rw [Fintype.sum_eq_single y' (fun z hz => by simp [P₀, hz])]
    simp [P₀]
  simp only [e] at h
  exact h

/-- Expectations of functions of `y_C` under `P(· | x)` are computed from `c_C`. -/
theorem sum_kernel_mul_local (x : Config V) (C : Finset V) {g : Config V → ℝ}
    (hg : ∀ y y', Agree C y y' → g y = g y') :
    ∑ y, P x y * g y = ((2 : ℝ) ^ #Cᶜ)⁻¹ * ∑ y, cylMass P x C y * g y := by
  have h2 : (0 : ℝ) < 2 ^ #Cᶜ := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ h2.ne']
  unfold cylMass
  have : ∀ y, (∑ y', if Agree C y' y then P x y' else 0) * g y =
      ∑ y', P x y' * (if Agree C y' y then g y' else 0) := by
    intro y
    rw [sum_mul]
    refine sum_congr rfl fun y' _ => ?_
    split_ifs with h
    · rw [hg y' y h]
    · simp
  rw [sum_congr rfl fun y _ => this y, sum_comm, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [← mul_sum]
  have e : ∑ y, (if Agree C y' y then g y' else 0) = g y' * 2 ^ #Cᶜ := by
    rw [← sum_agree_one C y', mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [e]; ring

/-- Pairing the two values of site `v`. -/
theorem two_mul_sum_eq (v : V) (F : Config V → ℝ) :
    2 * ∑ y, F y = ∑ y, (F y + F (flipAt y v)) := by
  rw [sum_add_distrib, sum_flip v F]; ring

/-! ## Shannon -/

/-- `∑_y c_C(y) log₂(c_C(y) / c_{C'}(y))`: `-2^{|Cᶜ|}` times the conditional entropy of `Y_C` given
`X = x` and `Y_{C'}` (for `C' ⊆ C`). -/
def shannonGap (P : Config V → Config V → ℝ) (x : Config V) (C' C : Finset V) : ℝ :=
  ∑ y, cylMass P x C y * Real.logb 2 (cylMass P x C y / cylMass P x C' y)

/-- One site: `∑_y c_{C+v} log₂(c_{C+v}/c_C) ≤ -(1/2) H_b(η) ∑_y c_C`. -/
theorem sum_entropy_step (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) (x : Config V) {C : Finset V} {v : V} (hv : v ∉ C) :
    2 * ∑ y, cylMass P x (insert v C) y *
        Real.logb 2 (cylMass P x (insert v C) y / cylMass P x C y) ≤
      -(binEntBits η * ∑ y, cylMass P x C y) := by
  rw [two_mul_sum_eq v, mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun y _ => ?_
  set A := cylMass P x C y
  set N := cylMass P x (insert v C) y
  have hA : 0 < A := cylMass_pos hP x C y
  have hN' : cylMass P x (insert v C) (flipAt y v) = A - N := by
    have := cylMass_split (P := P) x hv y; linarith
  have hAf : cylMass P x C (flipAt y v) = A := cylMass_flipAt hv x y
  rw [hN', hAf]
  have h1 := cylMass_insert_ge hη x hv y
  have h2 := cylMass_insert_le hη x hv y
  set t := N / A
  have hNt : N = A * t := by simp only [t]; field_simp
  have ht1 : η ≤ t := by simp only [t]; rw [le_div_iff₀ hA]; linarith
  have ht2 : t ≤ 1 - η := by simp only [t]; rw [div_le_iff₀ hA]; linarith
  have hAN : (A - N) / A = 1 - t := by simp only [t]; field_simp
  rw [hAN]
  have key := negEntBits_le hη0 hη2 ht1 ht2
  have e : N * Real.logb 2 t + (A - N) * Real.logb 2 (1 - t) =
      A * (t * Real.logb 2 t + (1 - t) * Real.logb 2 (1 - t)) := by rw [hNt]; ring
  rw [e]
  nlinarith

theorem card_compl_insert {C : Finset V} {v : V} (hv : v ∉ C) :
    #(insert v C)ᶜ + 1 = #Cᶜ := by
  rw [card_compl, card_compl, card_insert_of_notMem hv]
  have : #(insert v C) ≤ Fintype.card V := card_le_univ _
  rw [card_insert_of_notMem hv] at this
  omega

/-- **Shannon chain rule with the noise floor.** The conditional entropy of `Y_D` given `X = x`
and `Y_{C'}` is at least `|D| H_b(η)`. -/
theorem shannonGap_le (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) {η : ℝ}
    (hη : NoiseBound η P) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (x : Config V) (C' : Finset V)
    {D : Finset V} (hD : Disjoint C' D) :
    shannonGap P x C' (C' ∪ D) ≤ -((2 : ℝ) ^ #(C' ∪ D)ᶜ * (#D * binEntBits η)) := by
  induction D using Finset.induction_on with
  | empty =>
    unfold shannonGap
    simp only [union_empty, card_empty, Nat.cast_zero, zero_mul, mul_zero, neg_zero]
    refine le_of_eq (sum_eq_zero fun y _ => ?_)
    rw [div_self (cylMass_pos hP x C' y).ne', Real.logb_one, mul_zero]
  | insert v D hvD ih =>
    have hD' : Disjoint C' D := disjoint_of_subset_right (subset_insert v D) hD
    have hvC' : v ∉ C' := fun h => disjoint_left.1 hD h (mem_insert_self v D)
    set C'' := C' ∪ D
    have hv : v ∉ C'' := by simp [C'', hvC', hvD]
    have hU : C' ∪ insert v D = insert v C'' := union_insert v C' D
    have hcard := card_compl_insert hv
    rw [hU, card_insert_of_notMem hvD]
    have IH := ih hD'
    unfold shannonGap at IH ⊢
    have hsplit : ∀ y, cylMass P x (insert v C'') y *
          Real.logb 2 (cylMass P x (insert v C'') y / cylMass P x C' y) =
        cylMass P x (insert v C'') y *
          Real.logb 2 (cylMass P x (insert v C'') y / cylMass P x C'' y) +
        cylMass P x (insert v C'') y * Real.logb 2 (cylMass P x C'' y / cylMass P x C' y) := by
      intro y
      have hA := cylMass_pos hP x C'' y
      have hB := cylMass_pos hP x C' y
      have hN := cylMass_pos hP x (insert v C'') y
      rw [Real.logb_div hN.ne' hB.ne', Real.logb_div hN.ne' hA.ne', Real.logb_div hA.ne' hB.ne']
      ring
    simp only [hsplit, sum_add_distrib]
    have hpair : 2 * ∑ y, cylMass P x (insert v C'') y *
          Real.logb 2 (cylMass P x C'' y / cylMass P x C' y) =
        ∑ y, cylMass P x C'' y * Real.logb 2 (cylMass P x C'' y / cylMass P x C' y) := by
      rw [two_mul_sum_eq v]
      refine sum_congr rfl fun y _ => ?_
      have hAf : cylMass P x C'' (flipAt y v) = cylMass P x C'' y := cylMass_flipAt hv x y
      have hBf : cylMass P x C' (flipAt y v) = cylMass P x C' y :=
        cylMass_flipAt (fun h => hv (subset_union_left h)) x y
      have hNs : cylMass P x (insert v C'') y + cylMass P x (insert v C'') (flipAt y v) =
          cylMass P x C'' y := (cylMass_split (P := P) x hv y).symm
      rw [hAf, hBf, ← add_mul, hNs]
    have hent := sum_entropy_step hP hη hη0 hη2 x hv
    rw [sum_cylMass_eq hsum] at hent
    have h2 : (2 : ℝ) ^ #C''ᶜ = 2 * 2 ^ #(insert v C'')ᶜ := by rw [← hcard, pow_succ]; ring
    rw [h2] at hent IH
    push_cast
    nlinarith

/-! ## Rényi power sums -/

/-- `∑_y c_C(y)^α c_{C'}(y)^{1-α}`, the power sum of the conditional law of `Y_C` given `X = x`
and `Y_{C'}` (for `C' ⊆ C`), weighted by `2^{|Cᶜ|}`. -/
def renyiGap (P : Config V → Config V → ℝ) (x : Config V) (a : ℝ) (C' C : Finset V) : ℝ :=
  ∑ y, cylMass P x C y ^ a * cylMass P x C' y ^ (1 - a)

theorem renyiGap_self (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) (x : Config V)
    (a : ℝ) (C : Finset V) : renyiGap P x a C C = 2 ^ #Cᶜ := by
  unfold renyiGap
  rw [← sum_cylMass_eq hsum x C]
  refine sum_congr rfl fun y _ => ?_
  rw [← Real.rpow_add (cylMass_pos hP x C y), add_sub_cancel, Real.rpow_one]

/-- One site of the power sums: the pair `(y, y^v)` contributes `c_C^α (t^α + (1-t)^α)`. -/
theorem pair_rpow (hP : ∀ x y, 0 < P x y) {η : ℝ} (hη : NoiseBound η P) (x : Config V)
    {C : Finset V} {v : V} (hv : v ∉ C) (a : ℝ) (y : Config V) :
    ∃ t, η ≤ t ∧ t ≤ 1 - η ∧
      cylMass P x (insert v C) y ^ a + cylMass P x (insert v C) (flipAt y v) ^ a =
        cylMass P x C y ^ a * (t ^ a + (1 - t) ^ a) := by
  set A := cylMass P x C y
  set N := cylMass P x (insert v C) y
  have hA : 0 < A := cylMass_pos hP x C y
  have hN0 : 0 < N := cylMass_pos hP x (insert v C) y
  have hN' : cylMass P x (insert v C) (flipAt y v) = A - N := by
    have := cylMass_split (P := P) x hv y; linarith
  have h1 := cylMass_insert_ge hη x hv y
  have h2 := cylMass_insert_le hη x hv y
  have hN'0 : 0 < A - N := by rw [← hN']; exact cylMass_pos hP x _ _
  refine ⟨N / A, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [hN', mul_add, ← Real.mul_rpow hA.le (div_pos hN0 hA).le,
      ← Real.mul_rpow hA.le (by rw [sub_nonneg, div_le_one hA]; linarith)]
    congr 2
    · field_simp
    · field_simp

/-- Power sums of order `α ≥ 1`:
`∑_y c_{C'∪D}^α c_{C'}^{1-α} ≤ 2^{|(C'∪D)ᶜ|} (η^α + (1-η)^α)^{|D|}`. -/
theorem renyiGap_le (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) {η : ℝ}
    (hη : NoiseBound η P) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) {a : ℝ} (ha : 1 ≤ a) (x : Config V)
    (C' : Finset V) {D : Finset V} (hD : Disjoint C' D) :
    renyiGap P x a C' (C' ∪ D) ≤ 2 ^ #(C' ∪ D)ᶜ * (η ^ a + (1 - η) ^ a) ^ #D := by
  induction D using Finset.induction_on with
  | empty => simp [renyiGap_self hP hsum]
  | insert v D hvD ih =>
    have hD' : Disjoint C' D := disjoint_of_subset_right (subset_insert v D) hD
    have hvC' : v ∉ C' := fun h => disjoint_left.1 hD h (mem_insert_self v D)
    set C'' := C' ∪ D
    have hv : v ∉ C'' := by simp [C'', hvC', hvD]
    have hU : C' ∪ insert v D = insert v C'' := union_insert v C' D
    have hcard := card_compl_insert hv
    rw [hU, card_insert_of_notMem hvD]
    have IH := ih hD'
    have hK : 0 ≤ η ^ a + (1 - η) ^ a := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have key : 2 * renyiGap P x a C' (insert v C'') ≤
        (η ^ a + (1 - η) ^ a) * renyiGap P x a C' C'' := by
      unfold renyiGap
      rw [two_mul_sum_eq v, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hBf : cylMass P x C' (flipAt y v) = cylMass P x C' y :=
        cylMass_flipAt (fun h => hv (subset_union_left h)) x y
      rw [hBf, ← add_mul]
      obtain ⟨t, ht1, ht2, he⟩ := pair_rpow hP hη x hv a y
      rw [he]
      have hb := rpow_add_rpow_le ha hη0 hη2 ht1 ht2
      have hpos : 0 ≤ cylMass P x C'' y ^ a * cylMass P x C' y ^ (1 - a) :=
        mul_nonneg (Real.rpow_nonneg (cylMass_pos hP x C'' y).le _)
          (Real.rpow_nonneg (cylMass_pos hP x C' y).le _)
      nlinarith
    have h2 : (2 : ℝ) ^ #C''ᶜ = 2 * 2 ^ #(insert v C'')ᶜ := by rw [← hcard, pow_succ]; ring
    rw [h2] at IH
    have := mul_le_mul_of_nonneg_left IH hK
    rw [pow_succ]
    nlinarith

/-- Power sums of order `α ≤ 1`:
`∑_y c_{C'∪D}^α c_{C'}^{1-α} ≥ 2^{|(C'∪D)ᶜ|} (η^α + (1-η)^α)^{|D|}`. -/
theorem le_renyiGap (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) {η : ℝ}
    (hη : NoiseBound η P) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (x : Config V) (C' : Finset V) {D : Finset V} (hD : Disjoint C' D) :
    2 ^ #(C' ∪ D)ᶜ * (η ^ a + (1 - η) ^ a) ^ #D ≤ renyiGap P x a C' (C' ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp [renyiGap_self hP hsum]
  | insert v D hvD ih =>
    have hD' : Disjoint C' D := disjoint_of_subset_right (subset_insert v D) hD
    have hvC' : v ∉ C' := fun h => disjoint_left.1 hD h (mem_insert_self v D)
    set C'' := C' ∪ D
    have hv : v ∉ C'' := by simp [C'', hvC', hvD]
    have hU : C' ∪ insert v D = insert v C'' := union_insert v C' D
    have hcard := card_compl_insert hv
    rw [hU, card_insert_of_notMem hvD]
    have IH := ih hD'
    have hK : 0 ≤ η ^ a + (1 - η) ^ a := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have key : (η ^ a + (1 - η) ^ a) * renyiGap P x a C' C'' ≤
        2 * renyiGap P x a C' (insert v C'') := by
      unfold renyiGap
      rw [two_mul_sum_eq v, mul_sum]
      refine sum_le_sum fun y _ => ?_
      have hBf : cylMass P x C' (flipAt y v) = cylMass P x C' y :=
        cylMass_flipAt (fun h => hv (subset_union_left h)) x y
      rw [hBf, ← add_mul]
      obtain ⟨t, ht1, ht2, he⟩ := pair_rpow hP hη x hv a y
      rw [he]
      have hb := le_rpow_add_rpow ha0 ha hη0 hη2 ht1 ht2
      have hpos : 0 ≤ cylMass P x C'' y ^ a * cylMass P x C' y ^ (1 - a) :=
        mul_nonneg (Real.rpow_nonneg (cylMass_pos hP x C'' y).le _)
          (Real.rpow_nonneg (cylMass_pos hP x C' y).le _)
      nlinarith
    have h2 : (2 : ℝ) ^ #C''ᶜ = 2 * 2 ^ #(insert v C'')ᶜ := by rw [← hcard, pow_succ]; ring
    rw [h2] at IH
    have := mul_le_mul_of_nonneg_left IH hK
    rw [pow_succ]
    nlinarith

end Irrev.Cap.Upper
