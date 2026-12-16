module

public import QuantSmallSampler
public import QuantSmallRank
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log

/-! # Hitting polynomials with rare zeros (Corollary `hit`)

Section "A single list for rare zeros" of the note. For `C q^{-d} ≤ 1/2` one applies the sampler
to `g = 1 - f^{q-1}` with `a = 0` and `ε = 1/4`. Otherwise `d < log₂(2C)`; with
`b = ⌈log₂(2C)⌉` one appends the points with at most `b` nonzero coordinates drawn from a fixed
alphabet of `min(q, b+1)` elements containing zero: reducing by `x^q = x`, choosing a surviving
monomial and zeroing the variables outside its support, repeated univariate interpolation gives a
hit. Repeating entries up to the next power of two gives a seed of `O_C(log(n+1))` bits. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type u} [Field F] [Fintype F]

/-- The hitting property of Corollary `hit` for a list `H`: every nonzero polynomial function of
degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}` (for any `d`) is nonzero at some entry. -/
def HitsRare {n : ℕ} {ι : Type*} (C : ℝ) (H : ι → Fin n → F) : Prop :=
  ∀ (d : ℕ) (f : (Fin n → F) → F), IsPolyFn d f → (∃ x, f x ≠ 0) →
    probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ i, f (H i) ≠ 0

/-! ### Few variables: points of low weight -/

/-- A nonzero function of degree at most `d` is nonzero at some point with at most `d` nonzero
coordinates, all in an alphabet `T ∋ 0` with more than `min(q-1, d)` elements. Reduce by
`x^q = x`, choose a surviving monomial, set the variables outside its support to zero, and apply
repeated univariate interpolation (the combinatorial Nullstellensatz). -/
theorem exists_lowWeight_ne {n d : ℕ} {f : (Fin n → F) → F} (hf : IsPolyFn d f)
    (hne : ∃ x, f x ≠ 0) (T : Finset F) (h0 : (0 : F) ∈ T)
    (hT : min (Fintype.card F - 1) d < T.card) :
    ∃ x : Fin n → F, (∀ i, x i ∈ T) ∧ (Finset.univ.filter fun i => x i ≠ 0).card ≤ d ∧
      f x ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_dot_evalRow hf
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, c α₀ ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hne
    exact hx (by rw [hc x, show c = 0 from funext h, zero_dotProduct])
  set U : Finset (Fin n) := Finset.univ.filter fun i => (α₀.1 i : ℕ) ≠ 0 with hU
  set good : Finset (RedMon F n d) :=
    Finset.univ.filter fun α => ∀ i, i ∉ U → (α.1 i : ℕ) = 0 with hgood
  set P : MvPolynomial (Fin n) F := ∑ α ∈ good, MvPolynomial.monomial α.toFinsupp (c α) with hP
  have heval : ∀ x, MvPolynomial.eval x P = ∑ α ∈ good, c α * evalRow d x α := by
    intro x
    simp only [hP, map_sum, MvPolynomial.eval_monomial, evalRow]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [RedMon.toFinsupp]
  have hfx : ∀ x : Fin n → F, (∀ i, i ∉ U → x i = 0) → f x = MvPolynomial.eval x P := by
    intro x hx
    rw [hc x, heval, dotProduct]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun α _ hα => ?_
    obtain ⟨i, hiU, hi⟩ : ∃ i, i ∉ U ∧ (α.1 i : ℕ) ≠ 0 := by
      by_contra h
      push Not at h
      exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [evalRow]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx i hiU, zero_pow hi]), mul_zero]
  have hα₀good : α₀ ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hP0 : P ≠ 0 := by
    intro hP0
    have hcoef := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff α₀.toFinsupp) hP0
    simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoef
    rw [Finset.sum_eq_single α₀] at hcoef
    · simp only [ite_true] at hcoef
      exact hα₀ (by simpa using hcoef)
    · intro β _ hβ
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (RedMon.toFinsupp_injective h) hβ
    · intro h
      exact absurd hα₀good h
  set Sx : Fin n → Finset F := fun i => if i ∈ U then T else {0} with hSx
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hdeg : ∀ i, MvPolynomial.degreeOf i P < (Sx i).card := by
    intro i
    have hpos : 0 < (Sx i).card := by
      by_cases hi : i ∈ U
      · simpa [hSx, hi] using hTpos
      · simp [hSx, hi]
    rw [MvPolynomial.degreeOf_lt_iff hpos]
    intro m hm
    obtain ⟨α, hα, hαm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have := MvPolynomial.support_monomial_subset hαm
    rw [Finset.mem_singleton] at this
    subst this
    simp only [RedMon.toFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply]
    by_cases hi : i ∈ U
    · simp only [hSx, hi, ite_true]
      have h1 : (α.1 i : ℕ) ≤ Fintype.card F - 1 := by
        have := (α.1 i).2
        omega
      have h2 : (α.1 i : ℕ) ≤ d :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans α.2
      have := le_min h1 h2
      omega
    · have := (Finset.mem_filter.mp hα).2 i hi
      simp [hSx, hi, this]
  obtain ⟨x, hxS, hxP⟩ : ∃ x : Fin n → F, (∀ i, x i ∈ Sx i) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P Sx hdeg h)
  have hxU : ∀ i, i ∉ U → x i = 0 := by
    intro i hi
    have := hxS i
    simpa [hSx, hi] using this
  refine ⟨x, fun i => ?_, ?_, by rw [hfx x hxU]; exact hxP⟩
  · by_cases hi : i ∈ U
    · have := hxS i
      simpa [hSx, hi] using this
    · rw [hxU i hi]
      exact h0
  · calc (Finset.univ.filter fun i => x i ≠ 0).card ≤ U.card := by
          refine Finset.card_le_card fun i hi => ?_
          by_contra hiU
          exact (Finset.mem_filter.mp hi).2 (hxU i hiU)
      _ = ∑ i ∈ U, 1 := Finset.card_eq_sum_ones U
      _ ≤ ∑ i ∈ U, (α₀.1 i : ℕ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i, (α₀.1 i : ℕ) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ d := α₀.2

/-- The appended points: at most `b` nonzero coordinates, all in the alphabet `T`. -/
def lowWeightSet (n b : ℕ) (T : Finset F) : Finset (Fin n → F) :=
  Finset.univ.filter fun x => (∀ i, x i ∈ T) ∧ (Finset.univ.filter fun i => x i ≠ 0).card ≤ b

/-- Encoding a point of low weight by the list of its nonzero coordinates (in increasing order). -/
def lowWeightCode {n : ℕ} (b : ℕ) (x : Fin n → F) (j : Fin b) : Option (Fin n × F) :=
  if h : (j : ℕ) < (Finset.univ.filter fun i => x i ≠ 0).card then
    some ((Finset.univ.filter fun i => x i ≠ 0).orderEmbOfFin rfl ⟨j, h⟩,
      x ((Finset.univ.filter fun i => x i ≠ 0).orderEmbOfFin rfl ⟨j, h⟩))
  else none

omit [Fintype F] in
theorem lowWeightCode_some {n b : ℕ} {x : Fin n → F} {j : Fin b} {i : Fin n} {v : F}
    (h : lowWeightCode b x j = some (i, v)) : v = x i := by
  unfold lowWeightCode at h
  split_ifs at h with hj
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1, h.2]

omit [Fintype F] in
theorem exists_lowWeightCode {n b : ℕ} {x : Fin n → F}
    (hx : (Finset.univ.filter fun i => x i ≠ 0).card ≤ b) {i : Fin n} (hi : x i ≠ 0) :
    ∃ j : Fin b, lowWeightCode b x j = some (i, x i) := by
  set s := Finset.univ.filter fun i => x i ≠ 0 with hs
  have hmem : i ∈ (s : Set (Fin n)) := by simp [hs, hi]
  rw [← Finset.range_orderEmbOfFin s rfl] at hmem
  obtain ⟨k, hk⟩ := hmem
  refine ⟨⟨k, lt_of_lt_of_le k.2 hx⟩, ?_⟩
  unfold lowWeightCode
  rw [dite_eq_left_of_eq_true (eq_true k.2)]
  simp only [← hs]
  rw [show (⟨(k : ℕ), k.2⟩ : Fin s.card) = k from rfl, hk]

omit [Fintype F] in
theorem lowWeightCode_inj_aux {n b : ℕ} {x y : Fin n → F}
    (hx : (Finset.univ.filter fun i => x i ≠ 0).card ≤ b)
    (h : lowWeightCode b x = lowWeightCode b y) {i : Fin n} (hi : x i ≠ 0) : y i = x i := by
  obtain ⟨j, hj⟩ := exists_lowWeightCode hx hi
  rw [h] at hj
  unfold lowWeightCode at hj
  split_ifs at hj with hj'
  simp only [Option.some.injEq, Prod.mk.injEq] at hj
  obtain ⟨h1, h2⟩ := hj
  subst h1
  exact h2

/-- The number of appended points is at most `(n |T| + 1)^b`. -/
theorem card_lowWeightSet_le (n b : ℕ) (T : Finset F) :
    (lowWeightSet n b T).card ≤ (n * T.card + 1) ^ b := by
  have hmaps : ∀ x ∈ lowWeightSet n b T, lowWeightCode b x ∈
      Fintype.piFinset (fun _ : Fin b => (Finset.univ ×ˢ T).insertNone) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rw [Fintype.mem_piFinset]
    intro j
    unfold lowWeightCode
    split_ifs with hj
    · rw [Finset.some_mem_insertNone, Finset.mem_product]
      exact ⟨Finset.mem_univ _, hx'.1 _⟩
    · exact Finset.none_mem_insertNone
  have hinj : Set.InjOn (lowWeightCode (F := F) (n := n) b) (lowWeightSet n b T) := by
    intro x hx y hy h
    have hx' := (Finset.mem_filter.mp hx).2.2
    have hy' := (Finset.mem_filter.mp hy).2.2
    funext i
    by_cases hi : x i = 0
    · by_contra hne
      have hyi : y i ≠ 0 := fun h0 => hne (by rw [hi, h0])
      exact hne (lowWeightCode_inj_aux hy' h.symm hyi)
    · exact (lowWeightCode_inj_aux hx' h hi).symm
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Fintype.card_piFinset, Finset.card_insertNone, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem mul_succ_add_one_le_pow (n b : ℕ) : n * (b + 1) + 1 ≤ (n + 1) ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    calc n * (b + 1 + 1) + 1 ≤ (n * (b + 1) + 1) * (n + 1) := by
          have : 0 ≤ n * (b + 1) * n := Nat.zero_le _
          ring_nf
          ring_nf at this
          omega
      _ ≤ (n + 1) ^ (b + 1) * (n + 1) := Nat.mul_le_mul_right _ ih

theorem exists_notMem_of_prob_lt_one {ι α : Type*} [Fintype ι] [Nonempty ι] {S : ι → α}
    {E : Set α} (h : prob S E < 1) : ∃ i, S i ∉ E := by
  by_contra hall
  push Not at hall
  have : prob S E = 1 := by
    rw [prob, show (fun i => E.indicator (fun _ => (1 : ℝ)) (S i)) = fun _ => 1 from
      funext fun i => Set.indicator_of_mem (hall i) _]
    exact Fintype.expect_const 1
  linarith

/-! ### Corollary `hit` -/

/-- **Corollary `hit` (hitting polynomials with rare zeros)**, from the lists of Theorem
`sampler` for `a = 0` and `ε = 1/4`: a list of length `(n+1)^{O_C(1)}` hitting every nonzero `f`
of degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}`, for all `d`. It is the sampler list followed
by the points with at most `b = ⌈log₂(2C)⌉` nonzero coordinates from an alphabet of
`min(q, b+1)` elements containing zero. -/
theorem hit_of_lists {C : ℝ} {KS : ℕ}
    (hS : ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ KS ∧ SamplerProp C 0 (1 / 4) S) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (H : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧ HitsRare C H := by
  set b := Nat.clog 2 ⌈2 * C⌉₊ with hb
  refine ⟨max KS (b * (b + 1)) + 1, fun F _ _ n hn => ?_⟩
  obtain ⟨N₁, S₁, hN₁, hN₁le, hS₁⟩ := hS F n hn
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨T, hT0, -, hTcard⟩ := Finset.exists_subsuperset_card_eq
    (s := ({0} : Finset F)) (t := Finset.univ) (n := min (Fintype.card F) (b + 1))
    (Finset.subset_univ _) (by rw [Finset.card_singleton]; omega)
    (by rw [Finset.card_univ]; exact min_le_left _ _)
  set L := lowWeightSet n b T with hL
  let H₂ : Fin L.card → Fin n → F := fun j => (L.equivFin.symm j : Fin n → F)
  refine ⟨N₁ + L.card, Fin.append S₁ H₂, by omega, ?_, ?_⟩
  · -- the size
    have hn1 : 1 ≤ n + 1 := by omega
    have h2 : L.card ≤ (n + 1) ^ (b * (b + 1)) := by
      calc L.card ≤ (n * T.card + 1) ^ b := card_lowWeightSet_le n b T
        _ ≤ (n * (b + 1) + 1) ^ b := by
            gcongr
            rw [hTcard]
            exact min_le_right _ _
        _ ≤ ((n + 1) ^ (b + 1)) ^ b := Nat.pow_le_pow_left (mul_succ_add_one_le_pow n b) b
        _ = (n + 1) ^ (b * (b + 1)) := by rw [← pow_mul, mul_comm]
    set M := max KS (b * (b + 1))
    have hM1 : N₁ ≤ (n + 1) ^ M := hN₁le.trans (Nat.pow_le_pow_right hn1 (le_max_left _ _))
    have hM2 : L.card ≤ (n + 1) ^ M := h2.trans (Nat.pow_le_pow_right hn1 (le_max_right _ _))
    rw [pow_succ]
    nlinarith
  · intro d f hf hne hprob
    by_cases hcase : C / (Fintype.card F : ℝ) ^ d ≤ 1 / 2
    · -- many zeros are impossible: sample `g = 1 - f^{q-1}`
      set g : (Fin n → F) → F := fun x => 1 - f x ^ (Fintype.card F - 1) with hg
      have hgdeg : IsPolyFn ((Fintype.card F - 1) * d + 0) g := by
        rw [add_zero]
        exact (IsPolyFn.const 1).sub (hf.pow _)
      have hgset : {x | g x ≠ 0} = {x | f x = 0} := by
        ext x
        by_cases hx : f x = 0
        · have : Fintype.card F - 1 ≠ 0 := by omega
          simp [hg, hx, zero_pow this]
        · simp [hg, hx, FiniteField.pow_card_sub_one_eq_one _ hx]
      have h := hS₁ d g hgdeg (by rw [hgset]; exact hprob)
      rw [hgset] at h
      have hlt : prob S₁ {x | f x = 0} < 1 := by
        have := (abs_le.mp h).2
        linarith
      have : Nonempty (Fin N₁) := ⟨⟨0, hN₁⟩⟩
      obtain ⟨i, hi⟩ := exists_notMem_of_prob_lt_one hlt
      exact ⟨Fin.castAdd L.card i, by rw [Fin.append_left]; exact hi⟩
    · -- few variables: `d < b`
      push Not at hcase
      have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d := by positivity
      have hqd : (Fintype.card F : ℝ) ^ d < 2 * C := by
        rw [lt_div_iff₀ hqpos] at hcase
        linarith
      have hdb : d < b := by
        have h2d : (2 : ℝ) ^ d ≤ (Fintype.card F : ℝ) ^ d :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq2) d
        have hceil : 2 * C ≤ (⌈2 * C⌉₊ : ℝ) := Nat.le_ceil _
        have hclog : ((⌈2 * C⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) _
        have : (2 : ℝ) ^ d < (2 : ℝ) ^ b := by linarith
        exact (pow_lt_pow_iff_right₀ (by norm_num)).mp this
      obtain ⟨x, hxT, hxw, hfx⟩ := exists_lowWeight_ne hf hne T
        (hT0 (Finset.mem_singleton_self 0)) (by rw [hTcard]; omega)
      have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT, hxw.trans hdb.le⟩
      refine ⟨Fin.natAdd N₁ (L.equivFin ⟨x, hxL⟩), ?_⟩
      rw [Fin.append_right]
      simpa [H₂] using hfx

/-- **Corollary `hit`, seed form**: a generator `{0,1}^ℓ → F^n` with `ℓ = O_C(log(n+1))`,
obtained by repeating entries of the hitting list up to the next power of two. -/
theorem hit_seed_of_lists {C : ℝ} {K : ℕ}
    (hH : ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (H : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧ HitsRare C H)
    (F : Type u) [Field F] [Fintype F] (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ℓ : ℕ) (G : (Fin ℓ → Bool) → Fin n → F), ℓ ≤ K * Nat.clog 2 (n + 1) ∧ HitsRare C G := by
  obtain ⟨N, H, hN, hNle, hHit⟩ := hH F n hn
  set ℓ := Nat.clog 2 N
  have hN2 : N ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) N
  let e : (Fin ℓ → Bool) ≃ Fin (2 ^ ℓ) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  let sel : Fin (2 ^ ℓ) → Fin N := fun j => ⟨min j (N - 1), by omega⟩
  refine ⟨ℓ, fun s => H (sel (e s)), ?_, ?_⟩
  · refine (Nat.clog_mono_right 2 hNle).trans (Nat.clog_le_of_le_pow ?_)
    calc (n + 1) ^ K ≤ (2 ^ Nat.clog 2 (n + 1)) ^ K :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) K
      _ = 2 ^ (K * Nat.clog 2 (n + 1)) := by rw [← pow_mul, mul_comm]
  · intro d f hf hne hprob
    obtain ⟨i, hi⟩ := hHit d f hf hne hprob
    refine ⟨e.symm ⟨i, lt_of_lt_of_le i.2 hN2⟩, ?_⟩
    have : sel (e (e.symm ⟨i, lt_of_lt_of_le i.2 hN2⟩)) = i := by
      rw [Equiv.apply_symm_apply]
      ext
      simp only [sel]
      have := i.2
      omega
    change f (H (sel (e (e.symm ⟨i, lt_of_lt_of_le i.2 hN2⟩)))) ≠ 0
    rw [this]
    exact hi

end Quant.Small
