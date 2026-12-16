import LeakReduceSudan
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! # A shared anchor on the whole field (consensus.tex, §17)

The decoder draws an anchor `A ∈ K^k` and a guess `c ∈ K`, sets `G(A) = c`, and at `x ≠ A`
returns the value at `x` of the unique candidate on the line `x + ξ (A - x)` taking the value `c`
at `A` (zero if there is none or several). The candidates are the polynomials of degree at most
`d` meeting the lists `S` in at least `T` parameters.

Main results
* `lineDeg_of_totalDegree`: a polynomial of total degree at most `d` has degree at most `d` on
  every line (`LineDeg`).
* `few_good_on_line` (variance bound): if the good points `P(z) ∈ S_z` have density `p` and
  `2θ ≤ q p`, a uniform line `x + ξΔ` carries fewer than `θ` good parameters with probability at
  most `4/(q p)`. The `q` points of a line through two independent uniform points are pairwise
  independent.
* `rival_shift`, `pr_rival`: the shared anchor. A rival candidate (a candidate differing from `P`
  on the line) takes the value `P(A)` at the anchor with probability at most `ℓ d / q`, where
  `ℓ` bounds the list size. The proof reparametrizes the line by a translation of the parameter:
  the candidate list is intrinsic to the geometric line and the anchor is uniform on it.
* `anchor_error`: conditional on the correct guess `c = P(A)`,
  `Pr_{x,A}[G(x) ≠ P(x)] ≤ q^{-k} + 4/(q p) + ℓ d/q`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

/-- The point with parameter `ξ` on the line through `x` with direction `Δ`. -/
def line (x Δ : Fin k → K) (ξ : K) : Fin k → K := x + ξ • Δ

/-- `P` has degree at most `d` along every line. -/
def LineDeg (P : (Fin k → K) → K) (d : ℕ) : Prop :=
  ∀ x Δ : Fin k → K, ∃ g : K[X], g.natDegree ≤ d ∧ ∀ ξ, g.eval ξ = P (line x Δ ξ)

/-- Number of parameters at which `g` lies in the lists `S` along a line. -/
def agree (S : (Fin k → K) → Finset K) (x Δ : Fin k → K) (g : K[X]) : ℕ :=
  (univ.filter fun ξ => g.eval ξ ∈ S (line x Δ ξ)).card

/-- A candidate on the line: degree at most `d`, at least `T` agreements with the lists. -/
def Cand (S : (Fin k → K) → Finset K) (d T : ℕ) (x Δ : Fin k → K) (g : K[X]) : Prop :=
  g.natDegree ≤ d ∧ T ≤ agree S x Δ g

open Classical in
/-- **The anchored decoder** `G` of §17 for the anchor `A` and the guess `c`. -/
def anchorDec (S : (Fin k → K) → Finset K) (d T : ℕ) (A : Fin k → K) (c : K)
    (x : Fin k → K) : K :=
  if x = A then c else
    if h : ∃! g : K[X], Cand S d T x (A - x) g ∧ g.eval 1 = c then h.exists.choose.eval 0
    else 0

/-- Number of good parameters `P(z) ∈ S_z` on a line. -/
def goodCount (S : (Fin k → K) → Finset K) (P : (Fin k → K) → K) (x Δ : Fin k → K) : ℕ :=
  (univ.filter fun ξ => P (line x Δ ξ) ∈ S (line x Δ ξ)).card

/-- A rival candidate takes the value of `P` at the parameter `β`. -/
def Rival (S : (Fin k → K) → Finset K) (P : (Fin k → K) → K) (d T : ℕ) (x Δ : Fin k → K)
    (β : K) : Prop :=
  ∃ g : K[X], Cand S d T x Δ g ∧ (∃ ξ, g.eval ξ ≠ P (line x Δ ξ)) ∧ g.eval β = P (line x Δ β)

/-! ### Polynomials of bounded total degree -/

omit [Fintype K] [DecidableEq K] in
theorem eval_aeval (p : MvPolynomial (Fin k) K) (f : Fin k → K[X]) (ξ : K) :
    (MvPolynomial.aeval f p).eval ξ = MvPolynomial.eval (fun i => (f i).eval ξ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

omit [Fintype K] [DecidableEq K] in
/-- A polynomial of total degree at most `d` has degree at most `d` along every line. -/
theorem lineDeg_of_totalDegree (p : MvPolynomial (Fin k) K) {d : ℕ} (hp : p.totalDegree ≤ d) :
    LineDeg (fun z => MvPolynomial.eval z p) d := by
  intro x Δ
  refine ⟨MvPolynomial.aeval (fun i => C (x i) + C (Δ i) * X) p, ?_, fun ξ => ?_⟩
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hlin : ∀ i, ((C (x i) + C (Δ i) * X) ^ m i).natDegree ≤ m i := fun i => by
      refine natDegree_pow_le.trans ?_
      have : (C (x i) + C (Δ i) * X).natDegree ≤ 1 := by
        rw [add_comm]; exact natDegree_linear_le
      simpa using Nat.mul_le_mul_left (m i) this
    have hsum : ∑ i, ((C (x i) + C (Δ i) * X) ^ m i).natDegree ≤ ∑ i, m i :=
      Finset.sum_le_sum fun i _ => hlin i
    have htot := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htot
    calc ((algebraMap K K[X]) (p.coeff m) * ∏ i, (C (x i) + C (Δ i) * X) ^ m i).natDegree
        ≤ (∏ i, (C (x i) + C (Δ i) * X) ^ m i).natDegree := by
          rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
          exact natDegree_C_mul_le _ _
      _ ≤ ∑ i, ((C (x i) + C (Δ i) * X) ^ m i).natDegree := natDegree_prod_le _ _
      _ ≤ d := by omega
  · have hpt : (fun i => (C (x i) + C (Δ i) * X).eval ξ) = line x Δ ξ := by
      funext i
      simp only [line, eval_add, eval_C, eval_mul, eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [eval_aeval, hpt]

/-! ### Uniform points on uniform lines -/

omit [DecidableEq K] in
theorem expect_translate (c : Fin k → K) (F : (Fin k → K) → ℝ) :
    𝔼 x, F (x + c) = 𝔼 x, F x :=
  Fintype.expect_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

omit [DecidableEq K] in
theorem expect_dilate (y : Fin k → K) {a : K} (ha : a ≠ 0) (F : (Fin k → K) → ℝ) :
    𝔼 Δ, F (y + a • Δ) = 𝔼 z, F z := by
  have hinj : Function.Injective (fun Δ : Fin k → K => y + a • Δ) := by
    intro Δ Δ' h
    exact smul_right_injective (Fin k → K) ha (add_left_cancel h)
  exact Fintype.expect_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ (fun _ => rfl)

omit [DecidableEq K] in
/-- Every point of a uniform line is uniform. -/
theorem expect_line_point (ξ : K) (F : (Fin k → K) → ℝ) :
    𝔼 p : (Fin k → K) × (Fin k → K), F (p.1 + ξ • p.2) = 𝔼 z, F z := by
  rw [expect_prod, Finset.expect_comm]
  rw [Finset.expect_congr rfl (fun Δ _ => expect_translate (ξ • Δ) F)]
  exact Fintype.expect_const _

omit [DecidableEq K] in
/-- Two distinct points of a uniform line are independent. -/
theorem expect_line_pair {ξ ξ' : K} (h : ξ ≠ ξ') (F G : (Fin k → K) → ℝ) :
    𝔼 p : (Fin k → K) × (Fin k → K), F (p.1 + ξ • p.2) * G (p.1 + ξ' • p.2) =
      (𝔼 z, F z) * 𝔼 z, G z := by
  rw [expect_prod, Finset.expect_comm]
  have h1 : ∀ Δ : Fin k → K, (𝔼 x, F (x + ξ • Δ) * G (x + ξ' • Δ)) =
      𝔼 x, F x * G (x + (ξ' - ξ) • Δ) := by
    intro Δ
    rw [← expect_translate (-(ξ • Δ)) (fun x => F (x + ξ • Δ) * G (x + ξ' • Δ))]
    refine Finset.expect_congr rfl fun x _ => ?_
    congr 2
    · abel
    · rw [sub_smul]; abel
  simp_rw [h1]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect]
  rw [Finset.expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [expect_dilate x (sub_ne_zero.mpr h.symm)]

/-- **Variance bound for good points on a line.** -/
theorem few_good_on_line (good : (Fin k → K) → Prop) [DecidablePred good] {θ : ℝ}
    (hp : 0 < pr good) (hθ : 2 * θ ≤ (Fintype.card K : ℝ) * pr good) :
    pr (fun p : (Fin k → K) × (Fin k → K) =>
      (((univ.filter fun ξ : K => good (p.1 + ξ • p.2)).card : ℕ) : ℝ) < θ) ≤
      4 / ((Fintype.card K : ℝ) * pr good) := by
  set q : ℝ := (Fintype.card K : ℝ)
  set pg := pr good
  set μ := q * pg
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : 0 < μ := mul_pos hq hp
  let Y : (Fin k → K) × (Fin k → K) → ℝ := fun p => ∑ ξ : K, ind (good (p.1 + ξ • p.2))
  have hX : ∀ p : (Fin k → K) × (Fin k → K),
      (((univ.filter fun ξ : K => good (p.1 + ξ • p.2)).card : ℕ) : ℝ) = Y p := by
    intro p
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : good (p.1 + ξ • p.2)
    · rw [ind_pos h]; simp [h]
    · rw [ind_neg h]; simp [h]
  have hEX : (𝔼 p, Y p) = μ := by
    simp only [Y]
    rw [Finset.expect_sum_comm,
      Finset.sum_congr rfl (fun ξ _ => expect_line_point ξ (fun z => ind (good z)))]
    simp [μ, pg, pr, q]
  have hEX2 : (𝔼 p, Y p ^ 2) = μ + q * (q - 1) * pg ^ 2 := by
    have hpair : ∀ ξ ξ' : K, (𝔼 p : (Fin k → K) × (Fin k → K),
        ind (good (p.1 + ξ • p.2)) * ind (good (p.1 + ξ' • p.2))) =
        if ξ = ξ' then pg else pg ^ 2 := by
      intro ξ ξ'
      split_ifs with he
      · subst he
        simp_rw [← ind_and, and_self]
        exact expect_line_point ξ (fun z => ind (good z))
      · rw [expect_line_pair he (fun z => ind (good z)) (fun z => ind (good z))]
        simp [pg, pr, sq]
    have hin : ∀ ξ : K, (∑ ξ' : K, if ξ = ξ' then pg else pg ^ 2) = pg + (q - 1) * pg ^ 2 := by
      intro ξ
      have h1 : ∀ ξ' : K, (if ξ = ξ' then pg else pg ^ 2) =
          pg ^ 2 + if ξ = ξ' then pg - pg ^ 2 else 0 := by
        intro ξ'; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun ξ' _ => h1 ξ'), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [q]; ring
    simp only [Y, sq, Finset.sum_mul_sum]
    rw [Finset.expect_sum_comm,
      Finset.sum_congr rfl (fun ξ _ => Finset.expect_sum_comm _ _ _),
      Finset.sum_congr rfl (fun ξ _ => Finset.sum_congr rfl (fun ξ' _ => hpair ξ ξ'))]
    simp only [← sq]
    rw [Finset.sum_congr rfl (fun ξ _ => hin ξ)]
    simp [μ, q]; ring
  have hvar : (𝔼 p, (Y p - μ) ^ 2) ≤ μ := by
    have : ∀ p, (Y p - μ) ^ 2 = Y p ^ 2 - 2 * μ * Y p + μ ^ 2 := fun p => by ring
    simp_rw [this]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect, hEX2, hEX,
      Fintype.expect_const]
    have hpg1 : pg ≤ 1 := pr_le_one good
    have : q * (q - 1) * pg ^ 2 + μ ^ 2 - 2 * μ * μ = - q * pg ^ 2 := by simp only [μ]; ring
    nlinarith [sq_nonneg pg, hp, hq]
  have hsub : pr (fun p : (Fin k → K) × (Fin k → K) =>
      (((univ.filter fun ξ : K => good (p.1 + ξ • p.2)).card : ℕ) : ℝ) < θ) ≤
      pr (fun p => (μ / 2) ^ 2 ≤ (Y p - μ) ^ 2) := by
    refine pr_mono fun p hlt => ?_
    rw [hX] at hlt
    have h1 : μ / 2 ≤ μ - Y p := by linarith
    have h2 : 0 ≤ μ / 2 := by positivity
    nlinarith
  have hc : 0 < (μ / 2) ^ 2 := by positivity
  calc _ ≤ pr (fun p => (μ / 2) ^ 2 ≤ (Y p - μ) ^ 2) := hsub
    _ ≤ (𝔼 p, (Y p - μ) ^ 2) / (μ / 2) ^ 2 := markov' _ (fun p => sq_nonneg _) hc
    _ ≤ μ / (μ / 2) ^ 2 := by gcongr
    _ = 4 / μ := by field_simp; ring

/-! ### The decoder is correct away from bad events -/

omit [Fintype K] [DecidableEq K] in
theorem line_zero (x Δ : Fin k → K) : line x Δ 0 = x := by simp [line]

omit [Fintype K] [DecidableEq K] in
theorem line_one (x A : Fin k → K) : line x (A - x) 1 = A := by simp [line]

omit [Fintype K] [DecidableEq K] in
theorem line_shift (x Δ : Fin k → K) (c ξ : K) : line (x + c • Δ) Δ ξ = line x Δ (ξ + c) := by
  simp only [line, add_smul]; abel

/-- On a line where `P` has at least `T` good parameters and no rival takes the value `P(A)` at
the anchor, the anchored decoder with the correct guess returns `P(x)`. -/
theorem dec_correct {S : (Fin k → K) → Finset K} {P : (Fin k → K) → K} {d T : ℕ}
    (hdq : d < Fintype.card K) (hP : LineDeg P d) {x A : Fin k → K} (hxA : x ≠ A)
    (hgood : T ≤ goodCount S P x (A - x)) (hno : ¬ Rival S P d T x (A - x) 1) :
    anchorDec S d T A (P A) x = P x := by
  classical
  obtain ⟨g₀, hg₀d, hg₀⟩ := hP x (A - x)
  have hcand : Cand S d T x (A - x) g₀ := by
    refine ⟨hg₀d, ?_⟩
    unfold agree; unfold goodCount at hgood
    simpa only [hg₀] using hgood
  have hg₀1 : g₀.eval 1 = P A := by rw [hg₀, line_one]
  have huniq : ∀ g, Cand S d T x (A - x) g ∧ g.eval 1 = P A → g = g₀ := by
    rintro g ⟨hg, hg1⟩
    refine eq_of_eval_eq (lt_of_le_of_lt hg.1 hdq) (lt_of_le_of_lt hg₀d hdq) fun β => ?_
    by_contra hne
    exact hno ⟨g, hg, ⟨β, by rwa [← hg₀ β]⟩, by rw [hg1, line_one]⟩
  have hex : ∃! g : K[X], Cand S d T x (A - x) g ∧ g.eval 1 = P A :=
    ⟨g₀, ⟨hcand, hg₀1⟩, huniq⟩
  unfold anchorDec
  rw [ite_eq_right hxA, dite_eq_left_of_eq_true (eq_true hex), huniq _ hex.exists.choose_spec, hg₀, line_zero]

/-! ### Rivals: the shared anchor -/

/-- Every finite family of candidates on any line has at most `ℓ` members. -/
def ListBound (S : (Fin k → K) → Finset K) (d T ℓ : ℕ) : Prop :=
  ∀ (x Δ : Fin k → K) (F : Finset K[X]), (∀ g ∈ F, Cand S d T x Δ g) → F.card ≤ ℓ

theorem cand_finite {S : (Fin k → K) → Finset K} {d T ℓ : ℕ} (hlist : ListBound S d T ℓ)
    (x Δ : Fin k → K) : {g : K[X] | Cand S d T x Δ g}.Finite := by
  by_contra h
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq h (ℓ + 1)
  have := hlist x Δ F fun g hg => hFsub hg
  omega

open Classical in
/-- **Rivals per line.** A rival candidate differs from `P` on the line, so it meets `P` in at
most `d` parameters; with at most `ℓ` candidates, at most `ℓ d` parameters carry a rival. -/
theorem rival_count {S : (Fin k → K) → Finset K} {P : (Fin k → K) → K} {d T ℓ : ℕ}
    (hP : LineDeg P d) (hlist : ListBound S d T ℓ) (x Δ : Fin k → K) :
    (univ.filter fun β => Rival S P d T x Δ β).card ≤ ℓ * d := by
  obtain ⟨g₀, hg₀d, hg₀⟩ := hP x Δ
  let C : Finset K[X] := (cand_finite hlist x Δ).toFinset.filter (· ≠ g₀)
  have hCmem : ∀ g, g ∈ C ↔ Cand S d T x Δ g ∧ g ≠ g₀ := fun g => by simp [C]
  have hC : C.card ≤ ℓ := hlist x Δ C fun g hg => ((hCmem g).mp hg).1
  have hsub : (univ.filter fun β => Rival S P d T x Δ β) ⊆
      C.biUnion fun g => univ.filter fun β => g.eval β = g₀.eval β := by
    intro β hβ
    obtain ⟨g, hg, ⟨ξ, hξ⟩, hgβ⟩ := (Finset.mem_filter.mp hβ).2
    refine Finset.mem_biUnion.mpr ⟨g, ?_, ?_⟩
    · refine (hCmem g).mpr ⟨hg, ?_⟩
      rintro rfl; exact hξ (hg₀ ξ)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgβ, hg₀]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ C, (univ.filter fun β => g.eval β = g₀.eval β).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ C, d := Finset.sum_le_sum fun g hg => by
        have hg' := (hCmem g).mp hg
        exact card_agree_le hg'.1.1 hg₀d hg'.2
    _ = C.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ℓ * d := Nat.mul_le_mul_right d hC

/-- **Reparametrization.** A rival at parameter `1` on the line through `x₀ + (β - 1)Δ` with
direction `Δ` is a rival at parameter `β` on the line through `x₀` with the same direction. -/
theorem rival_shift {S : (Fin k → K) → Finset K} {P : (Fin k → K) → K} {d T : ℕ}
    (x₀ Δ : Fin k → K) (β : K) (h : Rival S P d T (x₀ + (β - 1) • Δ) Δ 1) :
    Rival S P d T x₀ Δ β := by
  obtain ⟨h, ⟨hdeg, hagr⟩, ⟨ξ, hξ⟩, h1⟩ := h
  set c := β - 1
  have hlin : ∀ ζ, line x₀ Δ ζ = line (x₀ + c • Δ) Δ (ζ - c) := fun ζ => by
    rw [line_shift, sub_add_cancel]
  have hev : ∀ ζ, (h.comp (X - C c)).eval ζ = h.eval (ζ - c) := fun ζ => by simp
  refine ⟨h.comp (X - C c), ⟨?_, ?_⟩, ⟨ξ + c, ?_⟩, ?_⟩
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]; exact hdeg
  · refine hagr.trans (le_of_eq ?_)
    unfold agree
    refine Finset.card_nbij' (fun ξ => ξ + c) (fun ζ => ζ - c) ?_ ?_ ?_ ?_
    · intro ξ hξ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hξ ⊢
      rw [hev, hlin, add_sub_cancel_right]; exact hξ
    · intro ζ hζ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hζ ⊢
      rw [hev, hlin] at hζ; exact hζ
    · intro ξ _; simp
    · intro ζ _; simp
  · rw [hev, add_sub_cancel_right, hlin, add_sub_cancel_right]; exact hξ
  · rw [hev, hlin, show β - c = 1 by simp [c]]; exact h1

/-- The change of variables `(x₀, Δ) ↦ (x₀ + (β - 1)Δ, x₀ + βΔ)`: the anchor sits at parameter
`β` of the line through `x₀`. -/
def shiftEquiv (β : K) : ((Fin k → K) × (Fin k → K)) ≃ ((Fin k → K) × (Fin k → K)) where
  toFun p := (p.1 + (β - 1) • p.2, p.1 + β • p.2)
  invFun p := (p.1 - (β - 1) • (p.2 - p.1), p.2 - p.1)
  left_inv p := by
    ext i <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  right_inv p := by
    ext i <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

omit [Field K] [DecidableEq K] in
theorem expect_ind_card (R : K → Prop) [DecidablePred R] :
    𝔼 β, ind (R β) = ((univ.filter R).card : ℝ) / Fintype.card K := by
  rw [Finset.expect_eq_sum_div_card, Finset.natCast_card_filter, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : R β
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]; simp [h]

/-- **The shared anchor.** For independent uniform `x` and `A`, a rival candidate takes the value
`P(A)` at the anchor with probability at most `ℓ d / q`. -/
theorem pr_rival {S : (Fin k → K) → Finset K} {P : (Fin k → K) → K} {d T ℓ : ℕ}
    (hP : LineDeg P d) (hlist : ListBound S d T ℓ) :
    pr (fun p : (Fin k → K) × (Fin k → K) => Rival S P d T p.1 (p.2 - p.1) 1) ≤
      (ℓ * d : ℝ) / Fintype.card K := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hβ : ∀ β : K, pr (fun p : (Fin k → K) × (Fin k → K) => Rival S P d T p.1 (p.2 - p.1) 1) ≤
      𝔼 p : (Fin k → K) × (Fin k → K), ind (Rival S P d T p.1 p.2 β) := by
    intro β
    unfold pr
    rw [Fintype.expect_equiv (shiftEquiv β)
      (fun p => ind (Rival S P d T (shiftEquiv β p).1 ((shiftEquiv β p).2 - (shiftEquiv β p).1) 1))
      (fun p => ind (Rival S P d T p.1 (p.2 - p.1) 1)) (fun _ => rfl) |>.symm]
    refine Finset.expect_le_expect fun p _ => ind_mono fun h => rival_shift p.1 p.2 β ?_
    have : (shiftEquiv β p).2 - (shiftEquiv β p).1 = p.2 := by
      simp only [shiftEquiv, Equiv.coe_fn_mk]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at h
    exact h
  calc _ = 𝔼 _β : K, pr (fun p : (Fin k → K) × (Fin k → K) => Rival S P d T p.1 (p.2 - p.1) 1) :=
        (Fintype.expect_const _).symm
    _ ≤ 𝔼 β : K, 𝔼 p : (Fin k → K) × (Fin k → K), ind (Rival S P d T p.1 p.2 β) :=
        Finset.expect_le_expect fun β _ => hβ β
    _ = 𝔼 p : (Fin k → K) × (Fin k → K), 𝔼 β : K, ind (Rival S P d T p.1 p.2 β) :=
        Finset.expect_comm _ _ _
    _ ≤ 𝔼 _p : (Fin k → K) × (Fin k → K), (ℓ * d : ℝ) / Fintype.card K := by
        refine Finset.expect_le_expect fun p _ => ?_
        rw [expect_ind_card]
        gcongr
        exact_mod_cast rival_count hP hlist p.1 p.2
    _ = _ := Fintype.expect_const _

omit [DecidableEq K] in
theorem pr_diag : pr (fun p : (Fin k → K) × (Fin k → K) => p.1 = p.2) =
    1 / Fintype.card (Fin k → K) := by
  classical
  unfold pr
  rw [expect_prod]
  have : ∀ x : Fin k → K, 𝔼 A, ind (x = A) = 1 / Fintype.card (Fin k → K) := by
    intro x
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    congr 1
    rw [Finset.sum_congr rfl (fun A _ => (show ind (x = A) = if x = A then 1 else 0 by
      by_cases h : x = A
      · rw [ind_pos h]; simp [h]
      · rw [ind_neg h]; simp [h]))]
    simp
  simp_rw [this]
  exact Fintype.expect_const _

/-- **The anchor bound** (§17). Let `P` have degree at most `d < q` on every line, let the good
points `P(z) ∈ S_z` have density `p > 0`, let candidates need `T` agreements with
`T < θ + 1` and `2θ ≤ q p`, and let every line carry at most `ℓ` candidates. With the correct
guess at a uniform anchor `A`, the decoder errs at a uniform `x` with probability at most
`q^{-k} + 4/(q p) + ℓ d / q`. -/
theorem anchor_error {S : (Fin k → K) → Finset K} {P : (Fin k → K) → K} {d T ℓ : ℕ}
    (hdq : d < Fintype.card K) (hP : LineDeg P d) (hlist : ListBound S d T ℓ) {θ : ℝ}
    (hθT : (T : ℝ) < θ + 1) (hp : 0 < pr (fun z => P z ∈ S z))
    (hθ : 2 * θ ≤ (Fintype.card K : ℝ) * pr (fun z => P z ∈ S z)) :
    pr (fun p : (Fin k → K) × (Fin k → K) => anchorDec S d T p.2 (P p.2) p.1 ≠ P p.1) ≤
      1 / Fintype.card (Fin k → K) + 4 / ((Fintype.card K : ℝ) * pr (fun z => P z ∈ S z)) +
        (ℓ * d : ℝ) / Fintype.card K := by
  have hgood := few_good_on_line (fun z => P z ∈ S z) hp hθ
  have hgood' : pr (fun p : (Fin k → K) × (Fin k → K) =>
      ((goodCount S P p.1 (p.2 - p.1) : ℕ) : ℝ) < θ) ≤
      4 / ((Fintype.card K : ℝ) * pr (fun z => P z ∈ S z)) := by
    refine le_of_eq_of_le ?_ hgood
    unfold pr
    let e : ((Fin k → K) × (Fin k → K)) ≃ ((Fin k → K) × (Fin k → K)) :=
      { toFun := fun p => (p.1, p.1 + p.2), invFun := fun p => (p.1, p.2 - p.1),
        left_inv := fun p => by simp, right_inv := fun p => by simp }
    refine (Fintype.expect_equiv e _ _ fun p => ?_).symm
    simp only [e, Equiv.coe_fn_mk, add_sub_cancel_left, goodCount, line]
  calc _ ≤ pr (fun p : (Fin k → K) × (Fin k → K) =>
        (p.1 = p.2 ∨ ((goodCount S P p.1 (p.2 - p.1) : ℕ) : ℝ) < θ) ∨
          Rival S P d T p.1 (p.2 - p.1) 1) := by
        refine pr_mono fun p hne => ?_
        by_contra hc
        simp only [not_or, not_lt] at hc
        obtain ⟨⟨hxA, hcnt⟩, hno⟩ := hc
        have hT : T ≤ goodCount S P p.1 (p.2 - p.1) := by
          have : (T : ℝ) < goodCount S P p.1 (p.2 - p.1) + 1 := by linarith
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
        exact hne (dec_correct hdq hP hxA hT hno)
    _ ≤ _ := (pr_or_le _ _).trans (add_le_add ((pr_or_le _ _).trans
        (add_le_add (le_of_eq pr_diag) hgood')) (pr_rival hP hlist))

/-! ### The list bound from Sudan's argument -/

/-- **Lists on lines.** If every list `S_z` has at most `L` entries, `1 ≤ d`, `0 < T`, and the
number of monomials of `(1, d)`-weighted degree below `T` exceeds `q L`, then every line carries
at most `(T - 1)/d` candidates. -/
theorem listBound_of_sudan {S : (Fin k → K) → Finset K} {d T L : ℕ} (hd : 1 ≤ d) (hT : 0 < T)
    (hL : ∀ z, (S z).card ≤ L) (hmon : Fintype.card K * L < (monos T d).card) :
    ListBound S d T ((T - 1) / d) := by
  intro x Δ F hF
  let Pp : Finset (K × K) := univ.filter fun pr => pr.2 ∈ S (line x Δ pr.1)
  have hPp : Pp.card ≤ Fintype.card K * L := by
    have hsub : Pp ⊆ univ.biUnion fun ξ => (S (line x Δ ξ)).image fun s => (ξ, s) := by
      intro pr hpr
      refine Finset.mem_biUnion.mpr ⟨pr.1, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨pr.2, (Finset.mem_filter.mp hpr).2, rfl⟩⟩
    calc Pp.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ ξ : K, ((S (line x Δ ξ)).image fun s => (ξ, s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ξ : K, L := Finset.sum_le_sum fun ξ _ => Finset.card_image_le.trans (hL _)
      _ = Fintype.card K * L := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine sudan_list Pp hd hT (lt_of_le_of_lt hPp hmon) F fun g hg => ⟨(hF g hg).1, ?_⟩
  refine (hF g hg).2.trans (le_of_eq ?_)
  unfold agree
  congr 1
  ext ξ
  simp [Pp]

end

end Leak.Reduce
