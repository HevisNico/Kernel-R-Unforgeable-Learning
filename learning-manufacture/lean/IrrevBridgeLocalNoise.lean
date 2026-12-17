import IrrevCapUpperRemoval

/-! # Inverting the noise on small panels

Proof of Lemma 3 of `bridge.tex`, first two steps: for the local dynamics (dyn) with the product
flip channel `N_p`, `p ≠ 1/2`,

* `ideal_col_sum`: `uP = u` implies `uK = u` for the ideal kernel `K` (`P = K N_p`), i.e. `K` is
  doubly stochastic ("invertibility of `N_p` and `uP = u` imply `uK = u`");
* `ideal_cyl_uniform`: the `k`-wise privacy (privacy) of `P` implies that the ideal output `Z_C`
  is uniform given `X = x` for every set `C` of at most `k` sites ("inverting the noise on small
  panels");
* `ideal_kept_uniform`: for the removal partition, the interiors `I_F` of the removed parts use
  disjoint seeds, so `Z_I`, `I = ⋃_F I_F`, is uniform given every input.

The inversion is done with Walsh characters `chi A y = ∏_{v ∈ A} (-1)^{y_v}`:
the flips multiply the coefficient of `chi A` by `(1 - 2p)^{|A|} ≠ 0` (`sum_chi_mul_flip`), and a
law whose coefficients vanish for all `∅ ≠ A ⊆ C` has uniform marginal on `C` (`agree_eq`).
`noise_inversion` is the resulting statement.
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Irrev Irrev.Positive Irrev.Cap.Upper

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Walsh characters -/

/-- `(-1)^b`. -/
def sgnB (b : Bool) : ℝ := if b then -1 else 1

/-- The Walsh character `χ_A(y) = ∏_{v ∈ A} (-1)^{y_v}`. -/
def chi (A : Finset V) (y : Config V) : ℝ := ∏ v ∈ A, sgnB (y v)

theorem prod_mem_eq (A : Finset V) (f : V → ℝ) :
    ∏ v ∈ A, f v = ∏ v, (if v ∈ A then f v else 1) := by
  rw [prod_ite_mem, univ_inter]

theorem prod_ite_compl_two (C : Finset V) :
    ∏ v, (if v ∈ C then (1 : ℝ) else 2) = 2 ^ #Cᶜ := by
  rw [← prod_const, prod_mem_eq Cᶜ]
  refine prod_congr rfl fun v _ => ?_
  by_cases h : v ∈ C <;> simp [h]

/-- The flips multiply the Walsh coefficient of `χ_A` by `(1 - 2p)^{|A|}`. -/
theorem sum_chi_mul_flip (p : ℝ) {A C : Finset V} (hAC : A ⊆ C) (z : Config V) :
    ∑ y, chi A y * ∏ v ∈ C, flipProb p (xor (z v) (y v)) =
      (1 - 2 * p) ^ #A * chi A z * 2 ^ #Cᶜ := by
  set g : V → Bool → ℝ := fun v b =>
    (if v ∈ A then sgnB b else 1) * (if v ∈ C then flipProb p (xor (z v) b) else 1)
  have hpt : ∀ y : Config V, chi A y * ∏ v ∈ C, flipProb p (xor (z v) (y v)) =
      ∏ v, g v (y v) := by
    intro y
    simp only [g, prod_mul_distrib, chi]
    rw [prod_mem_eq A, prod_mem_eq C]
  rw [sum_congr rfl fun y _ => hpt y, sum_prod_sites]
  have hv : ∀ v, g v true + g v false =
      (if v ∈ A then (1 - 2 * p) * sgnB (z v) else 1) * (if v ∈ C then 1 else 2) := by
    intro v
    by_cases hA : v ∈ A
    · have hC := hAC hA
      cases h : z v <;> simp [g, hA, hC, h, sgnB, flipProb] <;> ring
    · by_cases hC : v ∈ C
      · cases h : z v <;> simp [g, hA, hC, h, flipProb]
      · simp [g, hA, hC]; norm_num
  simp only [hv, prod_mul_distrib]
  rw [← prod_mem_eq A, prod_mul_distrib, prod_const, prod_ite_compl_two]
  rfl

/-- A nontrivial character has mean zero. -/
theorem sum_chi_eq_zero {A : Finset V} (hA : A.Nonempty) : ∑ y : Config V, chi A y = 0 := by
  obtain ⟨v₀, hv₀⟩ := hA
  have hpt : ∀ y : Config V, chi A y = ∏ v, (if v ∈ A then sgnB (y v) else 1) := fun y =>
    prod_mem_eq A _
  rw [sum_congr rfl fun y _ => hpt y,
    sum_prod_sites (fun v b => if v ∈ A then sgnB b else 1)]
  exact prod_eq_zero (mem_univ v₀) (by simp [hv₀, sgnB])

omit [Fintype V] [DecidableEq V] in
/-- Fourier expansion of the agreement indicator on `C`. -/
theorem agree_eq (C : Finset V) (z w : Config V) :
    (if Agree C z w then (1 : ℝ) else 0) =
      (2 ^ #C)⁻¹ * ∑ A ∈ C.powerset, chi A z * chi A w := by
  have h1 : ∑ A ∈ C.powerset, chi A z * chi A w =
      ∏ v ∈ C, (1 + sgnB (z v) * sgnB (w v)) := by
    rw [prod_one_add]
    exact sum_congr rfl fun A _ => by simp only [chi, prod_mul_distrib]
  have h2 : ∀ v, 1 + sgnB (z v) * sgnB (w v) = if z v = w v then 2 else 0 := by
    intro v
    cases z v <;> cases w v <;> simp [sgnB] <;> norm_num
  rw [h1, prod_congr rfl fun v _ => h2 v, prod_ite_zero, prod_const]
  by_cases hA : Agree C z w
  · have hA' : ∀ v ∈ C, z v = w v := hA
    rw [ite_eq_left hA, ite_eq_left hA']
    field_simp
  · have hA' : ¬ ∀ v ∈ C, z v = w v := hA
    rw [ite_eq_right hA, ite_eq_right hA', mul_zero]

/-- **Noise inversion.** If flipping the coordinates of `C` at rate `p ≠ 1/2` makes the
`C`-marginal of a law `q` uniform, this marginal was already uniform. -/
theorem noise_inversion {p : ℝ} (hp : p ≠ 1 / 2) {q : Config V → ℝ} (hq1 : ∑ z, q z = 1)
    (C : Finset V)
    (h : ∀ y : Config V, ∑ z, q z * ∏ v ∈ C, flipProb p (xor (z v) (y v)) = (2 ^ #C)⁻¹)
    (w : Config V) : ∑ z, q z * (if Agree C z w then 1 else 0) = (2 ^ #C)⁻¹ := by
  have hr : (1 - 2 * p) ≠ 0 := by
    intro h0; apply hp; linarith
  have hcoef : ∀ A ∈ C.powerset, A.Nonempty → ∑ z, q z * chi A z = 0 := by
    intro A hA hne
    have hAC := mem_powerset.1 hA
    have e1 : ∑ y, chi A y * (∑ z, q z * ∏ v ∈ C, flipProb p (xor (z v) (y v))) =
        ((1 - 2 * p) ^ #A * 2 ^ #Cᶜ) * ∑ z, q z * chi A z := by
      calc ∑ y, chi A y * (∑ z, q z * ∏ v ∈ C, flipProb p (xor (z v) (y v)))
          = ∑ z, q z * ∑ y, chi A y * ∏ v ∈ C, flipProb p (xor (z v) (y v)) := by
            simp_rw [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
        _ = ∑ z, q z * ((1 - 2 * p) ^ #A * chi A z * 2 ^ #Cᶜ) := by
            simp_rw [sum_chi_mul_flip p hAC]
        _ = ((1 - 2 * p) ^ #A * 2 ^ #Cᶜ) * ∑ z, q z * chi A z := by
            rw [mul_sum]
            exact sum_congr rfl fun z _ => by ring
    have e2 : ∑ y, chi A y * (∑ z, q z * ∏ v ∈ C, flipProb p (xor (z v) (y v))) = 0 := by
      simp_rw [h]
      rw [← sum_mul, sum_chi_eq_zero hne, zero_mul]
    have hne0 : (1 - 2 * p) ^ #A * (2 : ℝ) ^ #Cᶜ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ two_ne_zero)
    rw [e2] at e1
    exact (mul_eq_zero.1 e1.symm).resolve_left hne0
  have hexp : ∑ z, q z * (if Agree C z w then 1 else 0) =
      (2 ^ #C)⁻¹ * ∑ A ∈ C.powerset, chi A w * ∑ z, q z * chi A z := by
    calc ∑ z, q z * (if Agree C z w then 1 else 0)
        = ∑ z, q z * ((2 ^ #C)⁻¹ * ∑ A ∈ C.powerset, chi A z * chi A w) :=
          sum_congr rfl fun z _ => by rw [agree_eq C z w]
      _ = ∑ z, ∑ A ∈ C.powerset, (2 ^ #C)⁻¹ * (chi A w * (q z * chi A z)) :=
          sum_congr rfl fun z _ => by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun A _ => by ring
      _ = ∑ A ∈ C.powerset, ∑ z, (2 ^ #C)⁻¹ * (chi A w * (q z * chi A z)) := sum_comm
      _ = (2 ^ #C)⁻¹ * ∑ A ∈ C.powerset, chi A w * ∑ z, q z * chi A z := by
          rw [mul_sum]
          simp_rw [mul_sum]
  rw [hexp, sum_eq_single (∅ : Finset V)]
  · simp [chi, hq1]
  · intro A hA hA0
    rw [hcoef A hA (nonempty_iff_ne_empty.2 hA0), mul_zero]
  · intro h0
    exact absurd (empty_mem_powerset C) h0

/-! ## Consequences for the local dynamics (dyn) -/

section Model

variable {G : SimpleGraph V} {R : ℕ}

theorem card_config : (Fintype.card (Config V) : ℝ) = 2 ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl

/-- **`uP = u` implies `uK = u`.** If the uniform law is stationary for `P = K N_p` with
`p ≠ 1/2`, the ideal kernel `K` is doubly stochastic. -/
theorem ideal_col_sum (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) (hst : IsStationary (flipDyn S p hp0 hp1).kernel uniformLaw)
    (z : Config V) : ∑ x, S.kernel x z = 1 := by
  set n := Fintype.card V
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  set q : Config V → ℝ := fun z => (2 ^ n)⁻¹ * ∑ x, S.kernel x z
  have hq1 : ∑ z, q z = 1 := by
    simp only [q]
    rw [← mul_sum, sum_comm]
    simp only [S.sum_kernel, sum_const, card_univ, nsmul_eq_mul, mul_one, card_config]
    exact inv_mul_cancel₀ hn.ne'
  have h : ∀ y : Config V, ∑ z, q z * ∏ v ∈ univ, flipProb p (xor (z v) (y v)) =
      (2 ^ #(univ : Finset V))⁻¹ := by
    intro y
    have e1 : ∑ z, q z * ∏ v ∈ univ, flipProb p (xor (z v) (y v)) =
        ∑ x, uniformLaw x * (flipDyn S p hp0 hp1).kernel x y := by
      calc ∑ z, q z * ∏ v ∈ univ, flipProb p (xor (z v) (y v))
          = ∑ z, ∑ x, (2 ^ n)⁻¹ * (S.kernel x z * flipLaw p z y) := sum_congr rfl fun z _ => by
            simp only [q]
            rw [mul_assoc, sum_mul, mul_sum]
            rfl
        _ = ∑ x, uniformLaw x * (flipDyn S p hp0 hp1).kernel x y := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [flipDyn_kernel, mul_sum]
            rfl
    rw [e1, hst.invariant y, card_univ]
    rfl
  have h2 := noise_inversion hp hq1 univ h z
  have e2 : ∑ z', q z' * (if Agree univ z' z then 1 else 0) = q z := by
    have : ∀ z' : Config V, Agree univ z' z ↔ z' = z := fun z' =>
      ⟨fun h => funext fun v => h v (mem_univ v), fun h => h ▸ Agree.refl _ _⟩
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [e2, card_univ] at h2
  simp only [q] at h2
  exact (mul_right_inj' (inv_ne_zero hn.ne')).1 (h2.trans (mul_one _).symm)

/-- The `k`-wise privacy (privacy) of `P = K N_p`: `P_x(Y_C = y_C) = 2^{-|C|}` for `|C| ≤ k`. -/
def Private (k : ℕ) (P : Config V → Config V → ℝ) : Prop :=
  ∀ x (C : Finset V), #C ≤ k → ∀ y, cylMass P x C y = (2 ^ #C)⁻¹

/-- **Inverting the noise on small panels.** Under (privacy), the ideal output on any set of at
most `k` sites is uniform given every input. -/
theorem ideal_cyl_uniform (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≠ 1 / 2) {k : ℕ} (hpriv : Private k (flipDyn S p hp0 hp1).kernel) (x : Config V)
    {C : Finset V} (hC : #C ≤ k) (w : Config V) : cylMass S.kernel x C w = (2 ^ #C)⁻¹ := by
  have h : ∀ y : Config V, ∑ z, S.kernel x z * ∏ v ∈ C, flipProb p (xor (z v) (y v)) =
      (2 ^ #C)⁻¹ := fun y => by rw [← cylMass_flipDyn S hp0 hp1, hpriv x C hC y]
  have h2 := noise_inversion hp (S.sum_kernel x) C h w
  rw [← h2]
  unfold cylMass
  exact sum_congr rfl fun z _ => by split_ifs <;> simp

/-- **Disjoint seeds.** For a removal partition, the ideal output on `I = ⋃_F I_F` is uniform
given every input. -/
theorem ideal_kept_uniform [DecidableRel G.Adj] (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) {k : ℕ} (hpriv : Private k (flipDyn S p hp0 hp1).kernel)
    {a : ℝ} {c : V → V} {Srem : Finset V} (hrem : IsRemoval G a k c Srem) (x w : Config V) :
    cylMass S.kernel x (keptInterior G R c Srem) w = (2 ^ #(keptInterior G R c Srem))⁻¹ := by
  rw [cylMass_kernel, outProb_keptInterior]
  have hi : ∀ i ∈ smallLabels c Srem, outProb S x (interior G R c i) w =
      (2 ^ #(interior G R c i))⁻¹ := by
    intro i hi
    rw [← cylMass_kernel]
    exact ideal_cyl_uniform S hp0 hp1 hp hpriv x
      ((card_le_card (interior_subset_block i)).trans (card_block_small hrem hi)) w
  rw [prod_congr rfl hi, prod_inv_distrib, prod_pow_eq_pow_sum]
  congr 2
  unfold keptInterior
  rw [card_biUnion]
  intro i _ j _ hij
  refine disjoint_left.2 fun v hvi hvj => hij ?_
  rw [← (mem_interior.1 hvi).1, ← (mem_interior.1 hvj).1]

end Model

end Irrev.Bridge.Local
