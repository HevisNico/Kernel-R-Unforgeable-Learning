module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Kernels whose small output projections are fresh fair bits

Abstract one-step layer of the observer part of the formalisation of "Can every local observer
miss the arrow of time?" (`papers/local-arrow-of-time/arrow.tex`, Theorem 2 item 2 and the
section "What any sequence of local tests can see").

Setting. `V` is a finite set of sites and `Cfg V = V → ZMod 2` the set of states. Laws are
real weights on `Cfg V` and a kernel `P : Cfg V → Cfg V → ℝ` gives the probability `P x y` of
the next state `y` from the state `x` (`IsMarkovKernel`).

Definitions.
* `cyl S a` : the states that agree with `a` on the sites of `S`; `cylMass μ S a` its mass.
* `KWiseUniform k μ` : every projection of `μ` to a set `S` of at most `k` sites is uniform,
  `cylMass μ S a = 2^{-|S|}` for every pattern `a`.
* `KWiseFresh k P` : for every input `x`, `P x` is `k`-wise uniform (Theorem 2 item 2: "for
  every input state and every set of at most `k` sites the next values are independent fair
  bits").
* `uniformLaw V`, `freshKernel` (a fresh uniform state at every step), `UniformStationary P`
  (the uniform law is stationary), `revKernel P` (the time reversal of `P` with respect to the
  uniform law, `P^rev(x | y) = π(x) P(y | x) / π(y)`; `revKernel_apply` : it is `P x y`).
* `addKernel σ q` : the rule `Y = σ X + Z` with noise `Z ∼ q` independent of `X`, i.e.
  `P(y | x) = q (y - σ x)` (rules (9): `σ = id` and `σ = T`). `sitePerm τ` : the bijection
  `x ↦ x ∘ τ` of states induced by a permutation `τ` of the sites (the cyclic map `T` is one).

Main results.
1. `kWiseFresh_freshKernel` : fresh noise is `k`-wise fresh for every `k`.
2. `kWiseFresh_addKernel_iff` : `Y = σ X + Z` is `k`-wise fresh iff `q` is `k`-wise uniform,
   for every map `σ`.
3. The reversed rule. `uniformStationary_addKernel` : the uniform law is stationary when `σ` is a
   bijection. `noise_indep_output` : if `X` is uniform and `Z ∼ q` is independent of `X`, then
   `(Y, Z) = (σ X + Z, Z)` has law `uniform ⊗ q`: given `Y`, the noise keeps its law (the
   paper's claim, which is correct). `revKernel_addKernel` : given `Y = y`, the predecessor is
   `σ⁻¹ (y - Z)` with `Z ∼ q`. `kWiseFresh_rev_addKernel_iff` : the reversed kernel is
   `k`-wise fresh iff every law `x ↦ q (y - σ x)` is `k`-wise uniform.
4. Sufficient conditions. `kWiseFresh_rev_sitePerm` : for a permutation of sites (the case of
   rules (9), including reset sites, see below) `k`-wise uniformity of `q` suffices.
   `kWiseFresh_rev_addEquiv_iff` : for an additive (linear) bijection `σ` the reversed kernel is
   `k`-wise fresh iff the law of `σ⁻¹ Z` is `k`-wise uniform.
5. The precise limit of the argument. `linear_counterexample` : on two sites, a strictly
   positive `1`-wise uniform noise `q` and the linear bijection `(x₀, x₁) ↦ (x₀, x₀ + x₁)` give a
   forward rule that is `1`-wise fresh with uniform stationary law, while the reversed kernel is
   not: `k`-wise uniformity of `q` is not enough beyond permutations of sites.
6. Non-vacuity. `example_kWiseFresh` : a strictly positive, non-uniform noise on two sites with
   the swap of the sites gives a kernel which differs from fresh noise and whose forward and
   reversed kernels are both `1`-wise fresh.

Reset sites. The paper resets the sites outside the three groups to fair bits. That rule is
`addKernel` with `σ` the identity on those sites and uniform noise there: `q(y - x)` with `q`
uniform does not depend on `x`. So the rules (9) with reset sites are `addKernel (sitePerm τ) q`
for a permutation `τ` (`T` on the groups, the identity elsewhere) and a noise `q` which is a
product of the three copies of the group noise and fair bits.
-/

@[expose] public section
noncomputable section

namespace Irrev.Observer

open Finset

/-- Rewriting the condition of an `if` by an equivalence, whatever the decision procedures. -/
theorem ite_congr_iff {α : Type*} {P R : Prop} {_ : Decidable P} {_ : Decidable R} (h : P ↔ R)
    (a b : α) : (if P then a else b) = if R then a else b := by
  have := propext h
  subst this
  congr

/-- States: one bit at every site. -/
abbrev Cfg (V : Type*) := V → ZMod 2

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cylinder of the states that agree with `a` on the sites of `S`. -/
def cyl (S : Finset V) (a : Cfg V) : Finset (Cfg V) :=
  univ.filter fun y => ∀ v ∈ S, y v = a v

theorem mem_cyl {S : Finset V} {a y : Cfg V} : y ∈ cyl S a ↔ ∀ v ∈ S, y v = a v := by
  simp [cyl]

/-- The mass of the cylinder `cyl S a` under the weights `μ`: the probability that the
projection to `S` equals the pattern `a|_S`. -/
def cylMass (μ : Cfg V → ℝ) (S : Finset V) (a : Cfg V) : ℝ :=
  ∑ y ∈ cyl S a, μ y

/-- `k`-wise uniformity: every projection to a set of at most `k` sites consists of independent
fair bits. -/
def KWiseUniform (k : ℕ) (μ : Cfg V → ℝ) : Prop :=
  ∀ S : Finset V, S.card ≤ k → ∀ a : Cfg V, cylMass μ S a = (1 / 2 : ℝ) ^ S.card

/-- A probability law on states. -/
def IsProbLaw (μ : Cfg V → ℝ) : Prop :=
  (∀ y, 0 ≤ μ y) ∧ ∑ y, μ y = 1

/-- A Markov kernel: `P x y` is the probability of the next state `y` from the state `x`. -/
structure IsMarkovKernel (P : Cfg V → Cfg V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  sum_eq_one : ∀ x, ∑ y, P x y = 1

/-- The kernel-level property of Theorem 2 item 2: for every input state and every set of at
most `k` sites, the next values are independent fair bits. -/
def KWiseFresh (k : ℕ) (P : Cfg V → Cfg V → ℝ) : Prop :=
  ∀ x, KWiseUniform k (P x)

variable (V) in
/-- The uniform law on states. -/
def uniformLaw : Cfg V → ℝ := fun _ => (1 / 2 : ℝ) ^ Fintype.card V

/-- Fresh noise: a fresh uniform state at every step, whatever the input. -/
def freshKernel : Cfg V → Cfg V → ℝ := fun _ => uniformLaw V

/-- The uniform law is stationary for `P`. -/
def UniformStationary (P : Cfg V → Cfg V → ℝ) : Prop :=
  ∀ y, ∑ x, uniformLaw V x * P x y = uniformLaw V y

/-- The time reversal of `P` with respect to the uniform law:
`P^rev(x | y) = π(x) P(y | x) / π(y)` with `π` uniform. -/
def revKernel (P : Cfg V → Cfg V → ℝ) : Cfg V → Cfg V → ℝ :=
  fun y x => uniformLaw V x * P x y / uniformLaw V y

omit [DecidableEq V] in
theorem uniformLaw_pos (x : Cfg V) : 0 < uniformLaw V x := by
  unfold uniformLaw; positivity

theorem card_cfg : Fintype.card (Cfg V) = 2 ^ Fintype.card V := by
  simp [ZMod.card]

theorem isProbLaw_uniformLaw : IsProbLaw (uniformLaw V) := by
  refine ⟨fun y => (uniformLaw_pos y).le, ?_⟩
  simp only [uniformLaw, sum_const, card_univ, card_cfg, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]; norm_num

omit [DecidableEq V] in
@[simp] theorem revKernel_apply (P : Cfg V → Cfg V → ℝ) (y x : Cfg V) :
    revKernel P y x = P x y := by
  simp only [revKernel, uniformLaw]
  field_simp

omit [DecidableEq V] in
theorem revKernel_revKernel (P : Cfg V → Cfg V → ℝ) : revKernel (revKernel P) = P := by
  funext x y; simp

omit [DecidableEq V] in
/-- The reversal identity `π(x) P(y | x) = π(y) P^rev(x | y)`. -/
theorem uniformLaw_mul_revKernel (P : Cfg V → Cfg V → ℝ) (x y : Cfg V) :
    uniformLaw V x * P x y = uniformLaw V y * revKernel P y x := by
  simp [uniformLaw]

theorem uniformStationary_iff (P : Cfg V → Cfg V → ℝ) :
    UniformStationary P ↔ ∀ y, ∑ x, P x y = 1 := by
  unfold UniformStationary
  simp only [uniformLaw, ← mul_sum]
  refine forall_congr' fun y => ?_
  have hp : (1 / 2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  constructor
  · intro h
    exact mul_left_cancel₀ hp (h.trans (mul_one _).symm)
  · intro h; rw [h, mul_one]

/-- Under uniform stationarity the reversed kernel is a Markov kernel. -/
theorem isMarkovKernel_revKernel {P : Cfg V → Cfg V → ℝ} (hP : IsMarkovKernel P)
    (hs : UniformStationary P) : IsMarkovKernel (revKernel P) where
  nonneg y x := by rw [revKernel_apply]; exact hP.nonneg x y
  sum_eq_one y := by simp only [revKernel_apply]; exact (uniformStationary_iff P).1 hs y

/-- A Markov kernel whose reversal is a Markov kernel leaves the uniform law stationary. -/
theorem uniformStationary_of_isMarkovKernel_rev {P : Cfg V → Cfg V → ℝ}
    (h : IsMarkovKernel (revKernel P)) : UniformStationary P := by
  rw [uniformStationary_iff]
  intro y
  simpa using h.sum_eq_one y

end Basic

section Cylinders

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cyl_eq_piFinset (S : Finset V) (a : Cfg V) :
    cyl S a = Fintype.piFinset fun v => if v ∈ S then {a v} else univ := by
  ext y
  simp only [mem_cyl, Fintype.mem_piFinset]
  constructor
  · intro h v
    split_ifs with hv
    · simp [h v hv]
    · exact mem_univ _
  · intro h v hv
    simpa [hv] using h v

/-- A cylinder on `S` contains `2^{|Sᶜ|}` states. -/
theorem card_cyl (S : Finset V) (a : Cfg V) : (cyl S a).card = 2 ^ Sᶜ.card := by
  rw [cyl_eq_piFinset, Fintype.card_piFinset]
  have : ∀ v, (if v ∈ S then ({a v} : Finset (ZMod 2)) else univ).card =
      if v ∈ S then 1 else 2 := by
    intro v; split_ifs <;> simp [ZMod.card]
  simp only [this, prod_ite, prod_const_one, prod_const, one_mul]
  congr 1
  congr 1
  ext v
  simp

/-- The uniform law gives every cylinder on `S` the mass `2^{-|S|}`. -/
theorem cylMass_uniformLaw (S : Finset V) (a : Cfg V) :
    cylMass (uniformLaw V) S a = (1 / 2 : ℝ) ^ S.card := by
  simp only [cylMass, uniformLaw, sum_const, card_cyl, nsmul_eq_mul]
  push_cast
  rw [← card_add_card_compl S, pow_add, mul_comm, mul_assoc, ← mul_pow]
  norm_num

/-- Translating a law by `c` translates its cylinders. -/
theorem cylMass_comp_sub (μ : Cfg V → ℝ) (c : Cfg V) (S : Finset V) (a : Cfg V) :
    cylMass (fun y => μ (y - c)) S a = cylMass μ S (a - c) := by
  simp only [cylMass, cyl, sum_filter]
  exact Fintype.sum_equiv (Equiv.subRight c) _ _ fun y => by simp

/-- Reflecting a law through `c` reflects its cylinders. -/
theorem cylMass_comp_subLeft (μ : Cfg V → ℝ) (c : Cfg V) (S : Finset V) (a : Cfg V) :
    cylMass (fun y => μ (c - y)) S a = cylMass μ S (c - a) := by
  simp only [cylMass, cyl, sum_filter]
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ fun y => by simp

variable {k : ℕ}

theorem KWiseUniform.comp_sub {μ : Cfg V → ℝ} (h : KWiseUniform k μ) (c : Cfg V) :
    KWiseUniform k fun y => μ (y - c) := fun S hS a => by
  rw [cylMass_comp_sub]; exact h S hS _

theorem KWiseUniform.comp_subLeft {μ : Cfg V → ℝ} (h : KWiseUniform k μ) (c : Cfg V) :
    KWiseUniform k fun y => μ (c - y) := fun S hS a => by
  rw [cylMass_comp_subLeft]; exact h S hS _

theorem kWiseUniform_comp_sub_iff {μ : Cfg V → ℝ} (c : Cfg V) :
    (KWiseUniform k fun y => μ (y - c)) ↔ KWiseUniform k μ := by
  refine ⟨fun h => ?_, fun h => h.comp_sub c⟩
  have := h.comp_sub (-c)
  simpa using this

/-- `KWiseUniform` unfolded, with the fair-bit probability written `(2 ^ |S|)⁻¹`. -/
theorem kWiseUniform_iff_inv {μ : Cfg V → ℝ} :
    KWiseUniform k μ ↔ ∀ S : Finset V, S.card ≤ k → ∀ a : Cfg V,
      ∑ y with ∀ v ∈ S, y v = a v, μ y = ((2 : ℝ) ^ S.card)⁻¹ := by
  simp only [KWiseUniform, cylMass, cyl, one_div, inv_pow]

theorem kWiseUniform_uniformLaw (k : ℕ) : KWiseUniform k (uniformLaw V) :=
  fun S _ a => cylMass_uniformLaw S a

end Cylinders

section Fresh

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fresh noise is `k`-wise fresh for every `k`. -/
theorem kWiseFresh_freshKernel (k : ℕ) : KWiseFresh k (freshKernel : Cfg V → Cfg V → ℝ) :=
  fun _ => kWiseUniform_uniformLaw k

theorem isMarkovKernel_freshKernel : IsMarkovKernel (freshKernel : Cfg V → Cfg V → ℝ) where
  nonneg _ y := (uniformLaw_pos y).le
  sum_eq_one _ := isProbLaw_uniformLaw.2

theorem uniformStationary_freshKernel : UniformStationary (freshKernel : Cfg V → Cfg V → ℝ) := by
  intro y
  simp only [freshKernel, ← sum_mul, isProbLaw_uniformLaw.2, one_mul]

omit [DecidableEq V] in
/-- Fresh noise is its own reversal. -/
theorem revKernel_freshKernel : revKernel (freshKernel : Cfg V → Cfg V → ℝ) = freshKernel := by
  funext y x; simp [freshKernel, uniformLaw]

end Fresh

section Additive

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The rule `Y = σ X + Z` with noise `Z ∼ q` independent of `X`: `P(y | x) = q (y - σ x)`.
The rules (9) are `σ = id` (reversible) and `σ = T` (cyclic). -/
def addKernel (σ : Cfg V → Cfg V) (q : Cfg V → ℝ) : Cfg V → Cfg V → ℝ :=
  fun x y => q (y - σ x)

theorem isMarkovKernel_addKernel (σ : Cfg V → Cfg V) {q : Cfg V → ℝ} (hq : IsProbLaw q) :
    IsMarkovKernel (addKernel σ q) where
  nonneg _ _ := hq.1 _
  sum_eq_one x := by
    simp only [addKernel]
    rw [← hq.2]
    exact Equiv.sum_comp (Equiv.subRight (σ x)) q

/-- The forward rule is `k`-wise fresh iff the noise is `k`-wise uniform, whatever `σ`. -/
theorem kWiseFresh_addKernel_iff (σ : Cfg V → Cfg V) (q : Cfg V → ℝ) :
    KWiseFresh k (addKernel σ q) ↔ KWiseUniform k q :=
  ⟨fun h => (kWiseUniform_comp_sub_iff (σ 0)).1 (h 0), fun h x => h.comp_sub (σ x)⟩

/-- For a bijection `σ` and a noise of total mass one the uniform law is stationary
("Both kernels preserve the uniform law"). -/
theorem uniformStationary_addKernel (σ : Cfg V ≃ Cfg V) {q : Cfg V → ℝ}
    (hq : ∑ z, q z = 1) : UniformStationary (addKernel ⇑σ q) := by
  rw [uniformStationary_iff]
  intro y
  rw [← hq]
  exact Equiv.sum_comp (σ.trans (Equiv.subLeft y)) q

/-- "Given `Y`, the noise retains its original law under uniform stationarity": if `X` is
uniform and `Z ∼ q` is independent of `X`, the pair `(Y, Z) = (σ X + Z, Z)` has the law
`uniform ⊗ q`, i.e. `Y` is uniform and independent of `Z`. -/
theorem noise_indep_output (σ : Cfg V ≃ Cfg V) (q : Cfg V → ℝ) (y z : Cfg V) :
    ∑ x with σ x + z = y, uniformLaw V x * q z = uniformLaw V y * q z := by
  have : (univ.filter fun x => σ x + z = y) = {σ.symm (y - z)} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Equiv.eq_symm_apply,
      eq_sub_iff_add_eq]
  rw [this, sum_singleton]
  rfl

/-- The predecessor in the reversed rule: given `Y = y`, `X = σ⁻¹ (y - Z)` with `Z ∼ q`
("the predecessor is obtained using `T⁻¹`"). -/
theorem revKernel_addKernel (σ : Cfg V ≃ Cfg V) (q : Cfg V → ℝ) (y x : Cfg V) :
    revKernel (addKernel ⇑σ q) y x = ∑ z with σ.symm (y - z) = x, q z := by
  have : (univ.filter fun z => σ.symm (y - z) = x) = {y - σ x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Equiv.symm_apply_eq]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  rw [this, sum_singleton, revKernel_apply]
  rfl

/-- The reversed rule is `k`-wise fresh iff, for every later state `y`, the law
`x ↦ q (y - σ x)` of the predecessor `σ⁻¹ (y - Z)` is `k`-wise uniform. -/
theorem kWiseFresh_rev_addKernel_iff (σ : Cfg V → Cfg V) (q : Cfg V → ℝ) :
    KWiseFresh k (revKernel (addKernel σ q)) ↔ ∀ y, KWiseUniform k fun x => q (y - σ x) := by
  have : ∀ y, revKernel (addKernel σ q) y = fun x => q (y - σ x) := fun y => by
    funext x; simp [addKernel]
  simp only [KWiseFresh, this]

/-- Cylinders of the predecessor law are noise events: `X|_S = a|_S` iff
`(σ⁻¹ (y - Z))|_S = a|_S`. -/
theorem cylMass_pred (σ : Cfg V ≃ Cfg V) (q : Cfg V → ℝ) (y : Cfg V) (S : Finset V)
    (a : Cfg V) :
    cylMass (fun x => q (y - σ x)) S a =
      ∑ z with ∀ v ∈ S, σ.symm (y - z) v = a v, q z := by
  simp only [cylMass, cyl, sum_filter]
  exact Fintype.sum_equiv (σ.trans (Equiv.subLeft y)) _ _ fun x => by simp

/-- The bijection of states induced by a permutation `τ` of the sites, `x ↦ x ∘ τ`. It is
additive. The cyclic map `T(x₁, x₂, x₃) = (x₃, x₁, x₂)` of rules (9) is of this form, with
`τ (i, j) = (i - 1, j)` on three groups of sites. -/
def sitePerm (τ : V ≃ V) : Cfg V ≃+ Cfg V where
  toFun x v := x (τ v)
  invFun y v := y (τ.symm v)
  left_inv x := by funext v; simp
  right_inv y := by funext v; simp
  map_add' _ _ := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sitePerm_apply (τ : V ≃ V) (x : Cfg V) (v : V) : sitePerm τ x v = x (τ v) :=
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sitePerm_symm_apply (τ : V ≃ V) (y : Cfg V) (v : V) :
    (sitePerm τ).symm y v = y (τ.symm v) :=
  rfl

/-- The case of the paper's rules (9): for a permutation of the sites, `k`-wise uniform noise
makes the reversed rule `k`-wise fresh. Here a pattern on `S` for the predecessor is a pattern
on `τ⁻¹ S` for the noise. -/
theorem kWiseFresh_rev_sitePerm (τ : V ≃ V) {q : Cfg V → ℝ} (hq : KWiseUniform k q) :
    KWiseFresh k (revKernel (addKernel ⇑(sitePerm τ) q)) := by
  rw [kWiseFresh_rev_addKernel_iff]
  intro y S hS a
  refine (cylMass_pred (sitePerm τ).toEquiv q y S a).trans ?_
  have hq' := hq (S.map τ.symm.toEmbedding) (by simpa using hS) (fun u => y u - a (τ u))
  rw [card_map] at hq'
  rw [← hq', cylMass]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  rw [mem_filter, mem_cyl]
  simp only [mem_univ, true_and, mem_map_equiv, Equiv.symm_symm]
  constructor
  · intro h u hu
    have := h (τ u) hu
    change y (τ.symm (τ u)) - z (τ.symm (τ u)) = a (τ u) at this
    rw [Equiv.symm_apply_apply] at this
    rw [← this]; abel
  · intro h v hv
    have := h (τ.symm v) (by simpa using hv)
    rw [Equiv.apply_symm_apply] at this
    change y (τ.symm v) - z (τ.symm v) = a v
    rw [this]; abel

/-- For an additive (linear) bijection `σ`, the reversed rule is `k`-wise fresh iff the law
`x ↦ q (σ x)` of `σ⁻¹ Z` is `k`-wise uniform. -/
theorem kWiseFresh_rev_addEquiv_iff (σ : Cfg V ≃+ Cfg V) (q : Cfg V → ℝ) :
    KWiseFresh k (revKernel (addKernel ⇑σ q)) ↔ KWiseUniform k fun x => q (σ x) := by
  rw [kWiseFresh_rev_addKernel_iff]
  have e : ∀ y, (fun x => q (y - σ x)) = fun x => q (σ (σ.symm y - x)) := fun y => by
    funext x; simp [map_sub]
  constructor
  · intro h
    have := (h 0).comp_subLeft 0
    simpa [e] using this
  · intro h y
    rw [e y]
    exact h.comp_subLeft (μ := fun x => q (σ x)) _

/-- The law of `σ⁻¹ Z` for `Z ∼ q` is `x ↦ q (σ x)`. -/
theorem pushforward_symm (σ : Cfg V ≃ Cfg V) (q : Cfg V → ℝ) (x : Cfg V) :
    ∑ z with σ.symm z = x, q z = q (σ x) := by
  have : (univ.filter fun z => σ.symm z = x) = {σ x} := by
    ext z; simp [Equiv.symm_apply_eq]
  rw [this, sum_singleton]

end Additive

section TwoSites

/-! Two sites: the limit of the reversal argument and a non-vacuity example. -/

theorem sum_zmod_two (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]

theorem sum_cfg_two (f : Cfg (Fin 2) → ℝ) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => ZMod 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [sum_zmod_two]
  rw [← add_assoc]
  rfl

theorem zmod_two_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

theorem zmod_two_add_add : ∀ a b : ZMod 2, a + (a + b) = b := by decide

theorem card_le_one_fin_two : ∀ S : Finset (Fin 2), S.card ≤ 1 → S = ∅ ∨ S = {0} ∨ S = {1} := by
  decide

/-- Correlated noise on two sites: the two bits agree with probability `3/4`. It is strictly
positive and `1`-wise uniform, but not uniform. -/
def pairNoise : Cfg (Fin 2) → ℝ := fun z => if z 0 = z 1 then 3 / 8 else 1 / 8

theorem pairNoise_pos (z : Cfg (Fin 2)) : 0 < pairNoise z := by
  unfold pairNoise; split_ifs <;> norm_num

theorem isProbLaw_pairNoise : IsProbLaw pairNoise := by
  refine ⟨fun z => (pairNoise_pos z).le, ?_⟩
  rw [sum_cfg_two]; simp [pairNoise]; norm_num

theorem kWiseUniform_pairNoise : KWiseUniform 1 pairNoise := by
  intro S hS a
  rcases card_le_one_fin_two S hS with rfl | rfl | rfl
  · simp [cylMass, cyl, isProbLaw_pairNoise.2]
  · rcases zmod_two_cases (a 0) with h | h <;>
      simp [cylMass, cyl, sum_filter, sum_cfg_two, pairNoise, h] <;> norm_num
  · rcases zmod_two_cases (a 1) with h | h <;>
      simp [cylMass, cyl, sum_filter, sum_cfg_two, pairNoise, h] <;> norm_num

/-- The linear bijection `(x₀, x₁) ↦ (x₀, x₀ + x₁)` of `Cfg (Fin 2)` (its own inverse). -/
def shear : Cfg (Fin 2) ≃+ Cfg (Fin 2) :=
  AddEquiv.mk'
    { toFun := fun x => ![x 0, x 0 + x 1]
      invFun := fun x => ![x 0, x 0 + x 1]
      left_inv := fun x => by
        funext i; fin_cases i <;> simp [zmod_two_add_add]
      right_inv := fun x => by
        funext i; fin_cases i <;> simp [zmod_two_add_add] }
    fun x y => by funext i; fin_cases i <;> simp; abel

theorem shear_apply (x : Cfg (Fin 2)) : shear x = ![x 0, x 0 + x 1] :=
  rfl

/-- The precise limit of the reversal argument. With the linear bijection `shear` and the
strictly positive, `1`-wise uniform noise `pairNoise`, the rule `Y = shear X + Z` is a Markov
kernel, `1`-wise fresh, with stationary uniform law, but its reversal is not `1`-wise fresh:
given `Y = 0`, the second bit of the predecessor is `0` with probability `3/4`. So beyond
permutations of sites, `k`-wise uniformity of the noise does not transfer to the reversal. -/
theorem linear_counterexample :
    IsProbLaw pairNoise ∧ (∀ z, 0 < pairNoise z) ∧ KWiseUniform 1 pairNoise ∧
      IsMarkovKernel (addKernel ⇑shear pairNoise) ∧
      UniformStationary (addKernel ⇑shear pairNoise) ∧
      KWiseFresh 1 (addKernel ⇑shear pairNoise) ∧
      ¬ KWiseFresh 1 (revKernel (addKernel ⇑shear pairNoise)) := by
  refine ⟨isProbLaw_pairNoise, pairNoise_pos, kWiseUniform_pairNoise,
    isMarkovKernel_addKernel _ isProbLaw_pairNoise,
    uniformStationary_addKernel shear.toEquiv isProbLaw_pairNoise.2,
    (kWiseFresh_addKernel_iff _ _).2 kWiseUniform_pairNoise, ?_⟩
  rw [kWiseFresh_rev_addEquiv_iff]
  intro h
  have := h {1} (by simp) 0
  simp [cylMass, cyl, sum_filter, sum_cfg_two, pairNoise, shear_apply] at this
  norm_num at this

/-- The two-site rule `Y = (X₁ + Z₀, X₀ + Z₁)`: the swap of the sites with the noise
`pairNoise`. -/
def swapKernel : Cfg (Fin 2) → Cfg (Fin 2) → ℝ :=
  addKernel ⇑(sitePerm (Equiv.swap 0 1)) pairNoise

/-- Non-vacuity of the hypotheses `KWiseFresh k P` and `KWiseFresh k (revKernel P)`: they hold
for `swapKernel` with `k = 1`, a Markov kernel with stationary uniform law which is not fresh
noise. -/
theorem example_kWiseFresh :
    IsMarkovKernel swapKernel ∧ UniformStationary swapKernel ∧ KWiseFresh 1 swapKernel ∧
      KWiseFresh 1 (revKernel swapKernel) ∧ swapKernel ≠ freshKernel := by
  refine ⟨isMarkovKernel_addKernel _ isProbLaw_pairNoise,
    uniformStationary_addKernel (sitePerm (Equiv.swap 0 1)).toEquiv isProbLaw_pairNoise.2,
    (kWiseFresh_addKernel_iff _ _).2 kWiseUniform_pairNoise,
    kWiseFresh_rev_sitePerm _ kWiseUniform_pairNoise, ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [swapKernel, addKernel, pairNoise, freshKernel, uniformLaw] at this
  norm_num at this

end TwoSites

end Irrev.Observer
