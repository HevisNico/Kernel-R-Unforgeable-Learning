import IrrevShareMomentLemma
import IrrevShareModel

/-!
# Two signal values can require three sites

"When does shared randomness change what a graph can hide?", section "Two signal values can
require three sites":

> At each step choose a bias `B` and draw fresh independent bits conditionally on `B`, then apply
> the final flips. Compare two laws for `B`, written as mixtures of point masses.
> `μ = ¼δ_0 + ¾δ_{2/3}`, `ν = ¾δ_{1/3} + ¼δ_1`.
> Both laws have first moments `1/2` and second moments `1/3`. Thus pair laws agree and
> independent frames give identical two-site panels. Third moments differ by
> `5/18 - 2/9 = 1/18`, so the probabilities of `111` after noise differ by `(1-2p)^3/18`.

On three sites, given the bias `β`, each output is `1` with probability `p + (1 - 2p) β`
independently (`biasBit`). The two output laws (`lawMu`, `lawNu`) are mixtures of two product
laws; they agree on every set of at most two sites and differ on the three sites for
`p ≠ 1/2`. So for `m = 2` signal values the `2m - 1 = 3` sites of `mixLaw_eq_of_marg` cannot be
lowered to `2m - 2`.

The third moments are `2/9` for `μ` and `5/18` for `ν`: the word `111` is more likely under `ν`,
`Pr_ν(111) - Pr_μ(111) = (1 - 2p)^3 / 18`.

## Definitions
* `biasBit p β b`: the law of one output given the bias `β`, after a flip of rate `p`.
* `wMu, betaMu, wNu, betaNu`: the two bias laws; `lawMu p`, `lawNu p`: the output laws on
  `Fin 3 → Bool`.

## Main results
* `moments_mu`, `moments_nu`: first and second moments `1/2`, `1/3`; third moments `2/9`, `5/18`.
* `marg_lawMu_eq_lawNu`: all marginals on at most two sites coincide.
* `lawNu_sub_lawMu_one`: `Pr_ν(111) - Pr_μ(111) = (1 - 2p)^3 / 18`.
* `lawMu_ne_lawNu`: the laws differ for `p ≠ 1/2`.
* `three_sites_needed`: two mixtures of two product laws on three binary sites, both laws, with
  equal marginals on every set of at most `2 * 2 - 2` sites and different joint laws.

## The two laws as shared systems
On the edgeless graph with three sites and range `0`, a bias `j/3` is produced from a seed uniform
on `Fin 3` (`thirdDyn j`); with the final flips, the kernel of model (1) is the product of
`biasBit p (j/3)` (`kernel_thirdDyn`). The signal selects the bias with the law `μ` or `ν`
(`isSharedSystem_mu`, `isSharedSystem_nu`: two signal values, `supportBudget 2`). The transition
ignores the input, so frames are independent and the stationary law is the output law; every
panel is a product of two marginals (`panel_indep`), and:
* `two_site_panels_not_enough`: two shared systems with two signal values on three sites, with
  identical panels at width `2 = 2m - 2` and different transition laws at every input (for
  `p ≠ 1/2`). "Thus pair laws agree and independent frames give identical two-site panels."
-/

noncomputable section

namespace Irrev.Share.Moment

open Finset Irrev Irrev.Cap

/-- One output given the bias `β`: a bit equal to `1` with probability `β`, then flipped with
probability `p`; `Pr[Y = 1] = p + (1 - 2p) β`. -/
def biasBit (p β : ℝ) (b : Bool) : ℝ := if b then p + (1 - 2 * p) * β else 1 - p - (1 - 2 * p) * β

theorem sum_biasBit (p β : ℝ) : ∑ b, biasBit p β b = 1 := by
  simp [biasBit]

/-- `μ = ¼ δ_0 + ¾ δ_{2/3}`: weights. -/
def wMu : Fin 2 → ℝ := ![1 / 4, 3 / 4]
/-- `μ = ¼ δ_0 + ¾ δ_{2/3}`: atoms. -/
def betaMu : Fin 2 → ℝ := ![0, 2 / 3]
/-- `ν = ¾ δ_{1/3} + ¼ δ_1`: weights. -/
def wNu : Fin 2 → ℝ := ![3 / 4, 1 / 4]
/-- `ν = ¾ δ_{1/3} + ¼ δ_1`: atoms. -/
def betaNu : Fin 2 → ℝ := ![1 / 3, 1]

/-- The output law on three sites under the bias law `μ`. -/
def lawMu (p : ℝ) : (Fin 3 → Bool) → ℝ := mixLaw wMu fun s (_ : Fin 3) b => biasBit p (betaMu s) b

/-- The output law on three sites under the bias law `ν`. -/
def lawNu (p : ℝ) : (Fin 3 → Bool) → ℝ := mixLaw wNu fun s (_ : Fin 3) b => biasBit p (betaNu s) b

/-- The moments of `μ`: `1`, `1/2`, `1/3`, `2/9`. -/
theorem moments_mu : ∑ s, wMu s = 1 ∧ ∑ s, wMu s * betaMu s = 1 / 2 ∧
    ∑ s, wMu s * betaMu s ^ 2 = 1 / 3 ∧ ∑ s, wMu s * betaMu s ^ 3 = 2 / 9 := by
  simp only [Fin.sum_univ_two, wMu, betaMu]
  norm_num

/-- The moments of `ν`: `1`, `1/2`, `1/3`, `5/18`. -/
theorem moments_nu : ∑ s, wNu s = 1 ∧ ∑ s, wNu s * betaNu s = 1 / 2 ∧
    ∑ s, wNu s * betaNu s ^ 2 = 1 / 3 ∧ ∑ s, wNu s * betaNu s ^ 3 = 5 / 18 := by
  simp only [Fin.sum_univ_two, wNu, betaNu]
  norm_num

theorem isLaw_lawMu {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ y, 0 ≤ lawMu p y) ∧ ∑ y, lawMu p y = 1 := by
  have h := marg_mixLaw (a := wMu) (μ := fun s (_ : Fin 3) b => biasBit p (betaMu s) b)
    (fun s _ => sum_biasBit p _) ∅ (fun _ => true)
  simp only [marg, notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, momentGap,
    prod_empty, mul_one] at h
  refine ⟨fun y => ?_, ?_⟩
  · unfold lawMu mixLaw
    refine sum_nonneg fun s _ => mul_nonneg ?_ (prod_nonneg fun j _ => ?_)
    · fin_cases s <;> norm_num [wMu]
    · fin_cases s <;> cases y j <;> simp [biasBit, betaMu] <;> nlinarith
  · rw [lawMu, h, Fin.sum_univ_two]
    simp [wMu]
    norm_num

theorem isLaw_lawNu {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ y, 0 ≤ lawNu p y) ∧ ∑ y, lawNu p y = 1 := by
  have h := marg_mixLaw (a := wNu) (μ := fun s (_ : Fin 3) b => biasBit p (betaNu s) b)
    (fun s _ => sum_biasBit p _) ∅ (fun _ => true)
  simp only [marg, notMem_empty, IsEmpty.forall_iff, implies_true, ite_true, momentGap,
    prod_empty, mul_one] at h
  refine ⟨fun y => ?_, ?_⟩
  · unfold lawNu mixLaw
    refine sum_nonneg fun s _ => mul_nonneg ?_ (prod_nonneg fun j _ => ?_)
    · fin_cases s <;> norm_num [wNu]
    · fin_cases s <;> cases y j <;> simp [biasBit, betaNu] <;> nlinarith
  · rw [lawNu, h, Fin.sum_univ_two]
    simp [wNu]
    norm_num

/-- **Pair laws agree.** The marginals of the two output laws on every set of at most two sites
coincide (only the first two moments of the bias enter). -/
theorem marg_lawMu_eq_lawNu (p : ℝ) {A : Finset (Fin 3)} (hA : #A ≤ 2) :
    marg A (lawMu p) = marg A (lawNu p) := by
  funext y
  rw [lawMu, lawNu, marg_mixLaw (fun s _ => sum_biasBit p _),
    marg_mixLaw (fun s _ => sum_biasBit p _)]
  unfold momentGap
  rcases Nat.lt_or_ge #A 2 with h | h
  · rcases Nat.lt_or_ge #A 1 with h' | h'
    · rw [card_eq_zero.1 (show #A = 0 by omega)]
      simp [Fin.sum_univ_two, wMu, wNu]
      norm_num
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (show #A = 1 by omega)
      simp only [prod_singleton, Fin.sum_univ_two]
      cases y i <;> simp [biasBit, wMu, wNu, betaMu, betaNu] <;> ring
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (show #A = 2 by omega)
    simp only [prod_pair hij, Fin.sum_univ_two]
    cases y i <;> cases y j <;> simp [biasBit, wMu, wNu, betaMu, betaNu] <;> ring

/-- **Third moments.** `Pr_ν(111) - Pr_μ(111) = (1 - 2p)^3 / 18`. -/
theorem lawNu_sub_lawMu_one (p : ℝ) :
    lawNu p (fun _ => true) - lawMu p (fun _ => true) = (1 - 2 * p) ^ 3 / 18 := by
  simp only [lawNu, lawMu, mixLaw, Fin.sum_univ_two, Fin.prod_univ_three]
  simp [biasBit, wMu, wNu, betaMu, betaNu]
  ring

/-- The two output laws differ for `p ≠ 1/2`. -/
theorem lawMu_ne_lawNu {p : ℝ} (hp : p ≠ 1 / 2) : lawMu p ≠ lawNu p := by
  intro h
  have h1 := lawNu_sub_lawMu_one p
  rw [h, sub_self] at h1
  have h2 : (1 - 2 * p) ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 => hp (by linarith)
  exact h2 (by linarith)

/-- **Two signal values can require three sites.** Two mixtures of two product laws on three
binary sites, both laws, whose marginals on every set of at most `2 * 2 - 2` sites coincide, but
which differ: in `mixLaw_eq_of_marg` with `m = 2`, the `2m - 1 = 3` sites cannot be lowered. -/
theorem three_sites_needed {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    ∃ (a b : Fin 2 → ℝ) (μ ν : Fin 2 → Fin 3 → Bool → ℝ),
      (∀ s j t, 0 ≤ μ s j t) ∧ (∀ s j t, 0 ≤ ν s j t) ∧
      (∀ s j, ∑ t, μ s j t = 1) ∧ (∀ s j, ∑ t, ν s j t = 1) ∧
      (∀ s, 0 ≤ a s) ∧ (∀ s, 0 ≤ b s) ∧ ∑ s, a s = 1 ∧ ∑ s, b s = 1 ∧
      (∀ A : Finset (Fin 3), #A ≤ 2 * 2 - 2 → marg A (mixLaw a μ) = marg A (mixLaw b ν)) ∧
      mixLaw a μ ≠ mixLaw b ν := by
  refine ⟨wMu, wNu, fun s _ b => biasBit p (betaMu s) b, fun s _ b => biasBit p (betaNu s) b,
    fun s _ t => ?_, fun s _ t => ?_, fun s _ => sum_biasBit p _, fun s _ => sum_biasBit p _,
    fun s => ?_, fun s => ?_, moments_mu.1, moments_nu.1,
    fun A hA => marg_lawMu_eq_lawNu p hA, lawMu_ne_lawNu hp⟩
  · fin_cases s <;> cases t <;> simp [biasBit, betaMu] <;> nlinarith
  · fin_cases s <;> cases t <;> simp [biasBit, betaNu] <;> nlinarith
  · fin_cases s <;> norm_num [wMu]
  · fin_cases s <;> norm_num [wNu]

/-! ## The two laws as shared systems -/

/-- The rule of one signal value on the edgeless graph with three sites: site `v` outputs `1`
iff its seed, uniform on `Fin 3`, is below `j` (a bit of bias `j / 3`). -/
def thirdDyn (j : ℕ) : LocalDynamics (⊥ : SimpleGraph (Fin 3)) 0 where
  W := Fin 3
  μ _ _ := 1 / 3
  μ_nonneg _ _ := by norm_num
  μ_sum _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  f v _ u := decide ((u v : ℕ) < j)
  isLocal v := fun _ _ u u' _ hu => by simp only [hu v (mem_ball_self _ _ v)]

/-- One site of `thirdDyn j` followed by a flip: `Pr[Y_v = b] = biasBit p (j/3) b`. -/
theorem sum_third {j : ℕ} (hj : j ≤ 3) (p : ℝ) (b : Bool) :
    ∑ w : Fin 3 × Bool, (if xor (decide ((w.1 : ℕ) < j)) w.2 = b then
      1 / 3 * Upper.flipProb p w.2 else 0) = biasBit p (j / 3) b := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_bool]
  interval_cases j <;> cases b <;> simp [Upper.flipProb, biasBit] <;> ring

/-- The kernel of model (1) for `thirdDyn j`: independent outputs with `Pr[Y_v = 1] =
p + (1 - 2p) j/3`, whatever the input. -/
theorem kernel_thirdDyn {j : ℕ} (hj : j ≤ 3) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Config (Fin 3)) :
    (Upper.flipDyn (thirdDyn j) p hp0 hp1).kernel x y = ∏ v, biasBit p (j / 3) (y v) := by
  have hind : ∀ u : Fin 3 → Fin 3 × Bool,
      (if (Upper.flipDyn (thirdDyn j) p hp0 hp1).out x u = y then
        (Upper.flipDyn (thirdDyn j) p hp0 hp1).weight u else 0) =
      ∏ v, (if xor (decide (((u v).1 : ℕ) < j)) (u v).2 = y v then
        1 / 3 * Upper.flipProb p (u v).2 else 0) := by
    intro u
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies]
    have e : (Upper.flipDyn (thirdDyn j) p hp0 hp1).out x u = y ↔
        ∀ v, xor (decide (((u v).1 : ℕ) < j)) (u v).2 = y v := funext_iff
    simp only [e]
    rfl
  unfold LocalDynamics.kernel
  refine (Fintype.sum_congr _ _ hind).trans ?_
  rw [← Fintype.prod_sum (fun v (w : Fin 3 × Bool) =>
    if xor (decide ((w.1 : ℕ) < j)) w.2 = y v then 1 / 3 * Upper.flipProb p w.2 else 0)]
  exact prod_congr rfl fun v _ => sum_third hj p (y v)

/-- The atoms of `μ` in thirds. -/
def jMu : Fin 2 → ℕ := ![0, 2]
/-- The atoms of `ν` in thirds. -/
def jNu : Fin 2 → ℕ := ![1, 3]

theorem betaMu_eq (s : Fin 2) : betaMu s = (jMu s : ℝ) / 3 := by
  fin_cases s <;> simp [betaMu, jMu]

theorem betaNu_eq (s : Fin 2) : betaNu s = (jNu s : ℝ) / 3 := by
  fin_cases s <;> simp [betaNu, jNu]

/-- Independent frames: the joint law of `(X, Y)` is `L ⊗ L`, and its panel on `B` is the product
of the marginals of `L` on `B`. -/
theorem panel_indep (L : Config (Fin 3) → ℝ) (B : Finset (Fin 3)) (x y : Config (Fin 3)) :
    panel (jointLaw (fun _ y => L y) L) B x y = marg B L x * marg B L y := by
  unfold panel jointLaw marg
  rw [sum_mul_sum]
  refine sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => ?_
  rw [ite_zero_mul_ite_zero]
  congr 1

/-- A kernel that ignores the input has its output law as stationary law. -/
theorem isStationary_indep {L : Config (Fin 3) → ℝ} (hL : (∀ y, 0 ≤ L y) ∧ ∑ y, L y = 1) :
    IsStationary (fun _ y => L y) L :=
  ⟨⟨hL.1, hL.2⟩, fun y => by rw [← sum_mul, hL.2, one_mul]⟩

/-- The signal with law `μ` selects the bias: a shared system with two signal values. -/
theorem isSharedSystem_mu {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSharedSystem (⊥ : SimpleGraph (Fin 3)) 0 p (supportBudget 2) (fun _ y => lawMu p y)
      (lawMu p) := by
  refine ⟨2, wMu, fun s => (Upper.flipDyn (thirdDyn (jMu s)) p hp0 hp1).kernel,
    ⟨fun s => ?_, moments_mu.1⟩, (card_filter_le _ _).trans (by simp),
    fun s => ⟨thirdDyn (jMu s), hp0, hp1, rfl⟩, fun x y => ?_, isStationary_indep
      (isLaw_lawMu hp0 hp1)⟩
  · fin_cases s <;> norm_num [wMu]
  · have hj : ∀ s, jMu s ≤ 3 := fun s => by fin_cases s <;> simp [jMu]
    simp only [kernel_thirdDyn (hj _), lawMu, mixLaw, betaMu_eq]

/-- The signal with law `ν` selects the bias: a shared system with two signal values. -/
theorem isSharedSystem_nu {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSharedSystem (⊥ : SimpleGraph (Fin 3)) 0 p (supportBudget 2) (fun _ y => lawNu p y)
      (lawNu p) := by
  refine ⟨2, wNu, fun s => (Upper.flipDyn (thirdDyn (jNu s)) p hp0 hp1).kernel,
    ⟨fun s => ?_, moments_nu.1⟩, (card_filter_le _ _).trans (by simp),
    fun s => ⟨thirdDyn (jNu s), hp0, hp1, rfl⟩, fun x y => ?_, isStationary_indep
      (isLaw_lawNu hp0 hp1)⟩
  · fin_cases s <;> norm_num [wNu]
  · have hj : ∀ s, jNu s ≤ 3 := fun s => by fin_cases s <;> simp [jNu]
    simp only [kernel_thirdDyn (hj _), lawNu, mixLaw, betaNu_eq]

/-- Pair laws agree and independent frames give identical two-site panels. -/
theorem two_site_panels {p : ℝ} :
    localData 2 (fun _ y => lawMu p y) (lawMu p) =
      localData 2 (fun _ y => lawNu p y) (lawNu p) := by
  rw [localData_eq_iff]
  intro B hB
  funext x y
  rw [panel_indep, panel_indep, marg_lawMu_eq_lawNu p hB]

/-- **Two signal values can require three sites, in the model.** Two shared systems on three
sites with at most two signal values have identical panels at width `2 = 2m - 2`, while their
transition laws differ at every input for `p ≠ 1/2`. -/
theorem two_site_panels_not_enough {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2) :
    ∃ P₁ π₁ P₂ π₂, IsSharedSystem (⊥ : SimpleGraph (Fin 3)) 0 p (supportBudget 2) P₁ π₁ ∧
      IsSharedSystem (⊥ : SimpleGraph (Fin 3)) 0 p (supportBudget 2) P₂ π₂ ∧
      localData 2 P₁ π₁ = localData 2 P₂ π₂ ∧ ∀ x, P₁ x ≠ P₂ x :=
  ⟨_, _, _, _, isSharedSystem_mu hp0 hp1, isSharedSystem_nu hp0 hp1, two_site_panels,
    fun _ => lawMu_ne_lawNu hp⟩

end Irrev.Share.Moment
