import IrrevPositivePanels
import IrrevPositiveCut
import IrrevPeelCut
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # The capacity paper, upper bounds: model (1), eq. (4) and the information constants

Definitions shared by the finite upper bounds of Theorem 1 of `capacity.tex`
("How much irreversibility can local observations miss?").

## The geometric quantity, eq. (4)
* `ExpandsInside G a K S`: every `F ⊆ S` with `1 ≤ |F| ≤ K` has at least `a |F|` edges to
  `S \ F` (the boundary of `F` inside `G[S]`); `Peel.edgesBetween G F (S \ F)` counts them.
* `sFrac G a K = s_{a,K}(G)`: the maximum of `|S| / n` over these sets (the empty set is allowed);
  `isGreatest_sFrac` states that it is this maximum, `card_le_sFrac_mul` is the bound used.

## Model (1)
* `flipProb p e`, `flipLaw p z y = ∏_v flipProb p (z_v ⊕ y_v) = Pr[z ⊕ E = y]`.
* `flipDyn S p`: the ideal update `Z = S.out X U` of a first-wave `LocalDynamics` followed by
  independent final flips `Y_v = Z_v ⊕ E_v`, `E_v ∼ Bernoulli(p)`; the flip of `v` is appended to
  its fresh variable, so `flipDyn S p` is again a `LocalDynamics` of the same range and all the
  first-wave block machinery applies to it.
* `flipDyn_kernel`: `P(y | x) = ∑_z Q(z | x) flipLaw p z y` with `Q = S.kernel` (ideal kernel);
  `cylMass_flipDyn`: `Pr[Y_C = y_C | x] = ∑_z Q(z | x) ∏_{v ∈ C} flipProb p (z_v ⊕ y_v)`.
* Specialization of the first-wave model: `noiseBound_flipDyn` shows that the positivity floor
  `η` of (2) of `arrow.tex` holds with `η = p`, and `flipDyn_kernel_pos` that the kernel is
  positive.
* `IsFlipSystem G R p P π`: `P` is the kernel of model (1) at range `R` and flip rate `p`, and `π`
  is a stationary law of it.
* `coinIdeal`, `coinKernel`: fair coins at every site, a system of model (1) whose panels are those
  of independent fair bits.

## Information constants (bits), in `IrrevCapUpperConst`
* `binEntBits p = H_b(p)`, `logOdds p = ℓ = log₂((1-p)/p)`, `asymConst p = Γ = (1/2 - p) ℓ`,
  `renyiEntBit α p = H_α(p)` for `α ∉ {1, ∞}`, `capOne p = C_1 = 1 - H_b(p)`,
  `capInf p = C_∞ = log₂(2(1-p))`, `capRenyi α p = C_α = 1 - H_α(p)`.
* `panelTV J B = TV(J_B, J_B^rev)` and `obsError k P π = Δ_k`, eq. (2).
* `mutualInfo`, `memoryRate = m_1`, `renyiDiv`, `maxDiv` (eq. (3) and Section "Four quantities").
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The geometric quantity `s_{a,K}(G)`, eq. (4) -/

section Geometry

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The constraint of eq. (4) on `S`: inside the induced subgraph `G[S]`, every `F ⊆ S` with
`1 ≤ |F| ≤ K` has at least `a |F|` edges to `S \ F`. -/
def ExpandsInside (a : ℝ) (K : ℕ) (S : Finset V) : Prop :=
  ∀ F ⊆ S, 1 ≤ #F → #F ≤ K → a * #F ≤ (Peel.edgesBetween G F (S \ F) : ℝ)

open Classical in
/-- Eq. (4): `s_{a,K}(G) = max_{S ⊆ V} |S| / n` over the sets `S` satisfying `ExpandsInside`. -/
def sFrac (a : ℝ) (K : ℕ) : ℝ :=
  ((univ.filter (ExpandsInside G a K)).sup card : ℕ) / Fintype.card V

variable {G}

omit [Fintype V] in
theorem expandsInside_empty (a : ℝ) (K : ℕ) : ExpandsInside G a K ∅ := by
  intro F hF h1 _
  rw [subset_empty.1 hF, card_empty] at h1
  exact absurd h1 (by norm_num)

/-- Every set satisfying the constraint of (4) has at most `n s_{a,K}(G)` sites. -/
theorem card_le_sFrac_mul {a : ℝ} {K : ℕ} {S : Finset V} (hS : ExpandsInside G a K S) :
    (#S : ℝ) ≤ sFrac G a K * Fintype.card V := by
  classical
  unfold sFrac
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have : #S = 0 := Nat.le_zero.1 (hn ▸ card_le_univ S)
    simp [this, hn]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
    exact_mod_cast le_sup (f := card) (by simp [hS])

/-- `s_{a,K}(G)` is attained. -/
theorem exists_sFrac (a : ℝ) (K : ℕ) :
    ∃ S, ExpandsInside G a K S ∧ sFrac G a K = #S / Fintype.card V := by
  classical
  obtain ⟨S, hS, hsup⟩ := exists_mem_eq_sup (univ.filter (ExpandsInside G a K))
    ⟨∅, by simp [expandsInside_empty]⟩ card
  refine ⟨S, (mem_filter.1 hS).2, ?_⟩
  unfold sFrac
  congr 2

/-- `s_{a,K}(G)` is the maximum of `|S| / n` subject to (4). -/
theorem isGreatest_sFrac (a : ℝ) (K : ℕ) :
    IsGreatest {r : ℝ | ∃ S, ExpandsInside G a K S ∧ r = #S / Fintype.card V} (sFrac G a K) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, h⟩ := exists_sFrac (G := G) a K
    exact ⟨S, hS, h⟩
  · rintro r ⟨S, hS, rfl⟩
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
    · obtain ⟨S', _, h'⟩ := exists_sFrac (G := G) a K
      rw [h']; simp [hn]
    · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      exact card_le_sFrac_mul hS

theorem sFrac_nonneg (a : ℝ) (K : ℕ) : 0 ≤ sFrac G a K :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sFrac_le_one (a : ℝ) (K : ℕ) : sFrac G a K ≤ 1 := by
  obtain ⟨S, _, h⟩ := exists_sFrac (G := G) a K
  rw [h]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast card_le_univ S

end Geometry

/-! ## Model (1): local updates with independent final flips -/

section Flip

/-- The law of one final flip of rate `p`: `flipProb p true = p` (the bit is flipped),
`flipProb p false = 1 - p`. -/
def flipProb (p : ℝ) (e : Bool) : ℝ := if e then p else 1 - p

/-- `flipLaw p z y = Pr[z ⊕ E = y] = ∏_v flipProb p (z_v ⊕ y_v)` for independent flips
`E_v ∼ Bernoulli(p)`. -/
def flipLaw (p : ℝ) (z y : Config V) : ℝ := ∏ v, flipProb p (xor (z v) (y v))

theorem flipProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : Bool) : 0 ≤ flipProb p e := by
  unfold flipProb; split_ifs <;> linarith

theorem flipProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : Bool) : 0 < flipProb p e := by
  unfold flipProb; split_ifs <;> linarith

theorem flipProb_add (p : ℝ) (c : Bool) :
    flipProb p (xor c true) + flipProb p (xor c false) = 1 := by
  cases c <;> simp [flipProb]

theorem flipProb_xor_not (p : ℝ) (c b : Bool) :
    flipProb p (xor c b) + flipProb p (xor c (!b)) = 1 := by
  cases c <;> cases b <;> simp [flipProb]

theorem le_flipProb {p : ℝ} (hp : p ≤ 1 / 2) (e : Bool) : p ≤ flipProb p e := by
  unfold flipProb; split_ifs <;> linarith

theorem flipProb_le {p : ℝ} (hp : p ≤ 1 / 2) (e : Bool) : flipProb p e ≤ 1 - p := by
  unfold flipProb; split_ifs <;> linarith

omit [DecidableEq V] in
theorem flipLaw_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z y : Config V) : 0 < flipLaw p z y :=
  prod_pos fun _ _ => flipProb_pos hp0 hp1 _

omit [DecidableEq V] in
theorem flipLaw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z y : Config V) : 0 ≤ flipLaw p z y :=
  prod_nonneg fun _ _ => flipProb_nonneg hp0 hp1 _

/-- Summing a product of site factors over all configurations. -/
theorem sum_prod_sites (g : V → Bool → ℝ) :
    ∑ y : Config V, ∏ v, g v (y v) = ∏ v, (g v true + g v false) := by
  rw [show (∏ v, (g v true + g v false)) = ∏ v, ∑ b, g v b by simp,
    Fintype.prod_sum]

/-- Summing the flip law over the outputs agreeing with `y` on `C`. -/
theorem sum_agree_flipLaw (p : ℝ) (z y : Config V) (C : Finset V) :
    ∑ y', (if Agree C y' y then flipLaw p z y' else 0) =
      ∏ v ∈ C, flipProb p (xor (z v) (y v)) := by
  set g : V → Bool → ℝ := fun v b =>
    if v ∈ C then (if b = y v then flipProb p (xor (z v) b) else 0) else flipProb p (xor (z v) b)
  have hpt : ∀ y' : Config V, (if Agree C y' y then flipLaw p z y' else 0) = ∏ v, g v (y' v) := by
    intro y'
    by_cases h : Agree C y' y
    · rw [ite_eq_left h]
      unfold flipLaw
      refine prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ C
      · simp [g, hv, h v hv]
      · simp [g, hv]
    · rw [ite_eq_right h]
      simp only [Agree, not_forall] at h
      obtain ⟨v, hv, hne⟩ := h
      exact (prod_eq_zero (mem_univ v) (by simp [g, hv, hne])).symm
  rw [sum_congr rfl fun y' _ => hpt y', sum_prod_sites]
  have hv : ∀ v, g v true + g v false = if v ∈ C then flipProb p (xor (z v) (y v)) else 1 := by
    intro v
    by_cases hv : v ∈ C
    · cases h : y v <;> simp [g, hv, h]
    · simp only [g, hv, ite_false]
      exact flipProb_add p (z v)
  simp only [hv]
  rw [prod_ite_mem, univ_inter]

/-- The flip law is a law in `y`. -/
theorem sum_flipLaw (p : ℝ) (z : Config V) : ∑ y, flipLaw p z y = 1 := by
  have := sum_agree_flipLaw p z z ∅
  simpa [Agree] using this

variable {G : SimpleGraph V} {R : ℕ}

/-- Model (1): the ideal update `Z = S.out X U` of the local dynamics `S`, followed by independent
final flips `Y_v = Z_v ⊕ E_v` with `E_v ∼ Bernoulli(p)`. The flip `E_v` is stored in the fresh
variable of site `v`, so the result is again a local dynamics of range `R`. -/
def flipDyn (S : LocalDynamics G R) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : LocalDynamics G R where
  W := S.W × Bool
  μ v w := S.μ v w.1 * flipProb p w.2
  μ_nonneg v w := mul_nonneg (S.μ_nonneg v w.1) (flipProb_nonneg hp0 hp1 w.2)
  μ_sum v := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Fintype.sum_bool, flipProb, ite_true, Bool.false_eq_true, ite_false,
      add_sub_cancel, mul_one]
    exact S.μ_sum v
  f v x u := xor (S.f v x fun w => (u w).1) (u v).2
  isLocal v := fun x x' u u' hx hu => by
    have h1 : S.f v x (fun w => (u w).1) = S.f v x' (fun w => (u' w).1) :=
      S.isLocal v x x' _ _ hx fun w hw => by simp only [hu w hw]
    simp only [h1, hu v (mem_ball_self G R v)]

/-- The kernel of model (1): `P(y | x) = ∑_z Q(z | x) Pr[z ⊕ E = y]`, `Q` the ideal kernel. -/
theorem flipDyn_kernel (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Config V) :
    (flipDyn S p hp0 hp1).kernel x y = ∑ z, S.kernel x z * flipLaw p z y := by
  let e := Equiv.arrowProdEquivProdArrow V (fun _ => S.W) (fun _ => Bool)
  have hlhs : (flipDyn S p hp0 hp1).kernel x y =
      ∑ a : V → S.W, S.weight a * flipLaw p (S.out x a) y := by
    unfold LocalDynamics.kernel
    refine (Fintype.sum_equiv e.symm _ _ (fun q => rfl)).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    have hout : ∀ b : V → Bool, (flipDyn S p hp0 hp1).out x (e.symm (a, b)) =
        fun v => xor (S.out x a v) (b v) := fun b => rfl
    have hw : ∀ b : V → Bool, (flipDyn S p hp0 hp1).weight (e.symm (a, b)) =
        S.weight a * ∏ v, flipProb p (b v) := by
      intro b
      unfold LocalDynamics.weight
      rw [← prod_mul_distrib]
      rfl
    have hiff : ∀ b : V → Bool, ((fun v => xor (S.out x a v) (b v)) = y) ↔
        b = fun v => xor (S.out x a v) (y v) := by
      intro b
      constructor
      · intro h; funext v; rw [← h]; beta_reduce
        cases S.out x a v <;> cases b v <;> rfl
      · intro h; funext v; rw [h]; beta_reduce
        cases S.out x a v <;> cases y v <;> rfl
    simp only [hout, hw, hiff]
    rw [sum_ite_eq' univ (fun v => xor (S.out x a v) (y v))]
    simp [flipLaw]
  rw [hlhs]
  unfold LocalDynamics.kernel
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (S.out x a)]
  · simp
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- Marginals of model (1):
`Pr[Y_C = y_C | X = x] = ∑_z Q(z | x) ∏_{v ∈ C} flipProb p (z_v ⊕ y_v)`. -/
theorem cylMass_flipDyn (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Config V) (C : Finset V) (y : Config V) :
    cylMass (flipDyn S p hp0 hp1).kernel x C y =
      ∑ z, S.kernel x z * ∏ v ∈ C, flipProb p (xor (z v) (y v)) := by
  unfold cylMass
  simp only [flipDyn_kernel]
  have : ∀ y', (if Agree C y' y then ∑ z, S.kernel x z * flipLaw p z y' else 0) =
      ∑ z, S.kernel x z * (if Agree C y' y then flipLaw p z y' else 0) := by
    intro y'
    split_ifs <;> simp
  rw [sum_congr rfl fun y' _ => this y', sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, sum_agree_flipLaw]

/-- The kernel of model (1) is positive for `0 < p < 1`. -/
theorem flipDyn_kernel_pos (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (x y : Config V) : 0 < (flipDyn S p hp0.le hp1.le).kernel x y := by
  rw [flipDyn_kernel]
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (univ : Finset (Config V)), 0 < S.kernel x z := by
    by_contra h
    simp only [mem_univ, true_and, not_exists, not_lt] at h
    have := S.sum_kernel x
    have h0 : ∑ z, S.kernel x z ≤ 0 := sum_nonpos fun z _ => h z
    linarith
  exact lt_of_lt_of_le (mul_pos hz (flipLaw_pos hp0 hp1 z y))
    (single_le_sum (f := fun z => S.kernel x z * flipLaw p z y)
      (fun z _ => mul_nonneg (S.kernel_nonneg x z) (flipLaw_nonneg hp0.le hp1.le z y))
      (mem_univ z))

/-- Specialization of the first-wave model: the flips give the positivity floor (2) of
`arrow.tex` with `η = p`. -/
theorem noiseBound_flipDyn (S : LocalDynamics G R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≤ 1 / 2) : NoiseBound p (flipDyn S p hp0 hp1).kernel := by
  intro x y v
  rw [flipDyn_kernel, flipDyn_kernel, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hsplit : ∀ y' : Config V, flipLaw p z y' =
      flipProb p (xor (z v) (y' v)) * ∏ w ∈ univ.erase v, flipProb p (xor (z w) (y' w)) :=
    fun y' => (mul_prod_erase univ _ (mem_univ v)).symm
  have hrest : ∏ w ∈ univ.erase v, flipProb p (xor (z w) (flipAt y v w)) =
      ∏ w ∈ univ.erase v, flipProb p (xor (z w) (y w)) :=
    prod_congr rfl fun w hw => by rw [flipAt_ne y (ne_of_mem_erase hw)]
  rw [hsplit y, hsplit (flipAt y v), hrest, flipAt_self]
  set rest := ∏ w ∈ univ.erase v, flipProb p (xor (z w) (y w))
  have hrest0 : 0 ≤ rest := prod_nonneg fun w _ => flipProb_nonneg hp0 hp1 _
  have hQ := S.kernel_nonneg x z
  have h1 := flipProb_xor_not p (z v) (y v)
  have h2 := le_flipProb hp (xor (z v) (y v))
  have e : p * (S.kernel x z * (flipProb p (xor (z v) (y v)) * rest) +
      S.kernel x z * (flipProb p (xor (z v) (!y v)) * rest)) =
      S.kernel x z *
        (p * (flipProb p (xor (z v) (y v)) + flipProb p (xor (z v) (!y v))) * rest) := by
    ring
  rw [e, h1, mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hrest0) hQ

/-- Systems of model (1) at range `R` and flip rate `p`: `P` is the kernel of an ideal local
update followed by independent flips of rate `p`, and `π` is a stationary law of `P`. -/
def IsFlipSystem (G : SimpleGraph V) (R : ℕ) (p : ℝ) (P : Config V → Config V → ℝ)
    (π : Config V → ℝ) : Prop :=
  ∃ (S : LocalDynamics G R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1), (flipDyn S p hp0 hp1).kernel = P ∧
    IsStationary P π

/-! ### Fair coins -/

/-- Fair coins: the ideal bit of every site is its own fair fresh bit. -/
def coinIdeal (G : SimpleGraph V) (R : ℕ) : LocalDynamics G R where
  W := Bool
  μ _ _ := 1 / 2
  μ_nonneg _ _ := by norm_num
  μ_sum _ := by rw [Fintype.sum_bool]; norm_num
  f v _ u := u v
  isLocal v := fun _ _ _ _ _ hu => hu v (mem_ball_self G R v)

/-- The kernel of independent fair bits, `P(y | x) = 2^{-n}`. -/
def coinKernel : Config V → Config V → ℝ := fun _ _ => ((2 : ℝ) ^ Fintype.card V)⁻¹

theorem coinIdeal_kernel (x z : Config V) :
    (coinIdeal G R).kernel x z = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
  unfold LocalDynamics.kernel
  refine (Fintype.sum_eq_single (f := fun u => if (coinIdeal G R).out x u = z then
    (coinIdeal G R).weight u else 0) z (fun u hu => ite_eq_right fun h => hu h)).trans ?_
  have hz : (coinIdeal G R).out x z = z := rfl
  rw [ite_eq_left hz]
  unfold LocalDynamics.weight
  simp [coinIdeal, prod_const, card_univ]

/-- Fair coins followed by flips are fair coins: the coin system is a system of model (1). -/
theorem flipDyn_coinIdeal_kernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (flipDyn (coinIdeal G R) p hp0 hp1).kernel = coinKernel := by
  funext x y
  rw [flipDyn_kernel]
  simp only [coinIdeal_kernel, ← mul_sum]
  have : ∑ z : Config V, flipLaw p z y = 1 := by
    unfold flipLaw
    refine (sum_prod_sites (fun v b => flipProb p (xor b (y v)))).trans ?_
    refine prod_eq_one fun v _ => ?_
    cases y v <;> simp [flipProb]
  rw [this, mul_one]; rfl

theorem isStationary_coin : IsStationary (coinKernel (V := V)) uniformLaw := by
  refine ⟨⟨fun _ => by unfold uniformLaw; positivity, ?_⟩, fun y => ?_⟩
  · unfold uniformLaw
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · unfold uniformLaw coinKernel
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_mul]

theorem isFlipSystem_coin (G : SimpleGraph V) (R : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsFlipSystem G R p coinKernel uniformLaw :=
  ⟨coinIdeal G R, hp0, hp1, flipDyn_coinIdeal_kernel hp0 hp1, isStationary_coin⟩

end Flip

end Irrev.Cap.Upper
