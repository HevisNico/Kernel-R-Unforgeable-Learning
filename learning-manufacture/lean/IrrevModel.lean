import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! # Local stochastic dynamics on a graph and what local observers see

Shared model for the formalization of "Can every local observer miss the arrow of time?"
(`arrow.tex`, sections "Systems, observations and time reversal" and "The geometric criterion").
Every other part of the formalization uses these definitions.

## Conventions
* Sites form a finite type `V` with `n = Fintype.card V`; a state is `X ∈ 𝔽₂^V`, here
  `Config V = V → Bool`.
* Laws are real weights on finite types (`IsLaw`: nonnegative, sum one). A kernel is a function
  `P : Config V → Config V → ℝ` with `P x y = P(y | x)`.
* All logarithms are in bits: `Real.logb 2`. Lean's conventions `Real.logb 2 0 = 0` and
  `0 * t = 0` give `0 log 0 = 0`.
* Per-site quantities divide by `n` (`(Fintype.card V : ℝ)`); for `n = 0` they are `0`.

## The model (paper, eqs. (1)–(3))
* `ball G R v` is the closed ball `B_R(v)` (walks of length at most `R`).
* `LocalDynamics G R` is a synchronous local dynamics (1): independent fresh variables `U_v` with
  laws `μ v` on a common finite type `W` (no loss of generality: finitely many finite types embed
  in one, with zero mass outside), and update rules `Y_v = f v X U` reading `X` and `U` only
  inside `B_R(v)` (`IsLocalRule`). Its kernel is `LocalDynamics.kernel`.
* `IsLocalKernel G R P`: `P` is the kernel of such a dynamics. `NoiseBound η P` is (2), stated
  multiplicatively: `η (P(y|x) + P(y^v|x)) ≤ P(y|x)` where `y^v` flips site `v`; for a positive
  kernel this is exactly `Pr[Y_v = y_v | X = x, Y_{V∖v} = y_{V∖v}] ≥ η` (`noiseBound_iff`).
* `IsStationary P π`, `jointLaw P π = J`, `entropyRate P π = h = H(Y|X)/n` and
  `timeAsymmetry P π = σ = D(J ‖ J^rev)/n`, eq. (3). A positive kernel has at most one
  stationary law (`IsStationary.eq_of_pos`).
* `Admissible G R η P π`: the class "(1)–(2) with a stationary law" of Theorem 1;
  `AdmissibleUniform` adds `π` uniform.

## Local data and estimability (Theorem 1)
* `panel J B x y = Pr_J[X_B = x_B, Y_B = y_B]`, the law `J_B` of `(X_B, Y_B)` written on full
  configurations (it depends only on `x_B, y_B`).
* `localData k P π` is the family `B ↦ J_B` for `|B| ≤ k` (and `0` for larger `B`).
* `EstimableWithin C k ε q`: some function of the local data at budget `k` is within `ε` of the
  quantity `q` for every system of the class `C`. `KernelPredictable C k ε` is item 4 of
  Theorem 1. Since an estimator is a function of `localData`, two systems with equal local data
  receive equal outputs (`EstimableWithin.abs_sub_le_of_localData_eq`,
  `not_estimableWithin_of_localData_eq`, `KernelPredictable.abs_logb_le_of_localData_eq`).
  `LocallyInferable C k ε` bundles items 2–4 of Theorem 1.

## Path laws and the hierarchy (7) (Theorem 3)
* `pathLaw P π T` is the stationary law `M` of `X_0, …, X_T`, `pathLawRev` its reversal,
  `klDiv` the relative entropy in bits.
* `PatternFeasible k T M N`: `N` is a path law matching under `M` every pattern indicator on at
  most `k` sites per frame; `maxEntBound k T P π = S_{k,T}`, eq. (7), as an infimum.

## The geometric criterion
* `cutEdges G c` are the edges crossing the partition into fibres of a labelling `c : V → V`;
  `IsBlockLabeling c k` says all fibres have at most `k` sites.
* `minCrossing G k` is the minimum number of crossing edges over such partitions and
  `aK G k = minCrossing G k / n` is the paper's `a_k(G)`. A partition of a nonempty `V` into
  sets of size at most `0` does not exist; we read `k = 0` as `k = 1`, which keeps `a_k`
  antitone and never makes `a_0` artificially small. `minCrossing_le_of_labeling` and
  `mul_card_le_cutEdges` give the converse use: `a_k(G) ≥ a` forces `a n` crossing edges in every
  partition into sets of at most `k` sites, with labels of any type.
* `FinGraph` bundles a finite graph; `Hyperfinite 𝒢` is `lim_k sup_{G ∈ 𝒢} a_k(G) = 0`, stated
  as `∀ ε > 0, ∃ k, ∀ G ∈ 𝒢, a_k(G) ≤ ε`.
-/

noncomputable section

namespace Irrev

open Finset

/-! ## Configurations and agreement -/

/-- States of all sites, `X ∈ 𝔽₂^V`, with `Bool` standing for `𝔽₂`. -/
abbrev Config (V : Type*) := V → Bool

/-- `x` and `x'` agree on every site of `B`. -/
def Agree {V α : Type*} (B : Finset V) (x x' : V → α) : Prop := ∀ v ∈ B, x v = x' v

instance {V α : Type*} [DecidableEq α] (B : Finset V) (x x' : V → α) :
    Decidable (Agree B x x') :=
  inferInstanceAs (Decidable (∀ v ∈ B, x v = x' v))

theorem Agree.refl {V α : Type*} (B : Finset V) (x : V → α) : Agree B x x := fun _ _ => rfl

theorem Agree.symm {V α : Type*} {B : Finset V} {x x' : V → α} (h : Agree B x x') :
    Agree B x' x := fun v hv => (h v hv).symm

theorem Agree.trans {V α : Type*} {B : Finset V} {x x' x'' : V → α} (h : Agree B x x')
    (h' : Agree B x' x'') : Agree B x x'' := fun v hv => (h v hv).trans (h' v hv)

theorem Agree.mono {V α : Type*} {B B' : Finset V} {x x' : V → α} (h : Agree B' x x')
    (hB : B ⊆ B') : Agree B x x' := fun v hv => h v (hB hv)

/-! ## Balls -/

section Ball

variable {V : Type*}

/-- `w` lies in the closed ball `B_R(v)`: some walk from `v` to `w` has length at most `R`. -/
def InBall (G : SimpleGraph V) (R : ℕ) (v w : V) : Prop := ∃ p : G.Walk v w, p.length ≤ R

variable [Fintype V]

/-- The closed ball `B_R(v)` of the paper, as a finset. -/
def ball (G : SimpleGraph V) (R : ℕ) (v : V) : Finset V :=
  haveI := Classical.decPred (InBall G R v)
  univ.filter (InBall G R v)

theorem mem_ball {G : SimpleGraph V} {R : ℕ} {v w : V} : w ∈ ball G R v ↔ InBall G R v w := by
  unfold ball; simp

theorem mem_ball_self (G : SimpleGraph V) (R : ℕ) (v : V) : v ∈ ball G R v :=
  mem_ball.2 ⟨SimpleGraph.Walk.nil, by simp⟩

theorem ball_mono (G : SimpleGraph V) {R R' : ℕ} (h : R ≤ R') (v : V) :
    ball G R v ⊆ ball G R' v := fun _ hw => by
  obtain ⟨p, hp⟩ := mem_ball.1 hw
  exact mem_ball.2 ⟨p, hp.trans h⟩

theorem mem_ball_of_adj {G : SimpleGraph V} {R : ℕ} (hR : 1 ≤ R) {v w : V} (h : G.Adj v w) :
    w ∈ ball G R v :=
  mem_ball.2 ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simpa using hR⟩

theorem mem_ball_comm {G : SimpleGraph V} {R : ℕ} {v w : V} :
    w ∈ ball G R v ↔ v ∈ ball G R w := by
  constructor <;> intro h <;> obtain ⟨p, hp⟩ := mem_ball.1 h <;>
    exact mem_ball.2 ⟨p.reverse, by simpa using hp⟩

end Ball

/-! ## Laws, kernels and the local dynamics (1) -/

/-- A law on a finite type: nonnegative weights summing to one. -/
structure IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

section Dynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A site rule `g` has range `R` at `v`: it reads the current state `x` and the fresh variables
`u` only inside `B_R(v)`. -/
def IsLocalRule {W : Type*} (G : SimpleGraph V) (R : ℕ) (v : V)
    (g : Config V → (V → W) → Bool) : Prop :=
  ∀ x x' u u', Agree (ball G R v) x x' → Agree (ball G R v) u u' → g x u = g x' u'

/-- Synchronous local dynamics (1) on `G` with range `R`: at each step independent fresh variables
`U_v ∼ μ v` are drawn at the sites (independent of the past) and every site updates by
`Y_v = f v X U`, a rule reading `X` and `U` only inside `B_R(v)`. Rules may differ by site and
neighbouring outputs may read the same fresh variable. -/
structure LocalDynamics (G : SimpleGraph V) (R : ℕ) where
  /-- Common finite type of the fresh variables. -/
  W : Type
  [instFintype : Fintype W]
  /-- Law of the fresh variable `U_v`. -/
  μ : V → W → ℝ
  μ_nonneg : ∀ v a, 0 ≤ μ v a
  μ_sum : ∀ v, ∑ a, μ v a = 1
  /-- Update rule of site `v`. -/
  f : V → Config V → (V → W) → Bool
  isLocal : ∀ v, IsLocalRule G R v (f v)

attribute [instance] LocalDynamics.instFintype

namespace LocalDynamics

variable {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R)

/-- Product law of the fresh variables `U = (U_v)_v`. -/
def weight (u : V → S.W) : ℝ := ∏ v, S.μ v (u v)

/-- The next state as a function of the current state and the fresh variables, eq. (1). -/
def out (x : Config V) (u : V → S.W) : Config V := fun v => S.f v x u

/-- The transition kernel `P(y | x)` of the dynamics. -/
def kernel (x y : Config V) : ℝ := ∑ u, if S.out x u = y then S.weight u else 0

omit [DecidableEq V] in
theorem weight_nonneg (u : V → S.W) : 0 ≤ S.weight u :=
  prod_nonneg fun v _ => S.μ_nonneg v (u v)

theorem sum_weight : ∑ u, S.weight u = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun v a => S.μ v a)]
  exact prod_eq_one fun v _ => S.μ_sum v

theorem kernel_nonneg (x y : Config V) : 0 ≤ S.kernel x y :=
  sum_nonneg fun u _ => by split_ifs <;> simp [S.weight_nonneg u]

theorem sum_kernel (x : Config V) : ∑ y, S.kernel x y = 1 := by
  unfold kernel
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact S.sum_weight

end LocalDynamics

/-- `P` is the transition kernel of a synchronous local dynamics (1) with range `R` on `G`. -/
def IsLocalKernel (G : SimpleGraph V) (R : ℕ) (P : Config V → Config V → ℝ) : Prop :=
  ∃ S : LocalDynamics G R, S.kernel = P

/-- The configuration `y` with the value at site `v` flipped. -/
def flipAt (y : Config V) (v : V) : Config V := Function.update y v (!y v)

/-- The noise bound (2), stated multiplicatively: for all `x, y, v`,
`η (P(y|x) + P(y^v|x)) ≤ P(y|x)` where `y^v = flipAt y v`. For a positive kernel this says
`Pr[Y_v = y_v | X = x, Y_{V∖v} = y_{V∖v}] ≥ η` for both values of `y_v` (`noiseBound_iff`). -/
def NoiseBound (η : ℝ) (P : Config V → Config V → ℝ) : Prop :=
  ∀ x y v, η * (P x y + P x (flipAt y v)) ≤ P x y

omit [Fintype V] in
theorem noiseBound_iff {η : ℝ} {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 < P x y) :
    NoiseBound η P ↔ ∀ x y v, η ≤ P x y / (P x y + P x (flipAt y v)) := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun v => ?_
  rw [le_div_iff₀ (add_pos (hP x y) (hP x _))]

/-- `π` is a stationary law of the kernel `P`. -/
structure IsStationary (P : Config V → Config V → ℝ) (π : Config V → ℝ) : Prop where
  isLaw : IsLaw π
  invariant : ∀ y, ∑ x, π x * P x y = π y

/-- A positive kernel has at most one stationary law (so `π` in `Admissible` is "the unique
stationary law" of the paper). -/
theorem IsStationary.eq_of_pos {P : Config V → Config V → ℝ} {π π' : Config V → ℝ}
    (h : IsStationary P π) (h' : IsStationary P π') (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) : π = π' := by
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image (univ : Finset (Config V × Config V))
    (fun p => P p.1 p.2) univ_nonempty
  set δ := P p₀.1 p₀.2
  have hδ : 0 < δ := hP _ _
  have hle : ∀ x y, δ ≤ P x y := fun x y => hp₀ (x, y) (mem_univ _)
  set N : ℝ := (Fintype.card (Config V) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let d : Config V → ℝ := fun x => π x - π' x
  have hd0 : ∑ x, d x = 0 := by
    simp only [d, sum_sub_distrib, h.isLaw.sum_eq_one, h'.isLaw.sum_eq_one, sub_self]
  have hdy : ∀ y, d y = ∑ x, d x * (P x y - δ) := by
    intro y
    have e1 : ∑ x, d x * (P x y - δ) = ∑ x, d x * P x y - (∑ x, d x) * δ := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e1, hd0, zero_mul, sub_zero]
    simp only [d, sub_mul, sum_sub_distrib, h.invariant, h'.invariant]
  have hrow : ∀ x, ∑ y, (P x y - δ) = 1 - N * δ := by
    intro x
    rw [sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul]
  have hcontr : ∑ y, |d y| ≤ (1 - N * δ) * ∑ x, |d x| := by
    calc ∑ y, |d y| ≤ ∑ y, ∑ x, |d x| * (P x y - δ) := sum_le_sum fun y _ => by
          rw [hdy y]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hle x y))]
      _ = ∑ x, |d x| * (1 - N * δ) := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => by rw [← mul_sum, hrow]
      _ = (1 - N * δ) * ∑ x, |d x| := by rw [← sum_mul, mul_comm]
  have hzero : ∑ x, |d x| = 0 := by
    have hnn : 0 ≤ ∑ x, |d x| := sum_nonneg fun x _ => abs_nonneg _
    nlinarith [mul_pos hN hδ]
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg (d x)).1 hzero x (mem_univ x)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- The uniform law on configurations. -/
def uniformLaw : Config V → ℝ := fun _ => ((2 : ℝ) ^ Fintype.card V)⁻¹

/-- The systems of Theorem 1 at range `R` and noise bound `η`: a positive kernel of a local
dynamics (1) satisfying (2), together with a stationary law (unique, the kernel being positive). -/
structure Admissible (G : SimpleGraph V) (R : ℕ) (η : ℝ) (P : Config V → Config V → ℝ)
    (π : Config V → ℝ) : Prop where
  isLocal : IsLocalKernel G R P
  pos : ∀ x y, 0 < P x y
  noise : NoiseBound η P
  stationary : IsStationary P π

/-- Admissible systems whose stationary law is uniform. -/
structure AdmissibleUniform (G : SimpleGraph V) (R : ℕ) (η : ℝ) (P : Config V → Config V → ℝ)
    (π : Config V → ℝ) : Prop extends Admissible G R η P π where
  uniform : π = uniformLaw

/-! ## Entropy rate and time asymmetry, eq. (3) -/

/-- The stationary pair law `J(x, y) = π(x) P(y | x)`. -/
def jointLaw (P : Config V → Config V → ℝ) (π : Config V → ℝ) (x y : Config V) : ℝ :=
  π x * P x y

/-- The conditional entropy `H(Y | X)` in bits under `J`. -/
def condEntropy (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  -∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P x y)

/-- The entropy rate per site `h = H(Y | X) / n`, eq. (3). -/
def entropyRate (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  condEntropy P π / Fintype.card V

/-- The time asymmetry per site `σ = D(J ‖ J^rev) / n` in bits, eq. (3), where
`J^rev(x, y) = J(y, x)`. -/
def timeAsymmetry (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  (∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (jointLaw P π x y / jointLaw P π y x)) /
    Fintype.card V

/-! ## Local data -/

/-- The law `J_B` of `(X_B, Y_B)` under a pair law `J`, written on full configurations:
`panel J B x y = Pr_J[X_B = x_B, Y_B = y_B]`. It depends on `x, y` only through `x_B, y_B`. -/
def panel (J : Config V → Config V → ℝ) (B : Finset V) (x y : Config V) : ℝ :=
  ∑ x', ∑ y', if Agree B x' x ∧ Agree B y' y then J x' y' else 0

/-- A family of panels indexed by sets of sites (what a local observer is given). -/
abbrev LocalData (V : Type*) := Finset V → Config V → Config V → ℝ

/-- The local data at budget `k`: the laws `J_B` of `(X_B, Y_B)` for every set `B` of at most
`k` sites (larger sets carry no information). -/
def localData (k : ℕ) (P : Config V → Config V → ℝ) (π : Config V → ℝ) : LocalData V :=
  fun B x y => if B.card ≤ k then panel (jointLaw P π) B x y else 0

theorem localData_eq_iff {k : ℕ} {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ} :
    localData k P₁ π₁ = localData k P₂ π₂ ↔
      ∀ B : Finset V, B.card ≤ k → panel (jointLaw P₁ π₁) B = panel (jointLaw P₂ π₂) B := by
  constructor
  · intro h B hB
    funext x y
    have := congrFun (congrFun (congrFun h B) x) y
    simpa [localData, hB] using this
  · intro h
    funext B x y
    unfold localData
    split_ifs with hB
    · rw [h B hB]
    · rfl

/-! ## Estimability from local data -/

/-- A class of systems: a predicate on (kernel, stationary law). -/
abbrev SystemClass (V : Type*) := (Config V → Config V → ℝ) → (Config V → ℝ) → Prop

/-- The quantity `q` is estimable to accuracy `ε` from local data at budget `k`, uniformly over
the class `C`: one function of the local data (no other information about the system, no
computability requirement) is within `ε` of `q` for every system of `C`. -/
def EstimableWithin (C : SystemClass V) (k : ℕ) (ε : ℝ)
    (q : (Config V → Config V → ℝ) → (Config V → ℝ) → ℝ) : Prop :=
  ∃ est : LocalData V → ℝ, ∀ P π, C P π → |est (localData k P π) - q P π| ≤ ε

/-- Item 4 of Theorem 1: the transition law can be predicted from local data at budget `k`,
uniformly over `C`, by a positive kernel `Q` with `max_{x,y} n⁻¹ |log (P(y|x) / Q(y|x))| ≤ ε`. -/
def KernelPredictable (C : SystemClass V) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ pred : LocalData V → Config V → Config V → ℝ, ∀ P π, C P π →
    (∀ x y, 0 < pred (localData k P π) x y) ∧ (∀ x, ∑ y, pred (localData k P π) x y = 1) ∧
      ∀ x y, |Real.logb 2 (P x y / pred (localData k P π) x y)| / Fintype.card V ≤ ε

theorem EstimableWithin.mono {C C' : SystemClass V} {k : ℕ} {ε : ℝ}
    {q : (Config V → Config V → ℝ) → (Config V → ℝ) → ℝ} (h : EstimableWithin C k ε q)
    (hC : ∀ P π, C' P π → C P π) : EstimableWithin C' k ε q := by
  obtain ⟨est, hest⟩ := h
  exact ⟨est, fun P π h' => hest P π (hC P π h')⟩

theorem KernelPredictable.mono {C C' : SystemClass V} {k : ℕ} {ε : ℝ}
    (h : KernelPredictable C k ε) (hC : ∀ P π, C' P π → C P π) : KernelPredictable C' k ε := by
  obtain ⟨pred, hpred⟩ := h
  exact ⟨pred, fun P π h' => hpred P π (hC P π h')⟩

theorem EstimableWithin.of_le {C : SystemClass V} {k : ℕ} {ε ε' : ℝ}
    {q : (Config V → Config V → ℝ) → (Config V → ℝ) → ℝ} (h : EstimableWithin C k ε q)
    (hε : ε ≤ ε') : EstimableWithin C k ε' q := by
  obtain ⟨est, hest⟩ := h
  exact ⟨est, fun P π hC => (hest P π hC).trans hε⟩

theorem KernelPredictable.of_le {C : SystemClass V} {k : ℕ} {ε ε' : ℝ}
    (h : KernelPredictable C k ε) (hε : ε ≤ ε') : KernelPredictable C k ε' := by
  obtain ⟨pred, hpred⟩ := h
  refine ⟨pred, fun P π hC => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hpred P π hC
  exact ⟨h1, h2, fun x y => (h3 x y).trans hε⟩

/-- The three local-inference properties of Theorem 1, items 2–4, on one graph: `σ`, `h` and
the transition law are estimable within `ε` from local data at budget `k`, uniformly over `C`. -/
def LocallyInferable (C : SystemClass V) (k : ℕ) (ε : ℝ) : Prop :=
  EstimableWithin C k ε timeAsymmetry ∧ EstimableWithin C k ε entropyRate ∧
    KernelPredictable C k ε

theorem LocallyInferable.mono {C C' : SystemClass V} {k : ℕ} {ε : ℝ}
    (h : LocallyInferable C k ε) (hC : ∀ P π, C' P π → C P π) : LocallyInferable C' k ε :=
  ⟨h.1.mono hC, h.2.1.mono hC, h.2.2.mono hC⟩

/-- Two systems of the class with the same local data receive the same estimate, so their
values of `q` differ by at most `2ε`. -/
theorem EstimableWithin.abs_sub_le_of_localData_eq {C : SystemClass V} {k : ℕ} {ε : ℝ}
    {q : (Config V → Config V → ℝ) → (Config V → ℝ) → ℝ} (h : EstimableWithin C k ε q)
    {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ} (h₁ : C P₁ π₁) (h₂ : C P₂ π₂)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) : |q P₁ π₁ - q P₂ π₂| ≤ 2 * ε := by
  obtain ⟨est, hest⟩ := h
  have e₁ := hest P₁ π₁ h₁
  have e₂ := hest P₂ π₂ h₂
  rw [heq] at e₁
  calc |q P₁ π₁ - q P₂ π₂|
      = |(est (localData k P₂ π₂) - q P₂ π₂) - (est (localData k P₂ π₂) - q P₁ π₁)| := by
        ring_nf
    _ ≤ |est (localData k P₂ π₂) - q P₂ π₂| + |est (localData k P₂ π₂) - q P₁ π₁| :=
        abs_sub _ _
    _ ≤ 2 * ε := by linarith

/-- The converse template of Theorem 1: two systems of the class with equal local data at budget
`k` and values of `q` more than `2ε` apart rule out estimation to accuracy `ε` at budget `k`. -/
theorem not_estimableWithin_of_localData_eq {C : SystemClass V} {k : ℕ} {ε : ℝ}
    {q : (Config V → Config V → ℝ) → (Config V → ℝ) → ℝ}
    {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ} (h₁ : C P₁ π₁) (h₂ : C P₂ π₂)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) (hgap : 2 * ε < |q P₁ π₁ - q P₂ π₂|) :
    ¬ EstimableWithin C k ε q := fun h =>
  absurd (h.abs_sub_le_of_localData_eq h₁ h₂ heq) (not_le.2 hgap)

/-- Two positive kernels of the class with the same local data are predicted by the same kernel,
so their log ratio is at most `2εn` everywhere. -/
theorem KernelPredictable.abs_logb_le_of_localData_eq {C : SystemClass V} {k : ℕ} {ε : ℝ}
    (h : KernelPredictable C k ε) {P₁ P₂ : Config V → Config V → ℝ} {π₁ π₂ : Config V → ℝ}
    (h₁ : C P₁ π₁) (h₂ : C P₂ π₂) (hP₁ : ∀ x y, 0 < P₁ x y) (hP₂ : ∀ x y, 0 < P₂ x y)
    (heq : localData k P₁ π₁ = localData k P₂ π₂) (x y : Config V) :
    |Real.logb 2 (P₁ x y / P₂ x y)| / Fintype.card V ≤ 2 * ε := by
  obtain ⟨pred, hpred⟩ := h
  obtain ⟨hQ, -, e₁⟩ := hpred P₁ π₁ h₁
  obtain ⟨-, -, e₂⟩ := hpred P₂ π₂ h₂
  have a₁ := e₁ x y
  have a₂ := e₂ x y
  rw [heq] at a₁ hQ
  set Q := pred (localData k P₂ π₂) x y
  have hq := hQ x y
  have hsplit : Real.logb 2 (P₁ x y / P₂ x y) =
      Real.logb 2 (P₁ x y / Q) - Real.logb 2 (P₂ x y / Q) := by
    rw [Real.logb_div (hP₁ x y).ne' (hP₂ x y).ne', Real.logb_div (hP₁ x y).ne' hq.ne',
      Real.logb_div (hP₂ x y).ne' hq.ne']
    ring
  rw [hsplit]
  calc |Real.logb 2 (P₁ x y / Q) - Real.logb 2 (P₂ x y / Q)| / Fintype.card V
      ≤ (|Real.logb 2 (P₁ x y / Q)| + |Real.logb 2 (P₂ x y / Q)|) / Fintype.card V :=
        div_le_div_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _)
    _ = |Real.logb 2 (P₁ x y / Q)| / Fintype.card V +
          |Real.logb 2 (P₂ x y / Q)| / Fintype.card V := add_div _ _ _
    _ ≤ 2 * ε := by linarith

/-! ## Path laws and the maximum-entropy hierarchy (7) -/

/-- Paths `X_0, …, X_T` of configurations. -/
abbrev Path (V : Type*) (T : ℕ) := Fin (T + 1) → Config V

/-- The stationary path law `M(x_0, …, x_T) = π(x_0) ∏_{t<T} P(x_{t+1} | x_t)`. -/
def pathLaw (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (ω : Path V T) : ℝ :=
  π (ω 0) * ∏ t : Fin T, P (ω t.castSucc) (ω t.succ)

/-- The reversed path law `M^rev(x_0, …, x_T) = M(x_T, …, x_0)` (sites fixed, all variables
even). -/
def pathLawRev (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (ω : Path V T) : ℝ :=
  pathLaw P π T fun t => ω (Fin.rev t)

/-- Relative entropy `D(p ‖ q) = ∑ p log₂ (p / q)` in bits (with `0 log 0 = 0`). -/
def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := ∑ a, p a * Real.logb 2 (p a / q a)

/-- The probability under `N` of the pattern `z_t` on the sites `S_t` in every frame `t`. -/
def patternProb {T : ℕ} (N : Path V T → ℝ) (S : Fin (T + 1) → Finset V) (z : Path V T) : ℝ :=
  ∑ ω, if ∀ t, Agree (S t) (ω t) (z t) then N ω else 0

/-- The constraint set of (7): path laws `N` matching, for every choice of at most `k` sites per
frame (the sites may differ across frames), the expectation under `M` of every pattern
indicator on these sites. -/
def PatternFeasible (k T : ℕ) (M N : Path V T → ℝ) : Prop :=
  IsLaw N ∧ ∀ S : Fin (T + 1) → Finset V, (∀ t, (S t).card ≤ k) →
    ∀ z, patternProb N S z = patternProb M S z

/-- The normalized nonequilibrium maximum-entropy bound (7),
`S_{k,T} = (nT)⁻¹ inf_N D(N ‖ M^rev)` over the pattern-feasible path laws `N` (the infimum is
over a nonempty set, `M` itself being feasible). -/
def maxEntBound (k T : ℕ) (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  (⨅ N : {N : Path V T → ℝ // PatternFeasible k T (pathLaw P π T) N},
      klDiv N.1 (pathLawRev P π T)) / (Fintype.card V * T)

end Dynamics

/-! ## The geometric criterion -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex has degree at most `D`. -/
def MaxDegreeLE (D : ℕ) : Prop := ∀ v, G.degree v ≤ D

/-- The edges of `G` whose endpoints get different labels under `c`, i.e. the edges crossing
the partition of `V` into the fibres of `c`. -/
def cutEdges {ι : Type*} [DecidableEq ι] (c : V → ι) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ (e.map c).IsDiag

omit [DecidableRel G.Adj] in
/-- The labelling `c` partitions `V` into blocks (its fibres) of at most `k` sites. -/
def IsBlockLabeling {ι : Type*} [DecidableEq ι] (c : V → ι) (k : ℕ) : Prop :=
  ∀ i, (univ.filter fun v => c v = i).card ≤ k

omit [DecidableRel G.Adj] in
theorem isBlockLabeling_id (k : ℕ) (hk : 1 ≤ k) : IsBlockLabeling (id : V → V) k := fun i => by
  refine le_trans (card_le_one.2 fun a ha b hb => ?_) hk
  simp only [mem_filter, mem_univ, true_and, id] at ha hb
  rw [ha, hb]

theorem exists_blockLabeling_cut (k : ℕ) :
    ∃ m, ∃ c : V → V, IsBlockLabeling c (max k 1) ∧ (cutEdges G c).card ≤ m :=
  ⟨_, id, isBlockLabeling_id _ (le_max_right _ _), le_rfl⟩

/-- The minimum number of edges crossing a partition of `V` into sets of at most `k` sites
(`k = 0` is read as `k = 1`). -/
def minCrossing (k : ℕ) : ℕ := by
  classical exact Nat.find (exists_blockLabeling_cut G k)

/-- The paper's `a_k(G)`: the minimum number of edges per site crossing a partition of `V` into
sets of size at most `k` (`k = 0` is read as `k = 1`). -/
def aK (k : ℕ) : ℝ := (minCrossing G k : ℝ) / Fintype.card V

theorem exists_minCrossing (k : ℕ) :
    ∃ c : V → V, IsBlockLabeling c (max k 1) ∧ (cutEdges G c).card = minCrossing G k := by
  classical
  unfold minCrossing
  obtain ⟨c, hc, hle⟩ := Nat.find_spec (exists_blockLabeling_cut G k)
  refine ⟨c, hc, le_antisymm hle ?_⟩
  exact Nat.find_min' (exists_blockLabeling_cut G k) ⟨c, hc, le_rfl⟩

theorem minCrossing_le {k : ℕ} {c : V → V} (hc : IsBlockLabeling c (max k 1)) :
    minCrossing G k ≤ (cutEdges G c).card := by
  classical
  unfold minCrossing
  exact Nat.find_min' (exists_blockLabeling_cut G k) ⟨c, hc, le_rfl⟩

/-- The minimum is also below the cut of any partition, whatever the type of its labels. -/
theorem minCrossing_le_of_labeling {ι : Type*} [DecidableEq ι] {k : ℕ} {c : V → ι}
    (hc : IsBlockLabeling c (max k 1)) : minCrossing G k ≤ (cutEdges G c).card := by
  classical
  -- relabel by a chosen representative of each block
  let c' : V → V := fun v => Classical.choose (⟨v, rfl⟩ : ∃ w, c w = c v)
  have hspec : ∀ v, c (c' v) = c v := fun v => Classical.choose_spec (⟨v, rfl⟩ : ∃ w, c w = c v)
  have hiff : ∀ v w, c' v = c' w ↔ c v = c w := by
    intro v w
    constructor
    · intro h; rw [← hspec v, ← hspec w, h]
    · intro h
      change Classical.choose (⟨v, rfl⟩ : ∃ u, c u = c v) =
        Classical.choose (⟨w, rfl⟩ : ∃ u, c u = c w)
      congr 1
      funext u; rw [h]
  have hc' : IsBlockLabeling c' (max k 1) := by
    intro j
    by_cases hj : ∃ v₀, c' v₀ = j
    · obtain ⟨v₀, rfl⟩ := hj
      have : (univ.filter fun v => c' v = c' v₀) = univ.filter fun v => c v = c v₀ := by
        ext v; simp [hiff]
      rw [this]; exact hc _
    · push Not at hj
      have : (univ.filter fun v => c' v = j) = ∅ := by
        ext v; simp [hj v]
      rw [this]; exact Nat.zero_le _
  have hcut : cutEdges G c' = cutEdges G c := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [cutEdges, Sym2.map_mk, Sym2.mk_isDiag_iff, hiff]
  rw [← hcut]
  exact minCrossing_le G hc'

/-- If `a_k(G) ≥ a`, every partition into sets of at most `max k 1` sites has at least `a n`
crossing edges. -/
theorem mul_card_le_cutEdges {ι : Type*} [DecidableEq ι] {k : ℕ} {a : ℝ} (ha : a ≤ aK G k)
    {c : V → ι} (hc : IsBlockLabeling c (max k 1)) :
    a * Fintype.card V ≤ (cutEdges G c).card := by
  have h := minCrossing_le_of_labeling G hc
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 hn
    unfold aK at ha
    rw [le_div_iff₀ hn'] at ha
    exact ha.trans (by exact_mod_cast h)

end Graph

/-- A finite simple graph, bundled so that families of graphs on varying vertex types can be
indexed by an arbitrary type. -/
structure FinGraph where
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  G : SimpleGraph V
  [instDecAdj : DecidableRel G.Adj]

attribute [instance] FinGraph.instFintype FinGraph.instDecEq FinGraph.instDecAdj

/-- A family of graphs has degree at most `D`. -/
def BoundedDegree {ι : Type*} (𝒢 : ι → FinGraph) (D : ℕ) : Prop :=
  ∀ i, MaxDegreeLE (𝒢 i).G D

/-- Hyperfiniteness, `lim_{k → ∞} sup_{G ∈ 𝒢} a_k(G) = 0`: for every `ε > 0` one budget `k`
gives `a_k(G) ≤ ε` on every graph of the family (equivalent to the limit since `a_k` is
antitone in `k`). -/
def Hyperfinite {ι : Type*} (𝒢 : ι → FinGraph) : Prop :=
  ∀ ε > 0, ∃ k, ∀ i, aK (𝒢 i).G k ≤ ε

end Irrev
