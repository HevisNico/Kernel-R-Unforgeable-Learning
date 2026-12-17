import IrrevPositivePanels
import IrrevPositiveCut

/-! # Theorem 3, eq. (8): the maximum-entropy hierarchy converges on hyperfinite families

`M = pathLaw P π T` is the stationary law of `X_0, …, X_T` and `M^rev` its reversal;
`S_{k,T} = maxEntBound k T P π` is the normalized minimum of `D(N ‖ M^rev)` over path laws `N`
matching all pattern expectations on at most `k` sites per frame, eq. (7).

Main results
* `sum_pathLaw_last`, `sum_pathLaw_first`, `sum_pathLaw_pairs`: one-time marginals of `M` are
  `π` and `E_M ∑_{t<T} g(X_t, X_{t+1}) = T E_J g`.
* `klDiv_pathLaw_pathLawRev`: `D(M ‖ M^rev) = T n σ`.
* `klDiv_ge_of_pairFeasible`: the stronger statement of Theorem 3. Every path law `N` that only
  matches the consecutive pair laws within the blocks of a partition satisfies
  `D(N ‖ M^rev) ≥ T n σ - 2 T b L + E`, where `E` bounds `log π(x) - log π(x')` from below
  (`E = -nL` in general, `E = 0` for uniform `π`).
* `maxEntBound_bounds`: eq. (8), `0 ≤ S_{k,T} ≤ σ` and `σ - S_{k,T} ≤ 2 b L / n + L / T`;
  `maxEntBound_bounds_uniform`: without `L / T` for uniform stationary laws.
* `maxEntBound_eq_zero_of_feasible_rev`: if `M^rev` is itself feasible then `S_{k,T} = 0` (the
  form used by the converse with the third system of Theorem 2).
* `hyperfinite_maxEnt_convergence`: on hyperfinite families, for every `ε > 0` there are `k, T₀`
  independent of `n` with `σ - S_{k,T} ≤ ε` for all admitted systems and all `T ≥ T₀`.
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Relative entropy -/

section KL

variable {α : Type*} [Fintype α]

theorem klDiv_eq_neg (p q : α → ℝ) (hq : ∀ a, 0 < q a) :
    klDiv p q = -∑ a, p a * Real.logb 2 (q a / p a) := by
  unfold klDiv
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · simp [h]
  · rw [Real.logb_div h (hq a).ne', Real.logb_div (hq a).ne' h]
    ring

/-- Relative entropy to a law with full support is nonnegative. -/
theorem klDiv_nonneg {p q : α → ℝ} (hp : IsLaw p) (hq : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1) :
    0 ≤ klDiv p q := by
  rw [klDiv_eq_neg p q hq]
  have := sum_mul_logb_div_le p q hp.nonneg hp.sum_eq_one hq
  rw [hq1, Real.logb_one] at this
  linarith

theorem klDiv_eq_add (p q r : α → ℝ) (hq : ∀ a, 0 < q a) (hr : ∀ a, 0 < r a) :
    klDiv p r = klDiv p q + ∑ a, p a * Real.logb 2 (q a / r a) := by
  unfold klDiv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · simp [h]
  · rw [Real.logb_div h (hr a).ne', Real.logb_div h (hq a).ne',
      Real.logb_div (hq a).ne' (hr a).ne']
    ring

end KL

/-! ## Markov path laws -/

section Markov

variable {P : Config V → Config V → ℝ} {π : Config V → ℝ}

theorem sum_path_succ {T : ℕ} (F : Path V (T + 1) → ℝ) :
    ∑ ω, F ω = ∑ ω : Path V T, ∑ y, F (Fin.snoc ω y) := by
  rw [← (Fin.snocEquiv fun _ => Config V).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem sum_path_zero (F : Config V → ℝ) : ∑ ω : Path V 0, F (ω 0) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Config V)) _ _ fun ω => by
    simp only [Equiv.funUnique_apply]
    rfl

omit [Fintype V] [DecidableEq V] in
theorem pathLaw_snoc {T : ℕ} (ω : Path V T) (y : Config V) :
    pathLaw P π (T + 1) (Fin.snoc ω y) = pathLaw P π T ω * P (ω (Fin.last T)) y := by
  unfold pathLaw
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc ω y : Path V (T + 1)) 0 = ω 0 := by
    have : (0 : Fin (T + 2)) = Fin.castSucc (0 : Fin (T + 1)) := Fin.castSucc_zero.symm
    rw [this, Fin.snoc_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, h0]
  ring

omit [Fintype V] [DecidableEq V] in
theorem pathLaw_nonneg (hπ : ∀ x, 0 ≤ π x) (hP : ∀ x y, 0 ≤ P x y) {T : ℕ} (ω : Path V T) :
    0 ≤ pathLaw P π T ω :=
  mul_nonneg (hπ _) (prod_nonneg fun _ _ => hP _ _)

omit [Fintype V] [DecidableEq V] in
theorem pathLaw_pos (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ} (ω : Path V T) :
    0 < pathLaw P π T ω :=
  mul_pos (hπ _) (prod_pos fun _ _ => hP _ _)

/-- The last frame of the stationary path is distributed as `π`. -/
theorem sum_pathLaw_last (hπ : IsStationary P π) :
    ∀ (T : ℕ) (φ : Config V → ℝ),
      ∑ ω : Path V T, pathLaw P π T ω * φ (ω (Fin.last T)) = ∑ x, π x * φ x
  | 0, φ => by
    unfold pathLaw
    simp only [Fin.prod_univ_zero, mul_one]
    rw [← sum_path_zero (fun x => π x * φ x)]
    exact sum_congr rfl fun ω _ => by rw [show Fin.last 0 = (0 : Fin 1) from rfl]
  | T + 1, φ => by
    rw [sum_path_succ]
    simp only [pathLaw_snoc, Fin.snoc_last]
    have h : ∀ ω : Path V T, ∑ y, pathLaw P π T ω * P (ω (Fin.last T)) y * φ y =
        pathLaw P π T ω * ∑ y, P (ω (Fin.last T)) y * φ y := by
      intro ω
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun ω _ => h ω, sum_pathLaw_last hπ T (fun x => ∑ y, P x y * φ y)]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hπ.invariant y, sum_mul]
    exact sum_congr rfl fun x _ => by ring

/-- Summing out the last frame. -/
theorem sum_pathLaw_init (hsum : ∀ x, ∑ y, P x y = 1) {T : ℕ} (F : Path V T → ℝ) :
    ∑ ω : Path V (T + 1), pathLaw P π (T + 1) ω * F (Fin.init ω) =
      ∑ ω, pathLaw P π T ω * F ω := by
  rw [sum_path_succ]
  refine sum_congr rfl fun ω _ => ?_
  simp only [pathLaw_snoc, Fin.init_snoc]
  rw [← sum_mul, ← mul_sum, hsum, mul_one]

/-- The first frame of the stationary path is distributed as `π`. -/
theorem sum_pathLaw_first (hsum : ∀ x, ∑ y, P x y = 1) :
    ∀ (T : ℕ) (ψ : Config V → ℝ), ∑ ω : Path V T, pathLaw P π T ω * ψ (ω 0) = ∑ x, π x * ψ x
  | 0, ψ => by
    unfold pathLaw
    simp only [Fin.prod_univ_zero, mul_one]
    exact sum_path_zero (fun x => π x * ψ x)
  | T + 1, ψ => by
    have h : ∀ ω : Path V (T + 1), ψ (ω 0) = (fun ω' : Path V T => ψ (ω' 0)) (Fin.init ω) := by
      intro ω
      simp only [Fin.init]
      rw [Fin.castSucc_zero]
    simp only [h]
    rw [sum_pathLaw_init hsum (fun ω' : Path V T => ψ (ω' 0)), sum_pathLaw_first hsum T]

theorem sum_pathLaw (hπ : IsStationary P π) (T : ℕ) : ∑ ω : Path V T, pathLaw P π T ω = 1 := by
  have := sum_pathLaw_last hπ T (fun _ => 1)
  simp only [mul_one] at this
  rw [this, hπ.isLaw.sum_eq_one]

/-- `E_M ∑_{t<T} g(X_t, X_{t+1}) = T E_J g`. -/
theorem sum_pathLaw_pairs (hπ : IsStationary P π) (hsum : ∀ x, ∑ y, P x y = 1)
    (g : Config V → Config V → ℝ) :
    ∀ T : ℕ, ∑ ω : Path V T, pathLaw P π T ω * ∑ t : Fin T, g (ω t.castSucc) (ω t.succ) =
      T * ∑ x, ∑ y, jointLaw P π x y * g x y
  | 0 => by simp
  | T + 1 => by
    rw [sum_path_succ]
    have hsplit : ∀ (ω : Path V T) (y : Config V),
        ∑ t : Fin (T + 1), g ((Fin.snoc ω y : Path V (T + 1)) t.castSucc)
          ((Fin.snoc ω y : Path V (T + 1)) t.succ) =
          ∑ t : Fin T, g (ω t.castSucc) (ω t.succ) + g (ω (Fin.last T)) y := by
      intro ω y
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
    simp only [pathLaw_snoc, hsplit, mul_add, sum_add_distrib]
    have e1 : ∀ ω : Path V T, ∑ y, pathLaw P π T ω * P (ω (Fin.last T)) y *
        ∑ t : Fin T, g (ω t.castSucc) (ω t.succ) =
          pathLaw P π T ω * ∑ t : Fin T, g (ω t.castSucc) (ω t.succ) := by
      intro ω
      rw [← sum_mul, ← mul_sum, hsum, mul_one]
    have e2 : ∀ ω : Path V T, ∑ y, pathLaw P π T ω * P (ω (Fin.last T)) y *
        g (ω (Fin.last T)) y =
          pathLaw P π T ω * ∑ y, P (ω (Fin.last T)) y * g (ω (Fin.last T)) y := by
      intro ω
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [sum_congr rfl fun ω _ => e1 ω, sum_congr rfl fun ω _ => e2 ω,
      sum_pathLaw_pairs hπ hsum g T, sum_pathLaw_last hπ T (fun x => ∑ y, P x y * g x y)]
    have e3 : ∑ x, π x * ∑ y, P x y * g x y = ∑ x, ∑ y, jointLaw P π x y * g x y := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by unfold jointLaw; ring
    rw [e3]
    push_cast
    ring

omit [Fintype V] [DecidableEq V] in
/-- The reversed path law: `M^rev(ω) = π(ω_T) ∏_{t<T} P(ω_t | ω_{t+1})`. -/
theorem pathLawRev_eq {T : ℕ} (ω : Path V T) :
    pathLawRev P π T ω = π (ω (Fin.last T)) * ∏ t : Fin T, P (ω t.succ) (ω t.castSucc) := by
  unfold pathLawRev pathLaw
  beta_reduce
  rw [Fin.rev_zero]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm (fun t => P (ω t.succ) (ω t.castSucc))]
  refine prod_congr rfl fun t _ => ?_
  simp [Fin.rev_castSucc, Fin.rev_succ]

omit [Fintype V] [DecidableEq V] in
theorem pathLawRev_pos (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ} (ω : Path V T) :
    0 < pathLawRev P π T ω :=
  pathLaw_pos hπ hP _

theorem sum_pathLawRev (hπ : IsStationary P π) (T : ℕ) :
    ∑ ω : Path V T, pathLawRev P π T ω = 1 := by
  have hinv : Function.Involutive (fun (ω : Path V T) t => ω (Fin.rev t)) := fun ω => by
    funext t; simp
  unfold pathLawRev
  exact (Equiv.sum_comp hinv.toPerm (pathLaw P π T)).trans (sum_pathLaw hπ T)

omit [Fintype V] [DecidableEq V] in
/-- `log₂ (M / M^rev)` is the endpoint term plus the sum of one-step log ratios. -/
theorem logb_pathLaw_div (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (ω : Path V T) :
    Real.logb 2 (pathLaw P π T ω / pathLawRev P π T ω) =
      Real.logb 2 (π (ω 0)) - Real.logb 2 (π (ω (Fin.last T))) +
        ∑ t : Fin T, (Real.logb 2 (P (ω t.castSucc) (ω t.succ)) -
          Real.logb 2 (P (ω t.succ) (ω t.castSucc))) := by
  rw [Real.logb_div (pathLaw_pos hπ hP ω).ne' (pathLawRev_pos hπ hP ω).ne', pathLawRev_eq]
  unfold pathLaw
  rw [Real.logb_mul (hπ _).ne' (prod_pos fun t _ => hP _ _).ne',
    Real.logb_mul (hπ _).ne' (prod_pos fun t _ => hP _ _).ne',
    Real.logb_prod _ _ fun t _ => (hP _ _).ne', Real.logb_prod _ _ fun t _ => (hP _ _).ne',
    sum_sub_distrib]
  ring

/-- `D(M ‖ M^rev) = T E_J log₂ (P(Y|X) / P(X|Y))`, i.e. `T n σ`: the divergence of a stationary
path from its reversal. -/
theorem klDiv_pathLaw_pathLawRev (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) :
    klDiv (pathLaw P π T) (pathLawRev P π T) =
      T * ∑ x, ∑ y, jointLaw P π x y * (Real.logb 2 (P x y) - Real.logb 2 (P y x)) := by
  have hπp := stationary_pos hπ hP
  unfold klDiv
  have h : ∀ ω : Path V T, pathLaw P π T ω *
      Real.logb 2 (pathLaw P π T ω / pathLawRev P π T ω) =
        pathLaw P π T ω * Real.logb 2 (π (ω 0)) -
          pathLaw P π T ω * Real.logb 2 (π (ω (Fin.last T))) +
          pathLaw P π T ω * ∑ t : Fin T, (Real.logb 2 (P (ω t.castSucc) (ω t.succ)) -
            Real.logb 2 (P (ω t.succ) (ω t.castSucc))) := by
    intro ω
    rw [logb_pathLaw_div hπp hP ω]
    ring
  rw [sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib,
    sum_pathLaw_first hsum T (fun x => Real.logb 2 (π x)),
    sum_pathLaw_last hπ T (fun x => Real.logb 2 (π x)),
    sum_pathLaw_pairs hπ hsum (fun x y => Real.logb 2 (P x y) - Real.logb 2 (P y x)) T]
  ring

theorem isLaw_pathLaw (hπ : IsStationary P π) (hP : ∀ x y, 0 ≤ P x y) (T : ℕ) :
    IsLaw (pathLaw P π T) :=
  ⟨pathLaw_nonneg hπ.isLaw.nonneg hP, sum_pathLaw hπ T⟩

end Markov

/-! ## Pair constraints within blocks -/

/-- The weaker constraint set of Theorem 3: path laws `N` matching, for every step `t < T` and
every block, the law of the consecutive pair `(X_t, X_{t+1})` restricted to the block. -/
def PairFeasible (c : V → V) (T : ℕ) (M N : Path V T → ℝ) : Prop :=
  IsLaw N ∧ ∀ (t : Fin T) (i : V),
    pairPanel N (fun ω => ω t.castSucc) (fun ω => ω t.succ) (block c i) =
      pairPanel M (fun ω => ω t.castSucc) (fun ω => ω t.succ) (block c i)

/-- Pattern constraints on at most `k` sites per frame contain the pair constraints within blocks
of at most `k` sites. -/
theorem pairFeasible_of_patternFeasible {c : V → V} {k T : ℕ} (hc : IsBlockLabeling c k)
    {M N : Path V T → ℝ} (h : PatternFeasible k T M N) : PairFeasible c T M N := by
  refine ⟨h.1, fun t i => ?_⟩
  funext x y
  set B := block c i
  let S : Fin (T + 1) → Finset V := fun s => if s = t.castSucc ∨ s = t.succ then B else ∅
  let z : Path V T := fun s => if s = t.castSucc then x else y
  have hne : t.succ ≠ t.castSucc := (Fin.castSucc_lt_succ).ne'
  have hS : ∀ s, (S s).card ≤ k := fun s => by
    simp only [S]
    split_ifs
    · exact hc i
    · simp
  have hev : ∀ ω : Path V T, (∀ s, Agree (S s) (ω s) (z s)) ↔
      Agree B (ω t.castSucc) x ∧ Agree B (ω t.succ) y := by
    intro ω
    constructor
    · intro h'
      have h1 := h' t.castSucc
      have h2 := h' t.succ
      simp only [S, z, true_or, or_true, ite_true, hne, ite_false] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩ s
      by_cases hs1 : s = t.castSucc
      · subst hs1; simpa [S, z] using h1
      · by_cases hs2 : s = t.succ
        · subst hs2; simpa [S, z, hne] using h2
        · simp only [S, hs1, hs2, or_self, ite_false]
          exact fun v hv => absurd hv (Finset.notMem_empty v)
  have key := h.2 S hS z
  unfold patternProb at key
  unfold pairPanel
  simp only [hev] at key
  exact key

theorem sum_eq_of_pairFeasible {c : V → V} {T : ℕ} {M N : Path V T → ℝ}
    (h : PairFeasible c T M N) (t : Fin T) (i : V) {g : Config V → Config V → ℝ}
    (hg : IsLocalPair (block c i) g) :
    ∑ ω, N ω * g (ω t.castSucc) (ω t.succ) = ∑ ω, M ω * g (ω t.castSucc) (ω t.succ) := by
  rw [← expectLocal_pairPanel N _ _ _ hg, h.2 t i, expectLocal_pairPanel M _ _ _ hg]

/-! ## The lower bound on `D(N ‖ M^rev)` -/

section Bound

variable {G : SimpleGraph V} {R : ℕ}

theorem outProb_congr_right {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R) (x : Config V)
    {C : Finset V} {y y' : Config V} (h : Agree C y y') : outProb S x C y = outProb S x C y' := by
  unfold outProb expect
  refine sum_congr rfl fun u _ => ?_
  have e : Agree C (S.out x u) y ↔ Agree C (S.out x u) y' :=
    ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  simp only [e]

/-- The block-`i` part of `f(x, y) = log A(x, y) - log A(y, x)`. -/
def fBlock (S : LocalDynamics G R) (c : V → V) (i : V) (x y : Config V) : ℝ :=
  Real.logb 2 (outProb S x (interior G R c i) y) - Real.logb 2 (outProb S y (interior G R c i) x)

theorem fBlock_local (S : LocalDynamics G R) (c : V → V) (i : V) :
    IsLocalPair (block c i) (fBlock S c i) := by
  intro x x' y y' hx hy
  have hI := interior_subset_block (G := G) (R := R) (c := c) i
  unfold fBlock
  rw [outProb_interior_congr S c i hx, outProb_congr_right S x' (hy.mono hI),
    outProb_interior_congr S c i hy, outProb_congr_right S y' (hx.mono hI)]

theorem sum_fBlock (S : LocalDynamics G R) (hP : ∀ x y, 0 < S.kernel x y) (c : V → V)
    (x y : Config V) :
    ∑ i, fBlock S c i x y = Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x) := by
  rw [logb_blockLik S hP, logb_blockLik S hP, ← sum_sub_distrib]
  rfl

/-- **Theorem 3, stronger form.** A path law `N` that only matches the consecutive pair laws
within the blocks satisfies `D(N ‖ M^rev) ≥ T E_J f - T b L + E`, where `E` is any lower bound
on `log₂ π(x) - log₂ π(x')`. -/
theorem klDiv_ge_of_pairFeasible (S : LocalDynamics G R) {π : Config V → ℝ}
    (hπ : IsStationary S.kernel π) (hP : ∀ x y, 0 < S.kernel x y) {η : ℝ}
    (hη : NoiseBound η S.kernel) (hη0 : 0 < η) (c : V → V) {T : ℕ} {N : Path V T → ℝ}
    (hN : PairFeasible c T (pathLaw S.kernel π T) N) {E : ℝ}
    (hE : ∀ x x', E ≤ Real.logb 2 (π x) - Real.logb 2 (π x')) :
    T * (∑ x, ∑ y, jointLaw S.kernel π x y *
        (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x))) -
      T * (numBoundary G R c * Real.logb 2 (1 / η)) + E ≤
        klDiv N (pathLawRev S.kernel π T) := by
  have hπp := stationary_pos hπ hP
  set M := pathLaw S.kernel π T
  set bL := (numBoundary G R c : ℝ) * Real.logb 2 (1 / η)
  set f : Config V → Config V → ℝ := fun x y =>
    Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x)
  -- the constraint transfers the expectation of `F = ∑_t f(X_t, X_{t+1})` from `M` to `N`
  have hF : ∑ ω, N ω * ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) =
      T * ∑ x, ∑ y, jointLaw S.kernel π x y * f x y := by
    have expand : ∀ Q : Path V T → ℝ, ∑ ω, Q ω * ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) =
        ∑ t : Fin T, ∑ i, ∑ ω, Q ω * fBlock S c i (ω t.castSucc) (ω t.succ) := by
      intro Q
      simp only [f, ← sum_fBlock S hP c, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
    rw [expand N, ← sum_pathLaw_pairs hπ S.sum_kernel f T, expand M]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    exact sum_eq_of_pairFeasible hN t i (fBlock_local S c i)
  -- pointwise lower bound on `log₂ (M / M^rev)`
  have hpt : ∀ ω : Path V T, E + ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) - T * bL ≤
      Real.logb 2 (M ω / pathLawRev S.kernel π T ω) := by
    intro ω
    rw [logb_pathLaw_div hπp hP ω]
    have hstep : ∀ t : Fin T, f (ω t.castSucc) (ω t.succ) - bL ≤
        Real.logb 2 (S.kernel (ω t.castSucc) (ω t.succ)) -
          Real.logb 2 (S.kernel (ω t.succ) (ω t.castSucc)) := by
      intro t
      obtain ⟨a1, -⟩ := logb_kernel_sub_logb_blockLik S c hη hη0 hP (ω t.castSucc) (ω t.succ)
      obtain ⟨-, b2⟩ := logb_kernel_sub_logb_blockLik S c hη hη0 hP (ω t.succ) (ω t.castSucc)
      simp only [f]
      linarith
    have hsumstep := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin T))) => hstep t
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsumstep
    have := hE (ω 0) (ω (Fin.last T))
    linarith
  -- assemble
  have hMpos : ∀ ω, 0 < M ω := pathLaw_pos hπp hP
  rw [klDiv_eq_add N M _ hMpos (pathLawRev_pos hπp hP)]
  have hKL := klDiv_nonneg hN.1 hMpos (sum_pathLaw hπ T)
  have hlow : ∑ ω, N ω * (E + ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) - T * bL) ≤
      ∑ ω, N ω * Real.logb 2 (M ω / pathLawRev S.kernel π T ω) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hN.1.nonneg ω)
  have hexp : ∑ ω, N ω * (E + ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) - T * bL) =
      E - T * bL + ∑ ω, N ω * ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) := by
    have : ∀ ω, N ω * (E + ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) - T * bL) =
        N ω * (E - T * bL) + N ω * ∑ t : Fin T, f (ω t.castSucc) (ω t.succ) := fun ω => by ring
    rw [sum_congr rfl fun ω _ => this ω, sum_add_distrib, ← sum_mul, hN.1.sum_eq_one, one_mul]
  rw [hexp, hF] at hlow
  simp only [f] at hlow
  linarith

end Bound

/-! ## Eq. (8) -/

section Theorem3

variable {G : SimpleGraph V} {R : ℕ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}

theorem isLaw_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsLaw p) (a : α) : p a ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact single_le_sum (fun b _ => hp.nonneg b) (mem_univ a)

theorem patternFeasible_self (hπ : IsStationary P π) (hP : ∀ x y, 0 ≤ P x y) (k T : ℕ) :
    PatternFeasible k T (pathLaw P π T) (pathLaw P π T) :=
  ⟨isLaw_pathLaw hπ hP T, fun _ _ _ => rfl⟩

/-- Infimum facts for (7): the feasible set is nonempty and the divergences are nonnegative. -/
theorem maxEnt_inf_facts (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (k T : ℕ) :
    Nonempty {N : Path V T → ℝ // PatternFeasible k T (pathLaw P π T) N} ∧
      BddBelow (Set.range fun N : {N : Path V T → ℝ // PatternFeasible k T (pathLaw P π T) N} =>
        klDiv N.1 (pathLawRev P π T)) ∧
      ∀ N : {N : Path V T → ℝ // PatternFeasible k T (pathLaw P π T) N},
        0 ≤ klDiv N.1 (pathLawRev P π T) := by
  have hπp := stationary_pos hπ hP
  have hnn : ∀ N : {N : Path V T → ℝ // PatternFeasible k T (pathLaw P π T) N},
      0 ≤ klDiv N.1 (pathLawRev P π T) := fun N =>
    klDiv_nonneg N.2.1 (pathLawRev_pos hπp hP) (sum_pathLawRev hπ T)
  exact ⟨⟨⟨_, patternFeasible_self hπ (fun x y => (hP x y).le) k T⟩⟩,
    ⟨0, by rintro _ ⟨N, rfl⟩; exact hnn N⟩, hnn⟩

/-- **Theorem 3, eq. (8).** For an admissible system, a partition into blocks of at most `k`
sites with `b` boundary sites, and `T ≥ 1`: `0 ≤ S_{k,T} ≤ σ` and
`σ - S_{k,T} ≤ 2 b L / n + E'`, where `E'` is `L / T` in general (`hE` with `E = -n L`) and
can be taken `0` for uniform `π`; see `maxEntBound_bounds` and `maxEntBound_bounds_uniform`. -/
theorem maxEntBound_bounds_aux [Nonempty V] (hadm : Admissible G R η P π) (hη0 : 0 < η)
    {c : V → V} {k : ℕ} (hc : IsBlockLabeling c k) {T : ℕ} (hT : 1 ≤ T) {E : ℝ}
    (hE : ∀ x x', E ≤ Real.logb 2 (π x) - Real.logb 2 (π x')) :
    0 ≤ maxEntBound k T P π ∧ maxEntBound k T P π ≤ timeAsymmetry P π ∧
      timeAsymmetry P π - maxEntBound k T P π ≤
        2 * (numBoundary G R c * Real.logb 2 (1 / η)) / Fintype.card V -
          E / (Fintype.card V * T) := by
  obtain ⟨S, rfl⟩ := hadm.isLocal
  have hπ := hadm.stationary
  have hP := hadm.pos
  obtain ⟨hne, hbdd, hnn⟩ := maxEnt_inf_facts hπ hP k T
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hnT : (0 : ℝ) < Fintype.card V * T := mul_pos hn hTr
  set I := ⨅ N : {N : Path V T → ℝ // PatternFeasible k T (pathLaw S.kernel π T) N},
    klDiv N.1 (pathLawRev S.kernel π T) with hI
  have hS : maxEntBound k T S.kernel π = I / (Fintype.card V * T) := rfl
  set X := ∑ x, ∑ y, jointLaw S.kernel π x y *
    (Real.logb 2 (S.kernel x y) - Real.logb 2 (S.kernel y x))
  have hσ : timeAsymmetry S.kernel π = X / Fintype.card V :=
    timeAsymmetry_eq hπ hP S.sum_kernel
  have hXY : X - numBoundary G R c * Real.logb 2 (1 / η) ≤
      ∑ x, ∑ y, jointLaw S.kernel π x y *
        (Real.logb 2 (blockLik S c x y) - Real.logb 2 (blockLik S c y x)) := by
    have h6 := abs_timeAsymmetry_sub_le S hπ hP hadm.noise hη0 c
    rw [hσ, ← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn] at h6
    have := (abs_le.1 h6).2
    linarith
  have hlow : T * X - 2 * T * (numBoundary G R c * Real.logb 2 (1 / η)) + E ≤ I := by
    refine le_ciInf fun N => ?_
    have := klDiv_ge_of_pairFeasible S hπ hP hadm.noise hη0 c
      (pairFeasible_of_patternFeasible hc N.2) hE
    have := mul_le_mul_of_nonneg_left hXY hTr.le
    linarith
  refine ⟨div_nonneg (le_ciInf hnn) hnT.le, ?_, ?_⟩
  · rw [hS, hσ, div_le_div_iff₀ hnT hn]
    have h1 : I ≤ T * X := by
      have := ciInf_le hbdd ⟨_, patternFeasible_self hπ (fun x y => (hP x y).le) k T⟩
      rw [klDiv_pathLaw_pathLawRev hπ hP S.sum_kernel] at this
      exact this
    have := mul_le_mul_of_nonneg_right h1 hn.le
    linarith
  · rw [hS, hσ]
    have e1 : X / Fintype.card V = T * X / (Fintype.card V * T) := by
      field_simp
    have e2 : 2 * (numBoundary G R c * Real.logb 2 (1 / η)) / Fintype.card V =
        2 * T * (numBoundary G R c * Real.logb 2 (1 / η)) / (Fintype.card V * T) := by
      field_simp
    rw [e1, e2, ← sub_div, ← sub_div, div_le_div_iff_of_pos_right hnT]
    linarith

/-- **Theorem 3, eq. (8).** `0 ≤ S_{k,T} ≤ σ` and `σ - S_{k,T} ≤ 2 b L / n + L / T`. -/
theorem maxEntBound_bounds [Nonempty V] (hadm : Admissible G R η P π) (hη0 : 0 < η)
    {c : V → V} {k : ℕ} (hc : IsBlockLabeling c k) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ maxEntBound k T P π ∧ maxEntBound k T P π ≤ timeAsymmetry P π ∧
      timeAsymmetry P π - maxEntBound k T P π ≤
        2 * numBoundary G R c * Real.logb 2 (1 / η) / Fintype.card V +
          Real.logb 2 (1 / η) / T := by
  obtain ⟨S, rfl⟩ := hadm.isLocal
  have hπ := hadm.stationary
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hE : ∀ x x', -(Fintype.card V * Real.logb 2 (1 / η)) ≤
      Real.logb 2 (π x) - Real.logb 2 (π x') := by
    intro x x'
    have hπp := stationary_pos hπ hadm.pos
    have h1 : Real.logb 2 (η ^ Fintype.card V) ≤ Real.logb 2 (π x) :=
      Real.logb_le_logb_of_le (by norm_num) (pow_pos hη0 _)
        (pow_card_le_stationary hadm.noise hη0.le S.sum_kernel hπ x)
    have h2 : Real.logb 2 (π x') ≤ 0 :=
      Real.logb_nonpos (by norm_num) (hπp x').le (isLaw_le_one hπ.isLaw x')
    rw [Real.logb_pow, one_div, Real.logb_inv] at *
    linarith
  obtain ⟨h1, h2, h3⟩ := maxEntBound_bounds_aux hadm hη0 hc hT hE
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  field_simp
  ring

/-- **Theorem 3, eq. (8), uniform stationary law:** `σ - S_{k,T} ≤ 2 b L / n`. -/
theorem maxEntBound_bounds_uniform [Nonempty V] (hadm : AdmissibleUniform G R η P π)
    (hη0 : 0 < η) {c : V → V} {k : ℕ} (hc : IsBlockLabeling c k) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ maxEntBound k T P π ∧ maxEntBound k T P π ≤ timeAsymmetry P π ∧
      timeAsymmetry P π - maxEntBound k T P π ≤
        2 * numBoundary G R c * Real.logb 2 (1 / η) / Fintype.card V := by
  have hE : ∀ x x', (0 : ℝ) ≤ Real.logb 2 (π x) - Real.logb 2 (π x') := by
    intro x x'
    rw [hadm.uniform]
    simp [uniformLaw]
  obtain ⟨h1, h2, h3⟩ := maxEntBound_bounds_aux hadm.toAdmissible hη0 hc hT hE
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  simp only [zero_div, sub_zero]
  ring

theorem klDiv_self {α : Type*} [Fintype α] (p : α → ℝ) : klDiv p p = 0 := by
  unfold klDiv
  refine sum_eq_zero fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · simp [h]
  · rw [div_self h, Real.logb_one, mul_zero]

/-- The converse use of (7) in Theorem 3: if the reversed path law itself matches all pattern
expectations, the hierarchy gives `S_{k,T} = 0`. -/
theorem maxEntBound_eq_zero_of_feasible_rev (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    {k T : ℕ} (h : PatternFeasible k T (pathLaw P π T) (pathLawRev P π T)) :
    maxEntBound k T P π = 0 := by
  obtain ⟨hne, hbdd, hnn⟩ := maxEnt_inf_facts hπ hP k T
  have hle := ciInf_le hbdd ⟨_, h⟩
  rw [klDiv_self] at hle
  have hge := le_ciInf hnn
  unfold maxEntBound
  rw [le_antisymm hle hge, zero_div]

/-- With no sites both sides of (8) vanish. -/
theorem timeAsymmetry_sub_maxEntBound_of_isEmpty [IsEmpty V] (k T : ℕ) :
    timeAsymmetry P π - maxEntBound k T P π = 0 := by
  simp [timeAsymmetry, maxEntBound, Fintype.card_eq_zero]

/-- **Convergence of the hierarchy on hyperfinite families.** For every range `R`, noise bound
`η > 0` and tolerance `ε > 0` there are `k` and `T₀`, independent of the graph (hence of `n`),
with `σ - S_{k,T} ≤ ε` for every admitted system on every graph of the family and every
`T ≥ T₀`. -/
theorem hyperfinite_maxEnt_convergence {ι : Type*} (𝒢 : ι → FinGraph) {D : ℕ}
    (hD : BoundedDegree 𝒢 D) (hyp : Hyperfinite 𝒢) (R : ℕ) {η : ℝ} (hη0 : 0 < η) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k T₀, ∀ i, ∀ P π, Admissible (𝒢 i).G R η P π → ∀ T, T₀ ≤ T →
      timeAsymmetry P π - maxEntBound k T P π ≤ ε := by
  set L := Real.logb 2 (1 / η)
  set L' := max L 0
  have hL' : 0 ≤ L' := le_max_right _ _
  set Q : ℝ := 2 * (D + 1) ^ R
  have hQ : 0 < Q := by positivity
  set M : ℝ := 4 * Q * (L' + 1)
  have hM : 0 < M := by positivity
  obtain ⟨k, hk⟩ := hyp (ε / M) (div_pos hε hM)
  obtain ⟨T₁, hT₁⟩ := exists_nat_ge (2 * L' / ε)
  refine ⟨max k 1, T₁ + 1, fun i P π hadm T hT => ?_⟩
  by_cases hV : Nonempty (𝒢 i).V
  · obtain ⟨c, hc, hb⟩ := exists_labeling_boundary_le (hD i) R k
    have hT1 : 1 ≤ T := le_trans (Nat.le_add_left 1 T₁) hT
    obtain ⟨-, -, h3⟩ := maxEntBound_bounds hadm hη0 hc hT1
    set β := (numBoundary (𝒢 i).G R c : ℝ) / Fintype.card (𝒢 i).V
    have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hA : Q * aK (𝒢 i).G k * (4 * (L' + 1)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (hk i) hM.le
      rw [mul_div_cancel₀ _ hM.ne'] at this
      calc Q * aK (𝒢 i).G k * (4 * (L' + 1)) = M * aK (𝒢 i).G k := by ring
        _ ≤ ε := this
    have hβ : β * (4 * (L' + 1)) ≤ ε :=
      (mul_le_mul_of_nonneg_right hb (by positivity)).trans hA
    have hβL : β * L ≤ β * L' := mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT1
    have hTge : (T₁ : ℝ) + 1 ≤ T := by exact_mod_cast hT
    have hLT : L / T ≤ ε / 2 := by
      rw [div_le_iff₀ hTr]
      have h1 : 2 * L' ≤ ε * T₁ := by
        rw [div_le_iff₀ hε] at hT₁; linarith
      have h2 : L ≤ L' := le_max_left _ _
      nlinarith
    have e : 2 * (numBoundary (𝒢 i).G R c : ℝ) * L / Fintype.card (𝒢 i).V = 2 * (β * L) := by
      simp only [β]; ring
    rw [e] at h3
    nlinarith
  · have : IsEmpty (𝒢 i).V := not_nonempty_iff.1 hV
    rw [timeAsymmetry_sub_maxEntBound_of_isEmpty]
    exact hε.le

end Theorem3

end Irrev.Positive
