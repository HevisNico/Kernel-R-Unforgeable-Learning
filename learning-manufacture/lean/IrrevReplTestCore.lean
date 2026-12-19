import IrrevPositiveMaxEnt
import IrrevCapUpperConst

/-!
# One test for every pattern of interruptions: the finite core of Theorem 4

Note "What does the graph decide? A replacement theorem for hidden communication on graphs",
section "Statistical decisions", Theorem 4 and its proof (page 10).

Fix a positive kernel `P` on configurations with stationary law `π` (then `π > 0`), the reversal
`P* x y = π y P y x / π x` and the reset `Π x y = π y`. A pattern `w : Fin T → Step` uses at the
transition `t` the kernel `P` (`fwd`, the note's `+`), `P*` (`rev`, `-`) or `Π` (`reset`, `0`);
its path law is `Q_w = π(x_0) ∏_t K_{w_t}(x_t, x_{t+1})` and the forward law is
`F = pathLaw P π T`.

The scores are `s x y = log₂(π x P x y / (π y P y x))` and `i x y = log₂(P x y / π y)`, with
totals `Σ = E_J s` and `I = E_J i` under `J = jointLaw P π`. With `n` sites these are `n σ` and
`n M` (`timeAsymmetry_eq`, `memoryRate_eq`). The total exponent of a pattern is
`d_w = a_w Σ + b_w I`, where `a_w` and `b_w` count the reversed and the reset transitions; it is
`n T` times the normalized exponent of the note (`patternExp_div`).

Main results
* `sum_patternLaw`: every `Q_w` is a law on paths.
* `logb_pathLaw_div_patternLaw`: `log₂(F/Q_w)` is the sum of `s` over reversed transitions and of
  `i` over reset transitions.
* `klDiv_pathLaw_patternLaw`: `E_F log₂(F/Q_w) = D(F ‖ Q_w) = d_w` (every transition of a
  stationary path has law `J`, `sum_pathLaw_step`).
* `abs_logRatio_sub_le`: `|log₂(F/Q_w) - d_w| ≤ Dev = ∑_t (|s_t - Σ| + |i_t - I|)` for every
  pattern `w`, and `sum_pathLaw_pathDev`: `E_F Dev = T E_J(|s - Σ| + |i - I|)`.
* `mass_reject_le`, `mass_reject_le_div`: for `A = {Dev ≤ η T}`, Markov's inequality
  `F(Aᶜ) ≤ E_J(|s - Σ| + |i - I|) / η`.
* `patternMass_bounds`: simultaneously for all patterns,
  `2^{-(d_w + η T)} F(A) ≤ Q_w(A) ≤ 2^{-(d_w - η T)}`.
* `patternTest_lower`: the converse, every test `φ` with values in `[0, 1]`, `E_F φ ≥ κ` and
  `F(Aᶜ) ≤ κ / 2` has `E_{Q_w} φ ≥ (κ / 2) 2^{-(d_w + η T)}` for every `w`.
* `mixMass_bounds`, `mixTest_lower`: the same for mixtures `∑_w ν_w Q_w`, eq. (12), with
  `∑_w ν_w 2^{-(d_w ± η T)}`.
-/

noncomputable section

namespace Irrev.Repl.Test

open Finset Irrev Irrev.Positive

/-- The type of one transition in a pattern: forward (`+`), reversed (`-`) or reset (`0`). -/
inductive Step
  | fwd
  | rev
  | reset
  deriving DecidableEq

instance : Fintype Step := ⟨{.fwd, .rev, .reset}, by intro s; cases s <;> simp⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

section Defs

variable (P : Config V → Config V → ℝ) (π : Config V → ℝ)

/-- The reversed kernel `P*(x, y) = π(y) P(y, x) / π(x)`. -/
def revKernel (x y : Config V) : ℝ := π y * P y x / π x

/-- The kernel used by one transition type: `P`, `P*` or the reset `Π(x, y) = π(y)`. -/
def stepKernel : Step → Config V → Config V → ℝ
  | .fwd => P
  | .rev => revKernel P π
  | .reset => fun _ y => π y

/-- The competing path law `Q_w(x_0, …, x_T) = π(x_0) ∏_t K_{w_t}(x_t, x_{t+1})`. -/
def patternLaw {T : ℕ} (w : Fin T → Step) (ω : Path V T) : ℝ :=
  π (ω 0) * ∏ t : Fin T, stepKernel P π (w t) (ω t.castSucc) (ω t.succ)

/-- The arrow score `s(x, y) = log₂(π(x) P(x, y) / (π(y) P(y, x)))`. -/
def arrowScore (x y : Config V) : ℝ := Real.logb 2 (π x * P x y / (π y * P y x))

/-- The information density `i(x, y) = log₂(P(x, y) / π(y))`. -/
def infoScore (x y : Config V) : ℝ := Real.logb 2 (P x y / π y)

/-- `Σ = E_J s = D(J ‖ J^rev)`, the total time asymmetry (`n σ` in the note). -/
def arrowTotal : ℝ := ∑ x, ∑ y, jointLaw P π x y * arrowScore P π x y

/-- `I = E_J i = I(X; Y)`, the total one-step information (`n M` in the note). -/
def infoTotal : ℝ := ∑ x, ∑ y, jointLaw P π x y * infoScore P π x y

/-- The log-likelihood contribution of one transition of each type. -/
def stepScore : Step → Config V → Config V → ℝ
  | .fwd => fun _ _ => 0
  | .rev => arrowScore P π
  | .reset => infoScore P π

/-- The mean contribution of one transition of each type. -/
def stepMean : Step → ℝ
  | .fwd => 0
  | .rev => arrowTotal P π
  | .reset => infoTotal P π

/-- The deviation of both scores on one transition, `|s - Σ| + |i - I|`. -/
def scoreDev (x y : Config V) : ℝ :=
  |arrowScore P π x y - arrowTotal P π| + |infoScore P π x y - infoTotal P π|

/-- The pathwise deviation `Dev(ω) = ∑_t (|s_t - Σ| + |i_t - I|)`. -/
def pathDev {T : ℕ} (ω : Path V T) : ℝ := ∑ t : Fin T, scoreDev P π (ω t.castSucc) (ω t.succ)

/-- The mean deviation `E_J(|s - Σ| + |i - I|)` of one stationary transition. -/
def meanDev : ℝ := ∑ x, ∑ y, jointLaw P π x y * scoreDev P π x y

/-- The common acceptance event `A = {Dev ≤ η T}`. -/
def accept (T : ℕ) (η : ℝ) : Finset (Path V T) := {ω | pathDev P π ω ≤ η * T}

/-- The mixture `∑_w ν_w Q_w` of the competing laws. -/
def mixLaw {T : ℕ} (ν : (Fin T → Step) → ℝ) (ω : Path V T) : ℝ :=
  ∑ w, ν w * patternLaw P π w ω

end Defs

/-- The number `a_w T` of reversed transitions. -/
def numRev {T : ℕ} (w : Fin T → Step) : ℕ := #{t | w t = Step.rev}

/-- The number `b_w T` of reset transitions. -/
def numReset {T : ℕ} (w : Fin T → Step) : ℕ := #{t | w t = Step.reset}

/-- The total exponent `d_w = a_w Σ + b_w I` of a pattern (`n T d_w` in the note). -/
def patternExp (P : Config V → Config V → ℝ) (π : Config V → ℝ) {T : ℕ} (w : Fin T → Step) :
    ℝ :=
  numRev w * arrowTotal P π + numReset w * infoTotal P π

variable {P : Config V → Config V → ℝ} {π : Config V → ℝ}

/-! ## The competing laws -/

section Laws

omit [Fintype V] [DecidableEq V] in
theorem stepKernel_pos (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) :
    ∀ (s : Step) (x y : Config V), 0 < stepKernel P π s x y
  | .fwd, x, y => hP x y
  | .rev, x, y => div_pos (mul_pos (hπ y) (hP y x)) (hπ x)
  | .reset, _, y => hπ y

theorem sum_stepKernel (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) : ∀ (s : Step) (x : Config V), ∑ y, stepKernel P π s x y = 1
  | .fwd, x => hsum x
  | .rev, x => by
    change ∑ y, π y * P y x / π x = 1
    rw [← sum_div, hπ.invariant x, div_self (stationary_pos hπ hP x).ne']
  | .reset, _ => hπ.isLaw.sum_eq_one

omit [Fintype V] [DecidableEq V] in
theorem patternLaw_pos (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) (ω : Path V T) : 0 < patternLaw P π w ω :=
  mul_pos (hπ _) (prod_pos fun _ _ => stepKernel_pos hπ hP _ _ _)

omit [Fintype V] [DecidableEq V] in
theorem patternLaw_snoc {T : ℕ} (w : Fin (T + 1) → Step) (ω : Path V T) (y : Config V) :
    patternLaw P π w (Fin.snoc ω y) =
      patternLaw P π (fun t => w t.castSucc) ω *
        stepKernel P π (w (Fin.last T)) (ω (Fin.last T)) y := by
  unfold patternLaw
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc ω y : Path V (T + 1)) 0 = ω 0 := by
    have : (0 : Fin (T + 2)) = Fin.castSucc (0 : Fin (T + 1)) := Fin.castSucc_zero.symm
    rw [this, Fin.snoc_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, h0]
  ring

/-- Every competing law `Q_w` is a probability law on paths. -/
theorem sum_patternLaw (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) :
    ∀ (T : ℕ) (w : Fin T → Step), ∑ ω : Path V T, patternLaw P π w ω = 1
  | 0, w => by
    unfold patternLaw
    simp only [Fin.prod_univ_zero, mul_one]
    rw [sum_path_zero π, hπ.isLaw.sum_eq_one]
  | T + 1, w => by
    rw [sum_path_succ]
    simp only [patternLaw_snoc]
    simp only [← mul_sum, sum_stepKernel hπ hP hsum, mul_one]
    exact sum_patternLaw hπ hP hsum T _

theorem patternLaw_nonneg (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) (ω : Path V T) : 0 ≤ patternLaw P π w ω :=
  (patternLaw_pos (stationary_pos hπ hP) hP w ω).le

omit [Fintype V] [DecidableEq V] in
/-- The all-forward pattern gives back the forward law. -/
theorem patternLaw_fwd {T : ℕ} (ω : Path V T) :
    patternLaw P π (fun _ => Step.fwd) ω = pathLaw P π T ω := rfl

end Laws

/-! ## Pointwise likelihood ratios -/

section Pointwise

omit [Fintype V] [DecidableEq V] in
theorem logb_div_stepKernel (hP : ∀ x y, 0 < P x y) :
    ∀ (s : Step) (x y : Config V),
      Real.logb 2 (P x y / stepKernel P π s x y) = stepScore P π s x y
  | .fwd, x, y => by
    change Real.logb 2 (P x y / P x y) = 0
    rw [div_self (hP x y).ne', Real.logb_one]
  | .rev, x, y => by
    change Real.logb 2 (P x y / (π y * P y x / π x)) = arrowScore P π x y
    unfold arrowScore
    rw [div_div_eq_mul_div, mul_comm (P x y)]
  | .reset, _, _ => rfl

omit [Fintype V] [DecidableEq V] in
/-- `log₂(F / Q_w)` is the sum of the arrow scores on reversed transitions and of the information
densities on reset transitions. -/
theorem logb_pathLaw_div_patternLaw (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) (ω : Path V T) :
    Real.logb 2 (pathLaw P π T ω / patternLaw P π w ω) =
      ∑ t : Fin T, stepScore P π (w t) (ω t.castSucc) (ω t.succ) := by
  unfold pathLaw patternLaw
  rw [mul_div_mul_left _ _ (hπ _).ne', ← prod_div_distrib,
    Real.logb_prod _ _ fun t _ => (div_pos (hP _ _) (stepKernel_pos hπ hP _ _ _)).ne']
  exact sum_congr rfl fun t _ => logb_div_stepKernel hP _ _ _

omit [Fintype V] [DecidableEq V] in
/-- The same identity written with the reversed and reset transitions separately. -/
theorem logb_pathLaw_div_patternLaw' (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) (ω : Path V T) :
    Real.logb 2 (pathLaw P π T ω / patternLaw P π w ω) =
      ∑ t with w t = Step.rev, arrowScore P π (ω t.castSucc) (ω t.succ) +
        ∑ t with w t = Step.reset, infoScore P π (ω t.castSucc) (ω t.succ) := by
  rw [logb_pathLaw_div_patternLaw hπ hP, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  cases w t <;> simp [stepScore]

theorem patternExp_eq_sum {T : ℕ} (w : Fin T → Step) :
    patternExp P π w = ∑ t, stepMean P π (w t) := by
  have h : ∀ s : Step, stepMean P π s = (if s = Step.rev then 1 else 0) * arrowTotal P π +
      (if s = Step.reset then 1 else 0) * infoTotal P π := by
    intro s
    cases s <;> simp [stepMean]
  rw [sum_congr rfl fun t _ => h (w t), sum_add_distrib, ← sum_mul, ← sum_mul, sum_boole,
    sum_boole]
  rfl

theorem scoreDev_nonneg (x y : Config V) : 0 ≤ scoreDev P π x y :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem pathDev_nonneg {T : ℕ} (ω : Path V T) : 0 ≤ pathDev P π ω :=
  sum_nonneg fun _ _ => scoreDev_nonneg _ _

theorem abs_stepScore_sub_le :
    ∀ (s : Step) (x y : Config V), |stepScore P π s x y - stepMean P π s| ≤ scoreDev P π x y
  | .fwd, x, y => by simpa [stepScore, stepMean] using scoreDev_nonneg x y
  | .rev, _, _ => le_add_of_nonneg_right (abs_nonneg _)
  | .reset, _, _ => le_add_of_nonneg_left (abs_nonneg _)

/-- **The pathwise bound**: `sup_w |log₂(F / Q_w) - d_w| ≤ Dev`. -/
theorem abs_logRatio_sub_le (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) (ω : Path V T) :
    |Real.logb 2 (pathLaw P π T ω / patternLaw P π w ω) - patternExp P π w| ≤
      pathDev P π ω := by
  rw [logb_pathLaw_div_patternLaw hπ hP, patternExp_eq_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => abs_stepScore_sub_le _ _ _)

/-- `E_F Dev = T E_J(|s - Σ| + |i - I|)`, by stationarity, whatever the temporal correlations. -/
theorem sum_pathLaw_pathDev (hπ : IsStationary P π) (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) :
    ∑ ω : Path V T, pathLaw P π T ω * pathDev P π ω = T * meanDev P π :=
  sum_pathLaw_pairs hπ hsum (scoreDev P π) T

/-- Every transition of the stationary path has law `J`:
`E_F g(X_t, X_{t+1}) = E_J g` for each `t < T`. -/
theorem sum_pathLaw_step (hπ : IsStationary P π) (hsum : ∀ x, ∑ y, P x y = 1)
    (g : Config V → Config V → ℝ) :
    ∀ (T : ℕ) (t : Fin T), ∑ ω : Path V T, pathLaw P π T ω * g (ω t.castSucc) (ω t.succ) =
      ∑ x, ∑ y, jointLaw P π x y * g x y
  | 0, t => t.elim0
  | T + 1, t => by
    rw [sum_path_succ]
    simp only [pathLaw_snoc]
    cases t using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      have h : ∀ ω : Path V T, ∑ y, pathLaw P π T ω * P (ω (Fin.last T)) y *
          g (ω (Fin.last T)) y =
            pathLaw P π T ω * ∑ y, P (ω (Fin.last T)) y * g (ω (Fin.last T)) y := by
        intro ω
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      rw [sum_congr rfl fun ω _ => h ω, sum_pathLaw_last hπ T (fun x => ∑ y, P x y * g x y)]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by unfold jointLaw; ring
    | cast t =>
      simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
      have h : ∀ ω : Path V T, ∑ y, pathLaw P π T ω * P (ω (Fin.last T)) y *
          g (ω t.castSucc) (ω t.succ) = pathLaw P π T ω * g (ω t.castSucc) (ω t.succ) := by
        intro ω
        rw [← sum_mul, ← mul_sum, hsum, mul_one]
      rw [sum_congr rfl fun ω _ => h ω]
      exact sum_pathLaw_step hπ hsum g T t

theorem sum_jointLaw_stepScore : ∀ s : Step,
    ∑ x, ∑ y, jointLaw P π x y * stepScore P π s x y = stepMean P π s
  | .fwd => by simp [stepScore, stepMean]
  | .rev => rfl
  | .reset => rfl

/-- `E_F log₂(F / Q_w) = d_w`: the total exponent of a pattern is the relative entropy of the
forward law to the competitor (the note's `E_F L_w = n T d_w`). -/
theorem klDiv_pathLaw_patternLaw (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) {T : ℕ} (w : Fin T → Step) :
    klDiv (pathLaw P π T) (patternLaw P π w) = patternExp P π w := by
  unfold klDiv
  simp only [logb_pathLaw_div_patternLaw (stationary_pos hπ hP) hP, mul_sum]
  rw [sum_comm, patternExp_eq_sum]
  exact sum_congr rfl fun t _ => (sum_pathLaw_step hπ hsum _ T t).trans
    (sum_jointLaw_stepScore (w t))

theorem meanDev_nonneg (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) : 0 ≤ meanDev P π :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hπ.isLaw.nonneg x) (hP x y).le) (scoreDev_nonneg x y)

/-- On `A`, every likelihood ratio is pinned: `2^{-(d_w + η T)} F ≤ Q_w ≤ 2^{-(d_w - η T)} F`. -/
theorem patternLaw_bounds (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y) {T : ℕ} {η : ℝ}
    (w : Fin T → Step) {ω : Path V T} (hω : ω ∈ accept P π T η) :
    (2 : ℝ) ^ (-(patternExp P π w + η * T)) * pathLaw P π T ω ≤ patternLaw P π w ω ∧
      patternLaw P π w ω ≤ (2 : ℝ) ^ (-(patternExp P π w - η * T)) * pathLaw P π T ω := by
  have hF := pathLaw_pos hπ hP ω
  have hQ := patternLaw_pos hπ hP w ω
  have hdev : pathDev P π ω ≤ η * T := (mem_filter.1 hω).2
  have habs := (abs_logRatio_sub_le hπ hP w ω).trans hdev
  rw [abs_le] at habs
  set L := Real.logb 2 (pathLaw P π T ω / patternLaw P π w ω)
  have hQeq : patternLaw P π w ω = (2 : ℝ) ^ (-L) * pathLaw P π T ω := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (div_pos hF hQ)]
    field_simp
  rw [hQeq]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hF.le
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hF.le

end Pointwise

/-! ## Markov's inequality and the simultaneous bounds -/

section Bounds

/-- Markov's inequality on a finite type, including the threshold `c = 0`. -/
theorem sum_filter_not_le_le {α : Type*} [Fintype α] (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hg : ∀ a, 0 ≤ g a) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : ∑ a, f a * g a ≤ r * c) :
    ∑ a with ¬ g a ≤ c, f a ≤ r := by
  have hfg : ∀ a, 0 ≤ f a * g a := fun a => mul_nonneg (hf a) (hg a)
  rcases hc.eq_or_lt with rfl | hc
  · have hz : ∑ a, f a * g a = 0 :=
      le_antisymm (by simpa using h) (sum_nonneg fun a _ => hfg a)
    have h0 := (sum_eq_zero_iff_of_nonneg fun a _ => hfg a).1 hz
    rw [sum_eq_zero fun a ha => ?_]
    · exact hr
    · have hga : 0 < g a := lt_of_not_ge (mem_filter.1 ha).2
      exact (mul_eq_zero.1 (h0 a (mem_univ a))).resolve_right hga.ne'
  · have key : c * ∑ a with ¬ g a ≤ c, f a ≤ c * r := by
      calc c * ∑ a with ¬ g a ≤ c, f a = ∑ a with ¬ g a ≤ c, c * f a := mul_sum _ _ _
        _ ≤ ∑ a with ¬ g a ≤ c, f a * g a := sum_le_sum fun a ha => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (lt_of_not_ge (mem_filter.1 ha).2).le (hf a)
        _ ≤ ∑ a, f a * g a :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hfg a
        _ ≤ c * r := by rw [mul_comm]; exact h
    exact le_of_mul_le_mul_left key hc

theorem compl_accept (T : ℕ) (η : ℝ) :
    (accept P π T η)ᶜ = ({ω | ¬ pathDev P π ω ≤ η * T} : Finset (Path V T)) := by
  unfold accept
  rw [compl_filter]

/-- **Markov**: `F(Aᶜ) ≤ r` whenever `E_J(|s - Σ| + |i - I|) ≤ r η` (any `η ≥ 0`). -/
theorem mass_reject_le (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (h : meanDev P π ≤ r * η) : ∑ ω ∈ (accept P π T η)ᶜ, pathLaw P π T ω ≤ r := by
  rw [compl_accept]
  refine sum_filter_not_le_le _ _ (pathLaw_nonneg hπ.isLaw.nonneg fun x y => (hP x y).le)
    pathDev_nonneg (mul_nonneg hη (Nat.cast_nonneg T)) hr ?_
  rw [sum_pathLaw_pathDev hπ hsum T]
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

/-- **Markov**: `F(Aᶜ) ≤ E_J(|s - Σ| + |i - I|) / η`. -/
theorem mass_reject_le_div (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {η : ℝ} (hη : 0 < η) :
    ∑ ω ∈ (accept P π T η)ᶜ, pathLaw P π T ω ≤ meanDev P π / η :=
  mass_reject_le hπ hP hsum T hη.le (div_nonneg (meanDev_nonneg hπ hP) hη.le)
    (by rw [div_mul_cancel₀ _ hη.ne'])

theorem mass_accept_add_reject (T : ℕ) (η : ℝ) (hπ : IsStationary P π) :
    ∑ ω ∈ accept P π T η, pathLaw P π T ω + ∑ ω ∈ (accept P π T η)ᶜ, pathLaw P π T ω = 1 := by
  rw [sum_add_sum_compl, sum_pathLaw hπ T]

theorem mass_accept_le_one (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (T : ℕ) (η : ℝ) :
    ∑ ω ∈ accept P π T η, pathLaw P π T ω ≤ 1 := by
  rw [← sum_pathLaw hπ T]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
    pathLaw_nonneg hπ.isLaw.nonneg (fun x y => (hP x y).le) ω

/-- **Theorem 4, simultaneous bounds**: for every pattern `w` at once,
`2^{-(d_w + η T)} F(A) ≤ Q_w(A) ≤ 2^{-(d_w - η T)} F(A) ≤ 2^{-(d_w - η T)}`. -/
theorem patternMass_bounds (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ} (η : ℝ)
    (w : Fin T → Step) :
    (2 : ℝ) ^ (-(patternExp P π w + η * T)) * ∑ ω ∈ accept P π T η, pathLaw P π T ω ≤
        ∑ ω ∈ accept P π T η, patternLaw P π w ω ∧
      ∑ ω ∈ accept P π T η, patternLaw P π w ω ≤
        (2 : ℝ) ^ (-(patternExp P π w - η * T)) * ∑ ω ∈ accept P π T η, pathLaw P π T ω ∧
      ∑ ω ∈ accept P π T η, patternLaw P π w ω ≤ (2 : ℝ) ^ (-(patternExp P π w - η * T)) := by
  have hπp := stationary_pos hπ hP
  have hup : ∑ ω ∈ accept P π T η, patternLaw P π w ω ≤
      (2 : ℝ) ^ (-(patternExp P π w - η * T)) * ∑ ω ∈ accept P π T η, pathLaw P π T ω := by
    rw [mul_sum]
    exact sum_le_sum fun ω hω => (patternLaw_bounds hπp hP w hω).2
  refine ⟨?_, hup, hup.trans ?_⟩
  · rw [mul_sum]
    exact sum_le_sum fun ω hω => (patternLaw_bounds hπp hP w hω).1
  · exact mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _)
      (mass_accept_le_one hπ hP T η)

/-- **Theorem 4, converse**: a test `φ` with values in `[0, 1]`, forward acceptance at least `κ`
and `F(Aᶜ) ≤ κ / 2` accepts every competitor with probability at least
`(κ / 2) 2^{-(d_w + η T)}`. -/
theorem patternTest_lower (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ} {η κ : ℝ}
    (φ : Path V T → ℝ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hκ : κ ≤ ∑ ω, pathLaw P π T ω * φ ω)
    (hrej : ∑ ω ∈ (accept P π T η)ᶜ, pathLaw P π T ω ≤ κ / 2) (w : Fin T → Step) :
    κ / 2 * (2 : ℝ) ^ (-(patternExp P π w + η * T)) ≤ ∑ ω, patternLaw P π w ω * φ ω := by
  have hπp := stationary_pos hπ hP
  set A := accept P π T η
  set c : ℝ := (2 : ℝ) ^ (-(patternExp P π w + η * T))
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hF : ∀ ω, 0 ≤ pathLaw P π T ω :=
    pathLaw_nonneg hπ.isLaw.nonneg fun x y => (hP x y).le
  have hAc : ∑ ω ∈ Aᶜ, pathLaw P π T ω * φ ω ≤ κ / 2 :=
    (sum_le_sum fun ω _ => mul_le_of_le_one_right (hF ω) (hφ1 ω)).trans hrej
  have hA : κ / 2 ≤ ∑ ω ∈ A, pathLaw P π T ω * φ ω := by
    have := sum_add_sum_compl A (fun ω => pathLaw P π T ω * φ ω)
    linarith
  calc κ / 2 * c ≤ (∑ ω ∈ A, pathLaw P π T ω * φ ω) * c := mul_le_mul_of_nonneg_right hA hc
    _ = ∑ ω ∈ A, c * pathLaw P π T ω * φ ω := by
        rw [sum_mul]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω ∈ A, patternLaw P π w ω * φ ω := sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_right (patternLaw_bounds hπp hP w hω).1 (hφ0 ω)
    _ ≤ ∑ ω, patternLaw P π w ω * φ ω :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
          mul_nonneg (patternLaw_nonneg hπ hP w ω) (hφ0 ω)

end Bounds

/-! ## Mixtures of patterns, eq. (12) -/

section Mixture

omit [Fintype V] [DecidableEq V] in
theorem sum_mixLaw_mul {T : ℕ} (ν : (Fin T → Step) → ℝ) (S : Finset (Path V T))
    (φ : Path V T → ℝ) :
    ∑ ω ∈ S, mixLaw P π ν ω * φ ω = ∑ w, ν w * ∑ ω ∈ S, patternLaw P π w ω * φ ω := by
  unfold mixLaw
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun ω _ => by ring

/-- **Eq. (12), bounds**: `(∑_w ν_w 2^{-(d_w + η T)}) F(A) ≤ (∑_w ν_w Q_w)(A) ≤
∑_w ν_w 2^{-(d_w - η T)}` for any nonnegative weights `ν`. -/
theorem mixMass_bounds (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ} (η : ℝ)
    (ν : (Fin T → Step) → ℝ) (hν : ∀ w, 0 ≤ ν w) :
    (∑ w, ν w * (2 : ℝ) ^ (-(patternExp P π w + η * T))) *
          ∑ ω ∈ accept P π T η, pathLaw P π T ω ≤
        ∑ ω ∈ accept P π T η, mixLaw P π ν ω ∧
      ∑ ω ∈ accept P π T η, mixLaw P π ν ω ≤
        ∑ w, ν w * (2 : ℝ) ^ (-(patternExp P π w - η * T)) := by
  have e := sum_mixLaw_mul (P := P) (π := π) ν (accept P π T η) (fun _ => 1)
  simp only [mul_one] at e
  rw [e, sum_mul]
  constructor
  · refine sum_le_sum fun w _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (patternMass_bounds hπ hP η w).1 (hν w)
  · exact sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (patternMass_bounds hπ hP η w).2.2 (hν w)

/-- **Eq. (12), converse**: under the hypotheses of `patternTest_lower`,
`E_{∑ ν_w Q_w} φ ≥ (κ / 2) ∑_w ν_w 2^{-(d_w + η T)}`. -/
theorem mixTest_lower (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ} {η κ : ℝ}
    (φ : Path V T → ℝ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hκ : κ ≤ ∑ ω, pathLaw P π T ω * φ ω)
    (hrej : ∑ ω ∈ (accept P π T η)ᶜ, pathLaw P π T ω ≤ κ / 2)
    (ν : (Fin T → Step) → ℝ) (hν : ∀ w, 0 ≤ ν w) :
    κ / 2 * ∑ w, ν w * (2 : ℝ) ^ (-(patternExp P π w + η * T)) ≤
      ∑ ω, mixLaw P π ν ω * φ ω := by
  rw [sum_mixLaw_mul, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (patternTest_lower hπ hP φ hφ0 hφ1 hκ hrej w) (hν w)

theorem sum_mixLaw (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) {T : ℕ} (ν : (Fin T → Step) → ℝ) (hν1 : ∑ w, ν w = 1) :
    ∑ ω, mixLaw P π ν ω = 1 := by
  have e := sum_mixLaw_mul (P := P) (π := π) ν univ (fun _ => 1)
  simp only [mul_one] at e
  rw [e]
  simp only [sum_patternLaw hπ hP hsum T, mul_one, hν1]

end Mixture

/-! ## The note's normalization -/

section Normalization

/-- `Σ = n σ`: the arrow total is `n` times the time asymmetry per site of the repository. -/
theorem timeAsymmetry_eq : timeAsymmetry P π = arrowTotal P π / Fintype.card V := rfl

/-- `I = n M`: the information total is `n` times the memory rate `m_1 = I(X; Y) / n`. -/
theorem memoryRate_eq (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) :
    Cap.Upper.memoryRate P π = infoTotal P π / Fintype.card V := by
  have hπp := stationary_pos hπ hP
  have hout : ∀ y, Cap.Upper.outLaw P π y = π y := fun y => hπ.invariant y
  unfold Cap.Upper.memoryRate Cap.Upper.mutualInfo infoTotal infoScore
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hout]
  unfold jointLaw
  rw [mul_div_mul_left _ _ (hπp x).ne']

/-- The normalized exponent of the note: `d_w / (n T) = a_w σ + b_w M` with
`a_w = #{t : w_t = -} / T` and `b_w = #{t : w_t = 0} / T`. -/
theorem patternExp_div (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) {T : ℕ}
    (w : Fin T → Step) :
    patternExp P π w / (Fintype.card V * T) =
      (numRev w / T : ℝ) * timeAsymmetry P π +
        (numReset w / T : ℝ) * Cap.Upper.memoryRate P π := by
  rw [timeAsymmetry_eq, memoryRate_eq hπ hP]
  unfold patternExp
  ring

end Normalization

end Irrev.Repl.Test
