import IrrevReplSimOneShot

/-!
# Composition: substituting the kernels of a finite network of calls

The composition statement of Theorem 1 of the note "What does the graph decide? A replacement
theorem for hidden communication on graphs" (page 3, "Proof of composition"), classical part.

A finite network is a sequence of stages. Stage `t` maps the record `H t` (all data held so far,
so that adaptivity and arbitrary storage are included) to the record `H (t + 1)` by a stochastic
kernel `K t`: a local processing step, or one call of a device whose input is read from the record
and whose output is appended to it (`callKernel`). Each stage uses fresh randomness. Substituting
the kernels `K t` by `K' t` changes the law of the final record by at most the sum of the errors of
the substitutions, each evaluated under the original law of the earlier record ("change the last
call first: at each replacement the earlier history still has its original law").

* `push K μ`: the law after one stage; `isLaw_push`, `tv_push_le` (data processing),
  `tv_push_kernel_le` (the joint error is the `μ`-average of the errors).
* `run K μ₀ t`: the law of the record after `t` stages.
* `tv_run_le_avg`: `TV(run K μ₀ T, run K' μ₀' T) ≤ TV(μ₀, μ₀') + ∑_{t < T} E TV(K t, K' t)`,
  the expectation `E` over the original law `run K μ₀ t` of the record.
* `tv_run_le`: the same with uniform errors `TV(K t h, K' t h) ≤ ε t`.
* `abs_score_run_le`: every score of the final record with values in `[0, 1]` changes by at most
  `∑_{t < T} ε t`.
* `callKernel rd W`: one call of a device `W` inside a network; `tv_callKernel`: its error is the
  error of the device on the input read from the record; `tv_callKernel_le`: a simulation within
  `ε` on every input is a substitution within `ε` in every network.
-/

noncomputable section

namespace Irrev.Repl.Sim

open Finset Irrev

universe u v w

/-! ## One stage -/

section Push

variable {A : Type u} {B : Type v} [Fintype A] [Fintype B]

/-- The law after one stage: `(μ K)(b) = ∑_a μ(a) K(a, b)`. -/
def push (K : A → B → ℝ) (μ : A → ℝ) (b : B) : ℝ := ∑ a, μ a * K a b

theorem isLaw_push {K : A → B → ℝ} (hK : ∀ a, IsLaw (K a)) {μ : A → ℝ} (hμ : IsLaw μ) :
    IsLaw (push K μ) := by
  refine ⟨fun b => sum_nonneg fun a _ => mul_nonneg (hμ.nonneg a) ((hK a).nonneg b), ?_⟩
  unfold push
  rw [sum_comm]
  simp only [← mul_sum, (hK _).sum_eq_one, mul_one, hμ.sum_eq_one]

/-- Data processing: `TV(μ K, ν K) ≤ TV(μ, ν)` for a stochastic kernel `K`. -/
theorem tv_push_le {K : A → B → ℝ} (hK : ∀ a, IsLaw (K a)) (μ ν : A → ℝ) :
    tv (push K μ) (push K ν) ≤ tv μ ν := by
  unfold tv push
  have h : ∑ b, |∑ a, μ a * K a b - ∑ a, ν a * K a b| ≤ ∑ a, |μ a - ν a| :=
    calc ∑ b, |∑ a, μ a * K a b - ∑ a, ν a * K a b| ≤ ∑ b, ∑ a, |μ a - ν a| * K a b :=
          sum_le_sum fun b _ => by
            rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
            rw [← sub_mul, abs_mul, abs_of_nonneg ((hK a).nonneg b)]
      _ = ∑ a, |μ a - ν a| := by
          rw [sum_comm]
          simp only [← mul_sum, (hK _).sum_eq_one, mul_one]
  linarith

/-- Changing the kernel of one stage: `TV(μ K, μ K') ≤ ∑_a μ(a) TV(K(a), K'(a))`. -/
theorem tv_push_kernel_le {K K' : A → B → ℝ} {μ : A → ℝ} (hμ : ∀ a, 0 ≤ μ a) :
    tv (push K μ) (push K' μ) ≤ ∑ a, μ a * tv (K a) (K' a) := by
  unfold tv push
  have h : ∑ b, |∑ a, μ a * K a b - ∑ a, μ a * K' a b| ≤ ∑ a, μ a * ∑ b, |K a b - K' a b| :=
    calc ∑ b, |∑ a, μ a * K a b - ∑ a, μ a * K' a b| ≤ ∑ b, ∑ a, μ a * |K a b - K' a b| :=
          sum_le_sum fun b _ => by
            rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
            rw [← mul_sub, abs_mul, abs_of_nonneg (hμ a)]
      _ = ∑ a, μ a * ∑ b, |K a b - K' a b| := by
          rw [sum_comm]
          simp only [← mul_sum]
  have e : ∑ a, μ a * ((∑ b, |K a b - K' a b|) / 2) = (∑ a, μ a * ∑ b, |K a b - K' a b|) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  linarith

theorem tv_push_kernel_le_of {K K' : A → B → ℝ} {μ : A → ℝ} (hμ : IsLaw μ) {ε : ℝ}
    (h : ∀ a, tv (K a) (K' a) ≤ ε) : tv (push K μ) (push K' μ) ≤ ε := by
  refine (tv_push_kernel_le hμ.nonneg).trans ?_
  calc ∑ a, μ a * tv (K a) (K' a) ≤ ∑ a, μ a * ε :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hμ.nonneg a)
    _ = ε := by rw [← sum_mul, hμ.sum_eq_one, one_mul]

end Push

/-! ## A finite network -/

section Run

variable {H : ℕ → Type u} [∀ t, Fintype (H t)]

/-- The law of the record after `t` stages, stage `s` applying the kernel `K s` from the record
`H s` to the record `H (s + 1)`. -/
def run (K : ∀ t, H t → H (t + 1) → ℝ) (μ₀ : H 0 → ℝ) : ∀ t, H t → ℝ
  | 0 => μ₀
  | t + 1 => push (K t) (run K μ₀ t)

theorem isLaw_run {K : ∀ t, H t → H (t + 1) → ℝ} (hK : ∀ t h, IsLaw (K t h)) {μ₀ : H 0 → ℝ}
    (hμ₀ : IsLaw μ₀) : ∀ t, IsLaw (run K μ₀ t)
  | 0 => hμ₀
  | t + 1 => isLaw_push (hK t) (isLaw_run hK hμ₀ t)

/-- **Composition, averaged form.** Substituting every stage `K t` by `K' t` changes the law of
the final record by at most the sum of the errors of the substitutions, the error of stage `t`
being averaged over the original law `run K μ₀ t` of the record before it. -/
theorem tv_run_le_avg {K K' : ∀ t, H t → H (t + 1) → ℝ} (hK : ∀ t h, IsLaw (K t h))
    (hK' : ∀ t h, IsLaw (K' t h)) {μ₀ : H 0 → ℝ} (hμ₀ : IsLaw μ₀) (μ₀' : H 0 → ℝ) :
    ∀ T, tv (run K μ₀ T) (run K' μ₀' T) ≤
      tv μ₀ μ₀' + ∑ t ∈ range T, ∑ h, run K μ₀ t h * tv (K t h) (K' t h)
  | 0 => by simp [run]
  | T + 1 => by
      have ih := tv_run_le_avg hK hK' hμ₀ μ₀' T
      have h1 := tv_triangle (run K μ₀ (T + 1)) (push (K' T) (run K μ₀ T))
        (run K' μ₀' (T + 1))
      have h2 : tv (run K μ₀ (T + 1)) (push (K' T) (run K μ₀ T)) ≤
          ∑ h, run K μ₀ T h * tv (K T h) (K' T h) :=
        tv_push_kernel_le (isLaw_run hK hμ₀ T).nonneg
      have h3 : tv (push (K' T) (run K μ₀ T)) (run K' μ₀' (T + 1)) ≤
          tv (run K μ₀ T) (run K' μ₀' T) := tv_push_le (hK' T) _ _
      rw [sum_range_succ]
      linarith

/-- **Composition** (page 3). If every substitution has error at most `ε t` for every record,
the final laws differ by at most `TV(μ₀, μ₀') + ∑_{t < T} ε t`. -/
theorem tv_run_le {K K' : ∀ t, H t → H (t + 1) → ℝ} (hK : ∀ t h, IsLaw (K t h))
    (hK' : ∀ t h, IsLaw (K' t h)) {μ₀ : H 0 → ℝ} (hμ₀ : IsLaw μ₀) (μ₀' : H 0 → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ t h, tv (K t h) (K' t h) ≤ ε t) (T : ℕ) :
    tv (run K μ₀ T) (run K' μ₀' T) ≤ tv μ₀ μ₀' + ∑ t ∈ range T, ε t := by
  refine (tv_run_le_avg hK hK' hμ₀ μ₀' T).trans ?_
  gcongr with t
  calc ∑ h, run K μ₀ t h * tv (K t h) (K' t h) ≤ ∑ h, run K μ₀ t h * ε t :=
        sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hε t h) ((isLaw_run hK hμ₀ t).nonneg h)
    _ = ε t := by rw [← sum_mul, (isLaw_run hK hμ₀ t).sum_eq_one, one_mul]

/-- **Every bounded external score is preserved.** A score of the final record with values in
`[0, 1]` changes by at most `∑_{t < T} ε t` when every stage is substituted. -/
theorem abs_score_run_le {K K' : ∀ t, H t → H (t + 1) → ℝ} (hK : ∀ t h, IsLaw (K t h))
    (hK' : ∀ t h, IsLaw (K' t h)) {μ₀ : H 0 → ℝ} (hμ₀ : IsLaw μ₀) {ε : ℕ → ℝ}
    (hε : ∀ t h, tv (K t h) (K' t h) ≤ ε t) (T : ℕ) {s : H T → ℝ} (hs0 : ∀ h, 0 ≤ s h)
    (hs1 : ∀ h, s h ≤ 1) :
    |∑ h, s h * run K μ₀ T h - ∑ h, s h * run K' μ₀ T h| ≤ ∑ t ∈ range T, ε t := by
  have hsum : ∑ h, run K μ₀ T h = ∑ h, run K' μ₀ T h := by
    rw [(isLaw_run hK hμ₀ T).sum_eq_one, (isLaw_run hK' hμ₀ T).sum_eq_one]
  refine (abs_sum_mul_sub_le_tv hsum hs0 hs1).trans ?_
  have := tv_run_le hK hK' hμ₀ μ₀ hε T
  rwa [tv_self, zero_add] at this

end Run

/-! ## One call of a device inside a network -/

section Call

variable {Hs : Type u} {X : Type v} {Y : Type w} [DecidableEq Hs]

/-- One call of a device `W` inside a network: the input `rd h` is read from the record `h`, and
the output `y ∼ W(rd h)` is appended to it. -/
def callKernel (rd : Hs → X) (W : X → Y → ℝ) (h : Hs) (hy : Hs × Y) : ℝ :=
  if hy.1 = h then W (rd h) hy.2 else 0

theorem isLaw_callKernel [Fintype Hs] [Fintype Y] (rd : Hs → X) {W : X → Y → ℝ}
    (hW : ∀ x, IsLaw (W x)) (h : Hs) : IsLaw (callKernel rd W h) := by
  refine ⟨fun hy => ?_, ?_⟩
  · unfold callKernel
    split_ifs
    · exact (hW _).nonneg _
    · exact le_refl 0
  · unfold callKernel
    rw [Fintype.sum_prod_type]
    simp [(hW _).sum_eq_one]

/-- The error of a call inside a network is the error of the device on the input read from the
record. -/
theorem tv_callKernel [Fintype Hs] [Fintype Y] (rd : Hs → X) (W W' : X → Y → ℝ) (h : Hs) :
    tv (callKernel rd W h) (callKernel rd W' h) = tv (W (rd h)) (W' (rd h)) := by
  unfold tv callKernel
  rw [Fintype.sum_prod_type]
  congr 1
  have e : ∀ h' : Hs, ∑ y : Y, |(if h' = h then W (rd h) y else 0) -
      (if h' = h then W' (rd h) y else 0)| =
      if h' = h then ∑ y, |W (rd h) y - W' (rd h) y| else 0 := by
    intro h'
    split_ifs <;> simp
  simp only [e, sum_ite_eq', mem_univ, ite_true]

/-- A device simulated within `ε` on every input is simulated within `ε` as a stage of any
network, whatever the record. -/
theorem tv_callKernel_le [Fintype Hs] [Fintype Y] (rd : Hs → X) {W W' : X → Y → ℝ} {ε : ℝ}
    (hW : ∀ x, tv (W x) (W' x) ≤ ε) (h : Hs) : tv (callKernel rd W h) (callKernel rd W' h) ≤ ε := by
  rw [tv_callKernel]
  exact hW (rd h)

end Call

end Irrev.Repl.Sim
