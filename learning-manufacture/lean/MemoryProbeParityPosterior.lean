import MemoryProbeParity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The unpinned block bound and the bipartite control

Theorem 4, p. 17 of *When can one network certify a memory law for all networks?*
The edge index type contains only the edges left after replacing the cut edges by
fixed letters. Pins outside the block are arbitrary. A change of variables in the
finite posterior sum works for each report word and pin record separately.
-/

noncomputable section

namespace MemoryProbe.Parity

open Finset Real

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Add a two-bit mask to a state. -/
def shift (m a : State) : State := (m.1 ^^ a.1, m.2 ^^ a.2)

private theorem shift_twice : ∀ m a : State, shift m (shift m a) = a := by decide

private theorem shift_to : ∀ a b : State, shift (shift a b) a = b := by decide

private theorem same_report : ∀ (m n a b : State) (z : Bool),
    m.1 = n.1 → (m.2 ^^ n.2) = m.1 →
    report (shift m a) (shift n b) z = report a b z := by decide

private theorem same_first : ∀ m n a b : State, m.1 = n.1 →
    ((shift m a).1 ^^ (shift n b).1) = (a.1 ^^ b.1) := by decide

private theorem same_channel {η : ℝ} (m n a b y : State) (hg : m.1 = n.1)
    (hu : η = 0 ∨ (m.2 ^^ n.2) = m.1) :
    channel η (shift m a) (shift n b) y = channel η a b y := by
  rcases hu with rfl | hu
  · rw [channel_zero, channel_zero, same_first m n a b hg]
  · simp_rw [channel_eq, same_report m n a b _ hg hu]

/-- An observation after the cut. Only retained edges contribute a likelihood. -/
structure Observation (V E : Type) where
  src : E → V
  dst : E → V
  word : E → State
  pins : V → Option State

namespace Observation

variable (o : Observation V E)

/-- Factors common to all configurations cancel under the uniform prior. -/
def likelihood (η : ℝ) (x : V → State) : ℝ :=
  (∏ e, channel η (x (o.src e)) (x (o.dst e)) (o.word e)) *
    ∏ i, if o.pins i = none ∨ o.pins i = some (x i) then (1 : ℝ) else 0

def mass (η : ℝ) (v : V) (a : State) : ℝ :=
  ∑ x : V → State, if x v = a then o.likelihood η x else 0

def total (η : ℝ) : ℝ := ∑ x, o.likelihood η x

/-- Site posterior, used with positive total likelihood. -/
def posterior (η : ℝ) (v : V) (a : State) : ℝ := o.mass η v a / o.total η

theorem sum_mass (η : ℝ) (v : V) : ∑ a, o.mass η v a = o.total η := by
  unfold mass
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq, total]

theorem mass_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (v : V) (a : State) :
    0 ≤ o.mass η v a := by
  apply sum_nonneg
  intro x _
  refine ite_nonneg (mul_nonneg (prod_nonneg ?_) (prod_nonneg ?_)) le_rfl
  · intro e _
    exact ite_nonneg (noise_nonneg h₀ h₁ _) le_rfl
  · intro i _
    exact ite_nonneg zero_le_one le_rfl

private def change (m : V → State) : (V → State) ≃ (V → State) where
  toFun x i := shift (m i) (x i)
  invFun x i := shift (m i) (x i)
  left_inv _ := funext fun _ ↦ shift_twice _ _
  right_inv _ := funext fun _ ↦ shift_twice _ _

/-- A mask vanishing on pins and preserving all retained edge laws gives a
measure-preserving bijection of configuration classes. -/
theorem mass_shift {η : ℝ} (v : V) (a : State) (m : V → State)
    (hp : ∀ i, o.pins i = none ∨ m i = (false, false))
    (he : ∀ e, (m (o.src e)).1 = (m (o.dst e)).1 ∧
      (η = 0 ∨ ((m (o.src e)).2 ^^ (m (o.dst e)).2) = (m (o.src e)).1)) :
    o.mass η v a = o.mass η v (shift (m v) a) := by
  apply Fintype.sum_equiv (change m)
  intro x
  have heq : (change m x v = shift (m v) a) ↔ x v = a := by
    exact (Function.LeftInverse.injective (g := shift (m v)) (f := shift (m v))
      (shift_twice (m v))).eq_iff
  simp only [heq]
  congr 1
  unfold likelihood
  congr 1
  · exact prod_congr rfl fun e _ ↦ (same_channel _ _ _ _ _ (he e).1 (he e).2).symm
  · apply prod_congr rfl
    intro i _
    rcases hp i with h | h <;> simp [change, h, shift]

/-- The selected block contains v, has no incident retained crossing edge and
contains no revealed site. It can be a union of connected components. -/
structure Unpinned (inside : V → Bool) (v : V) : Prop where
  here : inside v = true
  closed : ∀ e, inside (o.src e) = inside (o.dst e)
  hidden : ∀ i, inside i = true → o.pins i = none

variable {o} {inside : V → Bool} {v : V}

/-- Flipping every auxiliary bit in the block preserves all observations. -/
theorem mass_flip (h : o.Unpinned inside v) (η : ℝ) (g u : Bool) :
    o.mass η v (g, u) = o.mass η v (g, !u) := by
  let m := fun i ↦ (false, inside i)
  have he := o.mass_shift (η := η) v (g, u) m
    (fun i ↦ by cases hi : inside i with
                | true => exact Or.inl (h.hidden i hi)
                | false => exact Or.inr (by simp [m, hi]))
    (fun e ↦ by simp [m, h.closed e])
  simpa [shift, m, h.here] using he

theorem posterior_le_half (h : o.Unpinned inside v) {η : ℝ}
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (ht : 0 < o.total η) (a : State) :
    o.posterior η v a ≤ 1 / 2 := by
  have hs := o.sum_mass η v
  rw [Fintype.sum_prod_type] at hs
  simp only [Fintype.sum_bool] at hs
  have hf := mass_flip h η false true
  have hg := mass_flip h η true true
  have hn := o.mass_nonneg h₀ h₁ v (false, true)
  have hm := o.mass_nonneg h₀ h₁ v (true, true)
  simp only [Bool.not_true] at hf hg
  rw [posterior, div_le_iff₀ ht]
  obtain ⟨g, u⟩ := a
  cases g <;> cases u <;> linarith

/-- Upper bound on the posterior log gain at each state. -/
theorem gain_le_one (h : o.Unpinned inside v) {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (ht : 0 < o.total η) (a : State) (ha : 0 < o.posterior η v a) :
    log (o.posterior η v a / (1 / 4)) / log 2 ≤ 1 := by
  rw [div_le_iff₀ (log_pos one_lt_two), one_mul]
  exact log_le_log (by positivity) (by linarith [posterior_le_half h h₀ h₁ ht a])

private theorem colour_xor : ∀ (g u c d r : Bool), c ≠ d →
    ((u ^^ (g && (c ^^ r))) ^^ (u ^^ (g && (d ^^ r)))) = g := by decide

/-- On a bipartite block a flip of the first bit can be offset by flipping the
auxiliary bit on one side. At zero bias no colouring condition is needed. -/
theorem mass_uniform (h : o.Unpinned inside v) {η : ℝ} (colour : V → Bool)
    (hc : η = 0 ∨ ∀ e, inside (o.src e) = true → colour (o.src e) ≠ colour (o.dst e))
    (a b : State) : o.mass η v a = o.mass η v b := by
  let t := shift a b
  let m := fun i ↦ if inside i then (t.1, t.2 ^^ (t.1 && (colour i ^^ colour v)))
    else (false, false)
  have here : shift (m v) a = b := by
    have hm : m v = t := by simp [m, h.here]
    rw [hm, shift_to]
  rw [← here]
  apply o.mass_shift
  · intro i
    by_cases hi : inside i = true
    · exact Or.inl (h.hidden i hi)
    · exact Or.inr (by simp [m, hi])
  · intro e
    by_cases hi : inside (o.src e) = true
    · have hj := (h.closed e).symm.trans hi
      simp only [m, hi, hj, ite_true]
      exact ⟨trivial, hc.imp_right fun H ↦ colour_xor _ _ _ _ _ (H e hi)⟩
    · have hj : inside (o.dst e) ≠ true := fun H ↦ hi ((h.closed e).trans H)
      simp [m, hi, hj]

theorem posterior_uniform (h : o.Unpinned inside v) {η : ℝ} (ht : 0 < o.total η)
    (colour : V → Bool)
    (hc : η = 0 ∨ ∀ e, inside (o.src e) = true → colour (o.src e) ≠ colour (o.dst e))
    (a : State) : o.posterior η v a = 1 / 4 := by
  have hs := o.sum_mass η v
  have he : o.mass η v = fun _ ↦ o.mass η v a := funext fun b ↦ mass_uniform h colour hc b a
  rw [he] at hs
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hs
  rw [posterior, div_eq_iff ht.ne']
  linarith

end Observation

end MemoryProbe.Parity
