import MemoryProbeCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# One simultaneous frame on the oriented complete graph on four sites

*When can one network certify a memory law for all networks?*, Theorem 2, page 10.
The second report coordinate is either a fresh bit or the parity of the source's
`u` and the target's `v`. The latter six parities, together with two root bits,
give coordinates on the eight hidden role bits. Swapping the parities with the
fresh bits is a bijection of the entire experiment preserving the ordered frame.
-/

noncomputable section

namespace MemoryProbe.OneFrame

open Finset

abbrev Bit := Fin 2
abbrev Pair := Bit × Bit
abbrev State := Bit × Bit × Bit
abbrev Sensor := State → State → Bit → Pair

def fresh (x z : State) (r : Bit) : Pair := (x.1 + z.1, r)

def roles (x z : State) (_ : Bit) : Pair := (x.1 + z.1, x.2.1 + z.2.2)

def prior (_ : State) : ℝ := 1 / 8

def marginal (_ : Pair) : ℝ := 1 / 4

/-- Average over the fair random input and divide by the letter marginal. -/
def ratio (w : Sensor) (x z : State) (y : Pair) : ℝ :=
  ∑ r, if w x z r = y then 2 else 0

def law (w : Sensor) (x z : State) (y : Pair) : ℝ := marginal y * ratio w x z y

theorem ratio_fresh (x z : State) (y : Pair) :
    ratio fresh x z y = if x.1 + z.1 = y.1 then 2 else 0 := by
  rcases y with ⟨a,b⟩
  by_cases h : x.1 + z.1 = a <;> simp [ratio, fresh, h]

theorem ratio_roles (x z : State) (y : Pair) :
    ratio roles x z y = if roles x z 0 = y then 4 else 0 := by
  by_cases h : roles x z 0 = y
  · have he (r : Bit) : roles x z r = y := h
    norm_num [ratio, he, Bit]
  · have he (r : Bit) : roles x z r ≠ y := h
    simp [ratio, he]

private theorem normalization (w : Sensor) (x z : State) :
    ∑ y, marginal y * ratio w x z y = 1 := by
  simp only [ratio, marginal, mul_sum]
  rw [sum_comm]
  norm_num [mul_ite, Bit]

private theorem nonnegative (w : Sensor) (x z : State) (y : Pair) : 0 ≤ ratio w x z y :=
  sum_nonneg fun _ _ => by split <;> norm_num

private theorem make_balanced (w : Sensor)
    (h : ∀ a y, ∑ b, prior b * ratio w a b y = 1)
    (h' : ∀ b y, ∑ a, prior a * ratio w a b y = 1) :
    Balanced prior marginal (ratio w) := by
  refine ⟨?_, ?_, ?_, ?_, nonnegative w, normalization w, h, h'⟩ <;>
    norm_num [prior, marginal, State, Pair, Bit, Fintype.card_prod]

private theorem left_bit : ∀ a b c : Bit, a + b = c ↔ a = c - b := by decide
private theorem right_bit : ∀ a b c : Bit, a + b = c ↔ b = c - a := by decide

theorem fresh_balanced : Balanced prior marginal (ratio fresh) := by
  apply make_balanced
  · intro a y
    norm_num [Fintype.sum_prod_type, prior, ratio_fresh, right_bit, mul_ite, Bit]
  · intro b y
    norm_num [Fintype.sum_prod_type, prior, ratio_fresh, left_bit, mul_ite, Bit]

theorem roles_balanced : Balanced prior marginal (ratio roles) := by
  apply make_balanced
  · intro a y
    rcases y with ⟨s,t⟩
    norm_num [Fintype.sum_prod_type, prior, ratio_roles, roles, right_bit, ite_and, mul_ite, Bit]
  · intro b y
    rcases y with ⟨s,t⟩
    norm_num [Fintype.sum_prod_type, prior, ratio_roles, roles, left_bit, ite_and, mul_ite, Bit]

theorem scale_fresh : scale prior marginal (ratio fresh) = 2 := by
  have B := fresh_balanced
  apply scale_of_flat _ _ _ B.mass B.row B.nonneg
  intro a b y
  rw [ratio_fresh]
  split <;> simp

theorem scale_roles : scale prior marginal (ratio roles) = 4 := by
  have B := roles_balanced
  apply scale_of_flat _ _ _ B.mass B.row B.nonneg
  intro a b y
  rw [ratio_roles]
  split <;> simp

theorem fresh_model : DifferenceModel prior (law fresh) := by
  refine ⟨Multiplicative Bit, inferInstance, inferInstance, fun x => Multiplicative.ofAdd x.1,
    fun g y => if g.toAdd = y.1 then 1 / 2 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have h (x : Bit) : Multiplicative.ofAdd x = g ↔ x = g.toAdd :=
      Multiplicative.ofAdd.eq_symm_apply.symm
    norm_num [h, prior, Fintype.sum_prod_type, Bit]
  · intro g y
    change (0 : ℝ) ≤ if g.toAdd = y.1 then 1 / 2 else 0
    split <;> norm_num
  · intro g
    norm_num [Fintype.sum_prod_type, Bit]
  · intro g h y hg hh
    by_cases h₁ : g.toAdd = y.1
    · by_cases h₂ : h.toAdd = y.1
      · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)
      · simp [h₂] at hh
    · simp [h₁] at hg
  · intro x z y
    have bitSub : ∀ a b : Bit,
        (Multiplicative.ofAdd b * (Multiplicative.ofAdd a)⁻¹).toAdd = a + b := by decide
    simp only [law, ratio_fresh, marginal, bitSub]
    split <;> norm_num

theorem roles_not_model : ¬ DifferenceModel prior (law roles) := by
  rintro ⟨H, _, _, f, ν, _, _, _, _, hf⟩
  have hd : law roles (0,0,0) (0,0,0) (0,0) = law roles (0,1,0) (0,1,0) (0,0) := by
    rw [hf, hf, mul_inv_cancel, mul_inv_cancel]
  have h₀ : roles (0,0,0) (0,0,0) 0 = (0,0) := by decide
  have h₁ : roles (0,1,0) (0,1,0) 0 ≠ (0,0) := by decide
  norm_num [law, ratio_roles, h₀, h₁, marginal] at hd

/-! ## The exact coupling -/

abbrev Four := Bit × Bit × Bit × Bit
abbrev Six (A : Type) := A × A × A × A × A × A
abbrev Randomness := (Four × Four) × Six Bit

/-- Order the slots as 12, 13, 23, 24, 34, 41 along the separated forest. -/
def parities (u v : Four) : Six Bit :=
  (u.1 + v.2.1, u.1 + v.2.2.1, u.2.1 + v.2.2.1, u.2.1 + v.2.2.2,
    u.2.2.1 + v.2.2.2, u.2.2.2 + v.1)

/-- Invert the six parities using `u₁` and `u₄` as roots. -/
def propagate (a b : Bit) (r : Six Bit) : Four × Four :=
  let v₂ := r.1 - a
  let v₃ := r.2.1 - a
  let u₂ := r.2.2.1 - v₃
  let v₄ := r.2.2.2.1 - u₂
  let u₃ := r.2.2.2.2.1 - v₄
  let v₁ := r.2.2.2.2.2 - b
  ((a,u₂,u₃,b),(v₁,v₂,v₃,v₄))

def exchange (s : Randomness) : Randomness :=
  (propagate s.1.1.1 s.1.1.2.2.2 s.2, parities s.1.1 s.1.2)

theorem exchange_twice (s : Randomness) : exchange (exchange s) = s := by
  simp [exchange, propagate, parities]


def frame (w : Sensor) (g : Four) (s : Randomness) : Six Pair :=
  let u := s.1.1
  let v := s.1.2
  let r := s.2
  let a := (g.1, u.1, v.1)
  let b := (g.2.1, u.2.1, v.2.1)
  let c := (g.2.2.1, u.2.2.1, v.2.2.1)
  let d := (g.2.2.2, u.2.2.2, v.2.2.2)
  (w a b r.1, w a c r.2.1, w b c r.2.2.1, w b d r.2.2.2.1,
    w c d r.2.2.2.2.1, w d a r.2.2.2.2.2)

theorem exchange_frame (g : Four) (s : Randomness) :
    frame roles g s = frame fresh g (exchange s) := rfl

/-- Four independent uniform states and one fresh bit per edge for both
rules. The deterministic rule ignores its fresh bits. -/
def expectation (w : Sensor) (Φ : Six Pair → ℝ) : ℝ :=
  ∑ g, ∑ s, (1 / 8)^4 * (1 / 2)^6 * Φ (frame w g s)

/-- Page 10. The entire ordered law coincides despite the different scales
and opposite answers to the group-difference test. -/
theorem one_frame_collision :
    Balanced prior marginal (ratio fresh) ∧ Balanced prior marginal (ratio roles) ∧
    scale prior marginal (ratio fresh) = 2 ∧ scale prior marginal (ratio roles) = 4 ∧
    DifferenceModel prior (law fresh) ∧ ¬ DifferenceModel prior (law roles) ∧
    ∀ Φ, expectation roles Φ = expectation fresh Φ := by
  refine ⟨fresh_balanced, roles_balanced, scale_fresh, scale_roles, fresh_model,
    roles_not_model, ?_⟩
  intro Φ
  refine sum_congr rfl fun g _ => ?_
  exact Fintype.sum_equiv (⟨exchange, exchange, exchange_twice, exchange_twice⟩ :
    Equiv.Perm Randomness) _ _ (fun s => by rw [exchange_frame]; rfl)

end MemoryProbe.OneFrame
