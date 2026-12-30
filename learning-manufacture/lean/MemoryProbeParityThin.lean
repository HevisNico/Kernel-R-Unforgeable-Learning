import MemoryProbeParityValue

/-! # Thinning a pin record

To read at rate γβ when the given pin rate is β, independently keep each
revealed site with probability γ. The proof works for each latent assignment,
noise word and attack. It uses that the attack has already acted before the
pins are sampled.
-/

noncomputable section

namespace MemoryProbe.Parity.Game

open Finset Real

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def toss (γ : ℝ) (b : Bool) : ℝ := if b then γ else 1 - γ

def maskLaw (γ : ℝ) (m : V → Bool) : ℝ := ∏ v, toss γ (m v)

omit [DecidableEq V] in
theorem maskLaw_nonneg {γ : ℝ} (h : γ ∈ Set.Icc (0 : ℝ) 1) (m : V → Bool) :
    0 ≤ maskLaw γ m :=
  prod_nonneg fun _ _ ↦ ite_nonneg h.1 (sub_nonneg.mpr h.2)

theorem maskLaw_sum (V : Type) [Fintype V] [DecidableEq V] (γ : ℝ) :
    ∑ m : V → Bool, maskLaw γ m = 1 := by
  unfold maskLaw
  rw [← Fintype.prod_sum (fun (_ : V) a ↦ toss γ a)]
  simp [toss]

def thin (m : V → Bool) (t : V → Option State) (i : V) :=
  if m i then t i else none

private theorem thin_site (β γ : ℝ) (x : State) (r : Option State) :
    (∑ p : Bool × Option State, if (if p.1 then p.2 else none) = r then
      toss γ p.1 * pin β x p.2 else 0) = pin (γ * β) x r := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r with
  | none =>
    simp [pin, rate, toss]
    ring
  | some a =>
    by_cases h : a = x <;> simp [pin, rate, toss, h]

private theorem thin_mass (β γ : ℝ) (x : V → State) (r : V → Option State) :
    (∑ m : V → Bool, ∑ t : V → Option State,
      if thin m t = r then maskLaw γ m * pinLaw β x t else 0) = pinLaw (γ * β) x r := by
  let f := fun (i : V) (p : Bool × Option State) ↦
    if (if p.1 then p.2 else none) = r i then toss γ p.1 * pin β (x i) p.2 else 0
  have he (m : V → Bool) (t : V → Option State) :
      (if thin m t = r then maskLaw γ m * pinLaw β x t else 0) =
        ∏ i, f i (m i, t i) := by
    split
    · rename_i h
      rw [maskLaw, pinLaw, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact (ite_eq_left (show (if m i then t i else none) = r i from congrFun h i)).symm
    · rename_i h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp_rw [he]
  have hw : (∏ i, ∑ p, f i p) = pinLaw (γ * β) x r :=
    prod_congr rfl (fun i _ ↦ thin_site β γ (x i) (r i))
  refine Eq.trans ?_ hw
  rw [Fintype.prod_sum f, ← Fintype.sum_prod_type']
  exact (Equiv.arrowProdEquivProdArrow V (fun _ ↦ Bool)
    (fun _ ↦ Option State)).symm.sum_comp (fun a ↦ ∏ i, f i (a i))

/-- The probability law of the thinned record agrees with that at rate γβ. -/
theorem thin_sum (β γ : ℝ) (x : V → State) (g : (V → Option State) → ℝ) :
    (∑ m : V → Bool, maskLaw γ m * ∑ t, pinLaw β x t * g (thin m t)) =
      ∑ r, pinLaw (γ * β) x r * g r := by
  simp_rw [← thin_mass β γ x]
  simp only [sum_mul, ite_mul, zero_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := (univ : Finset (V → Option State))) (t := (univ : Finset (V → Bool)))]
  apply sum_congr rfl
  intro m _
  rw [sum_comm (s := (univ : Finset (V → Option State))) (t := (univ : Finset (V → Option State)))
    (f := fun r t ↦ if thin m t = r then maskLaw γ m * (pinLaw β x t * g r) else 0)]
  simp only [Fintype.sum_ite_eq]

/-- Deterministic reader selected by a private mask. -/
def masked (m : V → Bool) (R : Reader V E) : Reader V E :=
  fun i y ↦ R i (y.1, thin m y.2)

private theorem average_comm {X Y : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (f : X → Y → ℝ) :
    ∑ a, w a * ∑ b, f a b = ∑ b, ∑ a, w a * f a b := by
  simp only [mul_sum]
  rw [sum_comm]

private theorem through_div {X : Type} [Fintype X] (w : X → ℝ) (f : X → ℝ) (d : ℝ) :
    (∑ a, w a * (f a / d)) = (∑ a, w a * f a) / d := by
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]

theorem masked_payoff (src dst : E → V) (η β γ : ℝ) (R : Reader V E) (A : Attack V E) (v : V) :
    ∑ m, maskLaw γ m * payoff src dst η β (masked m R) A v =
      payoff src dst η (γ * β) R A v := by
  unfold payoff
  rw [through_div, through_div, average_comm]
  congr 2
  apply sum_congr rfl
  intro x _
  rw [average_comm]
  apply sum_congr rfl
  intro z _
  simp only [mul_left_comm (maskLaw γ _) (noiseLaw η _), ← mul_sum]
  exact congrArg (noiseLaw η z * ·) (thin_sum β γ x
    (fun t ↦ log (4 * (R v (A x (frame src dst x z), t)).q (x v))))

end MemoryProbe.Parity.Game
