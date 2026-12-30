import MemoryProbeBound
import MemoryProbeCertificate

/-!
# A single-probe certificate for a uniform group difference

*When can one network certify a memory law for all networks?*, 30 December
2026, PR #165, Theorem 1(i) ↔ (ii). The graph consists of directed edges
with at most one direction per pair. Its orientation is arbitrary.

`theorem1` uses the full channel and positive marginal. `theorem1_likelihood`
uses the equivalent normalized likelihoods. Total correlation is the KL
divergence in bits from the product of marginals. Independent dummy letters
on nonedges complete the word to a function on all ordered pairs. They
have likelihood ratio one. The converse works on every connected probe.

See also `MemoryProbe.Twist.three_colour_obstruction` for the sharpness
example after independent recodings. The adversarial game in part (iii)
is a separate assertion.
-/

namespace MemoryProbe

noncomputable section

open Finset
open Real (logb)

variable {V X Y : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype X] [Nonempty X] [Fintype Y]
    {E : Finset (V × V)} {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

/-- The simultaneous-frame test on a probe of chromatic number at least four. -/
theorem theorem1_likelihood (B : Balanced π μ L)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j) :
    tcBits E π μ L = rank E * logb 2 (scale π μ L) ↔
      DifferenceModel π (fun x z y => μ y * L x z y) := by
  rw [saturated_iff B (fun i h => asym i i h h) conn]
  exact ⟨difference_of_saturated B asym conn hχ, saturated_of_difference B⟩

/-- The scale of a channel, as defined on page 2. -/
def kappa (π : X → ℝ) (μ : Y → ℝ) (W : X → X → Y → ℝ) : ℝ :=
  ∑ a, π a * ∑ b, π b * ∑ y, W a b y ^ 2 / μ y

/-- Theorem 1(i) ↔ (ii) in the original channel parameters. -/
theorem theorem1 (W : X → X → Y → ℝ)
    (hp : ∀ a, 0 < π a) (hp1 : ∑ a, π a = 1)
    (hq : ∀ y, 0 < μ y) (hq1 : ∑ y, μ y = 1)
    (hw : ∀ a b y, 0 ≤ W a b y) (hw1 : ∀ a b, ∑ y, W a b y = 1)
    (hs : ∀ a y, ∑ b, π b * W a b y = μ y)
    (ht : ∀ b y, ∑ a, π a * W a b y = μ y)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j) :
    tcBits E π μ (fun a b y => W a b y / μ y) = rank E * logb 2 (kappa π μ W) ↔
      DifferenceModel π W := by
  let R := fun a b y => W a b y / μ y
  have undo (a b y) : μ y * R a b y = W a b y := mul_div_cancel₀ _ (hq y).ne'
  have B : Balanced π μ R := by
    refine ⟨hp, hp1, hq, hq1, fun a b y => div_nonneg (hw a b y) (hq y).le, ?_, ?_, ?_⟩
    · simp [undo, hw1]
    · intro a y
      simp only [R, ← mul_div_assoc, ← sum_div, hs, div_self (hq y).ne']
    intro b y
    simp only [R, ← mul_div_assoc, ← sum_div, ht, div_self (hq y).ne']
  have eq : scale π μ R = kappa π μ W := by
    have term (a b y) : μ y * R a b y ^ 2 = W a b y ^ 2 / μ y := by
      rw [sq, ← mul_assoc, undo, sq, mul_div_assoc]
    simp only [scale, kappa, term]
  rw [← eq, theorem1_likelihood B asym conn hχ]
  simp only [undo]

end

end MemoryProbe
