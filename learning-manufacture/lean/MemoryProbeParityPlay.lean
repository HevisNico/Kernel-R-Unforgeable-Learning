import MemoryProbeParityGame
import MemoryProbeParityLimits

/-! # Strategies on the same game

The cut strategy overwrites a fixed set of bridge reports by a constant before
the pin record is sampled. The odd-cycle reader computes the relative bits from
the received word and ignores all pins.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset Real Game

variable {l n : ℕ}

private theorem pinLaw_sum {V : Type} [Fintype V] [DecidableEq V]
    (β : ℝ) (x : V → State) : ∑ t, pinLaw β x t = 1 := by
  have hp (s : State) : ∑ r, pin β s r = 1 := by
    rw [Fintype.sum_option]
    simp [pin, rate]
  unfold pinLaw
  rw [← Fintype.prod_sum (fun i a ↦ pin β (x i) a)]
  simp only [hp, prod_const_one]

private theorem split_noises (η : ℝ) (f : (Edge l n → Bool) → ℝ) :
    (∑ z, noiseLaw η z * f z) =
    ∑ b : Fin n → Bool, noiseLaw η b *
      ∑ z : Fin (n+1) → Fin l → Bool, chainLaw η z *
        f (Sum.elim (fun u ↦ z u.1 u.2) b) := by
  let e := Equiv.sumArrowEquivProdArrow (Site l n) (Fin n) Bool
  rw [← e.symm.sum_comp (fun z ↦ noiseLaw η z * f z), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.curry (Fin (n+1)) (Fin l) Bool)
  intro w
  change noiseLaw η (Sum.elim w b) * f (Sum.elim w b) =
    noiseLaw η b * (chainLaw η (fun i j ↦ w (i,j)) * f (Sum.elim w b))
  rw [noiseLaw, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, chainLaw, cycleLaw, noiseLaw]
  ring

variable (p : Ports l)

def oddReader (rev : Edge l n → Bool) {q : ℝ} (hq : 0 < q ∧ q < 1) :
    Reader (Site l n) (Edge l n) :=
  fun v y ↦ calibrated (readBit p v rev y.1) hq

private theorem fixed_play (η β : ℝ) (v : Site l n) (rev : Edge l n → Bool)
    {q : ℝ} (hq : 0 < q ∧ q < 1) (x : Site l n → State) :
    (∑ z : Edge l n → Bool, noiseLaw η z *
      ∑ t : Site l n → Option State, pinLaw β x t *
        log (4 * (oddReader p rev hq v (frame (src p rev) (dst p rev) x z, t)).q (x v))) =
    ∑ b : Fin n → Bool, noiseLaw η b *
      ∑ z : Fin (n+1) → Fin l → Bool, chainLaw η z *
        log (4 * (calibrated (readBit p v rev (word p rev x z b)) hq).q (x v)) := by
  simp only [oddReader, ← sum_mul, pinLaw_sum, one_mul]
  rw [split_noises]
  rfl
private theorem average_swap {X B : Type} [Fintype X] [Fintype B] (w : B → ℝ)
    (f : X → B → ℝ) :
    (∑ x, ∑ b, w b * f x b) / Fintype.card X / log 2 =
      ∑ b, w b * ((∑ x, f x b) / Fintype.card X / log 2) := by
  rw [sum_comm]
  simp only [← mul_sum, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

/-- At every fixed finite length and sufficiently small δ, the vote is protected
against every legal strategy. Its score is independent of the pin rate. -/
theorem reader_payoff {η δ : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : Odd l)
    (hd : δ * Fintype.card (Site l n) < 1) (β : ℝ) (rev : Edge l n → Bool)
    (A : Attack (Site l n) (Edge l n)) (ha : Legal δ A) (v : Site l n) :
    payoff (src p rev) (dst p rev) η β (oddReader p rev (interior h₀ h₁ hl n)) A v =
      score (meanError η l (n+1)) := by
  have he (x w) : A x w = w := (no_edits hd _ _ (ha x w)).symm
  unfold payoff
  simp_rw [he, fixed_play]
  rw [average_swap]
  change ∑ b, noiseLaw η b * honestGain p η v rev b (interior h₀ h₁ hl n) = _
  simp_rw [honestGain_eq p h₀ h₁ hl]
  rw [← sum_mul]
  change (∑ b : Fin n → Bool, cycleLaw η b) * _ = _
  rw [cycle_sum, one_mul]

/-- A fixed bridge overwrite works simultaneously against all readers and sites. -/
theorem cut_payoff {η β δ : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) (hl : 3 ≤ l)
    (hd : 0 < δ) (hb : 0 ≤ β) (hb' : β ≤ 1) (rev : Edge l n → Bool)
    (c : ℝ) (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ Even l))) :
    Legal δ (erase (V := Site l n) (cut p n δ)) ∧
    ∀ (R : Reader (Site l n) (Edge l n)) (v : Site l n),
      payoff (src p rev) (dst p rev) η β R (erase (cut p n δ)) v ≤
        c + (2 - c) * ((width δ * l : ℕ) * β) := by
  refine ⟨erase_legal _ (cut_legal p hl n hd), ?_⟩
  intro R v
  rw [erase_payoff _ _ _ h₀ h₁.le]
  exact cut_upper h₀ h₁.le hb hb' hd (retained p hl δ rev) v (fun y ↦ R v (pad _ y)) c hc

/-- The uniform fallback gives zero even under arbitrary modifications. -/
theorem fallback_payoff (η β : ℝ) (rev : Edge l n → Bool)
    (A : Attack (Site l n) (Edge l n)) (v : Site l n) :
    payoff (src p rev) (dst p rev) η β (fun _ _ ↦ uniformPrediction) A v = 0 := by
  simp [payoff, uniformPrediction]

end MemoryProbe.Parity.Chain
