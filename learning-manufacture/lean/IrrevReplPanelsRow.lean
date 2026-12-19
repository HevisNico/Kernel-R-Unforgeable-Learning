import IrrevReplSimFamily
import IrrevReplTransPanels

/-! # The panels row of Theorem 1: both directions

Theorem 1 of "What does the graph decide? A replacement theorem for hidden communication on
graphs", row "Panels", with the exact privacy condition `Local.Private k P` of the bridge
formalization and `c = C_1 = 1 - h(p)`. The two directions are proved in separate modules:

* transmission (`IrrevReplTransPanels`): the largest rate that one call of a private device
  transports reliably is `θ C_1`, for the average and for the maximal error;
* simulation (`IrrevReplSimFamily`): one call of any such device is simulated by a one-way
  public-coin protocol of `n (θ C_1 + δ) + log₂ n + 2` bits with total variation error
  `2 · 2^{-c n} + e^{-n/2}`.

`panels_row` states both on one bounded-degree family. The constant `capOne p` of the
simulation is by definition the constant `1 - binEntBits p` of the transmission.
-/

noncomputable section

namespace Irrev.Repl

open Irrev Irrev.Cap Irrev.Bridge

theorem capOne_eq (p : ℝ) : Upper.capOne p = 1 - Upper.binEntBits p := rfl

/-- **Theorem 1, panels row.** On a family of graphs of maximal degree at most `D` and for
`0 < p < 1/2`, the one-call capacity of private devices is `θ C_1` for both error criteria,
and for every `δ > 0` one call of a device that is private at a large enough width is
simulated with `n (θ C_1 + δ) + log₂ n + 2` bits and an error exponentially small in `n`. -/
theorem panels_row {ι : Type} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] {D : ℕ}
    (hD : ∀ i, MaxDegreeLE (G i) D) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    (∀ e : Trans.ErrKind, Trans.oneCallCap G p e = Cap.theta G * Upper.capOne p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      ∀ (i : ι) (P : Config (V i) → Config (V i) → ℝ) (π : Config (V i) → ℝ),
        Upper.IsFlipSystem (G i) R p P π → Local.Private k P → 1 ≤ Fintype.card (V i) →
        ∃ S : Sim.OneWay (Config (V i)) (Config (V i)),
          Real.logb 2 S.M ≤ Fintype.card (V i) * (Cap.theta G * Upper.capOne p + δ) +
            Real.logb 2 (Fintype.card (V i)) + 2 ∧
          ∀ x, Sim.tv (S.out x) (P x) ≤
            2 * 2 ^ (-(c * Fintype.card (V i))) + Real.exp (-(Fintype.card (V i) / 2)) := by
  refine ⟨fun e => ?_, fun δ hδ => ?_⟩
  · rw [Trans.oneCallCap_eq hD hp0 hp e, capOne_eq, mul_comm]
  · obtain ⟨c, hc, h⟩ := Sim.simulation_family hp0 hp.le hδ
    exact ⟨c, hc, fun R => h G D R hD⟩

end Irrev.Repl
