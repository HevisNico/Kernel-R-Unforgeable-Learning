module

public import ArithShiftSavings
public import ArithGate

/-! The resulting two-tree test holds for every offset and every
degree-four polynomial twist, uniformly in the public prime. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
open ProbeBounds
variable {p d k b : ℕ} [Fact p.Prime]

theorem twisted (hp : 2^(64*d) < p) (hupp : p ≤ 2^(65*d))
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ 64*d) (a : ZMod p) :
    Twisted (I := Fin (64*d)) (Fintype.card (Fin (64*d))/2^(k+1)) (residueBit a) (1/2^b) := by
  have hh : 0 < 64*d := lt_of_lt_of_le (by positivity) hs
  have ht : 1024 ≤ (2^(16*d))^2 := by
    rw [← pow_mul]
    exact (show 1024 = 2^10 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : ((2^(16*d))^2)^2 ≤ p := by
    rw [← pow_mul,← pow_mul,show 16*d*(2*2) = 64*d by omega]
    exact hp.le
  have hc : DigitBudget p (64*d) b (limit b d) := by
    unfold limit
    simpa only [Nat.cast_ofNat] using (sparse_budget (b := b) hp)
  have hM : Fintype.card (Panel (Fin (64*d)) b) = (64*d).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have hi := (Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)).trans hs
  have : Nonempty (Panel (Fin (64*d)) b) :=
    Fintype.card_pos_iff.mp (hM.symm ▸ Nat.choose_pos hi)
  intro q hq
  exact panel_dyadic (residue_average ht ht' hp (by unfold limit; positivity) hc a hq)
    hb (by rw [Fintype.card_fin]; exact hs) rfl (saving_le hupp hb hs)

end CharacterSum

end Arithmetic
