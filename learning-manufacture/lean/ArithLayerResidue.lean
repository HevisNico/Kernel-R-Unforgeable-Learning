module

public import ArithLayerPrice
public import ArithScore

/-! Apply the nondeterministic bound on a block of consecutive
residues with any fixed public translation. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
namespace CharacterSum
variable {p d S T l : ℕ} [Fact p.Prime]

theorem residue_support (hp : 2^(64*d) < p) (hupp : p ≤ 2^(65*d))
    (a : ZMod p) (D : Recognizes (I := Fin (64*d)) (residueBit a) S T l)
    (hk : 129 ≤ multiplier (64*d) (S+1+4*l)) :
    64*d * Nat.log 2 (64*d/(S+1+4*l)) < 140*T := by
  rw [← Fintype.card_fin (64*d)] at hk ⊢
  refine certificate_lower D (fun _ => by
    rw [residueBit,residue_is_square]; split <;> simp) hk ?_
  intro k b _ hb hs
  rw [Fintype.card_fin] at hs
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
  have hz : DegreeAtMost Four (fun _ : Fin (64*d) → F => (0:F)) :=
    fun _ => ⟨0,fun _ => by simp⟩
  have ha := residue_average ht ht' hp (by unfold limit; positivity) hc a hz
  simp only [Exposure.sign_zero,mul_one] at ha
  have hw : 2^shiftBits k*b ≤ Fintype.card (Fin (64*d)) := by rw [Fintype.card_fin]; exact hs
  exact ⟨panel_dyadic ha hb hw rfl (saving_le hupp hb hs),
    panel_price ha hb hw rfl (saving_le hupp hb hs)⟩

end CharacterSum

end Arithmetic
