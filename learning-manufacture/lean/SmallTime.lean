module

public import SmallError
public import SmallRank

/-! Correlation against one fixed quartic tensor satisfying the mixed-rank condition. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {k l n a S T : ℕ} {F : Type} [Field F] [Fintype F] {C : Tensor (Fin n) F}
variable (χ : AddChar F ℂ) (hχ : χ ≠ 0)
include hχ

theorem hard (u : Regime k l n a S)
    (rank : Strong C (16*depth k l*panel k l n)) :
    productBound (fun x => χ (form C x)) (unread k l (panel k l n))
      (((2:ℝ)^panel k l n)⁻¹) := by
  intro R B br mr bb mb
  have hd : 2 ≤ depth k l := by unfold depth; have := u.large; omega
  have hb := u.pos
  have hn : 0 < n := lt_of_lt_of_le (by positivity) (Regime.low (k := k) (l := l) (n := n))
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hm,mn,rate,_⟩ := u.bounds
  have dbl := Nat.mul_le_mul_right (panel k l n) (show 2 ≤ 4*(16*depth k l) by omega)
  rw [mul_assoc 4] at dbl
  have h := two_tree_of_rank χ hχ rank br mr bb mb
    (by omega : panel k l n ≤ unread k l (panel k l n)) (by rw [Fintype.card_fin]; exact mn)
    (by omega) dbl (panel k l n)
  dsimp only at h
  rw [Fintype.card_fin] at h
  have inv (d : ℕ) : ((Fintype.card F:ℝ)^d)⁻¹ ≤ ((2:ℝ)^d)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)) d)
  have inner := (add_le_add_right (inv (16*depth k l*panel k l n)) _).trans
    (Sharp.inside (n := n) hd (by omega) u.depth_fit hb (by
      rw [show 8*depth k l+12+(l+12) = shift k l by unfold shift; omega]
      exact Regime.low))
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  exact h.trans ((mul_le_mul (Sharp.overhead hm (by omega) rate)
    inner (by positivity)
      (by positivity)).trans (Sharp.combine hb))

theorem fixed {Q : Type} [Fintype Q] (P : Program (Fin n) F Q) (out : Q → ℂ)
    (unit : ∀ q, ‖out q‖ ≤ 1) (u : Regime k l n a S)
    (rank : Strong C (16*depth k l*panel k l n))
    (hw : Fintype.card Q ≤ 2^S) (cap : T ≤ k*n) :
    ‖𝔼 x, out (P.state x T) * χ (form C x)‖ ≤ ((2:ℝ)^(a+1))⁻¹ := by
  have hk := u.large
  have rn : k^8 ≤ n := u.exponent.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans u.length)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) rn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let _ : NeZero (8*(k+2)) := ⟨by omega⟩
  obtain ⟨B,hB,time⟩ := Sharp.round_blocks (K := k) (t := 1) (by positivity) rn le_rfl
    (by simpa using cap : T ≤ k*1*n)
  rw [mul_one] at time
  have price := cheap hk hn u.scale u.upper time u.bounds.2.2.2
  have g := P.sample_time_bound (sampleSize k l a) B (unread k l (panel k l n)) out hB
    (by omega : 0 < k+2) (L := 8*(k+2)) (by rw [Fintype.card_fin]; exact price)
    unit (fun _ => (χ.norm_apply _).le) (hard χ hχ u rank)
  rw [Fintype.card_fin] at g
  exact g.trans ((add_le_add (sample_error hn u.positive u.exponent u.bounds.2.2.1)
    (records_error hw u.count)).trans_eq (half a))

end ProbeBounds.Time.Small
