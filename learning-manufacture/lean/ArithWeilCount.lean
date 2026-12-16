module

public import ArithWeilShort

/-! A homogeneous system yields simultaneous high multiplicity at all the points of a quadratic level. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
open CharacterSum (Key initial)
variable {K : Type} [Field K] {q B m : ℕ}
variable {p n r D : ℕ} [Fact p.Prime] [CharP K p]
open BinarySum (solve applyRow count_roots mult)

theorem count [Fintype K] {g : K[X]} (hf : (X*g).natDegree ≤ m) (hg : g.eval 0 ≠ 0)
    (hq : q = p^n) (hD : D ≤ q) (hd : D*(q/2+B+D*m+1) < 2*(B*(q/2)))
    (s : Finset K) (b v : K)
    (hc : ∀ x ∈ s, x^q = x+b ∧ (X*g).eval x ≠ 0 ∧ (X*g).eval x ^ (q/2) = v) :
    s.card*D ≤ q*(B+m+1) := by
  have hn : X*g ≠ 0 := mul_ne_zero X_ne_zero (by intro h; simp [h] at hg)
  choose Q hQ he using fun r : Fin D => fun a : Key q B =>
    short_column hf hn hq (r.isLt.trans_le hD) b v a
  let L := q/2+B+D*m+1
  have hl (r : Fin D) (a) : (Q r a).natDegree < L := by
    have := Nat.mul_le_mul_right m r.isLt.le
    exact (hQ r a).trans_lt (by unfold L; omega)
  obtain ⟨w,hw,hw'⟩ := solve Q hl (by
    simp only [Key,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact hd)
  refine (count_roots (auxiliary (X*g) w) s ?_).trans (auxiliary_degree hf w)
  intro x hx
  obtain ⟨hb,hz,hu⟩ := hc x hx
  have hpos : 0 < q := hq.symm ▸ pow_pos (Fact.out : p.Prime).pos n
  refine mult (auxiliary_ne hpos hg hw) ?_
  intro r hr
  have hh : (X*g).eval x ^ r * eval x (hasseDeriv r (auxiliary (X*g) w)) =
      eval x (applyRow (Q ⟨r,hr⟩) w) := by
    rw [auxiliary,map_sum,eval_finsetSum,mul_sum,applyRow,eval_finsetSum]
    apply sum_congr rfl
    intro a _
    have h := he ⟨r,hr⟩ a x hb hu
    rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]
    simp only [eval_mul,eval_C] at h ⊢
    rw [mul_left_comm,h]
  rw [hw',eval_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hz)

end Arithmetic.Weil
