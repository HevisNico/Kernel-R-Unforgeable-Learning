module

public import M2Compile
public import M2Lower

/-! Linear lesson count and the transfer from data length to the public template size. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Template
variable {e n p : ℕ} [NeZero p] {V G : Type} [Fintype V] [Fintype G] {f : Vec n → Trit}

def length (M : Template V G e n p f) := Fintype.card M.net.Lesson

theorem size (M : Template V G e n p f) :
    p*(2+(Fintype.card V+Fintype.card G)) ≤ M.length ∧
    M.length ≤ 9*(p*(2+(Fintype.card V+Fintype.card G)))+5 := by
  simpa only [length,Eqn,Row,Fintype.card_prod,ZMod.card,Fintype.card_sum,Fintype.card_bool]
    using M.net.cost

end Template

namespace Circuit
variable {e n p h : ℕ} [NeZero p] [NeZero e] [NeZero n] {W R : Type} [Fintype W] [Fintype R]
  {f : Vec n → Trit}

def factor (p e h : ℕ) := 900*p*e*(h+1)+5

theorem linear (M : Template (Signals e W R) (Gates e n W R) e n p f)
    (small : Fintype.card W + Fintype.card R ≤ h*n) :
    n ≤ M.length ∧ M.length ≤ factor p e h*n := by
  have en := Nat.le_mul_of_pos_left n (NeZero.pos e)
  have pe := Nat.le_mul_of_pos_left (e*n) (NeZero.pos p)
  have hn := NeZero.pos n
  have ee := Nat.le_mul_of_pos_right e hn
  have ep := NeZero.pos e
  have z := Nat.mul_le_mul_left e small
  have aux : e*n ≤ 2+(Fintype.card (Signals e W R)+Fintype.card (Gates e n W R)) ∧
      2+(Fintype.card (Signals e W R)+Fintype.card (Gates e n W R)) ≤ 100*(e*(h*n)+e*n) := by
    simp only [Signals,Nodes,ChecksAt,Test,RVar,Cell,Gates,Inputs,RGate,Digit,
      Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_unit,show Fintype.card Trit = 3 from ZMod.card 3]
    simp only [mul_add,mul_comm _ (3:ℕ),mul_comm _ (9:ℕ),mul_comm _ (10:ℕ)] at z ⊢
    constructor <;> nlinarith
  refine ⟨en.trans (pe.trans ((Nat.mul_le_mul_left _ aux.1).trans M.size.1)),M.size.2.trans ?_⟩
  refine (Nat.add_le_add (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left p aux.2))
    (Nat.le_mul_of_pos_right 5 hn)).trans_eq ?_
  unfold factor
  ring

end Circuit

theorem transfer_time {L n S T K : ℕ} {D : ℝ} (hd : 1 ≤ D) (pk : 1 ≤ K) (hs : 1 ≤ S)
    (size : L ≤ K*n) (big : (K:ℝ)*(K+D)*S ≤ L)
    (time : (T:ℝ) ≤ (36*(K:ℝ))⁻¹*L*Real.logb 2 ((L:ℝ)/S)) :
    D*S ≤ n ∧ (T:ℝ) ≤ 1/18*n*Real.logb 2 ((n:ℝ)/S) := by
  have ps : (1:ℝ) ≤ S := by exact_mod_cast hs
  have kp : (1:ℝ) ≤ K := by exact_mod_cast pk
  have u : (L:ℝ) ≤ K*n := by exact_mod_cast size
  have d : ((K:ℝ)+D)*S ≤ n := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ))
    rw [← mul_assoc]
    exact big.trans u
  have v : (K:ℝ) ≤ (n:ℝ)/S := (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_right (by linarith : (K:ℝ) ≤ K+D) (by positivity)).trans d)
  have pp : (0:ℝ) < L := lt_of_lt_of_le (by positivity) big
  have np := kp.trans v
  have l := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) np
  have r : Real.logb 2 ((L:ℝ)/S) ≤ 2*Real.logb 2 ((n:ℝ)/S) := by
    have e := (div_le_div_of_nonneg_right u (by positivity : 0 ≤ (S:ℝ)))
    rw [mul_div_assoc] at e
    have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (e.trans (mul_le_mul_of_nonneg_right v (by positivity)))
    rw [Real.logb_mul (by linarith) (by linarith),← two_mul] at b
    exact b
  refine ⟨(mul_le_mul_of_nonneg_right (by linarith : D ≤ K+D) (by positivity)).trans d,time.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left r (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by positivity : 0 ≤ (36*(K:ℝ))⁻¹)) (by positivity)).trans_eq ?_
  field_simp
  ring

end ProbeBounds.Time.Deletion
