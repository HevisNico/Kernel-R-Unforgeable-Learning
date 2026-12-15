module

public import M2Size

/-! Safe deletion with linear-size public templates compiled from a ternary circuit. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {ε : ℝ} {e p n K : ℕ}

def labels (e : ℕ) : Vec e ≃ ZMod (3^e) :=
  Fintype.equivOfCardEq (by simp [Vec,Trit,ZMod.card])

theorem odd_power (e : ℕ) : 3^e % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ]; omega

theorem copies (he : 0 < ε) : ∃ e : ℕ, 0 < e ∧ baseline (3^e) < 1/2+ε := by
  obtain ⟨e,h⟩ := exists_nat_gt (1/ε)
  have pe : 0 < e := by exact_mod_cast lt_trans (by positivity : 0 < 1/ε) h
  have v : (e:ℝ) ≤ ↑(3^e : ℕ) := by
    exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) e))
  refine ⟨e,pe,?_⟩
  apply add_lt_add_right
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact ((div_lt_iff₀ he).mp h).trans_le (mul_le_mul_of_nonneg_right (by linarith) he.le)

namespace Template
variable [NeZero p] {V G : Type} [Fintype V] [Fintype G] {f : Vec n → Trit}

def Lower (M : Template V G e n p f) (ε b R : ℝ) :=
  ∀ {S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω] (μ : Law Ω)
    (P : Ω → M.Solver Q) (answer : Ω → Q → M.net.Lesson),
    1 ≤ S → Fintype.card Q ≤ 2^S → R*S ≤ M.length → 1/2+ε ≤ M.success μ P answer T →
      b*M.length*Real.logb 2 ((M.length:ℝ)/S) < T

theorem lower (pk : 1 ≤ K) (gap : baseline p < 1/2+ε) :
    ∃ b R : ℝ, 0 < b ∧ 0 < R ∧
      ∀ {n e : ℕ} [NeZero e] [NeZero n] {C : Tensor (Fin n) Trit}
        {V G : Type} [Fintype V] [Fintype G] (M : Template V G e n p (form C)),
        Good C → M.length ≤ K*n → M.Lower ε b R := by
  let δ := (1/2+ε-baseline p)/(2*p)
  have pp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have pd : 0 < δ := div_pos (by linarith) (by positivity)
  have small : baseline p + p*δ < 1/2+ε := by
    have d : (p:ℝ)*δ = (1/2+ε-baseline p)/2 := by unfold δ; field_simp
    linarith
  obtain ⟨D,hd,h⟩ := hardness δ pd
  refine ⟨(36*(K:ℝ))⁻¹,(K:ℝ)*(K+D),by positivity,by positivity,?_⟩
  intro n e _ _ C V G _ _ M good size S T Q Ω _ _ μ P ans hs hw big high
  by_contra! time
  obtain ⟨len,cap⟩ := transfer_time hd pk hs size big time
  exact small.not_ge (high.trans (M.deletion μ P ans hw pd.le (h good hs len cap)))

end Template

theorem safe_deletion_reduction (h : ℕ) (he : 0 < ε) :
    ∃ e K : ℕ, 0 < e ∧ ∃ b R : ℝ, 0 < b ∧ 0 < R ∧
      ∀ {n : ℕ} [NeZero n] {C : Tensor (Fin n) Trit} {W A : Type} [Fintype W] [Fintype A]
        (P : Circuit n W A), Good C → P.Computes (form C) →
        Fintype.card W + Fintype.card A ≤ h*n →
        ∃ M : Template (Circuit.Signals e W A) (Circuit.Gates e n W A) e n (3^e) (form C),
          n ≤ M.length ∧ M.length ≤ K*n ∧ M.Lower ε b R := by
  obtain ⟨e,pe,gap⟩ := copies he
  let _ : NeZero e := ⟨pe.ne'⟩
  let K := Circuit.factor (3^e) e h
  obtain ⟨b,R,pb,pr,lo⟩ := Template.lower (show 1 ≤ K by unfold K Circuit.factor; omega) gap
  refine ⟨e,K,pe,b,R,pb,pr,?_⟩
  intro n _ C W A _ _ P good correct small
  let M := P.compile (labels e) (odd_power e) correct
  have sz := Circuit.linear M small
  exact ⟨M,sz.1,sz.2,lo M good sz.2⟩

end ProbeBounds.Time.Deletion
