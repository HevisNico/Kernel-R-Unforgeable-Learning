module

public import ArithWidth

/-! The arithmetic time–space estimate for arbitrary finite independent
coin laws. Each tape can choose its own transitions and its own output map. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q Ω : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  {S T k b : ℕ} {f : (I → F) → ℝ}

def error (k b : ℕ) := 2*Real.exp (-(exponent k)) + 1/Real.sqrt ((2:ℝ)^b)

theorem direct_time (P : Program I F Q) (out : Q → ℝ)
    (unit : ∀ q, |out q| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (hard : Tests (Fintype.card I/2^(k+1)) f (1/2^b)) :
    |𝔼 x, f x * out (P.state x T)| ≤ error k b := by
  let r := 2^(4*k)
  have hr : r = 2^(4*k) := rfl
  have hp : 0 < r := by rw [hr]; positivity
  obtain ⟨hl,_,hs⟩ := program_scale hk hS hn hr hb
  obtain ⟨B,hB,hT,ha,hu⟩ := blocks (by omega : 0 < k) hp hl
  refine (padded_bound P out unit hf hard hB hp ha (v := deviation (Fintype.card I) k)
    (by unfold deviation; positivity) (floor_deviation rfl) (ht.trans hT)).trans ?_
  exact add_le_add (failure_bound (by omega) hr hB hu) (states hw hs)

theorem random_time (P : Ω → Program I F Q) (out : Ω → Q → ℝ)
    (unit : ∀ c q, |out c q| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ Fintype.card I)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (hard : Tests (Fintype.card I/2^(k+1)) f (1/2^b))
    (μ : Ω → ℝ) (hp : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, f x * out c ((P c).state x T)| ≤ error k b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (show
    ∑ c, μ c * error k b = error k b by rw [← sum_mul,hμ,one_mul]).le)
  apply sum_le_sum
  intro c _
  rw [abs_mul,abs_of_nonneg (hp c)]
  exact mul_le_mul_of_nonneg_left (direct_time _ _ (unit c) hf hk hS hn hw ht hb hard) (hp c)

end Arithmetic
