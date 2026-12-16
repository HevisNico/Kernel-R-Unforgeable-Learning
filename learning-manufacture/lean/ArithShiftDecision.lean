module

public import ArithShiftLower

/-! Embed an ordinary bit program with zero polynomial budget.
Its output on every binary word is unchanged. This gives the main
time lower bound for testing quadratic residuosity unconditionally. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure hiding budget
open Polynomial
namespace CharacterSum
open ProbeBounds.Time Interleaved
variable {n p S T : ℕ} [Fact p.Prime] {I Q Ω : Type} [Fintype Q] [Fintype Ω]

def ordinary (P : Program I F Q) : Interleaved I Q where
  start := P.start
  asks _ _ _ := false
  address t q _ := P.query t q
  question _ _ _ _ := 0
  degree _ _ _ _ := ⟨0,fun _ => by simp⟩
  step t q _ := P.step t q

omit [Fintype Q] in
theorem ordinary_run (P : Program I F Q) (x : I → F) :
    ((ordinary P).run 0 T x).1 = P.state x T := by
  let M := (ordinary P).machine 0 ((ordinary P).truth (T := T) x)
  suffices ∀ t, (M.state x t).1 = P.state x t from this T
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.state,Program.state,← ih]
    simp [M,machine,advance,ordinary]

theorem residue_lower (hp : 2^n < p) (hp' : p < 2^(n+1))
    (P : Ω → Program (Fin (n+1)) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 130 ≤ multiplier n S) (hS : 0 < S) (hd : Fintype.card Q ≤ 2^S)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : 38/((multiplier n S - 1 : ℕ):ℝ) <
      |(∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ)|) :
    n * Nat.log 2 (n/S) < 280*T := by
  have he : budget n S 0 = S := by simp [budget]
  have hh : ∀ c x, (ordinary (P c)).paid 0 T x ≤ T := fun _ _ => Nat.sub_le _ _
  rw [← he] at hS
  have hu' := interleaved_lower hp hp' (fun c => ordinary (P c)) (fun c s => out c s.1)
    (fun c s => unit c _) hS (by rw [he]) hk hd hh μ hu hμ
  rw [he] at hu'
  apply hu'
  simpa only [Interleaved.score,ordinary_run,residueScore] using ha

end CharacterSum

end Arithmetic
