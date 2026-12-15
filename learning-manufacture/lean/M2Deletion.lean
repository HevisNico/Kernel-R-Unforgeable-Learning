module

public import M2Fourier

/-! A bound for any returned blocked index, including outputs that are invalid or auxiliary. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {p n e S T : ℕ} [NeZero p] {V G Q Ω : Type}
  [Fintype V] [Fintype G] {δ : ℝ} {f : Vec n → Trit}

structure Template (V G : Type) (e n p : ℕ) [NeZero p] (f : Vec n → Trit) where
  branches : ZMod p → Branch V G
  route : Data e n → ZMod p → Equiv.Perm G
  idx : Vec e ≃ ZMod p
  odd : p % 2 = 1
  localRead : Routed route
  check : ∀ x, Checks branches (route x) (idx (outputs f x))

namespace Template
variable (M : Template V G e n p f)

abbrev net := diagram M.branches

def view (x : Data e n) := M.net.support (rotation (M.route x))

abbrev Solver (Q : Type) := Program M.net.Lesson (Finset M.net.Port) Q

def win (x : Data e n) : M.net.Lesson → Prop
  | .inr (.inr o) => M.net.Safe (rotation (M.route x)) o
  | _ => False

def key : M.net.Lesson → ZMod p
  | .inr (.inr o) => decode M.branches o
  | _ => 0

theorem unique (x : Data e n) : ∃! w, M.net.Repair (rotation (M.route x)) w :=
  (repair M.branches (M.route x) M.odd (M.check x)).1

theorem safe (x : Data e n) (j : M.net.Lesson) :
    (if M.win x j then (1:ℝ) else 0) ≤ payoff (M.key j) (M.idx (outputs f x)) := by
  split
  next h =>
    rcases j with i|o|o
    · exact False.elim h
    · exact False.elim h
    have z := (repair M.branches (M.route x) M.odd (M.check x)).2 o h
    simp [payoff,key,z]
  unfold payoff active
  split <;> norm_num

def success [Fintype Ω] (μ : Law Ω) (P : Ω → M.Solver Q) (answer : Ω → Q → M.net.Lesson)
    (T : ℕ) := ∑ w, μ.weight w * (𝔼 x, if M.win x (answer w ((P w).state (M.view x) T))
      then (1:ℝ) else 0)

theorem deletion [NeZero e] [NeZero n] [Fintype Q] [Fintype Ω] (μ : Law Ω) (P : Ω → M.Solver Q)
    (answer : Ω → Q → M.net.Lesson) (hw : Fintype.card Q ≤ 2^S)
    (pd : 0 ≤ δ) (hard : Hard f S T δ) :
    M.success μ P answer T ≤ baseline p + p*δ := by
  have bound (w : Ω) : (𝔼 x, if M.win x (answer w ((P w).state (M.view x) T)) then
      (1:ℝ) else 0) ≤ baseline p + p*δ := by
    refine le_trans ?_ (payoff_bound M.idx M.odd pd (locality M.branches M.localRead)
      hard (P w) hw (M.key ∘ answer w))
    exact Finset.expect_le_expect fun x _ => M.safe x _
  have g := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (bound w) (μ.pos w)
  rwa [← Finset.sum_mul,μ.total,one_mul] at g

end Template

end ProbeBounds.Time.Deletion
