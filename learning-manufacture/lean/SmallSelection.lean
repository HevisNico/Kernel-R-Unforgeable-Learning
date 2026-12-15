module

public import SmallChernoff

/-! Select a colouring from sampled visit vectors, independently of the unobserved positions. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {m H n : ℕ}

def test (n m : ℕ) (v : Fin H → Finset J) (c : J → Bool) (b : Bool) :=
  2 * mean n m H ≤ ∑ a, if mono (v a) b c then (1:ℝ) else 0

def select (n m : ℕ) (v : Fin H → Finset J) : J → Bool :=
  if h : ∃ c, ∀ b, test n m v c b then Classical.choose h else fun _ => false

def sample (P : J → Finset I) (x : Fin H → I) := fun j => visits P (x j)

def mistake (P : J → Finset I) (m : ℕ) (cb : (J → Bool) × Bool) (x : Fin H → I) :=
  if 4*m ≤ (missed P cb.2 cb.1).card then ¬test (Fintype.card I) m (sample P x) cb.1 cb.2
  else (missed P cb.2 cb.1).card < m ∧ test (Fintype.card I) m (sample P x) cb.1 cb.2

variable {P : J → Finset I}

omit [Nonempty I] [DecidableEq J] in
theorem test_iff (x : Fin H → I) (c : J → Bool) (b : Bool) :
    test (Fintype.card I) m (sample P x) c b ↔
      2 * mean (Fintype.card I) m H ≤ hits (missed P b c) x := by
  unfold test hits
  suffices e : (∑ a, if mono (sample P x a) b c then (1:ℝ) else 0) =
      ∑ a, if x a ∈ missed P b c then (1:ℝ) else 0 by rw [e]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases u : mono (visits P (x a)) b c <;> simp [missed,sample,u]

omit [DecidableEq J] in
theorem mistake_bound (cb : (J → Bool) × Bool) :
    prob (fun x : Fin H → I => mistake P m cb x) ≤ Real.exp (-mean (Fintype.card I) m H / 3) := by
  by_cases a : 4*m ≤ (missed P cb.2 cb.1).card
  · simpa only [mistake,a,ite_true,test_iff] using
      (lower (H := H) (missed P cb.2 cb.1) a)
  by_cases b : (missed P cb.2 cb.1).card < m
  · simpa only [mistake,a,ite_false,b,true_and,test_iff] using
      (upper (H := H) (missed P cb.2 cb.1) b.le)
  rw [Sampling.indicator]
  simp [mistake,a,b]; positivity

omit [Nonempty I] in
theorem cover (witness : ∃ c, keep P (4*m) c) (x : Fin H → I)
    (bad : ¬ keep P m (select (Fintype.card I) m (sample P x))) :
    ∃ cb, mistake P m cb x := by
  by_contra! h
  obtain ⟨c,hc⟩ := witness
  have good (b : Bool) : test (Fintype.card I) m (sample P x) c b := by
    have big : 4*m ≤ (missed P b c).card := by cases b; exact hc.2; exact hc.1
    simpa [mistake,big] using h (c,b)
  let d := select (Fintype.card I) m (sample P x)
  have ok : ∀ b, test (Fintype.card I) m (sample P x) d b := by
    have e : ∃ y, ∀ b, test (Fintype.card I) m (sample P x) y b := ⟨c,good⟩
    unfold d select
    rw [dite_eq_left e]
    exact Classical.choose_spec e
  have bound (b : Bool) : m ≤ (missed P b d).card := by
    by_contra! low
    apply h (d,b)
    rw [mistake,ite_eq_right (by dsimp; omega)]
    exact ⟨low,ok b⟩
  exact bad ⟨bound true,bound false⟩

def failure (n r m H : ℕ) := (2:ℝ)^r * 2 * Real.exp (-mean n m H / 3)

theorem selection (witness : ∃ c, keep P (4*m) c) :
    prob (fun x : Fin H → I => ¬keep P m (select (Fintype.card I) m (sample P x))) ≤
      failure (Fintype.card I) (Fintype.card J) m H := by
  refine (Sampling.union_bound _ _ (cover witness)).trans ?_
  refine (Finset.sum_le_sum fun cb _ => mistake_bound (P := P) (m := m) (H := H) cb).trans_eq ?_
  simp [failure]

theorem witness {B D L : ℕ} [NeZero L] (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D)
    (small : Sharp.penalty (Fintype.card I) (Fintype.card J) B D (4*m) L < 1) :
    ∃ c, keep P (4*m) c := by
  by_contra! h
  have a := (Sharp.saved_bounds (H := L) cap hd (4*m)).1
  simp [Sharp.saved,h] at a
  linarith

end ProbeBounds.Time.Small
