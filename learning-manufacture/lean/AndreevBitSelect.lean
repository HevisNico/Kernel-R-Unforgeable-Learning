module

public import AndreevBitTests

/-! # Counting and taking a prescribed number of marked residues

The order is by least nonnegative representative. A point is kept if
it is marked and strictly fewer than k earlier points are marked.
-/

@[expose] public section
namespace Andreev.BitProgram
open Finset

def count (n : ℕ) (f : ℕ → Bool) := ∑ i ∈ range n, if f i then 1 else 0
def take (k : ℕ) (f : ℕ → Bool) (x : ℕ) := f x && decide (count x f < k)

theorem count_step (n : ℕ) (f : ℕ → Bool) :
    count (n+1) f = count n f + if f n then 1 else 0 := sum_range_succ _ _

theorem count_le (n : ℕ) (f : ℕ → Bool) : count n f ≤ n := by
  rw [count, ← card_filter]
  exact (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem count_take (n k : ℕ) (f : ℕ → Bool) :
    count n (take k f) = min k (count n f) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_step, count_step, ih]
    simp only [take, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : f n = true
    · simp only [h, true_and, ite_true]
      split <;> omega
    · simp [h]

variable {A : Type} [Width A] {n k : A → ℕ} {f : A × ℕ → Bool}

open Fast in
theorem Fast.count' (hn : Fast n) (hf : Fast f) :
    Fast (fun x => count (n x) fun i => f (x,i)) := by
  let body : A × ℕ × ℕ → ℕ := fun x => x.2.2 + if f (x.1,x.2.1) then 1 else 0
  have work : Fast body := (snd.comp snd).add
    ((hf.comp (fst.pair (fst.comp snd))).pick (constNat 1) zero)
  exact bounded hn zero work hn (fun x i => count i fun j => f (x,j))
    (fun _ => by simp [count]) (fun _ _ _ => (count_step _ _).symm)
    (fun _ _ hi => (count_le _ _).trans hi)

open Fast in
theorem Fast.take' (hk : Fast k) (hf : Fast f) :
    Fast (fun x : A × ℕ => take (k x.1) (fun i => f (x.1,i)) x.2) :=
  hf.and ((snd.count' (hf.comp ((fst.comp fst).pair snd))).lt (hk.comp fst))

variable {p : ℕ} [NeZero p]

def select (p : ℕ) [NeZero p] (f : ℕ → Bool) : Finset (ZMod p) :=
  univ.filter fun i => f i.val = true

theorem mem_select (f : ℕ → Bool) (x : ZMod p) :
    x ∈ select p f ↔ f x.val = true := by simp [select]

theorem select_count (p : ℕ) [NeZero p] (f : ℕ → Bool) :
    (select p f).card = count p f := by
  rw [select, card_filter, ← (ZMod.finEquiv p).toEquiv.sum_comp, count,
    ← Fin.sum_univ_eq_sum_range (fun i => if f i then 1 else 0)]
  apply sum_congr rfl
  intro i _
  change (if f (ZMod.finEquiv p i).val then 1 else 0) = _
  rw [fin_value]

theorem select_take (p k : ℕ) [NeZero p] (f : ℕ → Bool) :
    select p (take k f) ⊆ select p f ∧
      (select p (take k f)).card = min k (select p f).card := by
  constructor
  · intro x hx
    exact (mem_select _ _).mpr (Bool.and_eq_true _ _ |>.mp ((mem_select _ _).mp hx)).1
  · rw [select_count, select_count, count_take]

end Andreev.BitProgram
