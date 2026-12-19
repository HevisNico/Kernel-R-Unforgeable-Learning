import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Path sums of a finite Markov chain with step-dependent kernels

Elementary bookkeeping for "A single change" (Theorem 7, eq. (14)). A path with `n` steps is
`ω : Fin (n + 1) → Ω`; the kernel used at step `t` is `A t`, indexed by `t : ℕ`, so that a single
changed step is `fun t => if t = j then K else P`. Step `e : Fin n` is the edge
`(ω e.castSucc, ω e.succ)`.

* `pathW π A n ω = π (ω 0) * ∏ t, A t (ω t) (ω (t + 1))` is the path weight.
* `fwd π A n` is the law of the last site, propagated step by step; `sum_pathW_mul_last` says that
  the path sum of a function of the last site is its `fwd`-average.
* `twist A e h` multiplies the kernel at step `e` by an edge function `h`; this turns path sums of
  edge functions into `fwd` computations (`pathW_twist`).
* `sum_pathW_edge`: under stochastic, `π`-preserving kernels the pair at step `e` has law
  `π x * A e x y`.
* `sum_pathW_edge_mul_edge_eq_zero`: if `h` is centred under the kernel of step `j`, then the path
  sum of `f (edge i) * h (edge j)` vanishes for every earlier step `i < j` (Markov property).
-/

namespace Irrev.Repl.Single

open Finset

variable {Ω : Type*}

/-- Weight of a path with `n` steps, initial weights `π`, kernel `A t` at step `t`. -/
def pathW (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (n : ℕ) (ω : Fin (n + 1) → Ω) : ℝ :=
  π (ω 0) * ∏ t : Fin n, A t (ω t.castSucc) (ω t.succ)

/-- The kernel family with step `j` multiplied by the edge function `h`. -/
def twist (A : ℕ → Ω → Ω → ℝ) (j : ℕ) (h : Ω → Ω → ℝ) : ℕ → Ω → Ω → ℝ :=
  fun t x y => if t = j then A t x y * h x y else A t x y

theorem pathW_snoc (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (n : ℕ) (ω : Fin (n + 1) → Ω) (y : Ω) :
    pathW π A (n + 1) (Fin.snoc ω y : Fin (n + 2) → Ω) =
      pathW π A n ω * A n (ω (Fin.last n)) y := by
  unfold pathW
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc ω y : Fin (n + 2) → Ω) 0 = ω 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc, h0,
    Fin.val_castSucc, Fin.val_last]
  ring

theorem pathW_twist (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) {n : ℕ} (e : Fin n) (h : Ω → Ω → ℝ)
    (ω : Fin (n + 1) → Ω) :
    pathW π (twist A e h) n ω = pathW π A n ω * h (ω e.castSucc) (ω e.succ) := by
  unfold pathW twist
  have key : ∀ t : Fin n,
      (if (t : ℕ) = e then A t (ω t.castSucc) (ω t.succ) * h (ω t.castSucc) (ω t.succ)
        else A t (ω t.castSucc) (ω t.succ)) =
      A t (ω t.castSucc) (ω t.succ) * (if t = e then h (ω t.castSucc) (ω t.succ) else 1) := by
    intro t
    by_cases hte : t = e
    · simp [hte]
    · have : (t : ℕ) ≠ e := fun h' => hte (Fin.ext h')
      simp [hte, this]
  rw [Finset.prod_congr rfl (fun t _ => key t), Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  ring

variable [Fintype Ω]

/-- Weights of the last site after `n` steps. -/
def fwd (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => π
  | n + 1 => fun y => ∑ x, fwd π A n x * A n x y

theorem sum_pi_snoc (n : ℕ) (f : (Fin (n + 2) → Ω) → ℝ) :
    ∑ ω, f ω = ∑ ω : Fin (n + 1) → Ω, ∑ y, f (Fin.snoc ω y) := by
  rw [← (Fin.snocEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem sum_pathW_mul_last (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (n : ℕ) (g : Ω → ℝ) :
    ∑ ω, pathW π A n ω * g (ω (Fin.last n)) = ∑ y, fwd π A n y * g y := by
  induction n generalizing g with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Ω).symm.sum_comp]
    simp [pathW, fwd]
  | succ n ih =>
    rw [sum_pi_snoc]
    simp only [pathW_snoc, Fin.snoc_last]
    have h := ih (fun x => ∑ y, A n x y * g y)
    simp only [Finset.mul_sum] at h
    calc ∑ ω : Fin (n + 1) → Ω, ∑ y, pathW π A n ω * A n (ω (Fin.last n)) y * g y
        = ∑ ω : Fin (n + 1) → Ω, ∑ y, pathW π A n ω * (A n (ω (Fin.last n)) y * g y) := by
          simp only [mul_assoc]
      _ = ∑ x, ∑ y, fwd π A n x * (A n x y * g y) := h
      _ = ∑ y, fwd π A (n + 1) y * g y := by
          rw [Finset.sum_comm]
          simp only [fwd, Finset.sum_mul, mul_assoc]

theorem sum_pathW (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (n : ℕ) :
    ∑ ω, pathW π A n ω = ∑ y, fwd π A n y := by
  simpa using sum_pathW_mul_last π A n (fun _ => 1)

theorem fwd_congr (π : Ω → ℝ) {A B : ℕ → Ω → Ω → ℝ} (k : ℕ) (hAB : ∀ t, t < k → A t = B t) :
    fwd π A k = fwd π B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (fun t ht => hAB t (Nat.lt_succ_of_lt ht))
    have h2 := hAB k (Nat.lt_succ_self k)
    funext y
    simp only [fwd, h1, h2]

theorem fwd_eq_of_preserve (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (k : ℕ)
    (hpres : ∀ t, t < k → ∀ y, ∑ x, π x * A t x y = π y) : fwd π A k = π := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (fun t ht => hpres t (Nat.lt_succ_of_lt ht))
    funext y
    simp only [fwd, h1]
    exact hpres k (Nat.lt_succ_self k) y

theorem sum_fwd_succ (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) (n : ℕ) :
    ∑ y, fwd π A (n + 1) y = ∑ x, fwd π A n x * ∑ y, A n x y := by
  simp only [fwd, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_fwd_of_stoch (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (hst : ∀ t, k ≤ t → t < n → ∀ x, ∑ y, A t x y = 1) :
    ∑ y, fwd π A n y = ∑ y, fwd π A k y := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [sum_fwd_succ, ← ih (fun t h1 h2 => hst t h1 (Nat.lt_succ_of_lt h2))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hst n hkn (Nat.lt_succ_self n) x, mul_one]

/-- Law of one edge: under stochastic kernels that preserve `π` before step `e`, the pair at
step `e` has weights `π x * A e x y`. -/
theorem sum_pathW_edge (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) {n : ℕ} (e : Fin n)
    (h : Ω → Ω → ℝ) (hst : ∀ t x, ∑ y, A t x y = 1)
    (hpres : ∀ t, t < (e : ℕ) → ∀ y, ∑ x, π x * A t x y = π y) :
    ∑ ω, pathW π A n ω * h (ω e.castSucc) (ω e.succ) = ∑ x, ∑ y, π x * A e x y * h x y := by
  simp only [← pathW_twist]
  rw [sum_pathW, sum_fwd_of_stoch π (twist A e h) (k := (e : ℕ) + 1) e.isLt, sum_fwd_succ]
  · have hf : fwd π (twist A e h) e = π := by
      rw [fwd_congr π (B := A) (e : ℕ) (fun t ht => ?_)]
      · exact fwd_eq_of_preserve π A e hpres
      · funext x y
        simp [twist, ht.ne]
    rw [hf]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [twist, Finset.mul_sum, mul_assoc]
  · intro t ht _ x
    have : t ≠ (e : ℕ) := by omega
    simp [twist, this, hst t x]

/-- Orthogonality of increments: if `h` is centred under the kernel of step `j`, the path sum
of `f` at an earlier step times `h` at step `j` vanishes. -/
theorem sum_pathW_edge_mul_edge_eq_zero (π : Ω → ℝ) (A : ℕ → Ω → Ω → ℝ) {n : ℕ} (i j : Fin n)
    (hij : i < j) (f h : Ω → Ω → ℝ) (hst : ∀ t x, ∑ y, A t x y = 1)
    (hc : ∀ x, ∑ y, A j x y * h x y = 0) :
    ∑ ω, pathW π A n ω * (f (ω i.castSucc) (ω i.succ) * h (ω j.castSucc) (ω j.succ)) = 0 := by
  have hij' : (i : ℕ) < j := hij
  simp only [← mul_assoc, ← pathW_twist]
  rw [sum_pathW, sum_fwd_of_stoch π _ (k := (j : ℕ) + 1) j.isLt, sum_fwd_succ]
  · refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ∑ y, twist (twist A i f) j h j x y = 0 := by
      simp only [twist, ite_true, hij'.ne', ite_false]
      exact hc x
    rw [this, mul_zero]
  · intro t ht _ x
    have h1 : t ≠ (j : ℕ) := by omega
    have h2 : t ≠ (i : ℕ) := by omega
    simp [twist, h1, h2, hst t x]

end Irrev.Repl.Single
