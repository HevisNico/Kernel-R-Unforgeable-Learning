import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nominal pulse and first firing

*When can a hidden past still choose an action?*, pp. 3–6. Times are local to
a slot. The main charge is measured above rest. The two outer ports receive
at most one pulse each, with zero weight denoting an absent input.
-/

noncomputable section

namespace HiddenAction

open Real

def alpha : ℝ := log 4

def gain (n : ℕ) : ℝ := 0.3 * exp (0.6 * n)

def h (u : ℝ) : ℝ :=
  alpha / (alpha - 1/2) * (exp (-u/2) - exp (-alpha * u))

def pulse (u : ℝ) : ℝ :=
  if u < 0 then 0 else if u ≤ 1 then h u else h 1 * exp (-(u-1)/2)

def charge (x a b s t u : ℝ) : ℝ :=
  x * exp (-u/2) + a * pulse (u-s) + b * pulse (u-t)

def First (f : ℝ → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ f r = 0.9 ∧ ∀ u, 0 ≤ u → u < r → f u < 0.9

open Classical in
def date (f : ℝ → ℝ) : ℝ :=
  if h : ∃ r, First f r then Classical.choose h else 0

end HiddenAction
