import MemoryProbeQuotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The three-colour obstruction

*When can one network certify a memory law for all networks?*, Theorem 1, pp. 8 and 10.

The same pair of balanced sensors works on every three-colourable probe. The twist has
a varying diagonal, ruling out even a stochastic refinement of a quotient difference.
For the cyclic orientation of the colours, rotating the entire history at each vertex
gives a weight-preserving bijection. Its action on the observations is just one fixed
permutation per edge. The equality in `three_colour_obstruction` tests the joint law of
all positions together, for every finite number of frames. A separately oriented
transitive triangle instead permits exact decoding under the twist.
-/

noncomputable section

namespace MemoryProbe.Twist

open Finset

/-- Both the state and the report alphabet are the four-element additive group. -/
abbrev Letter := Fin 2 × Fin 2

/-- The order-three automorphism cycling the three nonzero vectors. -/
def alpha (x : Letter) : Letter := (x.2, x.1 + x.2)

theorem alpha_add : ∀ x y, alpha (x + y) = alpha x + alpha y := by decide

theorem alpha_cube : ∀ x, alpha (alpha (alpha x)) = x := by decide

theorem alpha_fixed : ∀ x, alpha x = x ↔ x = 0 := by decide

private def turn (j : Fin 3) (x : Letter) : Letter :=
  if j = 0 then x else if j = 1 then alpha x else alpha (alpha x)

/-- A fixed permutation for a vertex of colour `j`, also used on its incoming edges. -/
def rotation (j : Fin 3) : Equiv.Perm Letter where
  toFun := turn j
  invFun := turn (-j)
  left_inv := (show ∀ k x, turn (-k) (turn k x) = x by decide) j
  right_inv := (show ∀ k x, turn k (turn (-k) x) = x by decide) j

abbrev Rule := Letter → Letter → Letter

def plain (x z : Letter) : Letter := z - x

def twisted (x z : Letter) : Letter := z - alpha x

theorem recode_edge : ∀ (j : Fin 3) (x z : Letter),
    twisted (rotation j x) (rotation (j + 1) z) = rotation (j + 1) (plain x z) := by
  decide

/-- Conditional report probability for a deterministic sensor. -/
def channel (w : Rule) (x z y : Letter) : ℝ := if w x z = y then 1 else 0

/-- Both conditional marginals under independent uniform endpoint states. -/
def Balanced (w : Rule) : Prop :=
  (∀ x y, ∑ z, (1 / 4) * channel w x z y = 1 / 4) ∧
  (∀ z y, ∑ x, (1 / 4) * channel w x z y = 1 / 4)

private theorem balanced_of_translations (p : Equiv.Perm Letter) :
    Balanced (fun x z => z - p x) := by
  constructor
  · intro x y
    simp [channel, sub_eq_iff_eq_add, mul_ite]
  · intro z y
    have h : ∀ a b c : Letter, a - b = c ↔ b = a - c := by decide
    simp [channel, h, ← p.eq_symm_apply, mul_ite]

theorem plain_balanced : Balanced plain := balanced_of_translations (Equiv.refl _)

theorem twisted_balanced : Balanced twisted := balanced_of_translations (rotation 1)

/-- The report marginal under the uniform prior. -/
def marginal (w : Rule) (y : Letter) : ℝ :=
  ∑ x, (1 / 4) * ∑ z, (1 / 4) * channel w x z y

theorem marginal_eq {w : Rule} (h : Balanced w) (y : Letter) : marginal w y = 1 / 4 := by
  norm_num [marginal, h.1, Letter, Fintype.card_prod]

/-- The one-edge information scale from page 2. -/
def kappa (w : Rule) : ℝ :=
  ∑ x, ∑ z, ∑ y, (1 / 4) * (1 / 4) * channel w x z y ^ 2 / marginal w y

theorem kappa_eq {w : Rule} (h : Balanced w) : kappa w = 4 := by
  have one (x z : Letter) :
      ∑ y, (1 / 4) * (1 / 4) * channel w x z y ^ 2 / marginal w y = 1 / 4 := by
    rw [sum_eq_single (w x z)]
    · norm_num [channel, marginal_eq h]
    · intro y _ hy
      simp [channel, Ne.symm hy]
    · simp
  simp only [kappa, one]
  norm_num [Letter, Fintype.card_prod]

/-- Use equation (1) with the uniform four-state prior. -/
abbrev GroupModel (w : Rule) : Prop := DifferenceModel (fun _ => 1 / 4) (channel w)

theorem plain_groupModel : GroupModel plain := by
  refine ⟨Multiplicative Letter, inferInstance, inferInstance, Multiplicative.ofAdd,
    fun g y => if g.toAdd = y then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have h (x : Letter) : Multiplicative.ofAdd x = g ↔ x = g.toAdd :=
      Multiplicative.ofAdd.eq_symm_apply.symm
    norm_num [h, Letter, Fintype.card_prod]
  · intro g y
    change (0 : ℝ) ≤ if g.toAdd = y then 1 else 0
    split <;> norm_num
  · intro g
    simp
  · intro g h y hg hh
    by_cases h₁ : g.toAdd = y
    · by_cases h₂ : h.toAdd = y
      · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)
      · simp [h₂] at hh
    · simp [h₁] at hg
  · intro x z y
    simp [channel, plain, sub_eq_add_neg]

/-- Every refinement of a difference has the same diagonal law at every state. -/
theorem GroupModel.common_diagonal {w : Rule} (hw : GroupModel w) (x z y : Letter) :
    channel w x x y = channel w z z y := by
  obtain ⟨H, _, _, f, ν, _, _, _, _, h⟩ := hw
  simp only [h, mul_inv_cancel]

theorem twisted_not_groupModel : ¬ GroupModel twisted := by
  intro hw
  have h := hw.common_diagonal 0 (1, 0) 0
  have h₀ : twisted 0 0 = 0 := by decide
  have h₁ : twisted (1, 0) (1, 0) ≠ 0 := by decide
  simp [channel, h₀, h₁] at h

/-! ## The stationary process and its recoding -/

variable {V : Type} {n : ℕ}

/-- The retention transition, including a redraw that happens to give the old state. -/
def transition (ρ : ℝ) (x z : Letter) : ℝ :=
  (if x = z then ρ else 0) + (1 - ρ) / 4

def siteMass (ρ : ℝ) (X : Fin (n + 1) → Letter) : ℝ :=
  (1 / 4) * ∏ t : Fin n, transition ρ (X t.castSucc) (X t.succ)

private theorem sum_transition (ρ : ℝ) (z : Letter) : ∑ x, transition ρ x z = 1 := by
  simp [transition, sum_add_distrib, Letter, Fintype.card_prod]
  ring

private theorem siteMass_cons (ρ : ℝ) (x : Letter) (X : Fin (n + 1) → Letter) :
    siteMass ρ (Fin.cons x X) = transition ρ x (X 0) * siteMass ρ X := by
  unfold siteMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
  ring

theorem sum_siteMass (ρ : ℝ) (n : ℕ) :
    ∑ X : Fin (n + 1) → Letter, siteMass ρ X = 1 := by
  induction n with
  | zero =>
    norm_num [siteMass, Fintype.card_fun, Fintype.card_prod, Letter]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Letter)).sum_comp (siteMass ρ),
      Fintype.sum_prod_type_right]
    change (∑ X : Fin (n + 1) → Letter, ∑ x : Letter, siteMass ρ (Fin.cons x X)) = 1
    simp only [siteMass_cons, ← sum_mul, sum_transition, one_mul, ih]

abbrev History (V : Type) (n : ℕ) := V → Fin (n + 1) → Letter

/-- Joint mass on all site histories over `n` transitions. -/
def mass [Fintype V] (ρ : V → ℝ) (X : History V n) : ℝ :=
  ∏ v, siteMass (ρ v) (X v)

open Classical in
theorem sum_mass [Fintype V] (ρ : V → ℝ) (n : ℕ) :
    ∑ X : History V n, mass ρ X = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun v (x : Fin (n + 1) → Letter) => siteMass (ρ v) x)]
  simp [sum_siteMass]

theorem mass_nonneg [Fintype V] (ρ : V → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (X : History V n) : 0 ≤ mass ρ X := by
  refine prod_nonneg fun v _ => mul_nonneg (by norm_num) (prod_nonneg fun t _ => ?_)
  unfold transition
  exact add_nonneg (by split; exact (hρ v).1; exact le_rfl)
    (div_nonneg (sub_nonneg.mpr (hρ v).2) (by norm_num))

def rotateHistory (c : V → Fin 3) (n : ℕ) : Equiv.Perm (History V n) where
  toFun X v t := rotation (c v) (X v t)
  invFun X v t := (rotation (c v)).symm (X v t)
  left_inv X := by funext v t; exact (rotation (c v)).symm_apply_apply _
  right_inv X := by funext v t; exact (rotation (c v)).apply_symm_apply _

theorem mass_rotate [Fintype V] (ρ : V → ℝ) (c : V → Fin 3) (X : History V n) :
    mass ρ (rotateHistory c n X) = mass ρ X := by
  refine prod_congr rfl fun v _ => ?_
  change siteMass (ρ v) (fun t => rotation (c v) (X v t)) = siteMass (ρ v) (X v)
  simp [siteMass, transition]

/-! ## A single orientation and fixed edge permutations for all movie lengths -/

/-- The relation `E` can list each undirected edge once or in both orders. -/
def orient (E : V → V → Prop) (c : V → Fin 3) (i j : V) : Prop :=
  (E i j ∨ E j i) ∧ c j = c i + 1

def IsOrientation (E R : V → V → Prop) : Prop :=
  ∀ i j, ((R i j ∨ R j i) ↔ (E i j ∨ E j i)) ∧ ¬ (R i j ∧ R j i)

theorem orient_spec (E : V → V → Prop) (c : V → Fin 3)
    (hc : ∀ i j, E i j → c i ≠ c j) : IsOrientation E (orient E c) := by
  have step : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  have asymm : ∀ a b : Fin 3, b = a + 1 → a ≠ b + 1 := by decide
  intro i j
  refine ⟨⟨?_, ?_⟩, fun h => asymm _ _ h.1.2 h.2.2⟩
  · exact fun h => h.elim And.left (fun h' => h'.1.symm)
  · intro he
    have hne := he.elim (hc i j) (fun h => (hc j i h).symm)
    exact (step _ _ hne).imp (fun h => ⟨he, h⟩) (fun h => ⟨he.symm, h⟩)

abbrev Edge (R : V → V → Prop) := {e : V × V // R e.1 e.2}

abbrev Movie (R : V → V → Prop) (n : ℕ) := Edge R → Fin (n + 1) → Letter

def observe (R : V → V → Prop) (w : Rule) (X : History V n) : Movie R n :=
  fun e t => w (X e.val.1 t) (X e.val.2 t)

/-- The permutations act on letters only and stay fixed across time. -/
def rename {R : V → V → Prop} (p : Edge R → Equiv.Perm Letter) (Y : Movie R n) : Movie R n :=
  fun e t => p e (Y e t)

def edgeNames (E : V → V → Prop) (c : V → Fin 3) (e : Edge (orient E c)) :
    Equiv.Perm Letter := rotation (c e.val.2)

theorem observe_rotate (E : V → V → Prop) (c : V → Fin 3) (X : History V n) :
    observe (orient E c) twisted (rotateHistory c n X) =
    rename (edgeNames E c) (observe (orient E c) plain X) := by
  funext e t
  change twisted (rotation (c e.val.1) (X e.val.1 t)) (rotation (c e.val.2) (X e.val.2 t)) =
    rotation (c e.val.2) (plain (X e.val.1 t) (X e.val.2 t))
  rw [e.property.2, recode_edge]

open Classical in
/-- Exact joint laws agree after renaming, tested against arbitrary functions on movies. -/
theorem movie_law [Fintype V] (E : V → V → Prop) (c : V → Fin 3)
    (ρ : V → ℝ) (n : ℕ) (Φ : Movie (orient E c) n → ℝ) :
    ∑ X, mass ρ X * Φ (observe (orient E c) twisted X) =
    ∑ X, mass ρ X * Φ (rename (edgeNames E c) (observe (orient E c) plain X)) := by
  apply Fintype.sum_equiv (rotateHistory c n).symm
  intro X
  obtain ⟨Y, rfl⟩ := (rotateHistory c n).surjective X
  rw [Equiv.symm_apply_apply, mass_rotate, observe_rotate]

open Classical in
/-- Theorem 1, negative direction for the structural test (ii). The orientation and
letter permutations are chosen before the retention probabilities and the movie length. -/
theorem three_colour_obstruction [Fintype V] (E : V → V → Prop) (c : V → Fin 3)
    (hc : ∀ i j, E i j → c i ≠ c j) :
    Balanced plain ∧ Balanced twisted ∧ kappa plain = 4 ∧ kappa twisted = 4 ∧
    GroupModel plain ∧ ¬ GroupModel twisted ∧
    ∃ (R : V → V → Prop) (p : Edge R → Equiv.Perm Letter), IsOrientation E R ∧
      ∀ (ρ : V → ℝ) (n : ℕ) (Φ : Movie R n → ℝ),
        ∑ X, mass ρ X * Φ (observe R twisted X) =
        ∑ X, mass ρ X * Φ (rename p (observe R plain X)) :=
  ⟨plain_balanced, twisted_balanced, kappa_eq plain_balanced, kappa_eq twisted_balanced,
    plain_groupModel, twisted_not_groupModel, orient E c, edgeNames E c, orient_spec E c hc,
    movie_law E c⟩

/-! ## A transitive triangle exposes the twist -/

def triangle (w : Rule) (s : Letter × Letter × Letter) : Letter × Letter × Letter :=
  (w s.1 s.2.1, w s.2.1 s.2.2, w s.1 s.2.2)

/-- Recover the first state by `Y₁₃ - Y₂₃ - α Y₁₂`, then propagate to the other two. -/
def decode (y : Letter × Letter × Letter) : Letter × Letter × Letter :=
  let x := y.2.2 - y.2.1 - alpha y.1
  (x, y.1 + alpha x, y.2.2 + alpha x)

theorem decode_triangle : ∀ s, decode (triangle twisted s) = s := by decide

theorem triangle_decode : ∀ y, triangle twisted (decode y) = y := by decide

theorem triangle_plain_constraint : ∀ s, (triangle plain s).2.2 =
    (triangle plain s).1 + (triangle plain s).2.1 := by decide

end MemoryProbe.Twist
