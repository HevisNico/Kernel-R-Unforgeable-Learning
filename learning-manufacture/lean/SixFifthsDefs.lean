module

public import MiddleBitOBDD
public import Mathlib.Data.ZMod.ValMinAbs

/-! Shared definitions for the six-fifths paper. Both words use ordinary
low-to-high coordinates, as in the `MiddleBit` modules. The reflection
of the second word used in the paper appears only in `hiddenYRefl`. A
pair of words is a reference pair, drawn uniformly from `space n`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n p : ℕ} {u v : Word}

/-- The cyclic distance `|t|_N` to zero, for `N = 2^n`. -/
def cabs (z : G n) : ℕ := min z.val (2^n - z.val)

theorem cabs_eq (z : G n) : cabs z = z.valMinAbs.natAbs :=
  (ZMod.valMinAbs_natAbs_eq_min z).symm

/-- The target width `W = 2^(n-p+2C)` at precision `p`. -/
def targetW (n p C : ℕ) : ℕ := 2^(n-p+2*C)

/-- The reflection `i ↦ n-1-i`. -/
def reflect (n : ℕ) (s : Word) : Word := s.image fun i => n-1-i

/-- The first hidden set of (1), `H_x = I \ (U ∪ (V - {0,...,p}))`, where `u`
holds the unread positions of `x` and `v` the unread positions of `y`,
both in ordinary coordinates, and `V = reflect n v`. -/
def hiddenX (n p : ℕ) (u v : Word) : Word :=
  (range n).filter fun i => i ∉ u ∧ ∀ r ∈ reflect n v, ∀ k ≤ p, i + k ≠ r

/-- The second hidden set of (1) in the reflected coordinates of the
paper, `H_y = I \ (V ∪ (U + {0,...,p}))`. -/
def hiddenYRefl (n p : ℕ) (u v : Word) : Word :=
  (range n).filter fun r => r ∉ reflect n v ∧ ∀ i ∈ u, ∀ k ≤ p, r ≠ i + k

/-- The second hidden set in ordinary coordinates of `y`. -/
def hiddenY (n p : ℕ) (u v : Word) : Word := reflect n (hiddenYRefl n p u v)

/-- Read digits outside the hidden sets. -/
def visibleX (n p : ℕ) (u v : Word) : Word := (range n \ u) \ hiddenX n p u v
def visibleY (n p : ℕ) (u v : Word) : Word := (range n \ v) \ hiddenY n p u v

/-- The visible pattern of a pair. -/
def visible (n p : ℕ) (u v : Word) (z : Pair) : Word × Word :=
  (z.1 ∩ visibleX n p u v, z.2 ∩ visibleY n p u v)

/-- Condition (3) for two pairs: `|x'y' - xy|_N < 2W`. -/
def Within (W : ℕ) (z z' : Pair) : Prop := cabs (product n z' - product n z) < 2*W

/-- The pairs counted by `M(x,y)`: words agreeing with the reference
outside the remaining hidden sets `Hx`, `Hy` and satisfying (3),
including the reference itself. -/
def alts (n W : ℕ) (Hx Hy : Word) (z : Pair) : Finset Pair :=
  (space n).filter fun z' => z'.1 \ Hx = z.1 \ Hx ∧ z'.2 \ Hy = z.2 \ Hy ∧
    Within (n := n) W z z'

/-- Both words odd. -/
def OddPair (z : Pair) : Prop := 0 ∈ z.1 ∧ 0 ∈ z.2

/-- `E[1_{x,y odd} M(x,y)]` for uniform reference pairs. -/
def oddMean (n W : ℕ) (Hx Hy : Word) : ℚ :=
  𝔼 z ∈ space n, flag (OddPair z) * (alts n W Hx Hy z).card

/-! The target condition (2). -/

/-- Valuation at most one. -/
def LowVal (x : Word) : Prop := 0 ∈ x ∨ 1 ∈ x

/-- The two targets modulo `N`: `[0,W)` for `false` and `[-W,0)` for `true`. -/
def Hit (W : ℕ) (t : Bool) (z : G n) : Prop :=
  if t then 2^n ≤ z.val + W else z.val < W

/-- Free sets at one precision: unread digits, omitting ordinary digits
0 and 1 in both words, and at least one set of size at least `n/20`. -/
structure FreeSets (n : ℕ) (u v X Y : Word) : Prop where
  subX : X ⊆ u
  subY : Y ⊆ v
  zeroX : 0 ∉ X
  oneX : 1 ∉ X
  zeroY : 0 ∉ Y
  oneY : 1 ∉ Y
  large : n ≤ 20 * X.card ∨ n ≤ 20 * Y.card

/-- The specification of an individual test: an optional flip of one
unread digit, `(false,i)` for digit `i` of `x` and `(true,i)` for digit
`i` of `y`, and prescribed values `valX ⊆ pinX`, `valY ⊆ pinY`. -/
structure Spec where
  flip : Option (Bool × ℕ)
  pinX : Word
  pinY : Word
  valX : Word
  valY : Word

/-- Admissible specifications: the flip is outside the free sets, and
at most 1024 free digits are prescribed. -/
structure Spec.Admissible (s : Spec) (u v X Y : Word) : Prop where
  flipX : ∀ i, s.flip = some (false,i) → i ∈ u ∧ i ∉ X
  flipY : ∀ i, s.flip = some (true,i) → i ∈ v ∧ i ∉ Y
  pinX : s.pinX ⊆ X
  pinY : s.pinY ⊆ Y
  pins : s.pinX.card + s.pinY.card ≤ 1024
  valX : s.valX ⊆ s.pinX
  valY : s.valY ⊆ s.pinY

def applyFlip : Option (Bool × ℕ) → Pair → Pair
  | none, z => z
  | some (false,i), z => flipX i z
  | some (true,i), z => flipY i z

/-- The tested pair: reference after the flip, with the free digits
replaced by the prescribed values and the varying pattern `(a,b)`. -/
def tested (X Y : Word) (s : Spec) (z : Pair) (a b : Word) : Pair :=
  ((applyFlip s.flip z).1 \ X ∪ s.valX ∪ a, (applyFlip s.flip z).2 \ Y ∪ s.valY ∪ b)

/-- No pattern of the varying free digits reaches the target. -/
def Missed (n W : ℕ) (X Y : Word) (s : Spec) (t : Bool) (z : Pair) : Prop :=
  ∀ a ⊆ X \ s.pinX, ∀ b ⊆ Y \ s.pinY, ¬ Hit W t (product n (tested X Y s z a b))

/-- The event `{target missed} ∩ V`. -/
def MissEvent (n W : ℕ) (X Y : Word) (s : Spec) (t : Bool) (z : Pair) : Prop :=
  LowVal (applyFlip s.flip z).1 ∧ LowVal (applyFlip s.flip z).2 ∧ Missed n W X Y s t z

/-- Condition (2) for given free sets, at target width `W`. -/
def Targets (n W : ℕ) (u v X Y : Word) : Prop :=
  FreeSets n u v X Y ∧ ∀ s : Spec, s.Admissible u v X Y → ∀ t : Bool,
    prob (space n) (MissEvent n W X Y s t) < 1/2^4000

/-- The target condition at precision `p`: some free sets satisfy (2)
with `W = 2^(n-p+2C)`. Here `u`, `v` are the unread positions of `x`
and `y` in ordinary coordinates. -/
def TargetCondition (n p C : ℕ) (u v : Word) : Prop :=
  ∃ X Y, Targets n (targetW n p C) u v X Y

/-! The hidden sets agree with the windows of the one-word argument. -/

private theorem mem_reflect {s : Word} (hs : s ⊆ range n) {r : ℕ} :
    r ∈ reflect n s ↔ r < n ∧ n-1-r ∈ s := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp (hs hj)
    refine ⟨by omega,?_⟩
    rwa [show n-1-(n-1-j) = j by omega]
  rintro ⟨hr,h⟩
  exact mem_image.mpr ⟨n-1-r,h,by omega⟩

theorem hiddenX_eq (hv : v ⊆ range n) : hiddenX n p u v = hidden n p u v := by
  ext i
  simp only [hiddenX,mem_filter,mem_range,mem_hidden,sees]
  constructor
  · rintro ⟨hi,hu,h⟩
    refine ⟨hi,hu,fun j hj ⟨h₁,h₂⟩ => ?_⟩
    have hj' := mem_range.mp (hv hj)
    exact h (n-1-j) (mem_image.mpr ⟨j,hj,rfl⟩) (n-1-j-i) (by omega) (by omega)
  rintro ⟨hi,hu,h⟩
  refine ⟨hi,hu,fun r hr k hk he => ?_⟩
  obtain ⟨hr,hj⟩ := (mem_reflect hv).mp hr
  exact h (n-1-r) hj ⟨by omega,by omega⟩

theorem hiddenY_eq (hu : u ⊆ range n) (hv : v ⊆ range n) :
    hiddenY n p u v = hidden n p v u := by
  have hs : hiddenYRefl n p u v ⊆ range n := filter_subset _ _
  ext j
  rw [hiddenY,mem_reflect hs]
  simp only [hiddenYRefl,mem_filter,mem_range,mem_hidden,sees]
  constructor
  · rintro ⟨hj,-,hr,h⟩
    refine ⟨hj,fun hv' => hr ((mem_reflect hv).mpr ⟨by omega,?_⟩),fun i hi ⟨h₁,h₂⟩ => ?_⟩
    · rwa [show n-1-(n-1-j) = j by omega]
    have := mem_range.mp (hu hi)
    exact h i hi (n-1-j-i) (by omega) (by omega)
  rintro ⟨hj,hv',h⟩
  refine ⟨hj,by omega,fun hr => hv' ?_,fun i hi k hk he => ?_⟩
  · obtain ⟨-,h'⟩ := (mem_reflect hv).mp hr
    rwa [show n-1-(n-1-j) = j by omega] at h'
  exact h i hi ⟨by omega,by omega⟩

end SixFifths
