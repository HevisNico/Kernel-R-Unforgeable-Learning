module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Conditional sampling, substitution, replacement and fair prediction (§§2 and 8). -/
noncomputable section
@[expose] public section
namespace GrowingDegree
open scoped BigOperators

variable {X Y S I A : Type*}

/-- Boolean polynomials with an upper bound on degree, relative to the given
coordinate functions (which may in particular be one-hot indicators). -/
inductive Poly (c : I → Y → Bool) : ℕ → (Y → Bool) → Prop
  | const (b : Bool) : Poly c 0 (fun _ => b)
  | coord (i : I) : Poly c 1 (c i)
  | add {d f g} : Poly c d f → Poly c d g → Poly c d (fun x => f x ^^ g x)
  | mul {d e f g} : Poly c d f → Poly c e g → Poly c (d+e) (fun x => f x && g x)
  | weaken {d e f} : d ≤ e → Poly c d f → Poly c e f

theorem Poly.substitute {J : Type*} {c : I → Y → Bool} {v : J → X → Bool}
    {d : ℕ} {T : Y → Bool} (h : Poly c d T) (V : X → Y)
    (hv : ∀ i, Poly v 1 (fun x => c i (V x))) : Poly v d (fun x => T (V x)) := by
  induction h with
  | const b => exact .const b
  | coord i => exact hv i
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul _ _ h₁ h₂ => exact .mul h₁ h₂
  | weaken le _ h => exact .weaken le h

def bit (b : Bool) : ℝ := if b then 1 else 0

def phase (a b : Bool) : ℝ := if a then -(1 - 2*bit b) else 1 - 2*bit b

variable [Fintype X] [Nonempty X] [Fintype S] [Nonempty S]

def Balanced (f : X → Bool) : Prop :=
  ∀ g : Bool → ℝ, (𝔼 x, g (f x)) = (g false + g true)/2

theorem balanced_of_flip (f : X → Bool) (e : X ≃ X) (h : ∀ x, f (e x) = !(f x)) :
    Balanced f := by
  intro g
  have eq := Fintype.expect_equiv e (fun x => g (f (e x))) (fun x => g (f x)) (fun _ => rfl)
  have a : (𝔼 x, (g (f (e x)) + g (f x))) = g false + g true := by
    refine (Finset.expect_congr rfl ?_).trans (Fintype.expect_const _)
    intro x _
    rw [h]
    cases f x <;> simp [add_comm]
  rw [Finset.expect_add_distrib, eq] at a
  linarith

omit [Nonempty X] in
theorem identity_gap (f : X → Bool) (hf : Balanced f) (V : S → X → Y)
    (T : Y → Bool) (p : Bool → ℝ)
    (sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (f x)) :
    (𝔼 s, 𝔼 x, phase (f x) (T (V s x))) = p true - p false := by
  let g := fun b : Bool => if b then -(1 - 2*p b) else 1 - 2*p b
  rw [Finset.expect_comm]
  calc
    _ = 𝔼 x, g (f x) := by
      refine Finset.expect_congr rfl ?_
      intro x _
      have h := sample x
      cases he : f x <;> rw [he] at h <;>
        simp only [phase, g, Bool.false_eq_true, ite_false, ite_true,
          Finset.expect_neg_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
          Fintype.expect_const, h]
    _ = _ := by rw [hf g]; simp [g]; ring

/-- The good-coin input is a correlation estimate on the substituted test. -/
theorem comparison (f : X → Bool) (hf : Balanced f) (V : S → X → Y)
    (T : Y → Bool) (p : Bool → ℝ)
    (sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (f x))
    (bad : S → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (good : ∀ s, bad s = false → |𝔼 x, phase (f x) (T (V s x))| ≤ ε) :
    |p true - p false| ≤ ε + 𝔼 s, bit (bad s) := by
  rw [← identity_gap f hf V T p sample]
  refine (Finset.abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 s, (ε + bit (bad s)) := by
      refine Finset.expect_le_expect ?_
      intro s _
      cases h : bad s with
      | false => simpa [bit] using good s h
      | true =>
        refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
        intro x _
        cases f x <;> cases T (V s x) <;> norm_num [phase, bit, hε]
    _ = _ := by rw [Finset.expect_add_distrib, Fintype.expect_const]


theorem projected_gap {J : Type*} (f : X → Bool) (hf : Balanced f)
    (V : S → X → Y) (T : Y → Bool) (p : Bool → ℝ)
    (sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (f x))
    (bad : S → Bool) {ε : ℝ} (hε : 0 ≤ ε) {d : ℕ}
    (c : I → Y → Bool) (v : J → X → Bool) (test : Poly c d T)
    (literal : ∀ s, bad s = false → ∀ i, Poly v 1 (fun x => c i (V s x)))
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε) :
    |p true - p false| ≤ ε + 𝔼 s, bit (bad s) :=
  comparison f hf V T p sample bad hε fun s hs =>
    corr _ (test.substitute _ (literal s hs))

variable [Fintype A] [Nonempty A] {J : Type*}

/-- Replacing one uniform coordinate by an independent copy. The conditional
law at b is evaluated on the test restricted to a. -/
theorem one_row (μ : (Y → Bool) → ℝ) (ν : A → (Y → Bool) → ℝ)
    (put : A → Y → Y) (T : Y → Bool)
    (split : ∀ U, μ U = 𝔼 b, ν b (fun y => U (put b y)))
    (overwrite : ∀ a b y, put a (put b y) = put a y)
    {δ : ℝ} (gap : ∀ a b, |ν a (T ∘ put a) - ν b (T ∘ put a)| ≤ δ) :
    |μ T - 𝔼 a, μ (T ∘ put a)| ≤ δ := by
  rw [split T, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro a _
  rw [split (T ∘ put a)]
  change |ν a (T ∘ put a) - 𝔼 b, ν b (fun y => T (put a (put b y)))| ≤ δ
  simp only [overwrite]
  rw [← Fintype.expect_const (ι := A) (ν a (T ∘ put a)), ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun b _ => gap a b)

def replaceRows (μ : (Y → Bool) → ℝ) (put : J → A → Y → Y) :
    List J → (Y → Bool) → ℝ
  | [], T => μ T
  | j :: js, T => 𝔼 a, replaceRows μ put js (T ∘ put j a)

theorem hybrid (μ : (Y → Bool) → ℝ) (put : J → A → Y → Y)
    (c : I → Y → Bool) (δ : J → ℝ) (d : ℕ) (rows : List J)
    (closed : ∀ j ∈ rows, ∀ a i, Poly c 1 (fun y => c i (put j a y)))
    (step : ∀ j ∈ rows, ∀ T, Poly c d T → |μ T - 𝔼 a, μ (T ∘ put j a)| ≤ δ j)
    (T : Y → Bool) (test : Poly c d T) :
    |μ T - replaceRows μ put rows T| ≤ (rows.map δ).sum := by
  induction rows generalizing T with
  | nil => simp [replaceRows]
  | cons j js ih =>
    rw [replaceRows, List.map_cons, List.sum_cons]
    refine (abs_sub_le _ (𝔼 a, μ (T ∘ put j a)) _).trans
      (add_le_add (step j (by simp) T test) ?_)
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
    intro a _
    exact ih (fun i hi => closed i (List.mem_cons_of_mem _ hi))
      (fun i hi => step i (List.mem_cons_of_mem _ hi)) _
      (test.substitute _ (closed j (by simp) a))

theorem fair_prediction (p q u ε : ℝ) (hp : |p-u| ≤ ε) (hq : |q-u| ≤ ε) :
    |((1-p)+q)/2 - 1/2| ≤ ε := by
  rw [abs_le] at *
  constructor <;> linarith

end GrowingDegree
