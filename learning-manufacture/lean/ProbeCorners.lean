module

public import ProbeFourth

/-! Pairing paths intersects their unread sets. Iterating this operation
keeps the very same marks at all four corners. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical ComplexConjugate

variable {I A : Type} [Fintype I] [DecidableEq I] {d m b : ℕ}

structure Path (I A : Type) where
  val : (I → A) → ℂ
  free : (I → A) → Finset I
  bound : ∀ x, ‖val x‖ ≤ 1
  fixed : ∀ x y, (∀ t, t ∉ free x → y t = x t) → val y = val x ∧ free y = free x

def cross (f g : (I → A) → ℂ) (x : I → A) := f x * conj (g x)

def join (P Q : Path I A) : Path I A where
  val := cross P.val Q.val
  free x := P.free x ∩ Q.free x
  bound x := by
    rw [cross,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.bound x)).trans (Q.bound x)
  fixed x y h := by
    obtain ⟨e,u⟩ := P.fixed x y fun t ht => h t (by simp [ht])
    obtain ⟨g,v⟩ := Q.fixed x y fun t ht => h t (by simp [ht])
    simp [cross,e,u,g,v]

def observe (P : Path I A) (f : (I → A) → ℂ) (W : Marks I d) :=
  marked P.free (fun x => P.val x * f x) W

theorem join_observe (P Q : Path I A) (f g : (I → A) → ℂ) (W : Marks I d) (x : I → A) :
    observe P f W x * conj (observe Q g W x) = observe (join P Q) (cross f g) W x := by
  have e : hits (P.free x ∩ Q.free x) W ↔ hits (P.free x) W ∧ hits (Q.free x) W := by
    simp [hits,forall_and]
  by_cases a : hits (P.free x) W <;> by_cases c : hits (Q.free x) W <;>
    simp [observe,marked,join,cross,e,a,c]
  ring

variable [AddCommGroup A] [One A] {B : Tree I A}

def view (hb : B.bounded) (m : ℕ) (i j : Panel I b) : Path I A where
  val x := B.run (x + shift i j)
  free x := trim m (B.unread (x + shift i j))
  bound _ := hb _
  fixed x y h := by
    obtain ⟨e,u⟩ := B.stable (x := x + shift i j) (y := y + shift i j) (by
      intro t ht
      simp only [Pi.add_apply,h t (fun a => ht (trim_sub _ _ a))])
    exact ⟨e,by rw [u]⟩

def paths (hb : B.bounded) (m : ℕ) (q : Quad I b) :=
  join (join (view hb m q.1 q.2.2.1) (view hb m q.2.1 q.2.2.1))
    (join (view hb m q.1 q.2.2.2) (view hb m q.2.1 q.2.2.2))

def translated (f : (I → A) → ℂ) (i j : Panel I b) (x : I → A) := f (x + shift i j)

def phase (f : (I → A) → ℂ) (q : Quad I b) :=
  cross (cross (translated f q.1 q.2.2.1) (translated f q.2.1 q.2.2.1))
    (cross (translated f q.1 q.2.2.2) (translated f q.2.1 q.2.2.2))

theorem corners (hb : B.bounded) (m : ℕ) (f : (I → A) → ℂ) (W : Marks I d) (x : I → A) :
    (box (matrix b (leaf B m f W) x) : ℂ) =
    𝔼 q : Quad I b, observe (paths hb m q) (phase f q) W x := by
  rw [box_expand]
  simp only [Quad,← Finset.univ_product_univ,Finset.expect_product]
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun k _ =>
    Finset.expect_congr rfl fun j _ => Finset.expect_congr rfl fun l _ => ?_
  simp only [paths,phase,← join_observe]
  rfl

theorem phase_bound {f : (I → A) → ℂ} (unit : ∀ x, ‖f x‖ ≤ 1) (q : Quad I b) (x) :
    ‖phase f q x‖ ≤ 1 := by
  have two (i k j : Panel I b) :
      ‖cross (translated f i j) (translated f k j) x‖ ≤ 1 := by
    rw [cross,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit _)).trans (unit _)
  rw [phase,cross,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (two _ _ _)).trans (two _ _ _)

end ProbeBounds.Quartic

namespace ProbeBounds.Quartic
open scoped BigOperators Classical
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  {a d : ℕ} {β : ℝ} {g : (I → A) → ℂ}

def small (g : (I → A) → ℂ) (a : ℕ) (β : ℝ) :=
  ∀ S : Finset I, a ≤ S.card → ∀ x, ‖𝔼 y, g (replace S x y)‖ ≤ β

def contribution (P : Path I A) (g : (I → A) → ℂ) (d : ℕ) :=
  𝔼 W : Marks I d, 𝔼 x, observe P g W x

omit [Nonempty A] in
theorem expansion (P : Path I A) (g : (I → A) → ℂ) (d : ℕ) :
    contribution P g d =
    𝔼 x, (↑(density (P.free x) Finset.univ ^ d) : ℂ) * (P.val x * g x) := by
  rw [contribution,Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  unfold observe marked
  rw [gate,marks (Finset.subset_univ _)]

theorem cancel (P : Path I A) (d : ℕ)
    (bound : ∀ S : Finset I, ∀ x, density S Finset.univ ^ d *
      ‖𝔼 y, g (replace S x y)‖ ≤ β) :
    ‖contribution P g d‖ ≤ β := by
  have fixed (x y : I → A) := P.fixed x (replace (P.free x) x y)
    (by intro t ht; simp [replace,ht])
  rw [expansion,resample P.free (fun x y => (fixed x y).2)]
  refine (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  simp_rw [fun y => (fixed x y).1,fun y => (fixed x y).2,← Finset.mul_expect]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by unfold density; positivity),norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (P.bound x))
    (by unfold density; positivity)).trans (bound _ _)

end ProbeBounds.Quartic
