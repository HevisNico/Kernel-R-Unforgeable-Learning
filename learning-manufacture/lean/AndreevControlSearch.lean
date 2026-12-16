module

public import AndreevControlTest
public import AndreevAuxiliary

/-! # From control search to the sites of the reduction

Full auxiliary column rank gives the starting row rank. The combined
row span after simultaneous rank growth makes the completion matrix
bijective. The component ranks supply the control certificates via
interpolation in the rotation algebra.
-/

@[expose] public section
noncomputable section
namespace Andreev.Roots.Parameters
open Finset Submodule Module Rank Orbit Rotation
open scoped Classical

variable {K : Type} [Field K] {v D h : ℕ} {t : Coord K 3} {c : Coord K 2}
  {r : Roots v D t} (b : r.Parameters c)

def rowOf (D : ℕ) (c : Coord K 2) (u : Aux v → K) (x : K) : Row (v+1) :=
  fun j => c.val (1 - u (slots v j) * x ^ D)

def row := rowOf D c b.u

theorem orthogonal {ι : Type} [Fintype ι] {S : Set (ι → Bit)} (full : span Bit S = ⊤)
    (a : ι → Bit) (kill : ∀ x ∈ S, ∑ i, a i * x i = 0) : ∀ i, a i = 0 := by
  have every (x : ι → Bit) (hx : x ∈ span Bit S) : ∑ i, a i * x i = 0 := by
    induction hx using span_induction with
    | mem y hy => exact kill _ hy
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, zero_add]
    | smul b y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (a _) b, ← mul_sum, hy, mul_zero]
  intro i
  simpa [Pi.single_apply, mul_ite] using every (Pi.single i 1) (by rw [full]; exact mem_top)

theorem root_rank : finrank Bit (span Bit (Set.range (b.row ∘ r.a))) = v+1 := by
  have indep : LinearIndependent Bit (b.row ∘ r.a) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply orthogonal b.full g
    rintro _ ⟨j, rfl⟩
    have e := congrFun hg ((slots v).symm j)
    simpa [Finset.sum_apply, row, rowOf, column, columnOf] using e
  rw [finrank_span_eq_card indep]
  simp [Var]

def sites (x : Var v → K) : Sites v K := ⟨r.a, b.u, x⟩

theorem basis (x : Var v → K)
    (full : span Bit (Set.range (b.row ∘ r.a)) ⊔ span Bit (b.row '' Set.range x) = ⊤) :
    Function.Bijective ((b.sites x).matrix c D) := by
  rw [← span_union] at full
  suffices Function.Injective ((b.sites x).matrix c D) from
    ⟨this, Finite.surjective_of_injective this⟩
  intro u w hw
  let a : Row (v+1) := fun j => u (slots v j) - w (slots v j)
  have he (i : Aux v) : ∑ j, a j * b.row (Sum.elim r.a x i) j = 0 := by
    let f (j : Aux v) := (b.sites x).B c D i j * (u j - w j)
    have h : ∑ j, f j = 0 := by
      simp only [f, mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hw i)
    rw [← h, ← (slots v).sum_comp f]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hn : ∀ j, a j = 0 := by
    apply orthogonal full
    rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact he (.inl i)
    exact he (.inr i)
  funext j
  obtain ⟨l, rfl⟩ := (slots v).surjective j
  exact sub_eq_zero.mp (hn l)

variable [NeZero D] {E : Fin h → Type} [∀ i, Field (E i)] [∀ i, Algebra Bit (E i)]
  (P : Components E v D) (ζ : K)

def parityOf (D : ℕ) (c : Coord K 2) (a : Var v → K) (u : Aux v → K) (x : K) :=
  (∑ i, c.val (1 - (x / a i) ^ D)) + ∑ j, c.val (1 - u j * x ^ D)

def parity := parityOf D c r.a b.u

def samples : Samples K (v+1) E where
  proj i := P.proj i ∘ raw ζ c r.a
  aux := b.row
  parity := b.parity
  roots := span Bit (Set.range (b.row ∘ r.a))

variable [Fintype K]

def forbidden (r : Roots v D t) (ζ : K) : Finset K :=
  insert 0 (univ.image (phase ζ : Fin D → K) ∪
    univ.image fun q : Slot v D => r.a q.1 * phase ζ q.2)

def allowed (r : Roots v D t) (ζ : K) := (univ : Finset K) \ forbidden r ζ

def eligible [DecidableEq K] (D : ℕ) [NeZero D] (a : Var v → K) (ζ x : K) :=
  decide (x ≠ 0 ∧ (∀ j : Fin D, phase ζ j ≠ x) ∧
    ∀ q : Slot v D, a q.1 * phase ζ q.2 ≠ x)

theorem eligible_iff [DecidableEq K] (r : Roots v D t) (x : K) :
    eligible D r.a ζ x = true ↔ x ∈ allowed r ζ := by
  simp [eligible, allowed, forbidden, not_or]

def Estimate : Prop :=
  ∀ (f : Forms (v+1) E) (g : Row (v+1) →ₗ[Bit] Bit), (∀ i, f i ≠ 0) → g ≠ 0 →
    Search.ModeBound (allowed r ζ) (Rank.residual (b.samples P ζ) f g)
      (136 * (3 * (v+1) * D) * ((Fintype.card K).sqrt + 1))

theorem excluded (r : Roots v D t) :
    Fintype.card K - (allowed r ζ).card ≤ 3 * (v+1) * D := by
  have size : (forbidden r ζ).card ≤ D + (v+1)*D + 1 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp [Slot, Var]))
  rw [allowed, card_sdiff_of_subset (subset_univ _), card_univ]
  have : D ≤ (v+1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos v)
  have := NeZero.pos D
  rw [mul_assoc]
  omega

variable {ζ}

theorem avoids (hz : IsPrimitiveRoot ζ D) {x : K} (hx : x ∈ allowed r ζ) (i : Var v) :
    x ^ D ≠ r.a i ^ D := by
  intro h
  have e := block_eval hz (r.nz i) x
  rw [div_pow, h, div_self (pow_ne_zero _ (r.nz i)), sub_self] at e
  obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp e
  have hj' := (div_eq_one_iff_eq (mul_ne_zero (r.nz i) (phase_ne hz j))).mp
    (sub_eq_zero.mp hj).symm
  exact (mem_sdiff.mp hx).2 (mem_insert_of_mem
    (mem_union_right _ (mem_image.mpr ⟨(i,j), mem_univ _, hj'.symm⟩)))

def rootRows : List (Row (v+1)) := List.ofFn ((b.row ∘ r.a) ∘ finSuccEquiv v)

omit [NeZero D] [Fintype K] in
theorem rootRows_span :
    Elimination.space b.rootRows = span Bit (Set.range (b.row ∘ r.a)) := by
  unfold Elimination.space
  congr 1
  ext x
  rw [Set.mem_ofPred, rootRows, List.mem_ofFn]
  exact ⟨fun ⟨i, he⟩ => ⟨finSuccEquiv v i, he⟩, by
    rintro ⟨i, rfl⟩
    exact ⟨(finSuccEquiv v).symm i, by simp⟩⟩

def scanControls [DecidableEq K] (D : ℕ) [NeZero D] (xs : List K)
    (a : Var v → K) (u : Aux v → K) (ζ : K) (c : Coord K 2) :=
  let rows := List.ofFn ((rowOf D c u ∘ a) ∘ finSuccEquiv v)
  let A : K → Block v D := raw ζ c a
  let check := ControlTest.check A (rowOf D c u) (parityOf D c a u) (eligible D a ζ) rows xs
  Scan.run xs check (v+1)

def selectControls [DecidableEq K] (D : ℕ) [NeZero D] (xs : List K)
    (a : Var v → K) (u : Aux v → K) (ζ : K) (c : Coord K 2) : Var v → K :=
  Ordered.enumerate (finSuccEquiv v).symm xs (scanControls D xs a u ζ c).1

theorem controls [DecidableEq K] [∀ i, FiniteDimensional Bit (E i)]
    (stable : Stable P) (deg : ∀ i, finrank Bit (E i) = 2 * 3 ^ i.val)
    {xs : List K} (cover : ∀ x, x ∈ xs)
    (hz : IsPrimitiveRoot ζ D) (hd : D = 3 ^ h) (lo : 3 ≤ D)
    (size : modulus (v+1) D < Fintype.card K) (est : b.Estimate P ζ) :
    (b.sites (selectControls D xs r.a b.u ζ c)).Valid ζ c t D := by
  let A : K → Block v D := raw ζ c r.a
  let test := ControlTest.check A b.row b.parity (eligible D r.a ζ) b.rootRows xs
  have res := Rank.counted (b.samples P ζ) (U := allowed r ζ)
    (W := 136 * (3 * (v+1) * D) * ((Fintype.card K).sqrt + 1))
    (Nat.succ_pos v) (hd ▸ lo) (hd ▸ size) b.root_rank (by rw [← hd]; exact excluded ζ r)
    (by rw [← hd]) est (v+1) le_rfl cover
    test (ControlTest.check_spec A _ b.rootRows P stable hd deg (b.samples P ζ)
      (fun _ => rfl) (eligible_iff ζ r) cover b.rootRows_span)
    (ControlTest.check_cost _ _ _ _ _ cover (v+1))
  let S := (Scan.run xs test (v+1)).1
  have p : Progress (b.samples P ζ) (allowed r ζ) S (v+1) := res.1
  let x := Ordered.enumerate (finSuccEquiv v).symm xs S
  have range : Set.range x = (S : Set K) :=
    (Ordered.enumerate_spec (finSuccEquiv v).symm cover S p.size).2
  have mem (i : Var v) : x i ∈ S := by
    change x i ∈ (S : Set K)
    rw [← range]
    exact ⟨i, rfl⟩
  obtain ⟨proj, aux⟩ := Rank.full _ p
  change (b.sites x).Valid ζ c t D
  refine ⟨r.nz, r.distinct, r.outside, r.mass, fun i => (b.good i).1,
    fun i => (b.good i).2, ?_, ?_, b.basis x ?_, certificate P c hz _ ?_⟩
  · intro k
    exact avoids hz (p.good (x k) (mem k)).1
  · intro k
    exact (p.good (x k) (mem k)).2
  · rw [range]
    exact aux
  · intro i
    change span (E i) (Set.range ((P.proj i ∘ raw ζ c r.a) ∘ x)) = ⊤
    rw [Set.range_comp, range]
    exact proj i

end Andreev.Roots.Parameters

namespace Andreev.Sites

/-- Site selection is independent of the triples and of all extension-field
operations. The caller supplies the field enumeration and coordinates. -/
def compute {K : Type} [Field K] [DecidableEq K] (v D : ℕ) [NeZero D] (xs : List K)
    (ζ : K) (c : Coord K 2) (t : Coord K 3) : Sites v K :=
  let bases := (Cubic.scan xs t.val D (v+1)).1
  let a := Ordered.lookup (finSuccEquiv v).symm bases
  let p := Scan.preferred (Roots.firstClass t) (Roots.testOf D a c t xs) (2 * (v+1)) xs
  let us := Elimination.select xs p.1
  let u := Ordered.lookup (Roots.Parameters.slots v).symm us
  let q := Roots.Parameters.scanControls D xs a u ζ c
  let ctr := Elimination.select xs q.1
  ⟨a, u, Ordered.lookup (finSuccEquiv v).symm ctr⟩

/-- Each selection is materialized before its entries are used by the
next stage. The resulting fields agree with the separate selectors. -/
theorem compute_eq {K : Type} [Field K] [DecidableEq K] (v D : ℕ) [NeZero D] (xs : List K)
    (ζ : K) (c : Coord K 2) (t : Coord K 3) :
    compute v D xs ζ c t =
      let a := Cubic.bases v D xs t.val
      let u := Roots.auxiliaries D xs a c t
      ⟨a, u, Roots.Parameters.selectControls D xs a u ζ c⟩ := rfl

end Andreev.Sites
