module

public import AndreevBinaryRank

/-! # A binary-only control test

For k proposed sites we build kD differences, including the zero shift.
Test for rank k(D-1) and also check the binary auxiliary rank. All
extension fields occur only in the proof of correctness.
-/

@[expose] public section
namespace Andreev.ControlTest
open Elimination Rotation Rank Module
variable {v D h : ℕ} {X : Type} [DecidableEq X]

def order (v D : ℕ) : Slot v D ≃ Fin ((v+1)*D) :=
  (Equiv.prodCongr (finSuccEquiv v).symm (Equiv.refl _)).trans finProdFinEquiv

variable (A : X → Block v D)

def rows (ys : List X) :=
  ys.flatMap fun x => (List.finRange D).map fun j => diff j (A x)

omit [DecidableEq X] in
theorem length (ys : List X) : (rows A ys).length = ys.length * D := by
  induction ys with
  | nil => simp [rows]
  | cons x ys ih =>
    rw [rows, List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_cons, Nat.succ_mul, add_comm _ D]
    exact congrArg (D + ·) ih

theorem row_space {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) :
    space (rows A (select xs s)) = differences (fun x : s => A x.val) := by
  unfold space differences
  congr 1
  ext z
  simp only [Set.mem_ofPred, rows, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    select, List.mem_dedup, List.mem_filter, cover, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, j, he⟩ => ⟨(⟨x, hx⟩, j), he⟩,
    fun ⟨⟨x,j⟩, he⟩ => ⟨x.val, x.property, j, he⟩⟩

variable (aux : X → Row (v+1)) (parity : X → Bit) (eligible : X → Bool) (rs : List (Row (v+1)))

def check (xs : List X) (k : ℕ) (s : Finset X) : Bool × ℕ :=
  let a := run (order v D) (rows A (select xs s))
  let b := measure (Equiv.refl _) xs s rs aux
  let ok := (select xs s).all fun x => eligible x && decide (parity x = 0)
  (decide (s.card = k) && ok && decide (a.1 = k * (D-1)) && decide (b.1 = v+1+k), a.2 + b.2)

theorem check_cost {xs : List X} (cover : ∀ x, x ∈ xs) (m k : ℕ) (hk : k ≤ m)
    (s : Finset X) (hs : s.card ≤ k) :
    (check A aux parity eligible rs xs k s).2 ≤
      cost (m * D) ((v+1)*D) + cost (rs.length + m) (2*(v+1)) := by
  have ha := (run_spec (order v D) (rows A (select xs s))).2
  rw [length, Elimination.length cover] at ha
  have hb := (measure_spec (Equiv.refl _) cover s rs aux).2
  exact Nat.add_le_add (ha.trans (cost_mono (Nat.mul_le_mul_right _ (hs.trans hk)) _))
    (hb.trans (cost_mono (Nat.add_le_add_left (hs.trans hk) _) _))

variable [NeZero D] {E : Fin h → Type} [∀ i, Field (E i)] [∀ i, Algebra Bit (E i)]
  [∀ i, FiniteDimensional Bit (E i)] (P : Components E v D)

theorem check_spec (stable : Stable P) (hd : D = 3 ^ h)
    (deg : ∀ i, finrank Bit (E i) = 2 * 3 ^ i.val)
    (d : Samples X (v+1) E) (proj : ∀ i, d.proj i = P.proj i ∘ A)
    {U : Finset X} (ok : ∀ x, eligible x = true ↔ x ∈ U)
    {xs : List X} (cover : ∀ x, x ∈ xs) (roots : space rs = d.roots)
    (k : ℕ) (s : Finset X) :
    (check A d.aux d.parity eligible rs xs k s).1 = true ↔ Progress d U s k := by
  have ha := (run_spec (order v D) (rows A (select xs s))).1
  rw [row_space A cover] at ha
  have hb := (measure_spec (Equiv.refl _) cover s rs d.aux).1
  rw [roots] at hb
  have eq (i : Fin h) :
      component d s i = Rotation.part P (fun x : s => A x.val) i := by
    rw [Rank.component, proj, Set.image_eq_range]
    rfl
  have ranks := rank_iff P (fun x : s => A x.val) stable hd deg
  rw [Fintype.card_coe] at ranks
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, all_iff cover, ok, ha, hb]
  constructor
  · rintro ⟨⟨⟨rfl, good⟩, rank⟩, extra⟩
    refine ⟨rfl, good, fun i => ?_, extra⟩
    rw [eq i]
    exact ranks.mp rank i
  · intro p
    have card := p.size
    subst k
    refine ⟨⟨⟨rfl, p.good⟩, ranks.mpr (fun i => ?_)⟩, p.auxRank⟩
    rw [← eq i]
    exact p.ranks i

end Andreev.ControlTest
