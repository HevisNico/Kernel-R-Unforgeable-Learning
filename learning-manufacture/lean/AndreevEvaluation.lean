module

public import AndreevCharacters
public import AndreevRows

/-! # Evaluating the three tests of Section 8

The binary character of the surviving side at a root ignores the whole
diagonal block. Everywhere else it suffices to evaluate the left side for
the control test, and the difference of the two trits for a clause.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {v D : ℕ} {K : Type} [Field K] {F : List (Triple v)} {x : K}

def Pair.side {P : K[X]} (q : Pair P) (flag : Bool) := if flag then q.v else q.u

private theorem bit_weight : ∀ (a : ZMod 2) (b t : Bool),
    (if b = !t then a else 0) = a * (bit b + bit t) := by decide

private theorem aux_weight : ∀ (a s : ZMod 2) (t : Bool),
    (if decide (s = 1) = !t then a else 0) = a * (s + bit t) := by decide

private theorem binary_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide

namespace Family
variable (d : Family v D K) (T : Table F D)

theorem side_log (c : Coord K 2) (z : Copies v D) (s : Vector v) (t : Bool)
    (hn : ((d.pair z s).side t).eval x ≠ 0) :
    c.val (((d.pair z s).side t).eval x) =
      (∑ i, ∑ l, c.val ((d.factor (.inl (i,l))).eval x) * (bit (z i l) + bit t)) +
      ∑ j, c.val ((d.factor (.inr j)).eval x) * (s j + bit t) := by
  have e : (d.pair z s).side t = part univ d.factor (select z s) (!t) := by
    cases t <;> rfl
  rw [e] at hn ⊢
  rw [c.part_log _ _ _ hn, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
      bit_weight _ (z i l) t
  · exact sum_congr rfl fun j _ => aux_weight _ (s j) t

theorem control_iff (c : Coord K 2) (k : Var v) (j : Fin D)
    (hn : d.poly.eval x ≠ 0) (even : c.val (d.poly.eval x) = 0)
    (hl : ∀ i l, c.val ((d.factor (.inl (i,l))).eval x) = T.L k j i l)
    (hb : ∀ i, c.val ((d.factor (.inr i)).eval x) = T.B (.inr k) i)
    (z : Copies v D) (s : Vector v) :
    Control ((d.pair z s).u.eval x) ((d.pair z s).v.eval x) ↔
      T.linear k j z = T.matrix s (.inr k) := by
  have e := (d.pair z s).prod
  rw [← e, eval_mul] at hn even
  rw [control_log c hn even]
  have h := d.side_log c z s false (left_ne_zero_of_mul hn)
  change c.val (((d.pair z s).side false).eval x) = 0 ↔ _
  rw [h]
  simp only [hl, hb, show bit false = 0 from rfl, add_zero, binary_zero]
  rfl

theorem clause_iff (c : Coord K 3) (j : Fin F.length) (hn : d.poly.eval x ≠ 0)
    (hl : ∀ i l, c.val ((d.factor (.inl (i,l))).eval x) = T.trit j i l)
    (hb : ∀ i, c.val ((d.factor (.inr i)).eval x) = 0)
    (z : Copies v D) (s : Vector v) :
    Clause ((d.pair z s).u.eval x) ((d.pair z s).v.eval x) ↔ T.ratio j z ≠ 0 := by
  rw [← (d.pair z s).prod, eval_mul] at hn
  have hu := left_ne_zero_of_mul hn
  have hw := right_ne_zero_of_mul hn
  rw [clause_log c hu hw]
  have diff (a : ZMod 3) (b : Bool) :
      (if b = true then a else 0) - (if b = false then a else 0) = a * sign b := by
    cases b <;> simp [sign]
  change c.val ((part univ d.factor (select z s) true).eval x) -
    c.val ((part univ d.factor (select z s) false).eval x) ≠ 0 ↔ _
  rw [c.part_log _ _ _ hu, c.part_log _ _ _ hw, ← sum_sub_distrib,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [diff, hl, hb, select, zero_mul, sum_const_zero, add_zero, Table.ratio]

theorem survivor (c : Coord K 2) (i : Var v) (l : Fin D) (b : Choice v) (s : Vector v) :
    let q := d.pair (repeatBits b) s
    let x := d.a (i,l)
    (q.side (b i)).eval x ≠ 0 ∧
      (Root (q.u.eval x) (q.v.eval x) ↔ c.val ((q.side (b i)).eval x) = 0) := by
  intro q x
  have hu : q.u.eval x = 0 ↔ b i = true :=
    part_at_root d.factor (select (repeatBits b) s) true (d.root_iff (i,l))
  have hw : q.v.eval x = 0 ↔ b i = false :=
    part_at_root d.factor (select (repeatBits b) s) false (d.root_iff (i,l))
  cases h : b i
  · have hn := mt hu.mp (by simp [h])
    simp [Pair.side, hn, Root, hw.mpr h, c.kernel hn, Sq]
  · have hn := mt hw.mp (by simp [h])
    simp [Pair.side, hn, Root, hu.mpr h, c.kernel hn, Sq]

theorem root_test (c : Coord K 2) (i : Var v) (l : Fin D)
    (hl : ∀ j, j ≠ i →
      (∑ m, c.val ((d.factor (.inl (j,m))).eval (d.a (i,l)))) = T.rootBit i j)
    (hb : ∀ j, c.val ((d.factor (.inr j)).eval (d.a (i,l))) = T.B (.inl i) j)
    (b : Choice v) (s : Vector v) :
    let q := d.pair (repeatBits b) s
    Root (q.u.eval (d.a (i,l))) (q.v.eval (d.a (i,l))) ↔
      T.matrix s (.inl i) = T.root b i := by
  obtain ⟨hn, he⟩ := d.survivor c i l b s
  dsimp only
  rw [he, d.side_log c _ _ _ hn]
  let r (j : Var v) := ∑ m, c.val ((d.factor (.inl (j,m))).eval (d.a (i,l)))
  have off : ∑ j, r j * (bit (b j) + bit (b i)) =
      ∑ j ∈ univ.erase i, (bit (b j) + bit (b i)) * T.rootBit i j := by
    rw [← add_sum_erase _ _ (mem_univ i), (binary_zero _ _).mpr rfl, mul_zero, zero_add]
    apply sum_congr rfl
    intro j hj
    rw [mul_comm, ← hl j (mem_erase.mp hj).1]
  simp only [repeatBits, ← sum_mul, hb]
  refine Iff.trans ?_ (binary_zero (T.matrix s (.inl i)) (T.root b i))
  rw [off, Table.root, Table.matrix, Table.matrix]
  simp only [mul_add, sum_add_distrib, mul_one, ← sum_mul]
  apply iff_of_eq
  congr 1
  ring

end Family

variable [NeZero D] [Fintype K]

omit [Fintype K] in
theorem check_image {ι : Type} [Fintype ι] {P : K[X]} (q : Pair P)
    (test : K → K → Prop) (g : ι → K) :
    checkOn q (univ.image g) test ↔ ∀ i, test (q.u.eval (g i)) (q.v.eval (g i)) := by
  simp [checkOn]

/-- It is enough to give logarithms of individual factors. There is no
quantification over assignments or factor pairs in the input data. -/
def of_coordinates (d : Family v D K) (T : Table F D) (c : Coord K 2) (t : Coord K 3)
    (ctrl : Var v → Fin D → K) (cl : Fin F.length → K)
    (len : F.length ≤ D) (ranks : T.Ranks) (inj : Function.Injective cl)
    (hn : ∀ k j, d.poly.eval (ctrl k j) ≠ 0)
    (even : ∀ k j, c.val (d.poly.eval (ctrl k j)) = 0)
    (hl : ∀ k j i l, c.val ((d.factor (.inl (i,l))).eval (ctrl k j)) = T.L k j i l)
    (hb : ∀ k j i, c.val ((d.factor (.inr i)).eval (ctrl k j)) = T.B (.inr k) i)
    (hr : ∀ i l j, j ≠ i →
      (∑ m, c.val ((d.factor (.inl (j,m))).eval (d.a (i,l)))) = T.rootBit i j)
    (ha : ∀ i l j, c.val ((d.factor (.inr j)).eval (d.a (i,l))) = T.B (.inl i) j)
    (hc : ∀ j, d.poly.eval (cl j) ≠ 0)
    (ht : ∀ j i l, t.val ((d.factor (.inl (i,l))).eval (cl j)) = T.trit j i l)
    (hz : ∀ j i, t.val ((d.factor (.inr i)).eval (cl j)) = 0) : LocalData F D K where
  d := d
  T := T
  B := univ.image (Function.uncurry ctrl)
  C := univ.image cl
  controls := card_image_le.trans (by simp [Var])
  clauses := card_image_le.trans (by simpa using len)
  ranks := ranks
  binary := by
    intro z s
    rw [check_image, Table.Controls, Prod.forall]
    exact forall_congr' fun k => forall_congr' fun j =>
      d.control_iff T c k j (hn k j) (even k j) (hl k j) (hb k j) z s
  roots := by
    intro b s
    rw [d.all_roots, check_image, Prod.forall]
    exact ⟨fun h i => (d.root_test T c i 0 (hr i 0) (ha i 0) b s).mp (h i 0),
      fun h i l => (d.root_test T c i l (hr i l) (ha i l) b s).mpr (h i)⟩
  address := cl
  distinct := inj
  addresses := rfl
  atClause b s j := d.clause_iff T t j (hc j) (ht j) (hz j) (repeatBits b) s

end Andreev
