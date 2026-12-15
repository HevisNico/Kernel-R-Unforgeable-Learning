module

public import MiddleBitHidden

/-! Residuals are Boolean predicates on completions. A completion can
specify any bits, with the read coordinates ignored. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {n i : ℕ} {u v X Y : Word} {z z' : Pair} {p : Plan n}

def product (n : ℕ) (z : Pair) : G n := val n z.1 * val n z.2
def fill (x u b : Word) : Word := x \ u ∪ (b ∩ u)
def row (n : ℕ) (u v : Word) (z b : Pair) : Prop :=
  high (product n (fill z.1 u b.1,fill z.2 v b.2))

def rows (n : ℕ) (u v : Word) := (space n).image (row n u v)

structure Matched (n : ℕ) (u v : Word) (z z' : Pair) : Prop where
  xs : z.1 ∩ u = z'.1 ∩ u
  ys : z.2 ∩ v = z'.2 ∩ v
  same : row n u v z = row n u v z'

theorem Matched.on_bit (h : Matched n u v z z') :
    high (product n z) ↔ high (product n z') := by
  have he := congrFun h.same z
  unfold row fill at he
  rw [split_word,split_word,h.xs,h.ys,split_word,split_word] at he
  exact iff_of_eq he

theorem agree_on {x y : Word} (h : x ∩ u = y ∩ u) (hi : i ∈ u) : i ∈ x ↔ i ∈ y := by
  simpa [hi] using (show i ∈ x ∩ u ↔ i ∈ y ∩ u by rw [h])

private theorem toggle_out {x : Word} (hi : i ∈ u) : toggle i x \ u = x \ u := by
  ext j
  by_cases he : j = i <;> simp [mem_toggle,he,hi]

private theorem toggle_in {x y : Word} (h : x ∩ u = y ∩ u) :
    toggle i x ∩ u = toggle i y ∩ u := by
  ext j
  by_cases hj : j ∈ u
  · simp [mem_toggle,hj,agree_on h hj]
  simp [hj]

theorem Matched.fx (h : Matched n u v z z') (hi : i ∈ u) :
    Matched n u v (flipX i z) (flipX i z') := by
  refine ⟨toggle_in h.xs,h.ys,?_⟩
  funext b
  simpa only [row,fill,flipX,toggle_out hi] using congrFun h.same b

theorem Matched.fy (h : Matched n u v z z') (hi : i ∈ v) :
    Matched n u v (flipY i z) (flipY i z') := by
  refine ⟨h.xs,toggle_in h.ys,?_⟩
  funext b
  simpa only [row,fill,flipY,toggle_out hi] using congrFun h.same b

private theorem Matched.free (h : Matched n u v z z') {L b : Word}
    (hl : L ⊆ u) (hb : b ⊆ L) :
    Matched n u v (z.1 \ L ∪ b,z.2) (z'.1 \ L ∪ b,z'.2) := by
  have hout (x : Word) : (x \ L ∪ b) \ u = x \ u := by
    ext j
    simp only [mem_sdiff,mem_union]
    grind
  refine ⟨?_,h.ys,?_⟩
  · ext j
    by_cases hj : j ∈ u
    · simp [hj,agree_on h.xs hj]
    simp [hj]
  funext a
  simpa only [row,fill,hout] using congrFun h.same a

private theorem free_product (z : Pair) {b : Word} (hb : b ⊆ p.L) :
    product n (z.1 \ p.L ∪ b,z.2) =
      sectionVal (val n z.2) (shift p z.1 (val n z.2)) b := by
  have hd : Disjoint (z.1 \ p.L) b :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hb hj)
  change val n (z.1 \ p.L ∪ b) * val n z.2 = _
  unfold val sectionVal shift
  simp only [val,num_union hd,Nat.cast_add]
  ring

private theorem Matched.sections (h : Matched n u v z z') (hl : p.L ⊆ u) :
    ∀ b ⊆ p.L,
      high (sectionVal (val n z.2) (shift p z.1 (val n z.2)) b) ↔
      high (sectionVal (val n z'.2) (shift p z'.1 (val n z'.2)) b) := by
  intro b hb
  rw [← free_product z hb,← free_product z' hb]
  exact (h.free hl hb).on_bit

theorem val_toggle (x : Word) (i n : ℕ) :
    val n (toggle i x) = val n x + (if i ∈ x then -2^i else 2^i) := by
  unfold toggle val
  by_cases h : i ∈ x
  · have he : num x = 2^i + num (x.erase i) := (add_sum_erase _ (fun j => 2^j) h).symm
    rw [ite_eq_left h,ite_eq_left h,he,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp [h,num,sum_insert,add_comm]

theorem Matched.compare (h : Matched n u v z z') (hl : p.L ⊆ u)
    (hz : Pass p z) (hz' : Pass p z') (he : label p (val n z.2) = label p (val n z'.2))
    {a b : Pair} (hm : Matched n u v a b) (ha : Pass p a)
    (hy : val n b.2 - val n a.2 = val n z'.2 - val n z.2) :
    |gap (product n a) (product n b)| < 4*((2:ℤ)^fineR n p.L.card) := by
  have hb : a.1 ∩ p.L = b.1 ∩ p.L := by
    ext i
    by_cases hi : i ∈ p.L
    · simp [hi,agree_on hm.xs (hl hi)]
    simp [hi]
  have sub : a.1 ∩ p.L ⊆ p.L := inter_subset_right
  have hh := compare_sections hz.1 hz'.1 he (h.sections hl) ha hy (hm.sections hl)
    (a.1 ∩ p.L) sub
  rw [← free_product a sub,← free_product b sub,split_word,hb,split_word] at hh
  exact hh

structure Together (p : Plan n) (u v X Y : Word) (z z' : Pair) : Prop where
  mat : Matched n u v z z'
  lab : label p (val n z.2) = label p (val n z'.2)
  fst : Good p X Y z
  snd : Good p X Y z'

theorem Together.base (h : Together p u v X Y z z') (hl : p.L ⊆ u) :
    |gap (product n z) (product n z')| < 4*((2:ℤ)^fineR n p.L.card) :=
  h.mat.compare hl h.fst.base h.snd.base h.lab h.mat h.fst.base rfl

theorem Together.moveX (h : Together p u v X Y z z') (hl : p.L ⊆ u) (hx : X ⊆ u) (hi : i ∈ X) :
    |gap (product n (flipX i z)) (product n (flipX i z'))| < 4*((2:ℤ)^fineR n p.L.card) :=
  h.mat.compare hl h.fst.base h.snd.base h.lab (h.mat.fx (hx hi)) (h.fst.fx i hi) rfl

theorem Together.moveY (h : Together p u v X Y z z') (hl : p.L ⊆ u) (hy : Y ⊆ v) (hi : i ∈ Y) :
    |gap (product n (flipY i z)) (product n (flipY i z'))| < 4*((2:ℤ)^fineR n p.L.card) := by
  refine h.mat.compare hl h.fst.base h.snd.base h.lab (h.mat.fy (hy hi)) (h.fst.fy i hi) ?_
  change val n (toggle i z'.2) - val n (toggle i z.2) = _
  simp only [val_toggle,agree_on h.mat.ys (hy hi),add_sub_add_right_eq_sub]

end MiddleBit
