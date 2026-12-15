module

public import MiddleBitCount

/-! Deterministic ordered binary decision diagrams. Nodes may share
successors, skip variables, or halt before the end of the input order. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

abbrev Input (n : ℕ) := Fin n ⊕ Fin n
abbrev Bits (n : ℕ) := Input n → Bool

variable {m n h : ℕ} {π : Order n} {Node : Type}

def bits (n : ℕ) (z : Pair) : Bits n
  | .inl i => decide (i.val ∈ z.1)
  | .inr i => decide (i.val ∈ z.2)

def merge (π : Order n) (h : ℕ) (x y : Bits n) : Bits n :=
  fun i => if (π i).val < h then x i else y i

def stage (π : Order n) : Option (Input n) → ℕ
  | some i => (π i).val
  | none => 2*n

structure OBDD (π : Order n) (Node : Type) where
  root : Node
  query : Node → Option (Input n)
  child : Node → Bool → Node
  output : Node → Prop
  ordered : ∀ s i b, query s = some i → (π i).val < stage π (query (child s b))

namespace OBDD

variable (D : OBDD π Node)

private theorem decrease (s : Node) (i : Input n) (b : Bool) (hs : D.query s = some i) :
    2*n - stage π (D.query (D.child s b)) < 2*n - stage π (D.query s) := by
  have := D.ordered s i b hs
  have := (π i).isLt
  rw [hs,stage]
  omega

def eval (s : Node) (x : Bits n) : Prop :=
  match _hs : D.query s with
  | none => D.output s
  | some i => eval (D.child s (x i)) x
termination_by 2*n - stage π (D.query s)
decreasing_by exact D.decrease _ _ _ _hs

private theorem after (s : Node) (x y : Bits n) (h : ℕ) (hs : h ≤ stage π (D.query s)) :
    D.eval s (merge π h x y) = D.eval s y := by
  rw [eval,eval]
  split
  · rfl
  next i he =>
    rw [he,stage] at hs
    rw [show merge π h x y i = y i from ite_eq_right (not_lt.mpr hs)]
    exact after _ x y h (hs.trans (D.ordered s i _ he).le)
termination_by 2*n - stage π (D.query s)
decreasing_by exact D.decrease _ _ _ (by assumption)

/-- Freeze the prefix. The same node works for every suffix. -/
theorem reaches (s : Node) (h : ℕ) (x : Bits n) :
    ∃ a : Node, ∀ y, D.eval s (merge π h x y) = D.eval a y := by
  by_cases hs : h ≤ stage π (D.query s)
  · exact ⟨s,fun y => D.after s x y h hs⟩
  cases he : D.query s with
  | none =>
    refine ⟨s,fun y => ?_⟩
    rw [eval,eval]
    split <;> first | rfl | grind
  | some i =>
    rw [he,stage] at hs
    obtain ⟨a,ha⟩ := reaches (D.child s (x i)) h x
    refine ⟨a,fun y => ?_⟩
    rw [eval]
    split
    · grind
    next j hj =>
      obtain rfl := Option.some.inj (he.symm.trans hj)
      rw [show merge π h x y i = x i from ite_eq_left (lt_of_not_ge hs)]
      exact ha y
termination_by 2*n - stage π (D.query s)
decreasing_by exact D.decrease _ _ _ (by assumption)

end OBDD

def combined (π : Order n) (h : ℕ) (z b : Pair) : Pair :=
  (fill z.1 (left π h) b.1,fill z.2 (right π h) b.2)

theorem combined_mem (π : Order n) (h : ℕ) {z : Pair} (hz : z ∈ space n) (b : Pair) :
    combined π h z b ∈ space n := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_product.mpr ⟨mem_powerset.mpr (union_subset
    (sdiff_subset.trans (mem_powerset.mp hx)) (inter_subset_right.trans (left_sub π h))),
    mem_powerset.mpr (union_subset (sdiff_subset.trans (mem_powerset.mp hy))
      (inter_subset_right.trans (right_sub π h)))⟩

theorem mem_left (π : Order n) (h : ℕ) (i : Fin n) :
    i.val ∈ left π h ↔ h ≤ (π (.inl i)).val := by
  simp [left,Fin.val_inj]

theorem mem_right (π : Order n) (h : ℕ) (i : Fin n) :
    i.val ∈ right π h ↔ h ≤ (π (.inr i)).val := by
  simp [right,Fin.val_inj]

theorem combined_bits (π : Order n) (h : ℕ) (z b : Pair) :
    bits n (combined π h z b) = merge π h (bits n z) (bits n b) := by
  funext i
  cases i with
  | inl i =>
    simp only [bits,combined,fill,mem_union,mem_sdiff,mem_inter,mem_left,merge]
    by_cases hi : h ≤ (π (.inl i)).val
    · simp [hi,not_lt.mpr hi]
    simp [hi,lt_of_not_ge hi]
  | inr i =>
    simp only [bits,combined,fill,mem_union,mem_sdiff,mem_inter,mem_right,merge]
    by_cases hi : h ≤ (π (.inr i)).val
    · simp [hi,not_lt.mpr hi]
    simp [hi,lt_of_not_ge hi]

/-- Bit i of the ordinary product, numbered from the low end. -/
def productBit (i : ℕ) (z : Pair) : Prop := (num z.1 * num z.2).testBit i = true

theorem high_iff (hn : 1 ≤ n) (z : Pair) :
    high (product n z) ↔ productBit (n-1) z := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  subst n
  let a := num z.1 * num z.2
  have he : product (k+1) z = (a : G (k+1)) := by simp [product,val,a]
  unfold high productBit
  rw [he,ZMod.val_natCast,Nat.succ_sub_one]
  have hh : (a % 2^(k+1)).testBit k = a.testBit k := by simp [Nat.testBit_mod_two_pow]
  change _ ↔ a.testBit k = true
  rw [← hh,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have hb : a % 2^(k+1) / 2^k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hc := Nat.le_div_iff_mul_le (x := 1) (y := a % 2^(k+1)) (Nat.two_pow_pos k)
  rw [one_mul] at hc
  rw [Nat.mod_eq_of_lt hb]
  rw [pow_succ] at hb hc ⊢
  omega

/-- General transfer from rows to a fixed-length message or a reached node. -/
theorem row_transfer {ρ : Order m} {k : ℕ} [Fintype Node] (g : Node → Pair → Prop)
    (h : ∀ z ∈ space m, ∃ s, ∀ b,
      row m (left ρ k) (right ρ k) z b = g s b) :
    (rows m (left ρ k) (right ρ k)).card ≤ Fintype.card Node := by
  have hs : rows m (left ρ k) (right ρ k) ⊆ univ.image g := by
    intro f hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    obtain ⟨s,he⟩ := h z hz
    exact mem_image.mpr ⟨s,mem_univ _,(funext he).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_univ.le))

def OBDD.Computes (D : OBDD π Node) (i : ℕ) : Prop :=
  ∀ z ∈ space n, D.eval D.root (bits n z) ↔ productBit i z

theorem OBDD.rows_le [Fintype Node] (D : OBDD π Node) (hn : 1 ≤ n)
    (hd : D.Computes (n-1)) (k : ℕ) :
    (rows n (left π k) (right π k)).card ≤ Fintype.card Node := by
  apply row_transfer (fun s b => D.eval s (bits n b))
  intro z hz
  obtain ⟨a,ha⟩ := D.reaches D.root k (bits n z)
  refine ⟨a,fun b => ?_⟩
  change high (product n (combined π k z b)) = _
  rw [high_iff hn,← hd _ (combined_mem π k hz b),combined_bits]
  exact ha _

private theorem transfer_loss {a b k : ℕ} (h : 2^n ≤ a*2^k) (he : a ≤ b) :
    2^n ≤ b*2^k := h.trans (Nat.mul_le_mul_right _ he)

/-- Theorem 1, counting all nodes including the terminals. -/
theorem middle_bit_obdd [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node)
    (hd : D.Computes (n-1)) : 2^n ≤ Fintype.card Node * 2^6638 := by
  obtain ⟨k,_,hk⟩ := middle_bit_rows hn π
  exact transfer_loss hk (D.rows_le hn hd k)

/-- A fully levelled diagram starts at level zero and advances by one
on each edge. All its terminals are at level 2*n. -/
def OBDD.Levelled (D : OBDD π Node) : Prop :=
  stage π (D.query D.root) = 0 ∧
  ∀ s i b, D.query s = some i → stage π (D.query (D.child s b)) = (π i).val + 1

private theorem OBDD.reaches_level (D : OBDD π Node) (hl : D.Levelled)
    (x : Bits n) (k : ℕ) (hk : k ≤ 2*n) :
    ∃ a : Node, stage π (D.query a) = k ∧
      ∀ y, D.eval D.root (merge π k x y) = D.eval a y := by
  induction k with
  | zero =>
    refine ⟨D.root,hl.1,fun y => ?_⟩
    exact D.after _ _ _ _ (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    cases hq : D.query a with
    | none =>
      rw [hq,stage] at ha
      omega
    | some i =>
      rw [hq,stage] at ha
      have hb := hl.2 a i (x i) hq
      rw [ha] at hb
      refine ⟨D.child a (x i),hb,fun y => ?_⟩
      have hm : merge π k x (merge π (k+1) x y) = merge π (k+1) x y := by
        funext j
        simp only [merge]
        split <;> split <;> first | rfl | omega
      rw [← hm,he,OBDD.eval]
      split
      · grind
      next j hj =>
        obtain rfl := Option.some.inj (hq.symm.trans hj)
        rw [show merge π (k+1) x y i = x i from ite_eq_left (by omega)]
        exact D.after _ _ _ _ hb.ge

/-- For fully levelled OBDDs the same lower bound holds at one level. -/
theorem levelled_width [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node)
    (hd : D.Computes (n-1)) (hl : D.Levelled) :
    ∃ k ≤ 2*n, 2^n ≤ (univ.filter (fun a => stage π (D.query a) = k)).card * 2^6638 := by
  obtain ⟨k,hk,hc⟩ := middle_bit_rows hn π
  refine ⟨k,hk,transfer_loss hc ?_⟩
  rw [← Fintype.card_coe (univ.filter (fun a => stage π (D.query a) = k))]
  refine row_transfer (fun s b => D.eval s.val (bits n b)) ?_
  intro z hz
  obtain ⟨a,ha,he⟩ := D.reaches_level hl (bits n z) k hk
  refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,fun b => ?_⟩
  change high (product n (combined π k z b)) = _
  rw [high_iff hn,← hd _ (combined_mem π k hz b),combined_bits]
  exact he _

end MiddleBit
