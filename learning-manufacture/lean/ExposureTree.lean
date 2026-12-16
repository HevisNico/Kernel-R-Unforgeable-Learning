module

public import ProbeTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Binary observations. A test may depend on all preceding replies.
The inductive semantics permits early termination and repeated queries.
The finite enumeration below uses only fresh addresses. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped Classical

abbrev Bits (I : Type) := I → Bool
abbrev Test (I : Type) := Bits I → Bool

variable {I : Type} {k d : ℕ}

inductive Reads (I : Type) : ℕ → Test I → Prop
  | stop (d : ℕ) (b : Bool) : Reads I d (fun _ => b)
  | ask {d : ℕ} (i : I) (a b : Test I) (ha : Reads I d a) (hb : Reads I d b) :
      Reads I (d+1) (fun x => if x i then a x else b x)

theorem Reads.pad {f : Test I} (h : Reads I d f) {e : ℕ} (he : d ≤ e) :
    Reads I e f := by
  induction h generalizing e with
  | stop => exact .stop _ _
  | ask i a b _ _ ha hb =>
    cases e with
    | zero => omega
    | succ e => exact .ask i a b (ha (by omega)) (hb (by omega))

variable [DecidableEq I]

def tests (s : Finset I) : ℕ → Finset (Test I)
  | 0 => univ.image (fun b : Bool => fun _ => b)
  | d+1 => s.biUnion fun i =>
      ((tests (s.erase i) d) ×ˢ (tests (s.erase i) d)).image
        (fun p x => if x i then p.1 x else p.2 x)

theorem fork {s : Finset I} {i : I} (hi : i ∈ s) {a b : Test I}
    (ha : a ∈ tests (s.erase i) d) (hb : b ∈ tests (s.erase i) d) :
    (fun x => if x i then a x else b x) ∈ tests s (d+1) := by
  rw [tests]
  exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

private theorem constant {s : Finset I} (h : d ≤ s.card) (c : Bool) :
    (fun _ => c) ∈ tests s d := by
  induction d generalizing s with
  | zero => exact mem_image.mpr ⟨c,mem_univ _,rfl⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have ht := ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
    simpa only [ite_self] using fork hi ht ht

theorem pad {s : Finset I} {f : Test I} (h : f ∈ tests s d) (hs : d < s.card) :
    f ∈ tests s (d+1) := by
  induction d generalizing s f with
  | zero =>
    rw [tests] at h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact constant hs b
  | succ d ih =>
    rw [tests] at h
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hf
    have hc : d < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    exact fork hi (ih (mem_product.mp hab).1 hc) (ih (mem_product.mp hab).2 hc)

def freeze (s : Finset I) (v x : Bits I) : Bits I := fun i => if i ∈ s then x i else v i

theorem normalize {s : Finset I} {f : Test I} (hf : Reads I d f)
    (hs : d ≤ s.card) (v : Bits I) : (fun x => f (freeze s v x)) ∈ tests s d := by
  induction hf generalizing s v with
  | stop => exact constant hs _
  | @ask d i a b _ _ ha hb =>
    by_cases hi : i ∈ s
    · have h : d ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
      have eq (x : Bits I) : freeze (s.erase i) (Function.update v i (x i)) x = freeze s v x := by
        funext j
        by_cases e : j = i
        · subst j; simp [freeze,hi]
        simp [freeze,e]
      refine Eq.mp (congrArg (fun g => g ∈ tests s (d+1)) ?_)
        (fork hi (ha h (Function.update v i true)) (hb h (Function.update v i false)))
      funext x
      simp only [show freeze s v x i = x i by simp [freeze,hi]]
      cases e : x i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [← e,eq]
    have e (x : Bits I) : freeze s v x i = v i := by simp [freeze,hi]
    simp only [e]
    cases v i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact pad (hb (by omega) v) hs
    exact pad (ha (by omega) v) hs

theorem enumeration [Fintype I] {f : Test I} (hf : Reads I d f)
    (hs : d ≤ Fintype.card I) : f ∈ tests univ d := by
  have hu (v x : Bits I) : freeze univ v x = x := by funext i; simp [freeze]
  simpa only [hu] using normalize hf (s := univ) (by simpa using hs) (fun _ => false)

def count (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | d+1 => (k+d+1) * count k d ^ 2

theorem count_le : count k d * (k+d+2) ≤ (2*(k+2))^(2^d) := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    rw [pow_succ 2 d,pow_mul,count]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [mul_pow]
    have h : (k+d+1)*(k+(d+1)+2) ≤ (k+d+2)^2 := by nlinarith
    rw [mul_comm (k+d+1),mul_assoc]
    exact Nat.mul_le_mul_left _ h

theorem tests_card {s : Finset I} (hs : s.card = k+d) :
    (tests s d).card ≤ count k d := by
  induction d generalizing s with
  | zero =>
    rw [tests,count]
    exact card_image_le.trans (by simp)
  | succ d ih =>
    rw [tests,count,← Nat.add_assoc] at *
    refine le_trans (card_biUnion_le_card_mul _ _ (count k d ^ 2) ?_) (by rw [hs])
    intro i hi
    have h := ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
    refine card_image_le.trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul h h

end Exposure
