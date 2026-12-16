module

public import ExposurePolicy

/-! Cut a complete observer before its last e probes. A restriction to the
chosen face and any translation of its origin preserve the residual query budget. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I O : Type} [DecidableEq I] {d e K : ℕ}

def agrees (s : Finset I) (x y : Bits I) := ∀ i ∉ s, y i = x i

structure Cut (K e : ℕ) (b : Bits I → O) (S : Bits I → Finset I) : Prop where
  size : ∀ x, (S x).card = K
  stable : ∀ x y, agrees (S x) x y → S y = S x
  tail : ∀ x, ∃ g, Policy I O e g ∧ ∀ y, agrees (S x) x y → b y = g y

variable [Fintype O]

theorem cut {s : Finset I} {b : Bits I → O} (h : b ∈ family O s (d+e))
    (hs : s.card = K+d) :
    ∃ S, Cut K e b S ∧ ∀ x, S x ⊆ s := by
  induction d generalizing b s with
  | zero =>
    simp only [zero_add] at h
    exact ⟨fun _ => s,⟨fun _ => hs,fun _ _ _ => rfl,
      fun _ => ⟨b,family_policy h,fun _ _ => rfl⟩⟩,fun _ => Subset.rfl⟩
  | succ d ih =>
    rw [Nat.succ_add,family] at h
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp h
    obtain ⟨⟨a,c⟩,hac,rfl⟩ := mem_image.mp hb
    have hc : (s.erase i).card = K+d := by rw [card_erase_of_mem hi]; omega
    obtain ⟨S,hS,tS⟩ := ih (mem_product.mp hac).1 hc
    obtain ⟨T,hT,tT⟩ := ih (mem_product.mp hac).2 hc
    let U := fun x : Bits I => if x i then S x else T x
    have hu (x) : U x ⊆ s.erase i := by unfold U; split; exact tS _; exact tT _
    have same (x y) (hy : agrees (U x) x y) : y i = x i :=
      hy i (fun hi' => notMem_erase i s (hu _ hi'))
    refine ⟨U,⟨?_,?_,?_⟩,fun x => (hu x).trans (erase_subset _ _)⟩
    · intro x; unfold U; split; exact hS.size _; exact hT.size _
    · intro x y hy
      have he := same _ _ hy
      by_cases hx : x i = true
      · simp only [U,he,hx,ite_true] at hy ⊢
        exact hS.stable _ _ hy
      simp only [U,he,hx,Bool.false_eq_true,ite_false] at hy ⊢
      exact hT.stable _ _ hy
    intro x
    by_cases hx : x i = true
    · obtain ⟨g,hg,hz⟩ := hS.tail x
      refine ⟨g,hg,fun y hy => ?_⟩
      simp only [same _ _ hy,hx,ite_true]
      exact hz y (by simpa only [U,hx,ite_true] using hy)
    obtain ⟨g,hg,hz⟩ := hT.tail x
    refine ⟨g,hg,fun y hy => ?_⟩
    simp only [same _ _ hy,hx,Bool.false_eq_true,ite_false]
    exact hz y (by simpa only [U,hx,Bool.false_eq_true,ite_false] using hy)

def shift (s : Finset I) (x : Bits I) (z : Bits ↥s) : Bits I :=
  fun i => if hi : i ∈ s then xor (x i) (z ⟨i,hi⟩) else x i

omit [Fintype O] in
theorem Policy.shift {b : Bits I → O} (hb : Policy I O e b) (s : Finset I) (x : Bits I) :
    Policy ↥s O e (fun z => b (Exposure.shift s x z)) := by
  induction hb with
  | stop => exact .stop _ _
  | @ask e i a b _ _ ha hb =>
    by_cases hi : i ∈ s
    · let j : ↥s := ⟨i,hi⟩
      have eq (z) : Exposure.shift s x z i = xor (x i) (z j) := by simp [Exposure.shift,hi,j]
      simp only [eq]
      cases x i
      · simp only [Bool.false_xor]; exact .ask j _ _ ha hb
      have flip (u : Bool) : xor true u = true ↔ ¬ u = true := by cases u <;> decide
      simp only [flip,ite_not]
      exact .ask j _ _ hb ha
    have eq (z) : Exposure.shift s x z i = x i := by simp [Exposure.shift,hi]
    simp only [eq]
    cases x i
    · exact hb.pad (by omega)
    exact ha.pad (by omega)

theorem Cut.local_mem {b : Bits I → O} {S : Bits I → Finset I}
    (h : Cut K e b S) (hk : e ≤ K) (x : Bits I) :
    (fun z => b (shift (S x) x z)) ∈ family O univ e := by
  obtain ⟨g,hg,he⟩ := h.tail x
  have ha (z) : b (shift (S x) x z) = g (shift (S x) x z) :=
    he _ (fun i hi => by simp [shift,hi])
  simp only [ha]
  exact (hg.shift (S x) x).mem (by rw [Fintype.card_coe,h.size]; exact hk)

end Exposure
