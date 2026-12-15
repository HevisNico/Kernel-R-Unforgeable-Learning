module

public import ExposureOptimal

/-! Observers with arbitrary leaf labels. A transcript test labels each leaf
by its entire acceptance predicate on the subsequently revealed symbol. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I O : Type} {d k : ℕ}

inductive Policy (I O : Type) : ℕ → (Bits I → O) → Prop
  | stop (d : ℕ) (o : O) : Policy I O d (fun _ => o)
  | ask {d : ℕ} (i : I) (a b : Bits I → O) (ha : Policy I O d a) (hb : Policy I O d b) :
      Policy I O (d+1) (fun x => if x i then a x else b x)

theorem Reads.policy {f : Test I} (h : Reads I d f) : Policy I Bool d f := by
  induction h with
  | stop => exact .stop _ _
  | ask i _ _ _ _ ha hb => exact .ask i _ _ ha hb

theorem Policy.pad {f : Bits I → O} (h : Policy I O d f) {e : ℕ} (he : d ≤ e) :
    Policy I O e f := by
  induction h generalizing e with
  | stop => exact .stop _ _
  | ask i a b _ _ ha hb =>
    cases e with
    | zero => omega
    | succ e => exact .ask i a b (ha (by omega)) (hb (by omega))

variable [DecidableEq I] [Fintype O]

def family (O : Type) [Fintype O] (s : Finset I) : ℕ → Finset (Bits I → O)
  | 0 => univ.image (fun b : O => fun _ => b)
  | d+1 => s.biUnion fun i =>
      ((family O (s.erase i) d) ×ˢ (family O (s.erase i) d)).image
        (fun p x => if x i then p.1 x else p.2 x)

theorem family_fork {s : Finset I} {i : I} (hi : i ∈ s) {a b : Bits I → O}
    (ha : a ∈ family O (s.erase i) d) (hb : b ∈ family O (s.erase i) d) :
    (fun x => if x i then a x else b x) ∈ family O s (d+1) := by
  rw [family]
  exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩

theorem family_policy {s : Finset I} {b : Bits I → O} (h : b ∈ family O s d) :
    Policy I O d b := by
  induction d generalizing s b with
  | zero =>
    rw [family] at h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    exact .stop _ _
  | succ d ih =>
    rw [family] at h
    obtain ⟨i,_,hf⟩ := mem_biUnion.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hf
    exact .ask i a b (ih (mem_product.mp hab).1) (ih (mem_product.mp hab).2)

private theorem constant {s : Finset I} (h : d ≤ s.card) (c : O) :
    (fun _ => c) ∈ family O s d := by
  induction d generalizing s with
  | zero => exact mem_image.mpr ⟨c,mem_univ _,rfl⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have ht := ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
    simpa only [ite_self] using family_fork hi ht ht

private theorem extend {s : Finset I} {f : Bits I → O} (h : f ∈ family O s d) (hs : d < s.card) :
    f ∈ family O s (d+1) := by
  induction d generalizing s f with
  | zero =>
    rw [family] at h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact constant hs b
  | succ d ih =>
    rw [family] at h
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hf
    have hc : d < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    exact family_fork hi (ih (mem_product.mp hab).1 hc) (ih (mem_product.mp hab).2 hc)

theorem Policy.freeze_mem {s : Finset I} {f : Bits I → O} (hf : Policy I O d f)
    (hs : d ≤ s.card) (v : Bits I) : (fun x => f (freeze s v x)) ∈ family O s d := by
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
      refine Eq.mp (congrArg (fun g => g ∈ family O s (d+1)) ?_)
        (family_fork hi (ha h (Function.update v i true)) (hb h (Function.update v i false)))
      funext x
      simp only [show freeze s v x i = x i by simp [freeze,hi]]
      cases e : x i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [← e,eq]
    have e (x : Bits I) : freeze s v x i = v i := by simp [freeze,hi]
    simp only [e]
    cases v i <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact extend (hb (by omega) v) hs
    exact extend (ha (by omega) v) hs

theorem Policy.mem [Fintype I] {f : Bits I → O} (hf : Policy I O d f)
    (hs : d ≤ Fintype.card I) : f ∈ family O univ d := by
  have hu (v x : Bits I) : freeze univ v x = x := by funext i; simp [freeze]
  simpa only [hu] using hf.freeze_mem (s := univ) (by simpa using hs) (fun _ => false)

theorem labelled_count {s : Finset I} (hs : s.card = k+d) :
    (family O s d).card * (k+d+2) ≤ (Fintype.card O * (k+2))^(2^d) := by
  induction d generalizing s with
  | zero =>
    rw [family,add_zero,pow_zero,pow_one]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (card_univ.le))
  | succ d ih =>
    let f := fun i => family O (s.erase i) d
    let B := (Fintype.card O * (k+2))^(2^d)
    have h (i : I) (hi : i ∈ s) :
        ((f i ×ˢ f i).image (fun p x => if x i then p.1 x else p.2 x)).card *
          (k+(d+1)+2) * (k+d+1) ≤ B^2 := by
      have he : (f i).card * (k+d+2) ≤ B :=
        ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_image_le)) ?_
      rw [card_product,mul_assoc]
      refine le_trans ?_ (Nat.pow_le_pow_left he 2)
      rw [mul_pow,← sq]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    rw [family,pow_succ 2 d,pow_mul]
    apply le_of_mul_le_mul_right _ (show 0 < k+d+1 by omega)
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)) ?_
    rw [sum_mul,sum_mul]
    exact (sum_le_sum h).trans (by rw [sum_const,smul_eq_mul,hs,← Nat.add_assoc,mul_comm])

end Exposure
