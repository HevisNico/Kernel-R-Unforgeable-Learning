module

public import MiddleBitOBDD
public import Mathlib.Data.Finset.Sort

/-! Other product bits. Restrict the input order to the retained digits
and run the original diagram on the padded words. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {m n a i : ℕ} {π : Order n} {Node : Type}

/-- Each cut of the induced order is realised by a cut of the old order. -/
private theorem induced (π : Order n) (f : Input m → Input n) (hf : Function.Injective f) :
    ∃ ρ : Order m, ∀ h ≤ 2*m, ∃ k, ∀ j, (π (f j)).val < k ↔ (ρ j).val < h := by
  let g := fun j => π (f j)
  let s := univ.image g
  have hc : s.card = 2*m := by
    unfold s
    rw [card_image_of_injective _ (show Function.Injective g from π.injective.comp hf),card_univ]
    simp [Input,two_mul]
  let e := fun j => (⟨g j,mem_image_of_mem _ (mem_univ _)⟩ : s)
  have he : Function.Bijective e := by
    constructor
    · exact fun _ _ h => hf (π.injective (congrArg Subtype.val h))
    rintro ⟨x,hx⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨j,rfl⟩
  let o := s.orderIsoOfFin hc
  let ρ : Order m := (Equiv.ofBijective e he).trans o.symm.toEquiv
  refine ⟨ρ,fun h hh => ?_⟩
  by_cases ht : h < 2*m
  · let b : Fin (2*m) := ⟨h,ht⟩
    refine ⟨(o b).val.val,fun j => ?_⟩
    change e j < o b ↔ o.symm (e j) < b
    rw [← o.lt_iff_lt (x := o.symm (e j)),o.apply_symm_apply]
  refine ⟨2*n,fun j => ?_⟩
  exact iff_of_true (π (f j)).isLt ((ρ j).isLt.trans_le (by omega))

def pad (m a : ℕ) (x : Word) : Word :=
  (x ∩ range m).image (fun i => i+a)

def padded (m a : ℕ) (z : Pair) : Pair := (pad m a z.1,pad m a z.2)

private theorem pad_sub (h : m+a ≤ n) (x : Word) : pad m a x ⊆ range n := by
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  have := mem_range.mp (mem_inter.mp hl).2
  exact mem_range.mpr (by omega)

private theorem pad_num {x : Word} (h : x ⊆ range m) (a : ℕ) :
    num (pad m a x) = num x * 2^a := by
  unfold pad num
  rw [inter_eq_left.mpr h,sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he),sum_mul]
  exact sum_congr rfl fun _ _ => pow_add _ _ _

private theorem padded_bit (a : ℕ) {z : Pair} (hz : z ∈ space m) :
    productBit (m-1+2*a) (padded m a z) ↔ productBit (m-1) z := by
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  change (num (pad m a z.1) * num (pad m a z.2)).testBit _ = true ↔ _
  rw [pad_num (mem_powerset.mp hx),pad_num (mem_powerset.mp hy),
    show num z.1 * 2^a * (num z.2 * 2^a) = num z.1 * num z.2 * 2^(2*a) by
      rw [two_mul,pow_add]; ring,
    Nat.testBit_mul_two_pow]
  simp [productBit]

private def inj (ha : m+a ≤ n) : Fin m → Fin n :=
  fun i => ⟨i.val + a,by omega⟩

private def place (ha : m+a ≤ n) : Input m → Input n := Sum.map (inj ha) (inj ha)

private theorem place_inj (ha : m+a ≤ n) : Function.Injective (place ha) := by
  intro j k
  cases j <;> cases k <;> simp [place,inj,Fin.ext_iff]

private theorem pad_read (ha : m+a ≤ n) (z : Pair) (j : Input m) :
    bits n (padded m a z) (place ha j) = bits m z j := by
  cases j <;> simp [bits,padded,pad,place,inj]

private theorem pad_fixed (ha : m+a ≤ n) (z : Pair) (j : Input n)
    (hj : ¬∃ k, place ha k = j) : bits n (padded m a z) j = false := by
  cases j with
  | inl i =>
    suffices i.val ∉ pad m a z.1 by simp [bits,padded,this]
    intro h
    obtain ⟨l,hl,he⟩ := mem_image.mp h
    exact hj ⟨.inl ⟨l,mem_range.mp (mem_inter.mp hl).2⟩,congrArg Sum.inl (Fin.ext he)⟩
  | inr i =>
    suffices i.val ∉ pad m a z.2 by simp [bits,padded,this]
    intro h
    obtain ⟨l,hl,he⟩ := mem_image.mp h
    exact hj ⟨.inr ⟨l,mem_range.mp (mem_inter.mp hl).2⟩,congrArg Sum.inr (Fin.ext he)⟩

private theorem pad_merge (ha : m+a ≤ n) {ρ : Order m} {k h : ℕ}
    (hk : ∀ j, (π (place ha j)).val < k ↔ (ρ j).val < h) (z b : Pair) :
    bits n (padded m a (combined ρ h z b)) =
      merge π k (bits n (padded m a z)) (bits n (padded m a b)) := by
  funext j
  by_cases hj : ∃ l, place ha l = j
  · obtain ⟨l,rfl⟩ := hj
    rw [pad_read,combined_bits]
    simp only [merge,pad_read,hk]
  simp [merge,pad_fixed ha _ _ hj]

theorem restricted_obdd [Fintype Node] (D : OBDD π Node) (hm : 1 ≤ m) (ha : m+a ≤ n)
    (hd : D.Computes (m-1+2*a)) : 2^m ≤ Fintype.card Node * 2^6638 := by
  obtain ⟨ρ,ho⟩ := induced π (place ha) (place_inj ha)
  obtain ⟨h,hh,hc⟩ := middle_bit_rows hm ρ
  obtain ⟨k,hk⟩ := ho h hh
  suffices (rows m (left ρ h) (right ρ h)).card ≤ Fintype.card Node from
    hc.trans (Nat.mul_le_mul_right _ this)
  apply row_transfer (fun s b => D.eval s (bits n (padded m a b)))
  intro z hz
  obtain ⟨s,hs⟩ := D.reaches D.root k (bits n (padded m a z))
  refine ⟨s,fun b => ?_⟩
  let w := combined ρ h z b
  have hw : padded m a w ∈ space n :=
    mem_product.mpr ⟨mem_powerset.mpr (pad_sub ha _),mem_powerset.mpr (pad_sub ha _)⟩
  change high (product m (combined ρ h z b)) = _
  rw [high_iff hm,← padded_bit a (combined_mem ρ h hz b),← hd _ hw,pad_merge ha hk]
  exact hs _

/-- Other product bits, with the same absolute constant. -/
theorem other_product_bits [Fintype Node] (D : OBDD π Node) (hi : i+2 ≤ 2*n)
    (hd : D.Computes i) :
    2^min (i+1) (2*n-i-1) ≤ Fintype.card Node * 2^6638 := by
  let m := min (i+1) (2*n-i-1)
  let a := if i < n then 0 else n-m
  have hm : 1 ≤ m := by unfold m; omega
  have ha : m+a ≤ n := by unfold a m; split <;> omega
  have he : m-1+2*a = i := by unfold a m; split <;> omega
  exact restricted_obdd D hm ha (by rwa [he])

end MiddleBit
