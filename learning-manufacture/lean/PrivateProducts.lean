module

public import LocalMean

/-! # Tri-Sum-And, §8: private products and the bias of short parities

Work on the subhost indexed by the nonzero coordinates of the frequency.
The contribution of a product with two private inputs can be integrated
out exactly, even when the remaining rows have arbitrary overlaps.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Filter Topology
open scoped Classical
variable {n m s : ℕ}

def bias (H : FiveHost n s) := avg fun x => sign (parity (generator tsa H x))

def labels (H : FiveHost n s) (x : Bits n) :=
  parity (fun i => parity ((x ∘ H i) ∘ Sum.inl))

def oddLabels (H : FiveHost n s) :=
  Finset.univ.filter fun j => labels H (unitBit j) = true

def exposed (H : FiveHost n s) :=
  Finset.univ.filter fun p : Fin s × Fin 2 => Sum.inr p.2 ∈ shared H p.1

def isolated (H : FiveHost n s) :=
  Finset.univ.filter fun i => ∀ a : Fin 2, Sum.inr a ∉ shared H i

def vertices (H : FiveHost n s) := (Finset.univ.image (uses H)).card

lemma closed (H : FiveHost n s) (hb : bias H ≠ 0) : ClosedRows H := by
  intro i hi
  apply hb
  obtain ⟨a,ha⟩ := hi
  let j := H i (Sum.inl a)
  have he (x : Bits n) : generator tsa H (shift (unitBit j) x) =
      shift (unitBit i) (generator tsa H x) := by
    funext l
    unfold generator tsa
    rw [tri_eq]
    by_cases hl : l = i
    · subst l
      have e : (shift (unitBit j) x ∘ H i) ∘ Sum.inl =
          shift (unitBit a) ((x ∘ H i) ∘ Sum.inl) := by
        funext t
        simp [j,shift,unitBit]
      have r : (shift (unitBit j) x ∘ H i) ∘ Sum.inr =
          (x ∘ H i) ∘ Sum.inr := by
        funext t
        simp [j,shift,unitBit]
      unfold labelled
      rw [e,r,flip_parity]
      simp [shift,unitBit]
    · have eq : shift (unitBit j) x ∘ H l = x ∘ H l := by
        funext t
        simp [j,shift,unitBit,ha l hl t]
      rw [eq]
      simp [shift,unitBit,hl]
  apply balanced (fun x => parity (generator tsa H x)) (unitBit j)
  intro x
  rw [he,flip_parity]

def factor (H : FiveHost n s) (x : Bits n) (i : Fin s) :=
  sign (andTwo ((x ∘ H i) ∘ Sum.inr))

def partialPhase (H : FiveHost n s) (S : Finset (Fin s)) (x : Bits n) :=
  sign (labels H x) * ∏ i ∈ S, factor H x i

lemma bias_eq (H : FiveHost n s) :
    bias H = avg (partialPhase H Finset.univ) := by
  unfold bias
  congr 1
  funext x
  rw [parity_product,partialPhase,labels,parity_product,← Finset.prod_mul_distrib]
  simp only [generator,tsa,tri_eq,labelled,sign_xor,factor]

lemma labels_shift (H : FiveHost n s) (x z : Bits n) :
    labels H (shift z x) = (labels H x ^^ labels H z) := by
  unfold labels parity
  exact (congrArg (dot (fun _ => true)) (funext fun i =>
    dot_shift (fun _ => true) ((x ∘ H i) ∘ Sum.inl) ((z ∘ H i) ∘ Sum.inl))).trans
      (dot_shift _ (fun i => parity ((x ∘ H i) ∘ Sum.inl))
        (fun i => parity ((z ∘ H i) ∘ Sum.inl)))

lemma odd_bound (H : FiveHost n s) (hb : bias H ≠ 0) :
    (oddLabels H).card ≤ (exposed H).card := by
  let f := fun p : Fin s × Fin 2 => H p.1 (Sum.inr p.2)
  suffices oddLabels H ⊆ (exposed H).image f from
    (Finset.card_le_card this).trans Finset.card_image_le
  intro j hj
  have ht := (Finset.mem_filter.mp hj).2
  obtain ⟨i,a,ha⟩ : ∃ i a, H i (Sum.inl a) = j := by
    by_contra! h
    have hz (i : Fin s) : (unitBit j ∘ H i) ∘ Sum.inl = zeroWord 3 := by
      funext a
      simp [unitBit,h,zeroWord]
    simp only [labels,hz,parity,dot_comm (fun _ => true) (zeroWord 3),dot_zero] at ht
    change dot _ (zeroWord s) = true at ht
    rw [dot_comm,dot_zero] at ht
    contradiction
  by_contra h
  have hm (l : Fin s) (b : Fin 2) : H l (Sum.inr b) ≠ j := by
    intro he
    have hn : i ≠ l := by
      rintro rfl
      exact Sum.inl_ne_inr ((H i).injective (ha.trans he.symm))
    apply h
    exact Finset.mem_image.mpr ⟨(l,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hn,_,ha.trans he.symm⟩⟩,he⟩
  have he (x : Bits n) : partialPhase H Finset.univ (shift (unitBit j) x) =
      -1 * partialPhase H Finset.univ x := by
    have hr (l : Fin s) : (shift (unitBit j) x ∘ H l) ∘ Sum.inr = (x ∘ H l) ∘ Sum.inr := by
      funext b
      simp [shift,unitBit,hm]
    simp only [partialPhase,labels_shift,ht,sign_xor,factor,hr]
    rw [show sign true = -1 by rfl]
    ring
  have hu := changeVar (shift (unitBit j)) (partialPhase H Finset.univ)
  simp only [he,scale] at hu
  apply hb
  rw [bias_eq]
  linarith

lemma integrate_product (H : FiveHost n s) {i : Fin s} (hi : i ∈ isolated H)
    {S : Finset (Fin s)} (hs : i ∉ S) :
    avg (partialPhase H (insert i S)) = (1/2) * avg (partialPhase H S) := by
  let r : Fin 2 ↪ Fin n := ⟨fun a => H i (Sum.inr a),(H i).injective.comp Sum.inr_injective⟩
  let mask := fun (z : Bits n) (j : Fin n) => if j ∈ Set.range r then z j else false
  have miss (l : Fin s) (a : Slot 3 2) (ha : l ≠ i ∨ ∃ b, a = Sum.inl b) :
      H l a ∉ Set.range r := by
    rintro ⟨b,hb⟩
    by_cases hl : l = i
    · subst l
      obtain ⟨c,rfl⟩ := ha.resolve_left (not_not.mpr rfl)
      exact Sum.inr_ne_inl ((H i).injective hb)
    exact (Finset.mem_filter.mp hi).2 b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,a,hb.symm⟩)
  have he (x z : Bits n) :
      partialPhase H (insert i S) (shift (mask z) x) =
        partialPhase H S x * sign (andTwo (shift x z ∘ r)) := by
    have hl (l : Fin s) :
        (shift (mask z) x ∘ H l) ∘ Sum.inl = (x ∘ H l) ∘ Sum.inl := by
      funext a
      simp only [Function.comp_apply,shift,Equiv.coe_fn_mk,mask,
        ite_eq_right (miss l (.inl a) (.inr ⟨a,rfl⟩)),Bool.xor_false]
    have hf : (∏ l ∈ S, factor H (shift (mask z) x) l) = ∏ l ∈ S, factor H x l := by
      apply Finset.prod_congr rfl
      intro l h
      have hn : l ≠ i := by rintro rfl; contradiction
      have hr : (shift (mask z) x ∘ H l) ∘ Sum.inr = (x ∘ H l) ∘ Sum.inr := by
        funext b
        simp only [Function.comp_apply,shift,Equiv.coe_fn_mk,mask,
          ite_eq_right (miss l (.inr b) (.inl hn)),Bool.xor_false]
      rw [factor,hr]
      rfl
    have hr : (shift (mask z) x ∘ H i) ∘ Sum.inr = shift x z ∘ r := by
      funext b
      have hb : H i (.inr b) ∈ Set.range r := ⟨b,rfl⟩
      change (x _ ^^ mask z (H i (.inr b))) = (z (H i (.inr b)) ^^ x (H i (.inr b)))
      unfold mask
      rw [ite_eq_left hb,Bool.xor_comm]
    simp only [partialPhase,Finset.prod_insert hs,hf,labels,hl]
    rw [factor,hr]
    ring
  have hm (x : Bits n) : avg (fun z => sign (andTwo (shift x z ∘ r))) = 1/2 :=
    (changeVar (shift x) (fun z => sign (andTwo (z ∘ r)))).trans
      ((restrictAvg r (fun y => sign (andTwo y))).trans and_bias)
  calc
    _ = avg (fun z => avg (fun x => partialPhase H (insert i S) (shift (mask z) x))) := by
      simp only [changeVar,constAvg]
    _ = _ := by
      rw [exchange]
      simp only [he,scale,hm]
      simp only [mul_comm _ (1/2 : ℝ),scale]

lemma bound_isolated (H : FiveHost n s) :
    |bias H| ≤ (1/2 : ℝ)^(isolated H).card := by
  have hu (S : Finset (Fin s)) : |avg (partialPhase H S)| ≤ 1 := by
    have ha (x : Bits n) : |partialPhase H S x| = 1 := by
      have h (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
      simp [partialPhase,abs_mul,Finset.abs_prod,factor,h]
    rw [abs_le]
    constructor
    · exact (constAvg (A := Bits n) (-1)).symm.le.trans (mono fun x =>
        (abs_le.mp (ha x).le).1)
    exact (mono (g := fun _ => 1) (fun x => (abs_le.mp (ha x).le).2)).trans (constAvg _).le
  have h (T : Finset (Fin s)) (ht : T ⊆ isolated H) (S : Finset (Fin s)) (hs : T ⊆ S) :
      |avg (partialPhase H S)| ≤ (1/2 : ℝ)^T.card := by
    induction T using Finset.induction_on generalizing S with
    | empty => simpa using hu S
    | @insert i T hi ih =>
      have hm := Finset.insert_subset_iff.mp hs
      have he := Finset.insert_subset_iff.mp ht
      have hp : T ⊆ S.erase i := fun j hj => Finset.mem_erase.mpr
        ⟨fun e => hi (e ▸ hj),hm.2 hj⟩
      have hv := integrate_product H he.1 (Finset.notMem_erase i S)
      rw [Finset.insert_erase hm.1] at hv
      rw [hv,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2), Finset.card_insert_of_notMem hi,
        pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/2)]
      exact ih he.2 _ hp
  rw [bias_eq]
  exact h _ (Finset.Subset.refl _) _ (Finset.subset_univ _)

lemma slot_budget (H : FiveHost n s) (hc : ClosedRows H) :
    2 * vertices H + (exposed H).card ≤ 7 * s := by
  have ha := Finset.sum_le_sum (s := Finset.univ.image (uses H)) (fun j hj => cost_fiber H j hj)
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (uses H) hp),
    Fintype.sum_prod_type, Finset.sum_const, smul_eq_mul, mul_comm] at ha
  have he : (exposed H).card = ∑ i : Fin s, ∑ a : Fin 2,
      if Sum.inr a ∈ shared H i then 1 else 0 := by
    unfold exposed
    have eq := Fintype.sum_prod_type (fun p : Fin s × Fin 2 =>
      if Sum.inr p.2 ∈ shared H p.1 then (1:ℕ) else 0)
    rw [← Finset.sum_filter] at eq
    simpa only [Finset.sum_const,smul_eq_mul,mul_one] using eq
  rw [he]
  refine (Nat.add_le_add_right ha _).trans ?_
  rw [← Finset.sum_add_distrib]
  have hu (i : Fin s) : (∑ a : Slot 3 2, cost H (i,a)) +
      (∑ a : Fin 2, if Sum.inr a ∈ shared H i then 1 else 0) = 7 := by
    have hl (a : Fin 3) : Sum.inl a ∈ shared H i := by
      have hi := hc i
      unfold privateAt at hi
      push Not at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi a⟩
    rw [Fintype.sum_sum_type,add_assoc,← Finset.sum_add_distrib]
    simp [cost,hl,Fin.sum_univ_two]
    split_ifs <;> decide
  simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (mul_comm _ _).le

lemma count_isolated (H : FiveHost n s) :
    s ≤ (isolated H).card + (exposed H).card := by
  have h : Finset.univ ⊆ isolated H ∪ (exposed H).image Prod.fst := by
    intro i _
    by_cases hi : ∀ a : Fin 2, Sum.inr a ∉ shared H i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    push Not at hi
    obtain ⟨a,ha⟩ := hi
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
  simpa only [Finset.card_univ,Fintype.card_fin] using
    (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))

/-- The private-bits lemma in integer form. The slack q in twice the
vertex count bounds both the label weight and the lost factors of 1/2. -/
theorem private_bits (H : FiveHost n s) (hb : bias H ≠ 0) {q : ℕ}
    (hv : 7*s ≤ 2*vertices H + q) :
    |bias H| ≤ (1/2 : ℝ)^(s-q) ∧ (oddLabels H).card ≤ q := by
  have h := slot_budget H (closed H hb)
  have he := count_isolated H
  refine ⟨(bound_isolated H).trans ?_, (odd_bound H hb).trans (by omega)⟩
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end BooleanQuadratic.TriSum
