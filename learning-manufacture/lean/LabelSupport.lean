module

public import ShortParity
public import FibreMass

/-! # Support of a subspace in the kernel of the parity labels (§8)

Group the rows by their columns across all words of the subspace.
A parity vertex used exactly twice forces equal columns. A small
column class must use a vertex of multiplicity at least three, since
otherwise the class itself would be a closed subhost.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m s K R : ℕ}

def pivot (H : FiveHost n m) (p : Fin m × Fin 3) := H p.1 (Sum.inl p.2)

def positions (D : Finset (Bits m)) := supp D ×ˢ (Finset.univ : Finset (Fin 3))

def column (D : Finset (Bits m)) (i : Fin m) (x : ↥D) := x.val i

def colours (D : Finset (Bits m)) := (supp D).image (column D)

def occurrences (H : FiveHost n m) (D : Finset (Bits m)) (j : Fin n) :=
  (positions D).filter fun p => pivot H p = j

/-- Only the absence of singleton parity labels in each word is needed. -/
def Paired (H : FiveHost n m) (x : Bits m) :=
  ∀ i, x i = true → ∀ a : Fin 3, ∃ l, x l = true ∧ l ≠ i ∧
    ∃ b : Fin 3, H l (.inl b) = H i (.inl a)

lemma mate (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    {j : Fin n} {p : Fin m × Fin 3} (h : p ∈ occurrences H D j)
    (x : ↥D) (he : x.val p.1 = true) :
    ∃ q ∈ occurrences H D j, q.1 ≠ p.1 ∧ x.val q.1 = true := by
  obtain ⟨l,hl,hn,b,hb⟩ := hp x.val x.property p.1 he p.2
  have hm : l ∈ supp D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.val,x.property,hl⟩
  exact ⟨(l,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,Finset.mem_univ _⟩,
    hb.trans (Finset.mem_filter.mp h).2⟩,hn,hl⟩

lemma pair_or_three (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    {j : Fin n} {p : Fin m × Fin 3} (h : p ∈ occurrences H D j)
    (hsmall : (occurrences H D j).card < 3) :
    ∃ q ∈ occurrences H D j, q.1 ≠ p.1 ∧ column D q.1 = column D p.1 := by
  have hm := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hm).2
  obtain ⟨q,hq,hn,_⟩ := mate H hp h ⟨x,hx⟩ he
  have hne : p ≠ q := fun e => hn (congrArg Prod.fst e.symm)
  have heq : ({p,q} : Finset _) = occurrences H D j := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset h (Finset.singleton_subset_iff.mpr hq))
    rw [Finset.card_pair hne]
    omega
  refine ⟨q,hq,hn,?_⟩
  funext y
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hy
    obtain ⟨r,hr,hrq,hrt⟩ := mate H hp hq y hy
    rw [← heq,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hrt
    contradiction
  intro hy
  obtain ⟨r,hr,hrp,hrt⟩ := mate H hp h y hy
  rw [← heq,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · contradiction
  exact hrt

def heavy (H : FiveHost n m) (D : Finset (Bits m)) :=
  (positions D).filter fun p => 3 ≤ (occurrences H D (pivot H p)).card

lemma heavy_bound (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x) :
    (heavy H D).card + 6*((positions D).image (pivot H)).card ≤ 9*(supp D).card := by
  let f := fun p => if 3 ≤ (occurrences H D (pivot H p)).card then 1 else 0
  have h (j : Fin n) (hj : j ∈ (positions D).image (pivot H)) :
      (∑ p ∈ occurrences H D j, f p) + 6 ≤ ∑ _p ∈ occurrences H D j, 3 := by
    by_cases h3 : 3 ≤ (occurrences H D j).card
    · have hle := Finset.sum_le_sum (s := occurrences H D j)
        (fun p _ => show f p ≤ 1 by unfold f; split <;> decide)
      simp only [Finset.sum_const,smul_eq_mul,mul_one] at hle ⊢
      omega
    obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hj
    have hm : p ∈ occurrences H D j := Finset.mem_filter.mpr ⟨hp',he⟩
    obtain ⟨q,hq,hn,_⟩ := pair_or_three H hp hm (by omega)
    have h2 := Finset.one_lt_card.mpr
      (show ∃ a ∈ occurrences H D j, ∃ b ∈ occurrences H D j, a ≠ b from
        ⟨q,hq,p,hm,fun e => hn (congrArg Prod.fst e)⟩)
    have hz : ∑ p ∈ occurrences H D j, f p = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      simp [f,(Finset.mem_filter.mp hr).2,h3]
    rw [hz,Finset.sum_const,smul_eq_mul]
    omega
  have hu := Finset.sum_le_sum h
  unfold occurrences at hu
  have ht := fun p (hp' : p ∈ positions D) => Finset.mem_image_of_mem (pivot H) hp'
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to ht,
    Finset.sum_fiberwise_of_maps_to ht,Finset.sum_const,Finset.sum_const,smul_eq_mul,
    smul_eq_mul] at hu
  have he : ∑ p ∈ positions D, f p = (heavy H D).card := by
    unfold f heavy
    rw [← Finset.sum_filter]
    simp
  rw [he,show (positions D).card = (supp D).card*3 by simp [positions]] at hu
  omega

def pickRows (S : Finset (Fin m)) : Fin S.card ↪ Fin m :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

lemma picked (S : Finset (Fin m)) (i : Fin S.card) : pickRows S i ∈ S :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).property

lemma picked_all {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    ∃ a, pickRows S a = i := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩

lemma vertices_le (H : FiveHost n m) (D : Finset (Bits m)) :
    vertices (H ∘ pickRows (supp D)) ≤
      ((positions D).image (pivot H)).card + 2*(supp D).card := by
  let f := fun p : Fin m × Fin 2 => H p.1 (.inr p.2)
  let A := (supp D ×ˢ Finset.univ).image f
  have ha : A.card ≤ 2*(supp D).card := by
    refine Finset.card_image_le.trans ?_
    simp [mul_comm]
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ A).trans
    (Nat.add_le_add_left ha _))
  intro j hj
  obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hj
  cases a with
  | inl a => exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(pickRows (supp D) i,a),Finset.mem_product.mpr ⟨picked _ _,Finset.mem_univ _⟩,rfl⟩)
  | inr a => exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(pickRows (supp D) i,a),Finset.mem_product.mpr ⟨picked _ _,Finset.mem_univ _⟩,rfl⟩)

def block (D : Finset (Bits m)) (c : ↥D → Bool) :=
  (supp D).filter fun i => column D i = c

lemma small_block (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    (hc : Clear H (2*s)) {c : ↥D → Bool} (h : c ∈ colours D)
    (ht : (block D c).card < 2*s) :
    c ∈ (heavy H D).image (fun p => column D p.1) := by
  obtain ⟨i,hi,hcol⟩ := Finset.mem_image.mp h
  have hpos : 0 < (block D c).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hcol⟩⟩
  let e := pickRows (block D c)
  by_contra hn
  have hcl : ClosedRows (H ∘ e) := by
    intro l hl
    obtain ⟨a,ha⟩ := hl
    have hu := Finset.mem_filter.mp (picked (block D c) l)
    let p : Fin m × Fin 3 := (e l,a)
    have hm : p ∈ positions D := Finset.mem_product.mpr ⟨hu.1, Finset.mem_univ _⟩
    have he : (occurrences H D (pivot H p)).card < 3 := by
      by_contra! h3
      exact hn (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hm,h3⟩,hu.2⟩)
    obtain ⟨q,hq,hne,hqcol⟩ := pair_or_three H hp (p := p) (Finset.mem_filter.mpr ⟨hm,rfl⟩) he
    have hq' := Finset.mem_filter.mp hq
    have hb : q.1 ∈ block D c := Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp hq'.1).1,hqcol.trans hu.2⟩
    obtain ⟨j,hj⟩ := picked_all hb
    apply ha j (fun h => hne (hj.symm.trans (congrArg e h))) (.inl q.2)
    change H (pickRows (block D c) j) (.inl q.2) = pivot H p
    rw [hj]
    exact hq'.2
  have hu := slot_budget _ hcl
  apply hc _ hpos ht.le e
  change vertices (H ∘ e) ≤ 7*(block D c).card/2
  omega

lemma colour_bound (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    (hc : Clear H (2*s)) :
    2*s*(colours D).card ≤ (supp D).card + 2*s*(heavy H D).card := by
  let A := (heavy H D).image (fun p => column D p.1)
  have he : ∑ c ∈ colours D, (block D c).card = (supp D).card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := supp D) (t := colours D)
      (g := column D) (fun i hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
    simpa [block] using h
  have h := Finset.sum_le_sum (s := colours D) (fun c h => show
      2*s ≤ (block D c).card + (if c ∈ A then 2*s else 0) by
        by_cases ht : (block D c).card < 2*s
        · rw [ite_eq_left (show c ∈ A from small_block H hp hc h ht)]
          omega
        omega)
  rw [Finset.sum_add_distrib,he,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_comm (colours D).card] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Finset.card_le_card
    (show (colours D).filter (· ∈ A) ⊆ A from fun _ hi => (Finset.mem_filter.mp hi).2)).trans
      Finset.card_image_le)

lemma dimension_le {D : Finset (Bits m)} {d : ℕ} (h : D.card = 2^d) :
    d ≤ (colours D).card := by
  let f := fun (x : ↥D) (c : ↥(colours D)) => c.val x
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ supp D
    · exact congrFun he ⟨column D i,Finset.mem_image_of_mem _ hi⟩
    have hz (v : ↥D) : v.val i = false := by
      cases hvi : v.val i with
      | false => rfl
      | true => exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.val,v.property,hvi⟩)).elim
    rw [hz,hz]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe,h] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Each column class contributes at most one dimension. -/
theorem support_bound (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    (hc : Clear H (2*s)) (he : expands K R H) (hK : 0 < K) (hk : 6*s ≤ K)
    (hr : (supp D).card ≤ R) {d : ℕ} (hd : D.card = 2^d) :
    s*d ≤ (supp D).card := by
  have hdim := dimension_le hd
  refine (Nat.mul_le_mul_left s hdim).trans ?_
  by_cases hz : (supp D).card = 0
  · have hh := Finset.card_image_le (s := supp D) (f := column D)
    change (colours D).card ≤ _ at hh
    rw [show (colours D).card = 0 by omega,mul_zero]
    omega
  have hv := expand_slack hK _ (he _ (by omega) hr (pickRows (supp D)))
  have ht := vertices_le H D
  have hh := heavy_bound H hp
  have hle : (heavy H D).card ≤ 3*((supp D).card/K) := by omega
  have hsmall : 2*s*(heavy H D).card ≤ (supp D).card := by
    refine (Nat.mul_le_mul_left (2*s) hle).trans ?_
    rw [← mul_assoc,show 2*s*3 = 6*s by ring]
    exact (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le _ _)
  have h := colour_bound H hp hc
  rw [mul_assoc 2 s (colours D).card] at h
  omega

theorem label_spread (H : FiveHost n m) {D : Finset (Bits m)} (hp : ∀ x ∈ D, Paired H x)
    (hc : Clear H (2*s)) (he : expands K R H) (hK : 0 < K) (hk : 6*s ≤ K)
    (hr : (supp D).card ≤ R) : Spread s D := by
  intro U hu _ d hd
  exact support_bound H (fun x hx => hp x (hu hx)) hc he hK hk
    ((Finset.card_le_card (support_mono hu)).trans hr) hd

end BooleanQuadratic.TriSum
