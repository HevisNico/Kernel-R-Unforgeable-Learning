module

public import ProductCodegree

/-! # Counting product lists covered after cancelling repetitions

Mark one representative per unordered product avoiding the pins.
Every representative has at least one further occurrence. After
choosing the representatives, each further occurrence has at most
2s possibilities. This pays for the two free ends of the representative.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m s : ℕ}

abbrev Ends (n : ℕ) := Fin n × Fin n
abbrev Products (n s : ℕ) := Fin s → Ends n

def ends (H : FiveHost n s) : Products n s :=
  fun i => (H i (.inr 0), H i (.inr 1))

def key (p : Ends n) := ({p.1,p.2} : Finset _)

def Repeats (T : Finset (Fin n)) (f : Products n s) :=
  ∀ i, (f i).1 ∉ T → (f i).2 ∉ T → ∃ j, j ≠ i ∧ key (f j) = key (f i)

lemma repeats (H : FiveHost n s) {T : Finset (Fin n)} (h : Covers (oddGraph H) T) :
    Repeats T (ends H) := by
  intro i hi hj
  let a := (ends H i).1
  let b := (ends H i).2
  by_contra! hn
  have he : (fun l => decide (edge (H l) a b)) = unitBit i := by
    funext l
    apply Bool.eq_iff_iff.mpr
    rw [unitBit,decide_eq_true_iff,decide_eq_true_iff]
    constructor
    · intro he
      by_contra hl
      apply hn l hl
      change ({H l (.inr 0),H l (.inr 1)} : Finset _) = {a,b}
      rcases he with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · rw [h0,h1]
      rw [h0,h1,Finset.pair_comm]
    rintro rfl
    exact Or.inl ⟨rfl,rfl⟩
  have hu : oddGraph H a b = true := by
    unfold oddGraph parity
    rw [he,dot_unit]
  exact (h a b hu).elim hi hj

lemma key_eq {p q : Ends n} (h : key p = key q) : p = q ∨ p = q.swap := by
  have h1 : p.1 ∈ key q := h ▸ (show p.1 ∈ key p by simp [key])
  have h2 : p.2 ∈ key q := h ▸ (show p.2 ∈ key p by simp [key])
  have h3 : q.1 ∈ key p := h.symm ▸ (show q.1 ∈ key q by simp [key])
  have h4 : q.2 ∈ key p := h.symm ▸ (show q.2 ∈ key q by simp [key])
  simp only [key,Finset.mem_insert,Finset.mem_singleton] at h1 h2 h3 h4
  simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap]
  grind

def orient (P : Finset (Ends n)) := P ∪ P.image Prod.swap

lemma orient_card (P : Finset (Ends n)) : (orient P).card ≤ 2*P.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

lemma in_orient {p q : Ends n} {P : Finset (Ends n)} (hq : q ∈ P) (h : key p = key q) :
    p ∈ orient P := by
  rcases key_eq h with rfl | rfl
  · exact Finset.mem_union_left _ hq
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)

def choices (T : Finset (Fin n)) (S B : Finset (Fin s)) (v : ↥S → Ends n) (i : Fin s) :=
  if h : i ∈ S then {v ⟨i,h⟩}
  else if i ∈ B then orient (Finset.univ.image v)
  else orient (T ×ˢ Finset.univ)

def lists (T : Finset (Fin n)) (S B : Finset (Fin s)) :=
  if S.card ≤ B.card ∧ Disjoint S B then
    Finset.univ.biUnion (fun v : ↥S → Ends n => Fintype.piFinset (choices T S B v))
  else ∅

lemma transversal {α β : Type} [DecidableEq α] [DecidableEq β] (J : Finset α) (g : α → β) :
    ∃ S ⊆ J, S.image g = J.image g ∧ Set.InjOn g S := by
  choose e he using fun z : ↥(J.image g) => Finset.mem_image.mp z.property
  let S := Finset.univ.image e
  have hs : S ⊆ J := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact (he z).1
  refine ⟨S,hs,Finset.Subset.antisymm (Finset.image_mono g hs) ?_,?_⟩
  · intro z hz
    exact Finset.mem_image.mpr ⟨e ⟨z,hz⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (he ⟨z,hz⟩).2⟩
  intro x hx y hy h
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  exact congrArg e (Subtype.ext ((he u).2.symm.trans (h.trans (he v).2)))

lemma representatives {T : Finset (Fin n)} {f : Products n s} (h : Repeats T f) :
    ∃ S B, f ∈ lists T S B := by
  let J := Finset.univ.filter fun i => (f i).1 ∉ T ∧ (f i).2 ∉ T
  let g := fun i => key (f i)
  obtain ⟨S,hS,hg,hI⟩ := transversal J g
  let B := J \ S
  have he : S.image g ⊆ B.image g := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi1,hi2⟩ := (Finset.mem_filter.mp (hS hi)).2
    obtain ⟨j,hne,hj⟩ := h i hi1 hi2
    have hm : j ∈ J := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases key_eq hj with he | he <;> simp [he,hi1,hi2]
    have hn : j ∉ S := fun hs => hne (hI hs hi hj)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hm,hn⟩,hj⟩
  have hc : S.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn hI]
    exact (Finset.card_le_card he).trans Finset.card_image_le
  have hd : Disjoint S B := Finset.disjoint_left.mpr fun _ hi hb => (Finset.mem_sdiff.mp hb).2 hi
  refine ⟨S,B,?_⟩
  rw [lists,ite_eq_left (And.intro hc hd)]
  refine Finset.mem_biUnion.mpr ⟨fun i => f i.val,Finset.mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  unfold choices
  split
  · exact Finset.mem_singleton_self _
  next hi =>
    split
    next hb =>
      have hu : g i ∈ S.image g := by
        rw [hg]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hb).1
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hu
      exact in_orient (q := f j)
        (Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩) hji.symm
    next hb =>
      by_cases ha : (f i).1 ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
      have hu : (f i).2 ∈ T := by
        by_contra hz
        exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hz⟩,hi⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f i).swap,
        Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,rfl⟩)

lemma choice_count (T : Finset (Fin n)) (S B : Finset (Fin s)) (hd : Disjoint S B)
    (v : ↥S → Ends n) :
    (Fintype.piFinset (choices T S B v)).card ≤
      (2*s)^B.card * (2*T.card*n)^(s-S.card-B.card) := by
  rw [Fintype.card_piFinset]
  let f := fun i => if i ∈ S then 1 else if i ∈ B then 2*s else 2*T.card*n
  have h (i) : (choices T S B v i).card ≤ f i := by
    unfold choices f
    split
    next _ => simp
    next _ =>
      split
      · refine (orient_card _).trans (Nat.mul_le_mul_left _
          (Finset.card_image_le.trans ?_))
        simpa using Finset.card_le_univ S
      · refine (orient_card _).trans_eq ?_
        rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_assoc]
  refine (Finset.prod_le_prod (fun i _ => h i)).trans_eq ?_
  unfold f
  rw [Finset.prod_ite,Finset.prod_const_one,one_mul,Finset.prod_ite,
    Finset.prod_const,Finset.prod_const]
  have hb : (Finset.univ.filter fun i => i ∉ S).filter (fun i => i ∈ B) = B := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
    exact fun hi hs => Finset.disjoint_left.mp hd hs hi
  rw [hb,show (Finset.univ.filter fun i => i ∉ S).filter (fun i => i ∉ B) =
      Finset.univ \ (S ∪ B) by ext; simp [not_or],
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    Finset.card_union_of_disjoint hd,Nat.sub_add_eq]

lemma lists_count (T : Finset (Fin n)) (S B : Finset (Fin s))
    (ht : T.card^2 ≤ s) (hs : s ≤ n^2) :
    ((lists T S B).card : ℝ) ≤ (2*n*Real.sqrt s)^s := by
  unfold lists
  split
  next h =>
    have hu := Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (s := Finset.univ) (fun v _ => choice_count T S B h.2 v))
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fun,
      Fintype.card_coe] at hu
    have hc : Fintype.card (Ends n) = n^2 := by simp [Ends,pow_two]
    rw [hc] at hu
    refine (Nat.cast_le.mpr hu).trans ?_
    push_cast
    let L := (2:ℝ)*n*Real.sqrt s
    have hl : 0 ≤ L := by unfold L; positivity
    have hv : (T.card:ℝ) ≤ Real.sqrt s :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast ht) (by positivity)
    have hw : Real.sqrt s ≤ n :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hs) (by positivity)
    have h1 : (2:ℝ)*T.card*n ≤ L := by
      unfold L
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    have h2 : (2:ℝ)*s ≤ L := by
      unfold L
      nlinarith [mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg (s:ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ (s:ℝ))]
    have h3 : (n:ℝ)^2*(2*s) ≤ L^2 := by
      unfold L
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [show 0 ≤ (n:ℝ)^2*s by positivity]
    have hj : S.card + B.card ≤ s := by
      rw [← Finset.card_union_of_disjoint h.2]
      simpa using Finset.card_le_univ (S ∪ B)
    have hsb := h.1
    rw [show (2*(s:ℝ))^B.card = (2*s:ℝ)^S.card * (2*s:ℝ)^(B.card-S.card) by
      rw [← pow_add,Nat.add_sub_of_le hsb],← mul_assoc,← mul_assoc,← mul_pow]
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) h3 S.card)
      (pow_le_pow_left₀ (by positivity) h2 (B.card-S.card)) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1 (s-S.card-B.card)) (by positivity)
      (by positivity)).trans_eq ?_
    rw [← pow_mul,← pow_add,← pow_add,show 2*S.card+(B.card-S.card)+(s-S.card-B.card) = s by omega]
  simp
  positivity

lemma product_count (T : Finset (Fin n)) (ht : T.card^2 ≤ s) (hs : s ≤ n^2) :
    (Fintype.card {f : Products n s // Repeats T f} : ℝ) ≤ (8*n*Real.sqrt s)^s := by
  let A := fun p : Finset (Fin s) × Finset (Fin s) => lists T p.1 p.2
  have hc : Fintype.card {f : Products n s // Repeats T f} ≤
      (Finset.univ.biUnion A).card := by
    let e := fun f : {f : Products n s // Repeats T f} =>
      (⟨f.val,by
        obtain ⟨S,B,h⟩ := representatives f.property
        exact Finset.mem_biUnion.mpr ⟨(S,B),Finset.mem_univ _,h⟩⟩ : ↥(Finset.univ.biUnion A))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e
      (fun _ _ h => Subtype.ext (congrArg (fun z : ↥(Finset.univ.biUnion A) => z.val) h))
  refine (Nat.cast_le.mpr (hc.trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (fun p _ => lists_count T p.1 p.2 ht hs)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

end BooleanQuadratic.TriSum
