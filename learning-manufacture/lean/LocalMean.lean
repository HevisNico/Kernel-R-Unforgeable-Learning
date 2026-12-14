module

public import SmallSupports
public import PhaseTransfer

/-! # The single-pair expansion for bounded-support tests (Theorem E)

At m = 2n a clean pair gives gap 1/8 for its parity. Extra overlaps of
that pair, or dense sets of at least three rows, cost O_r(n⁻²).
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical
variable {n m s r : ℕ}

abbrev Row (n : ℕ) := Slot 3 2 ↪ Fin n
def ClosedRows (H : FiveHost n s) := ∀ i, ¬ privateAt H i

def labelSet (R : Row n) := Finset.univ.image (R ∘ Sum.inl)
def rowSet (R : Row n) := Finset.univ.image R

lemma label_card (R : Row n) : (labelSet R).card = 3 := by
  rw [labelSet,Finset.card_image_of_injective _ (R.injective.comp Sum.inl_injective)]
  exact Finset.card_fin _

lemma labels_shared (H : FiveHost n 2) {i j : Fin 2} (h : i ≠ j)
    (hi : ¬ privateAt H i) : labelSet (H i) ⊆ rowSet (H i) ∩ rowSet (H j) := by
  intro t ht
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
  unfold privateAt at hi
  push Not at hi
  obtain ⟨l,hl,b,hb⟩ := hi a
  have he : l = j := by omega
  subst l
  exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
    Finset.mem_image.mpr ⟨_, Finset.mem_univ b, hb⟩⟩

lemma pair_sets (H : FiveHost n 2) (hc : ClosedRows H)
    (hs : 7 ≤ (Finset.univ.image (uses H)).card) :
    labelSet (H 0) = labelSet (H 1) ∧
    ∀ a b : Fin 2, H 0 (Sum.inr a) ≠ H 1 (Sum.inr b) := by
  have hu : Finset.univ.image (uses H) ⊆ rowSet (H 0) ∪ rowSet (H 1) := by
    intro t ht
    obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp ht
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hcard (i) : (rowSet (H i)).card = 5 := by
    simp [rowSet,Finset.card_image_of_injective _ (H i).injective,Slot]
  have hle : (rowSet (H 0) ∩ rowSet (H 1)).card ≤ 3 := by
    have e := Finset.card_union_add_card_inter (rowSet (H 0)) (rowSet (H 1))
    rw [hcard,hcard] at e
    have := Finset.card_le_card hu
    omega
  have h0 := labels_shared H (by decide : (0 : Fin 2) ≠ 1) (hc 0)
  have h1 := labels_shared H (by decide : (1 : Fin 2) ≠ 0) (hc 1)
  rw [Finset.inter_comm] at h1
  have he := Finset.eq_of_subset_of_card_le h0 (by rw [label_card]; exact hle)
  refine ⟨he.trans (Finset.eq_of_subset_of_card_le h1 (by rw [label_card]; exact hle)).symm,?_⟩
  intro a b hab
  have hm : H 0 (Sum.inr a) ∈ labelSet (H 0) := by
    rw [he]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact Sum.inl_ne_inr ((H 0).injective hi)

lemma sign_label (R : Row n) (x : Bits n) :
    sign (parity ((x ∘ R) ∘ Sum.inl)) = ∏ i ∈ labelSet R, sign (x i) := by
  rw [parity_product,labelSet,Finset.prod_image (R.injective.comp Sum.inl_injective).injOn]
  rfl

lemma clean_corr (H : FiveHost n 2) (hc : ClosedRows H)
    (hs : 7 ≤ (Finset.univ.image (uses H)).card) :
    avg (fun x => sign (generator tsa H x 0 ^^ generator tsa H x 1)) = 1/4 := by
  obtain ⟨he,hd⟩ := pair_sets H hc hs
  let f := Sum.elim (fun a : Fin 2 => H 0 (Sum.inr a)) (fun b : Fin 2 => H 1 (Sum.inr b))
  have hinj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inr.inj ((H 0).injective h))
    · exact (hd a b h).elim
    · exact (hd b a h.symm).elim
    exact congrArg Sum.inr (Sum.inr.inj ((H 1).injective h))
  let p := fun y : Fin 2 ⊕ Fin 2 → Bool =>
    sign (andTwo (y ∘ Sum.inl)) * sign (andTwo (y ∘ Sum.inr))
  have hrow (x : Bits n) : sign (generator tsa H x 0 ^^ generator tsa H x 1) =
      p (x ∘ f) := by
    simp only [generator,tsa,tri_eq,labelled,sign_xor,sign_label,he]
    rw [mul_mul_mul_comm,← sq,← sign_label,sign_sq,one_mul]
    rfl
  simp only [hrow]
  rw [show avg (fun x : Bits n => p (x ∘ f)) = avg p from restrictAvg ⟨f,hinj⟩ p,
    ← changeVar (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 2) Bool).symm,prodAvg]
  change avg (fun x => avg (fun y => sign (andTwo x) * sign (andTwo y))) = _
  simp only [scale,and_bias]
  have e := scale (1/2) (fun x => sign (andTwo x))
  rw [and_bias] at e
  simpa only [mul_comm (1/2 : ℝ),show (1/2:ℝ)*(1/2) = 1/4 by norm_num] using e

lemma single_mean (H : FiveHost n m) (i : Fin m) :
    avg (fun x => sign (generator tsa H x i)) = 0 := by
  let G : FiveHost n 1 := fun _ => H i
  have he : ∀ a, privateAt G a := fun a => ⟨0,fun j hj => (hj (Subsingleton.elim _ _)).elim⟩
  have h := private_uniform G he andTwo (fun x => x 0)
  have hz : avg (fun x : Bits 1 => sign (x 0)) = 0 :=
    balanced _ (unitBit 0) (by intro x; simp [unitBit,shift])
  unfold gap at h
  rw [hz,sub_zero,← tri_eq] at h
  change |avg (fun x => sign (generator tsa H x i))| / 2 = 0 at h
  exact abs_eq_zero.mp (by linarith)

lemma pair_gap_upper (H : FiveHost n 2) (q : Bits 2 → Bool) :
    gap (generator tsa H) q ≤ |avg (fun x => sign
      (generator tsa H x 0 ^^ generator tsa H x 1))| / 2 := by
  let F := generator tsa H
  let f := fun y => sign (q y)
  let a := fun _ : Fin 2 => true
  let diff := fun t => walsh f t *
    (avg (fun x => sign (dot t (F x))) - avg (fun y => sign (dot t y)))
  have ht (t : Bits 2) (h : t ≠ a) : diff t = 0 := by
    have hu : ∀ i, avg (fun y : Bits 2 => sign (y i)) = 0 := fun i =>
      balanced _ (unitBit i) (by intro x; simp [unitBit,shift])
    have he : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
    unfold diff
    rw [he]
    cases h0 : t 0 <;> cases h1 : t 1
    · simp [dot,Fin.tail,constAvg]
    · simp [dot,Fin.tail,hu,F,single_mean]
    · simp [dot,Fin.tail,hu,F,single_mean]
    · exact (h (he.trans (by rw [h0,h1]; funext i; fin_cases i <;> rfl))).elim
  have he : avg (fun x => f (F x)) - avg f = diff a := by
    have h1 := expectation_expansion F q
    have h2 := expectation_expansion (fun y : Bits 2 => y) q
    unfold f
    rw [h1,h2,← Finset.sum_sub_distrib,Finset.sum_eq_single a]
    · exact (mul_sub _ _ _).symm
    · intro t _ hn
      rw [← mul_sub]
      exact ht t hn
    simp
  have hb : |walsh f a| ≤ 1 := by
    have h := Finset.single_le_sum (f := fun t => walsh f t ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ a)
    unfold f at h ⊢
    rw [parseval_sign] at h
    simpa using h
  have hd (x : Bits 2) : dot a x = (x 0 ^^ x 1) := by simp [a,dot,Fin.tail]
  change |avg (fun x => f (F x)) - avg f| / 2 ≤ _
  rw [he]
  unfold diff
  simp only [hd,pair_balanced (by decide : (0 : Fin 2) ≠ 1),sub_zero,abs_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hb) (by norm_num)

lemma loose_pair (H : FiveHost n 2) (h : ¬ ClosedRows H) :
    avg (fun x => sign (generator tsa H x 0 ^^ generator tsa H x 1)) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨a,ha⟩ := not_not.mp hi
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
  apply balanced _ (unitBit j)
  intro x
  rw [he]
  fin_cases i <;> simp [shift,unitBit]

def cut (s : ℕ) := min (7*s/2) (4*s-2)
def defect (H : FiveHost n m) (r : ℕ) :=
  ∃ s, 2 ≤ s ∧ s ≤ r ∧ ∃ e : Fin s ↪ Fin m,
    (Finset.univ.image (uses (H ∘ e))).card ≤ cut s

def sameLabel (H : FiveHost n m) := ¬ Function.Injective (fun i => labelSet (H i))

lemma pair_cap (H : FiveHost n m) (e : Fin 2 ↪ Fin m) (hs : 2 ≤ r)
    (h : ¬ defect H r) (q : Bits 2 → Bool) :
    gap (generator tsa (H ∘ e)) q ≤ flag (sameLabel H) / 8 := by
  apply (pair_gap_upper _ _).trans
  by_cases hc : ClosedRows (H ∘ e)
  · have hn : 7 ≤ (Finset.univ.image (uses (H ∘ e))).card := by
      by_contra! hle
      exact h ⟨2,le_rfl,hs,e,show _ ≤ 6 by omega⟩
    have hl : sameLabel H := fun hi =>
      (by decide : (0 : Fin 2) ≠ 1) (e.injective (hi (pair_sets _ hc hn).1))
    rw [clean_corr _ hc hn]
    norm_num [flag,hl]
  rw [loose_pair _ hc,abs_zero,zero_div]
  exact div_nonneg (flag_nn _) (by norm_num)

lemma peel_bound (F : Bits n → Bits (s+1))
    (hf : ∀ q : Bits (s+1) → ℝ, avg (fun x => q (shift (unitBit 0) (F x))) =
      avg (fun x => q (F x)))
    {c : ℝ} (ht : ∀ q, gap (fun x => Fin.tail (F x)) q ≤ c) (q : Bits (s+1) → Bool) :
    gap F q ≤ c := by
  let f := fun y => sign (q y)
  have he (y : Bits (s+1)) :
      f y + f (shift (unitBit 0) y) =
      f (Fin.cons true (Fin.tail y)) + f (Fin.cons false (Fin.tail y)) := by
    have hs : shift (unitBit 0) y = Fin.cons (!y 0) (Fin.tail y) := by
      funext i
      cases i using Fin.cases <;> simp [shift,unitBit,Fin.tail]
    rw [hs]
    conv_lhs => lhs; arg 1; rw [← Fin.cons_self_tail y]
    cases y 0 <;> simp [add_comm]
  have h := congrArg (avg (A := Bits n)) (funext fun x => he (F x))
  rw [addAvg, addAvg, hf f] at h
  have hb (b : Bool) := ht (fun x => q (Fin.cons b x))
  unfold gap at hb ⊢
  simp only [div_le_iff₀ (by norm_num : (0:ℝ) < 2), abs_le] at hb ⊢
  have hu := splitAvg f
  unfold f at h hu
  constructor <;> linarith [hb true,hb false]

theorem local_cap (H : FiveHost n m) (h : ¬ defect H r) (hs : s ≤ r)
    (e : Fin s ↪ Fin m) (q : Bits s → Bool) :
    gap (generator tsa (H ∘ e)) q ≤ flag (sameLabel H) / 8 := by
  induction s with
  | zero =>
    have he : ∀ i, privateAt (H ∘ e) i := fun i => Fin.elim0 i
    have hz := private_uniform _ he andTwo q
    rw [← tri_eq] at hz
    exact hz.trans_le (div_nonneg (flag_nn _) (by norm_num))
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      have he : ∀ i, privateAt (H ∘ e) i :=
        fun i => ⟨0,fun j hj => (hj (by omega)).elim⟩
      have hu := private_uniform _ he andTwo q
      rw [← tri_eq] at hu
      exact hu.trans_le (div_nonneg (flag_nn _) (by norm_num))
    by_cases ho : s = 1
    · subst s
      exact pair_cap H e hs h q
    have hd : ¬ Dense (H ∘ e) := by
      intro hd
      apply h
      refine ⟨s+1,by omega,hs,e,?_⟩
      unfold Dense at hd
      unfold cut
      omega
    obtain ⟨i,hi⟩ := light_row _ hd
    let u := Equiv.swap (0 : Fin (s+1)) i
    let g := u.toEmbedding.trans e
    have he : shared (H ∘ g) 0 ⊆ shared (H ∘ e) i := by
      intro a ha
      obtain ⟨j,hj,t,ht⟩ := (Finset.mem_filter.mp ha).2
      have hn : u j ≠ i := by
        rw [show i = u 0 by simp [u]]
        exact u.injective.ne hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u j,hn,t,by simpa [g,u] using ht⟩
    have hp : Level tsa := by rw [tsa,tri_eq]; exact labelled_level _
    have hf := flip_avg (H ∘ g) tsa hp 0 ((Finset.card_le_card he).trans_lt hi)
    let v := Equiv.arrowCongr u (Equiv.refl Bool)
    have hu := peel_bound (generator tsa (H ∘ g)) hf
      (fun p => ih (by omega) ((Fin.succEmb s).trans g) p) (fun y => q (v y))
    have hv (x : Bits n) : v (generator tsa (H ∘ g) x) = generator tsa (H ∘ e) x := by
      funext l
      change tsa (x ∘ H (e (u (u.symm l)))) = _
      rw [u.apply_symm_apply]
      rfl
    unfold gap at hu
    simp only [hv,changeVar v (fun y => sign (q y))] at hu
    exact hu

lemma label_box (S : Boxes 3 n) (t : Aux 3 2 n) :
    (↑(labelSet (rowEquiv 3 2 n (S,t))) : Set (Fin n)) = S.val := by
  let l := unordered 3 n (S,t.1)
  have he : (fun a => (splitRow 3 2 n).symm (l,t.2) (Sum.inl a)) = ⇑l :=
    congrArg (fun p : Label 3 n × Rest 3 2 n => ⇑(Prod.fst p)) ((splitRow 3 2 n).apply_symm_apply (l,t.2))
  change (↑(Finset.univ.image (fun a => (splitRow 3 2 n).symm (l,t.2) (Sum.inl a))) : Set (Fin n)) = _
  rw [he,Finset.coe_image,Finset.coe_univ,Set.image_univ]
  exact image_ordered (S,t.1)

lemma sameLabel_avg (hn : 5 ≤ n) (m : ℕ) :
    avg (fun H : FiveHost n m => flag (sameLabel H)) = collision (Boxes 3 n) m := by
  have : Nonempty (Rest 3 2 n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Rest, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  let e := (Equiv.arrowCongr (Equiv.refl (Fin m)) (rowEquiv 3 2 n).symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← changeVar e.symm,prodAvg]
  unfold collision
  congr 1
  funext l
  refine Eq.trans ?_ (constAvg (A := Fin m → Aux 3 2 n) _)
  congr 1
  funext t
  have he (i j : Fin m) :
      labelSet (rowEquiv 3 2 n (l i,t i)) = labelSet (rowEquiv 3 2 n (l j,t j)) ↔ l i = l j := by
    rw [← Finset.coe_inj,label_box,label_box,Subtype.val_inj]
  change flag (¬ Function.Injective (fun i => labelSet (rowEquiv 3 2 n (l i,t i)))) = _
  simp only [Function.Injective,he]

lemma birthday_upper (A : Type) [Fintype A] [Nonempty A] (m : ℕ) :
    2 * Fintype.card A * collision A m ≤ (m:ℝ)*(m-1) := by
  let N := Fintype.card A
  have hn : (0:ℝ) < N := by unfold N; positivity
  induction m with
  | zero => simp [collision_eq]
  | succ m ih =>
    have hp : (N.descFactorial m : ℝ) ≤ (N:ℝ)^m := by exact_mod_cast Nat.descFactorial_le_pow N m
    have hu : (N:ℝ) - m ≤ ((N-m : ℕ) : ℝ) := by
      by_cases h : m ≤ N
      · rw [Nat.cast_sub h]
      have h' : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
      exact (sub_nonpos.mpr h').trans (by positivity)
    have he : (N:ℝ) * (collision A (m+1) - collision A m) ≤ m := by
      rw [collision_eq,collision_eq]
      change (N:ℝ) * ((1 - ↑(N.descFactorial (m+1)) / (N:ℝ)^(m+1)) -
        (1 - ↑(N.descFactorial m) / (N:ℝ)^m)) ≤ m
      rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (N.descFactorial m)),
        mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m)]
    push_cast
    unfold N at he
    linarith

lemma label_cost (hn : 10 ≤ n) :
    collision (Boxes 3 n) (2*n) / 8 ≤ 3/(2*(n:ℝ)) + 12/(n:ℝ)^2 := by
  have e := box_card 3 n
  have : Nonempty (Boxes 3 n) := by
    apply Fintype.card_pos_iff.mp
    have := Nat.descFactorial_pos.mpr (by omega : 3 ≤ n)
    rw [← e] at this
    exact Nat.pos_of_mul_pos_right this
  have hb := birthday_upper (Boxes 3 n) (2*n)
  push_cast at hb
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) = Fintype.card (Boxes 3 n) * (6:ℝ) := by
    have h := (Nat.cast_inj (R := ℝ)).mpr e
    rw [show Nat.factorial 3 = 6 by decide,Nat.descFactorial_succ,
      Nat.descFactorial_succ,Nat.descFactorial_succ] at h
    simp only [Nat.sub_zero,Nat.descFactorial_zero,mul_one] at h
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  have hu : ((n:ℝ)-1)*(n-2) * collision (Boxes 3 n) (2*n) ≤ 12*n := by
    apply le_of_mul_le_mul_left _ hn0
    rw [← mul_assoc,← mul_assoc,hc]
    linarith
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n:ℝ)-1)*(n-2) by
    exact mul_pos (by linarith) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ)),sq_nonneg ((n:ℝ)-10)]

def rare (H : FiveHost n s) := (Finset.univ.image (uses H)).card ≤ cut s

lemma rare_count (hn : 0 < n) (s : ℕ) :
    Fintype.card {H : FiveHost n s // rare H} ≤ (cut s)^(5*s) * n^(cut s) := by
  choose p hp using fun H : {H : FiveHost n s // rare H} =>
    compress hn (uses H.val) H.property
  have he : Function.Injective p := by
    intro H G h
    apply Subtype.ext
    funext i
    apply DFunLike.ext
    intro j
    have e := hp H (i,j)
    rw [h] at e
    exact e.symm.trans (hp G (i,j))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Slot,Fintype.card_sum,
    show 3+2 = 5 by rfl,mul_comm s 5] using Fintype.card_le_of_injective p he

def rareCost (s : ℕ) := ((64:ℝ) * (cut s:ℝ)^5)^s

lemma rare_bound (hn : 10 ≤ n) (hs : 2 ≤ s) :
    avg (fun H : FiveHost n (2*n) => flag (∃ e : Fin s ↪ Fin (2*n), rare (H ∘ e))) ≤
      rareCost s / (n:ℝ)^2 := by
  have : Nonempty (Slot 3 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Slot,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_fin,
      Nat.descFactorial_pos]
    omega
  refine (mono (fun H => union_bound (fun e : Fin s ↪ Fin (2*n) => rare (H ∘ e)))).trans ?_
  rw [avg_sum]
  have e (i : Fin s ↪ Fin (2*n)) :
      avg (fun H : FiveHost n (2*n) => flag (rare (H ∘ i))) =
        avg (fun G : FiveHost n s => flag (rare G)) :=
    restrictRows i (fun G => flag (rare G))
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn' : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hd : 0 < n.descFactorial 5 := Nat.descFactorial_pos.mpr (by omega)
  have he : (Fintype.card (Fin s ↪ Fin (2*n)) : ℝ) ≤ (2*(n:ℝ))^s := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow (2*n) s
  unfold avg
  rw [flag_sum]
  simp only [FiveHost,Host,Rows,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_sum,Nat.cast_pow,show 3+2 = 5 by rfl]
  have hr : (Fintype.card {H : FiveHost n s // rare H} : ℝ) ≤
      (cut s:ℝ)^(5*s) * (n:ℝ)^cut s := by exact_mod_cast rare_count hn' s
  have hu : (n:ℝ)^5 / 32 ≤ n.descFactorial 5 := by
    have hb : n^5 ≤ (2*(n+1-5))^5 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at hb
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    rw [mul_comm _ 32]
    exact_mod_cast hb.trans (Nat.mul_le_mul_left (2^5) (Nat.pow_sub_le_descFactorial n 5))
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at he
  refine le_trans (mul_le_mul he
    (div_le_div₀ (by positivity) hr (by positivity) (pow_le_pow_left₀ (by positivity) hu s))
    (by positivity) (by positivity)) ?_
  have hw : (n:ℝ)^s * (n:ℝ)^cut s * (n:ℝ)^2 ≤ ((n:ℝ)^5)^s := by
    rw [← pow_add,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hn1 (by unfold cut; omega)
  unfold rareCost
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), div_pow,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ((64:ℝ)*(cut s:ℝ)^5)^s * ((n:ℝ)^s * (n:ℝ)^cut s * (n:ℝ)^2) := by
      rw [pow_mul,show (64:ℝ) = 2*32 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

def budget (r : ℕ) := ∑ t : Fin (r+1), rareCost t

lemma defect_bound (hn : 10 ≤ n) (r : ℕ) :
    avg (fun H : FiveHost n (2*n) => flag (defect H r)) ≤ budget r / (n:ℝ)^2 := by
  let p := fun (H : FiveHost n (2*n)) (s : Fin (r+1)) =>
    2 ≤ s.val ∧ ∃ e : Fin s.val ↪ Fin (2*n), rare (H ∘ e)
  have he (H : FiveHost n (2*n)) : defect H r ↔ ∃ s, p H s := by
    constructor
    · rintro ⟨s,hs,hle,e,h⟩
      exact ⟨⟨s,by omega⟩,hs,e,h⟩
    · rintro ⟨s,hs,e,h⟩
      exact ⟨s,hs,Nat.le_of_lt_succ s.isLt,e,h⟩
  simp only [he]
  refine (mono (fun H => union_bound (p H))).trans ?_
  rw [avg_sum,budget,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [← div_eq_mul_inv]
  by_cases h : 2 ≤ t.val
  · simpa only [p,h,true_and] using rare_bound hn h
  simp only [p,h,false_and,flag,↓reduceIte,avg,Finset.sum_const_zero,zero_div]
  unfold rareCost
  positivity

def Supported (r : ℕ) (q : Bits m → Bool) :=
  ∃ s, s ≤ r ∧ ∃ (e : Fin s ↪ Fin m) (p : Bits s → Bool), q = fun y => p (y ∘ e)

theorem local_opt (b r : ℕ) (F : Bits n → Bits m) :
    ∃ q, Test b q ∧ Supported r q ∧
      ∀ p, Test b p → Supported r p → gap F p ≤ gap F q := by
  let S := Finset.univ.filter (fun q : Bits m → Bool => Test b q ∧ Supported r q)
  have he : S.Nonempty := ⟨fun _ => false,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,.lift (Nat.zero_le _) (.const false),
      0,Nat.zero_le _,Function.Embedding.ofIsEmpty,fun _ => false,rfl⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image S (gap F) he
  obtain ⟨ht,hs⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨q,ht,hs,fun p a b => hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)⟩

def localD (b r : ℕ) (F : Bits n → Bits m) := gap F (local_opt b r F).choose

def localMean (b r n : ℕ) :=
  avg fun H : FiveHost n (2*n) => localD b r (generator tsa H)

theorem local_lower (hn : 5 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) :
    3/(2*(n:ℝ)) - 75/(4*(n:ℝ)^2) ≤ localMean b r n := by
  have he : ∀ F : Bits n → Bits (2*n), PairSmall F (localD b r F) := by
    intro F i j hij
    let e : Fin 2 ↪ Fin (2*n) := ⟨![i,j], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hij,Ne.symm hij]⟩
    exact (local_opt b r F).choose_spec.2.2 _ (.lift hb (.xor (.bit i) (.bit j)))
      ⟨2,hr,e,fun y => y 0 ^^ y 1,rfl⟩
  have hl := collision_mean_for (k := 3) andTwo hn (localD b r)
    (fun _ => gap_nonneg _ _) he
  rw [and_bias,← tri_eq] at hl
  exact (collision_constant hn).trans hl

theorem local_upper (hn : 10 ≤ n) (b r : ℕ) :
    localMean b r n ≤ 3/(2*(n:ℝ)) + (12 + budget r)/(n:ℝ)^2 := by
  refine le_trans (mono (g := fun H : FiveHost n (2*n) =>
    (1/8:ℝ) * flag (sameLabel H) + flag (defect H r)) ?_) ?_
  · intro H
    by_cases hd : defect H r
    · rw [show flag (defect H r) = 1 by simp [flag,hd]]
      exact (gap_le_one _ _).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (flag_nn _)))
    rw [show flag (defect H r) = 0 by simp [flag,hd],add_zero]
    obtain ⟨s,hs,e,q,he⟩ := (local_opt b r (generator tsa H)).choose_spec.2.1
    unfold localD
    rw [he,show (1/8:ℝ)*flag (sameLabel H) = flag (sameLabel H) / 8 by ring]
    have h := local_cap H hd hs e q
    unfold gap at h ⊢
    rw [restrictAvg e (fun x => sign (q x))]
    exact h
  rw [addAvg,scale,sameLabel_avg (by omega : 5 ≤ n)]
  rw [add_div (12:ℝ)]
  linarith [label_cost hn,defect_bound hn r]

/-- For any fixed support bound r ≥ 2, the leading term holds with
a two-sided O_r(n⁻²) error, uniformly in the test degree b ≥ 1. -/
theorem local_expansion (hn : 10 ≤ n) {b : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) :
    |localMean b r n - 3/(2*(n:ℝ))| ≤ (19 + budget r)/(n:ℝ)^2 := by
  have hp : 0 ≤ budget r := Finset.sum_nonneg fun _ _ => by unfold rareCost; positivity
  have h1 := local_lower (by omega : 5 ≤ n) hb hr
  have h2 := local_upper hn b r
  have h3 := div_le_div_of_nonneg_right (show (75:ℝ)/4 ≤ 19 + budget r by linarith)
    (sq_nonneg (n:ℝ))
  have h4 := div_le_div_of_nonneg_right (show (12:ℝ)+budget r ≤ 19 + budget r by linarith)
    (sq_nonneg (n:ℝ))
  rw [div_div] at h3
  rw [abs_le]
  constructor <;> linarith

end BooleanQuadratic
