module

public import PrivateLabels
public import MeanGap

/-! # Exact thresholds for labelled predicates for tests of bounded support

A closed set of s rows uses at most floor((k+2d)s/2) positions. Count these
configurations, then peel a private parity coordinate from each remaining
nonempty subhost. This gives exact joint uniformity on all bounded subsets
below the birthday scale. The bound is uniform over the choice of subset
and Boolean test, with no restriction on the degree within that subset.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical

variable {m n s k d : ℕ}

abbrev Slot (k d : ℕ) := Fin k ⊕ Fin d
abbrev Host (k d n m : ℕ) := Rows k d n m

def uses (H : Host k d n s) (p : Fin s × Slot k d) := H p.1 p.2

lemma compress {A : Type} [Fintype A] (hn : 0 < n) (f : A → Fin n) {t : ℕ}
    (h : (Finset.univ.image f).card ≤ t) :
    ∃ p : (A → Fin t) × (Fin t → Fin n), ∀ i, p.2 (p.1 i) = f i := by
  let S := Finset.univ.image f
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin t)
    (by simpa only [Fintype.card_coe,Fintype.card_fin] using h)
  let g := fun j => if hj : ∃ a, e a = j then (Classical.choose hj).val else (⟨0,hn⟩ : Fin n)
  refine ⟨(fun i => e ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,g), fun i => ?_⟩
  have hg (a : S) : g (e a) = a.val := by
    have ha : ∃ b, e b = e a := ⟨a,rfl⟩
    unfold g
    rw [dite_eq_left ha]
    exact congrArg Subtype.val (e.injective (Classical.choose_spec ha))
  exact hg _

def Dense (H : Host k d n s) := (Finset.univ.image (uses H)).card ≤ (k+2*d)*s/2

theorem dense_count (hn : 0 < n) (s : ℕ) :
    Fintype.card {H : Host k d n s // Dense H} ≤ ((k+2*d)*s/2)^((k+d)*s) * n^((k+2*d)*s/2) := by
  choose p hp using fun H : {H : Host k d n s // Dense H} =>
    compress hn (uses H.val) H.property
  have h : Function.Injective p := by
    intro H G he
    apply Subtype.ext
    funext i
    apply DFunLike.ext
    intro j
    have e := hp H (i,j)
    rw [he] at e
    exact e.symm.trans (hp G (i,j))
  have hc := Fintype.card_le_of_injective p h
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Slot, Fintype.card_sum,
    mul_comm s (k+d)] using hc

lemma restrictRows {A : Type} [Fintype A] [Nonempty A] (e : Fin s ↪ Fin m)
    (f : (Fin s → A) → ℝ) : avg (fun H : Fin m → A => f (H ∘ e)) = avg f := by
  let u : Fin s ⊕ ↥(Set.range e)ᶜ ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let v := (Equiv.arrowCongr u.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he := changeVar v (fun p => f p.1)
  rw [prodAvg] at he
  simp only [constAvg] at he
  exact he

def Clear (H : Host k d n m) (r : ℕ) :=
  ∀ t, 0 < t → t ≤ r → ∀ e : Fin t ↪ Fin m, ¬ Dense (H ∘ e)

def shared (H : Host k d n s) (i : Fin s) : Finset (Slot k d) :=
  Finset.univ.filter fun a => ∃ j, j ≠ i ∧ ∃ b, H j b = H i a

def cost (H : Host k d n s) (p : Fin s × Slot k d) : ℕ :=
  1 + if p.2 ∈ shared H p.1 then 0 else 1

lemma cost_fiber (H : Host k d n s) (j : Fin n)
    (hj : j ∈ Finset.univ.image (uses H)) :
    2 ≤ ∑ p ∈ Finset.univ.filter (fun p => uses H p = j), cost H p := by
  let S := Finset.univ.filter (fun p => uses H p = j)
  obtain ⟨⟨i,t⟩,_,ht⟩ := Finset.mem_image.mp hj
  have hm : (i,t) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
  by_cases h : t ∈ shared H i
  · obtain ⟨l,hl,a,he⟩ := (Finset.mem_filter.mp h).2
    have hm' : (l,a) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans ht⟩
    have hcard : 1 < S.card := Finset.one_lt_card.mpr
      ⟨_,hm,_,hm',fun e => hl (congrArg Prod.fst e).symm⟩
    calc
      2 ≤ S.card := hcard
      _ = ∑ _p ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ => Nat.le_add_right _ _
  · have hh := Finset.single_le_sum (f := cost H) (fun _ _ => Nat.zero_le _) hm
    simpa only [cost,h,↓reduceIte] using hh

lemma light_row (H : Host k d n s) (h : ¬ Dense H) :
    ∃ i, (shared H i).card < k := by
  by_contra! hh
  have hu (i : Fin s) : ∑ t, cost H (i,t) ≤ k+2*d := by
    have he : ∑ t : Slot k d, (if t ∈ shared H i then 0 else 1 : ℕ) =
        k+d - (shared H i).card := by
      have flip (t : Slot k d) : (if t ∈ shared H i then 0 else 1 : ℕ) =
          if t ∉ shared H i then 1 else 0 := by split <;> simp_all
      simp only [flip, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [show Finset.univ.filter (fun x => x ∉ shared H i) = Finset.univ \ shared H i by ext; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [Slot]
    simp only [cost, Finset.sum_add_distrib, he, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Slot, Fintype.card_sum, Fintype.card_fin, mul_one]
    have := hh i
    omega
  have ha := Finset.sum_le_sum (s := Finset.univ.image (uses H)) (fun j hj => cost_fiber H j hj)
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (uses H) hp),
    Fintype.sum_prod_type, Finset.sum_const, smul_eq_mul] at ha
  have he := ha.trans (Finset.sum_le_sum fun i _ => hu i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm s] at he
  exact h (by unfold Dense; omega)

/-- Orthogonality to every real function of fewer than k slots, the
conditional-balance formulation of τ ≥ k. -/
def Level (P : PredBits k d) :=
  ∀ S : Finset (Slot k d), S.card < k → ∀ g : (Slot k d → Bool) → ℝ,
    (∀ x y, (∀ a ∈ S, x a = y a) → g x = g y) →
      avg (fun x => sign (P x) * g x) = 0

def plug (r : Slot k d ↪ Fin n) (x : Slot k d → Bool) (z : ↥(Set.range r)ᶜ → Bool) :
    Bits n :=
  let e := (Equiv.sumCongr (Equiv.ofInjective r r.injective)
    (Equiv.refl ↥(Set.range r)ᶜ)).trans (Equiv.Set.sumCompl (Set.range r))
  Sum.elim x z ∘ e.symm

lemma plug_hit (r : Slot k d ↪ Fin n) (x : Slot k d → Bool)
    (z : ↥(Set.range r)ᶜ → Bool) (a : Slot k d) : plug r x z (r a) = x a := by
  let e := (Equiv.sumCongr (Equiv.ofInjective r r.injective)
    (Equiv.refl ↥(Set.range r)ᶜ)).trans (Equiv.Set.sumCompl (Set.range r))
  change Sum.elim x z (e.symm (e (Sum.inl a))) = _
  rw [e.symm_apply_apply]
  rfl

lemma plug_miss (r : Slot k d ↪ Fin n) (x : Slot k d → Bool)
    (z : ↥(Set.range r)ᶜ → Bool) (j : Fin n) (hj : j ∉ Set.range r) :
    plug r x z j = z ⟨j,hj⟩ := by
  let e := (Equiv.sumCongr (Equiv.ofInjective r r.injective)
    (Equiv.refl ↥(Set.range r)ᶜ)).trans (Equiv.Set.sumCompl (Set.range r))
  change Sum.elim x z (e.symm (e (Sum.inr ⟨j,hj⟩))) = _
  rw [e.symm_apply_apply]
  rfl

lemma integrate_row (r : Slot k d ↪ Fin n) (f : Bits n → ℝ) :
    avg f = avg (fun z => avg (fun x => f (plug r x z))) := by
  let e := (Equiv.sumCongr (Equiv.ofInjective r r.injective)
    (Equiv.refl ↥(Set.range r)ᶜ)).trans (Equiv.Set.sumCompl (Set.range r))
  let u := (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← changeVar u.symm,prodAvg,exchange]
  rfl

lemma except_one {y z : Bits s} (i : Fin s) (h : ∀ j, j ≠ i → y j = z j) (q : Bits s → ℝ) :
    sign (y i) * (q y - q (shift (unitBit i) y)) =
    sign (z i) * (q z - q (shift (unitBit i) z)) := by
  by_cases hi : y i = z i
  · have he : y = z := by
      funext j
      by_cases hj : j = i
      · subst j; exact hi
      exact h j hj
    rw [he]
  have e : shift (unitBit i) y = z := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [shift,unitBit,Bool.eq_not_of_ne hi]
    simp [shift,unitBit,hj,h j hj]
  have f : shift (unitBit i) z = y := by
    rw [← e]
    funext j
    simp [shift]
  rw [e,f,Bool.eq_not_of_ne hi]
  cases z i <;> norm_num [sign]

lemma others_equal (H : Host k d n s) (P : PredBits k d) (i : Fin s)
    (z : ↥(Set.range (H i))ᶜ → Bool) (x y : Slot k d → Bool)
    (he : ∀ a ∈ shared H i, x a = y a) (j : Fin s) (hj : j ≠ i) :
    generator P H (plug (H i) x z) j = generator P H (plug (H i) y z) j := by
  unfold generator
  congr 1
  funext t
  simp only [Function.comp_apply]
  by_cases ht : H j t ∈ Set.range (H i)
  · obtain ⟨a,ha⟩ := ht
    rw [← ha,plug_hit,plug_hit]
    exact he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,t,ha.symm⟩)
  rw [plug_miss _ _ _ _ ht,plug_miss _ _ _ _ ht]

lemma flip_avg (H : Host k d n s) (P : PredBits k d) (hp : Level P)
    (i : Fin s) (hi : (shared H i).card < k) (q : Bits s → ℝ) :
    avg (fun x => q (shift (unitBit i) (generator P H x))) =
      avg (fun x => q (generator P H x)) := by
  let F := generator P H
  let f := fun y => q (F y) - q (shift (unitBit i) (F y))
  have hz : avg f = 0 := by
    rw [integrate_row (H i)]
    refine Eq.trans ?_ (constAvg (A := ↥(Set.range (H i))ᶜ → Bool) 0)
    congr 1
    funext z
    let g := fun x => sign (F (plug (H i) x z) i) * f (plug (H i) x z)
    have h := hp (shared H i) hi g (fun x y he =>
      except_one i (others_equal H P i z x y he) q)
    have ha (x : Slot k d → Bool) : F (plug (H i) x z) i = P x := by
      unfold F generator
      congr 1
      funext t
      exact plug_hit _ _ _ _
    simp only [g,ha,← mul_assoc,← sq,sign_sq,one_mul] at h
    exact h
  simp only [f,F,avg,Finset.sum_sub_distrib,sub_div,sub_eq_zero] at hz
  exact hz.symm

lemma peel_real (F : Bits n → Bits (s+1))
    (hf : ∀ q : Bits (s+1) → ℝ, avg (fun x => q (shift (unitBit 0) (F x))) =
      avg (fun x => q (F x)))
    (ht : ∀ f : Bits s → ℝ, avg (fun x => f (Fin.tail (F x))) = avg f)
    (q : Bits (s+1) → ℝ) : avg (fun x => q (F x)) = avg q := by
  have he (y : Bits (s+1)) :
      q y + q (shift (unitBit 0) y) =
      q (Fin.cons true (Fin.tail y)) + q (Fin.cons false (Fin.tail y)) := by
    have hs : shift (unitBit 0) y = Fin.cons (!y 0) (Fin.tail y) := by
      funext i
      cases i using Fin.cases <;> simp [shift,unitBit,Fin.tail]
    rw [hs]
    conv_lhs => lhs; arg 1; rw [← Fin.cons_self_tail y]
    cases y 0 <;> simp [add_comm]
  have h := congrArg (avg (A := Bits n)) (funext fun x => he (F x))
  rw [addAvg, addAvg, hf q, ht (fun y => q (Fin.cons true y)),
    ht (fun y => q (Fin.cons false y))] at h
  rw [splitAvg q]
  linarith

theorem level_uniform (P : PredBits k d) (hp : Level P) (H : Host k d n m) {r : ℕ} (h : Clear H r) (hs : s ≤ r)
    (e : Fin s ↪ Fin m) (q : Bits s → ℝ) :
    avg (fun x => q (generator P (H ∘ e) x)) = avg q := by
  induction s with
  | zero =>
    have he (x : Bits n) : generator P (H ∘ e) x = (default : Bits 0) := Subsingleton.elim _ _
    simp only [he, constAvg]
    exact (show avg q = q default by
      rw [show q = (fun _ => q default) from funext (fun _ => congrArg q (Subsingleton.elim _ _))]
      exact constAvg _).symm
  | succ s ih =>
    obtain ⟨i,hi⟩ := light_row _ (h (s+1) (by omega) hs e)
    let u := Equiv.swap (0 : Fin (s+1)) i
    let g := u.toEmbedding.trans e
    have he : shared (H ∘ g) 0 ⊆ shared (H ∘ e) i := by
      intro a ha
      obtain ⟨j,hj,t,ht⟩ := (Finset.mem_filter.mp ha).2
      have hn : u j ≠ i := by
        rw [show i = u 0 by simp [u]]
        exact u.injective.ne hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u j,hn,t,by simpa [g,u] using ht⟩
    have hf := flip_avg (H ∘ g) P hp 0 ((Finset.card_le_card he).trans_lt hi)
    let v := Equiv.arrowCongr u (Equiv.refl Bool)
    have eq := peel_real (generator P (H ∘ g)) hf (fun f =>
      ih (by omega) ((Fin.succEmb s).trans g) f) (fun y => q (v y))
    rw [changeVar v q] at eq
    have hv (x : Bits n) : v (generator P (H ∘ g) x) = generator P (H ∘ e) x := by
      funext l
      change P (x ∘ H (e (u (u.symm l)))) = _
      rw [u.apply_symm_apply]
      rfl
    simp only [hv] at eq
    exact eq


lemma labelled_level (core : Bits d → Bool) : Level (labelled (k := k) parity core) := by
  intro S hs g hg
  have hm : ∃ i : Fin k, Sum.inl i ∉ S := by
    by_contra! h
    have hu : Finset.univ.image (Sum.inl : Fin k → Slot k d) ⊆ S := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact h i
    have he := Finset.card_le_card hu
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin] at he
    omega
  obtain ⟨i,hi⟩ := hm
  rw [← changeVar (Equiv.sumArrowEquivProdArrow (Fin k) (Fin d) Bool).symm, prodAvg,
    exchange]
  change avg (fun z : Bits d => avg (fun x : Bits k =>
    sign (parity x ^^ core z) * g (Sum.elim x z))) = 0
  refine Eq.trans ?_ (constAvg (A := Bits d) 0)
  congr 1
  funext z
  let f := fun x => sign (parity x ^^ core z) * g (Sum.elim x z)
  have he (x : Bits k) : f (shift (unitBit i) x) = -1 * f x := by
    have hh : g (Sum.elim (shift (unitBit i) x) z) = g (Sum.elim x z) := by
      apply hg
      intro a ha
      cases a with
      | inr j => rfl
      | inl j =>
        have hj : j ≠ i := by rintro rfl; exact hi ha
        simp [shift,unitBit,hj]
    unfold f
    rw [hh,flip_parity]
    cases parity x <;> cases core z <;> norm_num [sign]
  have h := changeVar (shift (unitBit i)) f
  simp only [he,scale] at h
  change avg f = 0
  linarith

theorem clear_uniform (core : Bits d → Bool) (H : Host k d n m) {r : ℕ} (h : Clear H r)
    (hs : s ≤ r) (e : Fin s ↪ Fin m) (q : Bits s → ℝ) :
    avg (fun x => q (generator (labelled parity core) (H ∘ e) x)) = avg q :=
  level_uniform _ (labelled_level core) H h hs e q

def event (k d n m s : ℕ) :=
  avg fun H : Host k d n m => flag (∃ e : Fin s ↪ Fin m, Dense (H ∘ e))

lemma event_bound (hn : k+d ≤ n) (hn0 : 0 < n) (m s : ℕ) :
    event k d n m s ≤
      (m : ℝ)^s * ((((k+2*d)*s/2 : ℕ) : ℝ)^((k+d)*s) * (n:ℝ)^((k+2*d)*s/2) / (n.descFactorial (k+d) : ℝ)^s) := by
  have : Nonempty (Slot k d ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Slot, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sum,
      Nat.descFactorial_pos]
    exact hn
  unfold event
  refine (mono (fun H => union_bound (fun e : Fin s ↪ Fin m => Dense (H ∘ e)))).trans ?_
  rw [avg_sum]
  have e (i : Fin s ↪ Fin m) :
      avg (fun H : Host k d n m => flag (Dense (H ∘ i))) =
        avg (fun G : Host k d n s => flag (Dense G)) :=
    restrictRows i (fun G => flag (Dense G))
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg
  · simp only [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow m s
  · unfold avg
    rw [flag_sum]
    simp only [Host, Rows, Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_sum, Nat.cast_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast dense_count (k := k) (d := d) (n := n) hn0 s
  · positivity
  · positivity

lemma denom (hn : 2*(k+d)+1 ≤ n) :
    (n:ℝ)^(k+d) ≤ (2:ℝ)^(k+d) * n.descFactorial (k+d) := by
  have h : n^(k+d) ≤ (2*(n+1-(k+d)))^(k+d) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at h
  exact_mod_cast (h.trans (Nat.mul_le_mul_left (2^(k+d)) (Nat.pow_sub_le_descFactorial n (k+d))))

lemma powers_bound (hn : 2*(k+d)+1 ≤ n) (s : ℕ) :
    (n:ℝ)^((k+2*d)*s/2) / (n.descFactorial (k+d) : ℝ)^s ≤
    ((2:ℝ)^(k+d) / Real.sqrt ((n:ℝ)^k))^s := by
  have hn' : 0 < n := by omega
  have hd : 0 < n.descFactorial (k+d) := Nat.descFactorial_pos.mpr (by omega)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← mul_pow]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (denom hn) s)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 2, pow_mul _ 2 s,
    Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ h1
  have he : (k + 2*d)*s + k*s = (k+d)*(s*2) := by ring
  omega

theorem no_closed_limit {M : ℕ → ℕ} (h : Below k M) (hs : 0 < s) :
    Tendsto (fun n => event k d n (M n) s) atTop (𝓝 0) := by
  have ht := ((h.const_mul ((2:ℝ)^(k+d))).pow s).const_mul ((((k+2*d)*s/2 : ℕ) : ℝ)^((k+d)*s))
  simp only [mul_zero, zero_pow hs.ne'] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop (2*(k+d)+1)] with n hn
  refine (event_bound (by omega : k+d ≤ n) (by omega) (M n) s).trans ?_
  rw [mul_div_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (powers_bound (k := k) (d := d) hn s) (by positivity)) (by positivity)) ?_
  rw [mul_pow, div_pow, div_pow]
  exact le_of_eq (by ring)

theorem clear_limit {M : ℕ → ℕ} (h : Below k M) (r : ℕ) :
    Tendsto (fun n => avg (fun H : Host k d n (M n) => flag (¬ Clear H r))) atTop (𝓝 0) := by
  induction r with
  | zero =>
    have he (n : ℕ) (H : Host k d n (M n)) : Clear H 0 :=
      fun t ht h0 => by omega
    simp [he,flag,avg]
  | succ r ih =>
    have ht := ih.add (no_closed_limit (d := d) h (Nat.succ_pos r))
    rw [add_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
    apply Eventually.of_forall
    intro n
    unfold event
    rw [← addAvg]
    apply mono
    intro H
    by_cases hr : Clear H r
    · by_cases he : ∃ e : Fin (r+1) ↪ Fin (M n), Dense (H ∘ e)
      · simp [flag,hr,he]
        split <;> norm_num
      have hh : Clear H (r+1) := by
        intro t ht hle e hc
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · subst t
          exact he ⟨e,hc⟩
        exact hr t ht (by omega) e hc
      simp [flag,hh,hr,he]
    · simp [flag,hr]
      split_ifs <;> norm_num

def UniformUpTo (F : Bits n → Bits m) (r : ℕ) :=
  ∀ s, s ≤ r → ∀ e : Fin s ↪ Fin m, ∀ q : Bits s → Bool,
    gap (fun x => F x ∘ e) q = 0

def localFailure (core : Bits d → Bool) (k n m r : ℕ) :=
  avg fun H : Host k d n m => flag (¬ UniformUpTo (generator (labelled parity core) H) r)

/-- For every fixed support budget r ≥ 2, the simultaneous *exact*
uniformity threshold is n^(k/2), including tests chosen after seeing H. -/
theorem bounded_labelled_iff (core : Bits d → Bool)
    (hc : avg (fun z => sign (core z)) ≠ 0) (hk : 1 ≤ k) (M : ℕ → ℕ) (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n => localFailure core k n (M n) r) atTop (𝓝 0) ↔ Below k M := by
  constructor
  · intro h
    apply pair_necessary (labelled parity core) parity hk (by rw [label_coefficient]; exact hc)
    intro ε hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
    apply Eventually.of_forall
    intro n
    apply mono
    intro H
    have himp : UniformUpTo (generator (labelled parity core) H) r → PairSmall (generator (labelled parity core) H) ε := by
      intro hu i j hij
      let e : Fin 2 ↪ Fin (M n) := ⟨![i,j], by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hij,Ne.symm hij]⟩
      have he := hu 2 hr e (fun y => y 0 ^^ y 1)
      unfold gap at he ⊢
      rw [pair_balanced hij]
      rw [pair_balanced (by decide : (0 : Fin 2) ≠ 1)] at he
      exact he.trans_le hp.le
    change flag (¬ PairSmall (generator (labelled parity core) H) ε) ≤ _
    unfold flag
    split_ifs <;> first | norm_num; done | tauto
  intro h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (clear_limit (d := d) h r)
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  apply mono
  intro H
  have himp : Clear H r → UniformUpTo (generator (labelled parity core) H) r := by
    intro hc s hs e q
    have eq := clear_uniform core H hc hs e (fun y => sign (q y))
    change |avg (fun x => sign (q (generator (labelled parity core) (H ∘ e) x))) - _| / 2 = 0
    rw [eq,sub_self,abs_zero,zero_div]
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

theorem bounded_iff (M : ℕ → ℕ) (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n => localFailure andTwo 3 n (M n) r) atTop (𝓝 0) ↔ Below 3 M :=
  bounded_labelled_iff andTwo (by rw [and_bias]; norm_num) (by decide) M r hr

theorem bounded_family (hk : 3 ≤ k) (M : ℕ → ℕ) (r : ℕ) (hr : 2 ≤ r) :
    ∃ a : Bits (coreSize k),
    Tendsto (fun n => localFailure (shifted (elementary (degree k)) a) k n (M n) r)
      atTop (𝓝 0) ↔ Below k M := by
  obtain ⟨a,ha⟩ := exists_shift (d := coreSize k) (elementary (degree k))
  exact ⟨a, bounded_labelled_iff _ ha (by omega) M r hr⟩

end BooleanQuadratic
