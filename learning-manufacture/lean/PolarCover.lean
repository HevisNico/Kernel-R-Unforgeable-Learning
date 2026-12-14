module

public import SpectralReduction

/-! # A vertex cover from the rank and the maximum codegree

For a symmetric binary matrix, first pick d coordinates separating its
row space. Every nonzero row meets this set. A row outside the set
therefore has at most d times the codegree many neighbours. The union
of the supports of these short rows is small by the same dimension
argument as for short spectral words.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m d k r : ℕ}

def hood (A : Fin n → Bits n) (i : Fin n) := ones Finset.univ (A i)

def Codegree (A : Fin n → Bits n) (k : ℕ) :=
  ∀ i j, i ≠ j → (hood A i ∩ hood A j).card ≤ k

def Covers (A : Fin n → Bits n) (T : Finset (Fin n)) :=
  ∀ i j, A i j = true → i ∈ T ∨ j ∈ T

def coverSize (d k : ℕ) := d + (d+1)*(d*k)

theorem matrix_cover (A : Fin n → Bits n) (ha : ∀ i j, A i j = A j i)
    (hk : Codegree A k) {D : Finset (Bits n)} (hD : Binary D) (hd : D.card = 2^d)
    (hrow : ∀ i, A i ∈ D) :
    ∃ T : Finset (Fin n), T.card ≤ coverSize d k ∧ Covers A T := by
  obtain ⟨B,_,hb,hsep,_⟩ := greedy hD hd (spread_one _) (fun _ => 0) (by simp)
  have short (i) (hi : i ∉ B) : weight (A i) ≤ d*k := by
    have hu : hood A i ⊆ B.biUnion (fun b => hood A i ∩ hood A b) := by
      intro j hj
      have he : A j i = true := (ha j i).trans (Finset.mem_filter.mp hj).2
      have hn : ¬ ∀ b ∈ B, A j b = false := by
        intro h
        rw [hsep _ (hrow j) h] at he
        contradiction
      push Not at hn
      obtain ⟨b,hb',hjb⟩ := hn
      exact Finset.mem_biUnion.mpr ⟨b,hb',Finset.mem_inter.mpr ⟨hj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ha b j).trans (by simpa using hjb)⟩⟩⟩
    refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
    have he := Finset.sum_le_sum (s := B) (fun b h => hk i b (fun e => hi (e ▸ h)))
    simpa only [Finset.sum_const,smul_eq_mul,hb] using he
  let C := (Finset.univ \ B).image A
  have hc : C ⊆ D := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hrow i
  have hw : ∀ x ∈ C, weight x ≤ d*k := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact short i (Finset.mem_sdiff.mp hi).2
  have hs := affine_support D (fun a h b g x f => hD.2 x f _ (hD.2 a h b g)) hd C hc hw
  refine ⟨B ∪ supp C,(Finset.card_union_le _ _).trans (Nat.add_le_add hb.le hs),?_⟩
  intro i j hij
  by_cases hi : i ∈ B
  · exact Or.inl (Finset.mem_union_left _ hi)
  have hm : A i ∈ C := Finset.mem_image_of_mem _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩)
  exact Or.inr (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,A i,hm,hij⟩))

def polar (q : Bits n → Bool) (i j : Fin n) :=
  delta (delta q (unitBit i)) (unitBit j) (zeroWord n)

lemma commute_delta (q : Bits n → Bool) (z w x : Bits n) :
    delta (delta q z) w x = delta (delta q w) z x := by
  have he : shift z (shift w x) = shift w (shift z x) := by
    funext j
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  unfold delta
  rw [he]
  simp [Bool.xor_comm,Bool.xor_left_comm]

lemma polar_mem {q : Bits n → Bool} (hq : Test 2 q) (i : Fin n) :
    polar q i ∈ directions q := by
  let f := delta q (unitBit i)
  have hn : (spectrum f).Nonempty := by
    by_contra h
    have h0 (a) : walsh (fun x => sign (f x)) a = 0 := by
      by_contra hh
      exact h ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
    have := parseval_sign f
    simp [h0] at this
  obtain ⟨a,ha⟩ := hn
  have hk (z : Bits n) : kernelDir f z := by
    obtain ⟨b,hb⟩ := derivative_affine hq le_rfl (unitBit i) z
    have h (x) : f (shift z x) = (f x ^^ b) := hb x
    intro x y
    simp [delta,h,Bool.xor_comm,Bool.xor_left_comm]
  have he : polar q i = a := by
    funext j
    exact (frequency_constraint ha _ (hk (unitBit j)) (zeroWord n)).symm.trans (dot_unit _ _)
  rw [he]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro z hz
  rw [frequency_constraint ha z (hk z) (zeroWord n)]
  unfold f
  rw [commute_delta]
  change (delta q z _ ^^ delta q z _) = false
  rw [hz _ (zeroWord n)]
  simp

theorem biased_cover {q : Bits n → Bool} (hq : Test 2 q) (hk : Codegree (polar q) k)
    (hb : (1/2:ℝ)^r ≤ |avg (fun x => sign (q x))|^2) :
    ∃ T : Finset (Fin n), T.card ≤ coverSize r k ∧ Covers (polar q) T := by
  obtain ⟨d,hd⟩ := binary_card (binary_directions q)
  have he := spectrum_sum hq
  rw [← spectrum_card hq,hd,Nat.cast_pow,Nat.cast_ofNat] at he
  have h := hb.trans (pow_le_pow_left₀ (abs_nonneg _) (uniform_bias hq) 2)
  have hn : 0 ≤ kernelMass q := div_nonneg
    (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  rw [Real.sq_sqrt hn,div_pow,one_pow,div_le_iff₀ (by positivity)] at h
  have hdr : d ≤ r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hu : (2:ℝ)^d ≤ 2^r := by
      apply le_of_mul_le_mul_left _ (show 0 < kernelMass q from
        lt_of_le_of_ne hn (fun h0 => by rw [← h0] at he; norm_num at he))
      rwa [mul_comm (kernelMass q) ((2:ℝ)^d),he]
    exact_mod_cast hu
  obtain ⟨T,ht,hT⟩ := matrix_cover _ (fun i j => commute_delta q (unitBit i) (unitBit j) _)
    hk (binary_directions q) hd (polar_mem hq)
  exact ⟨T,ht.trans (Nat.add_le_add hdr (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul_right _ hdr))),hT⟩


def edge (R : Row n) (i j : Fin n) :=
  ((R (.inr 0) = i ∧ R (.inr 1) = j) ∨ (R (.inr 0) = j ∧ R (.inr 1) = i))

def neighbours (H : FiveHost n m) (i : Fin n) :=
  Finset.univ.filter fun j => ∃ a, edge (H a) i j

def SparsePairs (H : FiveHost n m) (k : ℕ) :=
  ∀ i j, i ≠ j → (neighbours H i ∩ neighbours H j).card ≤ k

def oddGraph (H : FiveHost n m) (i j : Fin n) :=
  parity (fun l => decide (edge (H l) i j))

def seedPhase (H : FiveHost n m) (x : Bits n) := parity (generator tsa H x)

lemma seed_test (H : FiveHost n m) : Test 2 (seedPhase H) := by
  induction m with
  | zero => exact .lift (by decide : 0 ≤ 2) (.const false)
  | succ m ih =>
    let R := H 0
    have hl : Test 1 (fun x => tri ((x ∘ R) ∘ Sum.inl)) :=
      .xor (.xor (.bit (R (.inl 0))) (.bit (R (.inl 1)))) (.bit (R (.inl 2)))
    have hr : Test 2 (fun x => andTwo ((x ∘ R) ∘ Sum.inr)) :=
      .mul (.bit (R (.inr 0))) (.bit (R (.inr 1)))
    exact .xor (.xor (.lift (by decide : 1 ≤ 2) hl) hr) (ih (Fin.tail H))

lemma polar_xor (f g : Bits n → Bool) (i j : Fin n) :
    polar (fun x => f x ^^ g x) i j = (polar f i j ^^ polar g i j) := by
  simp [polar,delta,Bool.xor_comm,Bool.xor_left_comm]

lemma polar_bit (a i j : Fin n) : polar (fun x => x a) i j = false := by
  simp [polar,delta,shift,zeroWord,Bool.xor_comm,Bool.xor_left_comm]

lemma polar_product {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    polar (fun x => x a && x b) i j = decide ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
  simp only [polar,delta,shift,Equiv.coe_fn_mk,zeroWord,unitBit]
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    by_cases hc : a = j <;> by_cases hd : b = j <;> simp_all

lemma odd_eq (H : FiveHost n m) : polar (seedPhase H) = oddGraph H := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : seedPhase H = fun x => tsa (x ∘ H 0) ^^ seedPhase (Fin.tail H) x := rfl
    rw [he]
    funext i j
    rw [polar_xor,ih]
    let R := H 0
    have hr : R (.inr 0) ≠ R (.inr 1) := R.injective.ne (by decide)
    change (polar (fun x => (x (R (.inl 0)) ^^ x (R (.inl 1)) ^^ x (R (.inl 2))) ^^
      (x (R (.inr 0)) && x (R (.inr 1)))) i j ^^ _) = _
    rw [polar_xor,polar_xor,polar_xor,polar_bit,polar_bit,polar_bit,polar_product hr]
    simp only [Bool.false_xor]
    change _ = (decide (edge R i j) ^^ oddGraph (Fin.tail H) i j)
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    rfl

lemma codegree_sub {H : FiveHost n m} (hk : SparsePairs H k) {s : ℕ} (e : Fin s ↪ Fin m) :
    Codegree (polar (seedPhase (H ∘ e))) k := by
  rw [odd_eq]
  have h (i) : hood (oddGraph (H ∘ e)) i ⊆ neighbours H i := by
    intro j hj
    have ht := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra! h
    have hz : (fun l => decide (edge ((H ∘ e) l) i j)) = zeroWord s := by
      funext l
      simp [zeroWord,h]
    unfold oddGraph parity at ht
    rw [hz,dot_comm,dot_zero] at ht
    contradiction
  intro i j hij
  exact (Finset.card_le_card (Finset.inter_subset_inter (h i) (h j))).trans (hk i j hij)

/-- Every closed subhost whose odd products meet a small set has at
most w rows. This is the form of the extra-pins property used here. -/
def Pins (H : FiveHost n m) (p w : ℕ) :=
  ∀ s, ∀ e : Fin s ↪ Fin m, ClosedRows (H ∘ e) →
    ∀ T, T.card ≤ p → Covers (oddGraph (H ∘ e)) T → s ≤ w

theorem long_of_pins {H : FiveHost n m} (hk : SparsePairs H k) {w : ℕ}
    (hp : Pins H (coverSize r k) w) {η : ℝ} (hη : 0 ≤ η) (hr : (1/2:ℝ)^r ≤ η^2) :
    LongBound (generator tsa H) w η := by
  intro a ha
  have hn : a ≠ zeroWord m := by
    rintro rfl
    simp [weight,ones,zeroWord] at ha
  obtain ⟨s,hs,_,_,e,he⟩ := select_parity hn
  simp only [he]
  change |bias (H ∘ e)| ≤ η
  by_contra! h
  have hb : bias (H ∘ e) ≠ 0 := abs_pos.mp (hη.trans_lt h)
  obtain ⟨T,ht,hT⟩ := biased_cover (seed_test (H ∘ e)) (codegree_sub hk e)
    (hr.trans (pow_le_pow_left₀ hη h.le 2))
  rw [odd_eq] at hT
  exact (Nat.not_le_of_lt ha) (hs.trans_le (hp s e (closed _ hb) T ht hT))

end BooleanQuadratic.TriSum
