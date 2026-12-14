module

public import GrowingQuadratics

/-! # Reduction of arbitrary-support tests to two long-support estimates

On the planted distribution replace outputs outside the union of short
spectral words by fresh independent bits. The restricted tests have the
same degree. Only long parities pay for this replacement.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m b R w r : ℕ}

def mix (S : Finset (Fin m)) (y z : Bits m) : Bits m :=
  fun i => if i ∈ S then y i else z i

def extend (S : Finset (Fin m)) (z : Bits m) (y : Bits S.card) : Bits m :=
  fun i => if h : i ∈ S then y (Classical.choose (picked_all h)) else z i

lemma mix_eq (S : Finset (Fin m)) (y z : Bits m) :
    mix S y z = extend S z (y ∘ pickRows S) := by
  funext i
  by_cases h : i ∈ S
  · simp [mix,extend,h,Classical.choose_spec (picked_all h)]
  simp [mix,extend,h]

lemma test_extend (S : Finset (Fin m)) (z : Bits m) {q : Bits m → Bool} (hq : Test b q) :
    Test b (fun y => q (extend S z y)) := by
  induction hq with
  | const x => exact .const x
  | bit i =>
    by_cases h : i ∈ S
    · simp only [extend,dite_eq_left h]
      exact .bit _
    simp only [extend,dite_eq_right h]
    exact .lift (by decide : 0 ≤ 1) (.const _)
  | xor _ _ ih ig => exact .xor ih ig
  | mul _ _ ih ig => exact .mul ih ig
  | lift h _ ih => exact .lift h ih

def mixedMean (F : Bits n → Bits m) (S : Finset (Fin m)) (q : Bits m → Bool) :=
  avg fun z => avg fun x => sign (q (mix S (F x) z))

lemma uniform_mix (S : Finset (Fin m)) (q : Bits m → Bool) :
    mixedMean (fun y : Bits m => y) S q = avg (fun y => sign (q y)) := by
  let e : Bits m × Bits m ≃ Bits m × Bits m :=
    { toFun := fun p => (mix S p.1 p.2, mix S p.2 p.1)
      invFun := fun p => (mix S p.1 p.2, mix S p.2 p.1)
      left_inv := by
        intro p
        apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h]
      right_inv := by
        intro p
        apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h] }
  have he := changeVar e (fun p => sign (q p.2))
  rw [prodAvg,prodAvg] at he
  change mixedMean (fun y : Bits m => y) S q = avg (fun _ : Bits m => avg (fun j => sign (q j))) at he
  rw [constAvg] at he
  exact he

lemma local_mix (H : FiveHost n m) {ε : ℝ} (hl : LocalQuadratic H R ε)
    (S : Finset (Fin m)) (hs : S.card ≤ R) {q : Bits m → Bool} (hq : Test 2 q) :
    |mixedMean (generator tsa H) S q - avg (fun y => sign (q y))| ≤ 2*ε := by
  let f := fun z => avg fun x => sign (q (mix S (generator tsa H x) z))
  let g := fun z => avg fun y => sign (q (mix S y z))
  have hg (z : Bits m) : |f z - g z| ≤ 2*ε := by
    have hu := hl _ hs (pickRows S) _ (test_extend S z hq)
    unfold gap at hu
    unfold f g
    simp only [mix_eq]
    rw [restrictAvg (pickRows S) (fun y => sign (q (extend S z y)))]
    change |avg (fun x => sign (q (extend S z (generator tsa (H ∘ pickRows S) x)))) -
      avg (fun y => sign (q (extend S z y)))| ≤ _
    linarith
  rw [← uniform_mix S q]
  change |avg f - avg g| ≤ _
  rw [abs_le]
  have h1 := mono (f := fun z => -(2*ε) + g z) (g := f)
    (fun z => by linarith [(abs_le.mp (hg z)).1])
  have h2 := mono (f := f) (g := fun z => 2*ε + g z)
    (fun z => by linarith [(abs_le.mp (hg z)).2])
  rw [addAvg,constAvg] at h1 h2
  constructor <;> linarith

lemma dropped (S : Finset (Fin m)) (F : Bits n → Bits m) (a : Bits m)
    (h : ¬ ones Finset.univ a ⊆ S) :
    mixedMean F S (dot a) = 0 := by
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
  unfold mixedMean
  rw [exchange]
  have hz (x : Bits n) : avg (fun z => sign (dot a (mix S (F x) z))) = 0 := by
    apply balanced _ (unitBit i)
    intro z
    have he : mix S (F x) (shift (unitBit i) z) = shift (unitBit i) (mix S (F x) z) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [mix,shift,hn]
      simp [mix,shift,unitBit,hj]
    rw [he,dot_shift,dot_unit,(Finset.mem_filter.mp hi).2,Bool.xor_true]
  simp only [hz,constAvg]

lemma retained (S : Finset (Fin m)) (F : Bits n → Bits m) (a : Bits m)
    (h : ones Finset.univ a ⊆ S) :
    mixedMean F S (dot a) = avg (fun x => sign (dot a (F x))) := by
  have he (x : Bits n) (z : Bits m) :
      sign (dot a (mix S (F x) z)) = sign (dot a (F x)) := by
    rw [dot_product,dot_product]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : a i = true
    · simp [mix,h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)]
    simp [hi]
  simp only [mixedMean,he,constAvg]

lemma mixed_expansion (F : Bits n → Bits m) (S : Finset (Fin m)) (q : Bits m → Bool) :
    mixedMean F S q = ∑ a, coeff q a * mixedMean F S (dot a) := by
  unfold mixedMean coeff
  have he (z : Bits m) := expectation_expansion (fun x => mix S (F x) z) q
  simp only [he,avg_sum,scale]

def LongBound (F : Bits n → Bits m) (w : ℕ) (η : ℝ) :=
  ∀ a, w < weight a → |avg (fun x => sign (dot a (F x)))| ≤ η

lemma replacement (F : Bits n → Bits m) {η : ℝ} (hη : 0 ≤ η) (h : LongBound F w η)
    {q : Bits m → Bool} (hq : Test 2 q) {d : ℕ} (hd : (directions q).card = 2^d) :
    ∃ S : Finset (Fin m), S.card ≤ (d+1)*w ∧
      Real.sqrt (kernelMass q) *
        |avg (fun x => sign (q (F x))) - mixedMean F S q| ≤ η := by
  let C := (spectrum q).filter fun a => weight a ≤ w
  let S := supp C
  refine ⟨S, support_card q hq hd C (Finset.filter_subset _ _)
    (fun _ ha => (Finset.mem_filter.mp ha).2),?_⟩
  rw [expectation_expansion,mixed_expansion,← Finset.sum_sub_distrib]
  have he (a : Bits m) :
      |coeff q a * avg (fun x => sign (dot a (F x))) -
        coeff q a * mixedMean F S (dot a)| ≤ |coeff q a| * η := by
    by_cases hz : coeff q a = 0
    · simp [hz]
    by_cases hs : ones Finset.univ a ⊆ S
    · rw [retained S F a hs,sub_self,abs_zero]
      exact mul_nonneg (abs_nonneg _) hη
    have hw : w < weight a := by
      by_contra! hle
      have ha : a ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,hle⟩
      exact hs (fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,a,ha,(Finset.mem_filter.mp hi).2⟩)
    rw [dropped S F a hs,mul_zero,sub_zero,abs_mul]
    exact mul_le_mul_of_nonneg_left (h a hw) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => he a)) (Real.sqrt_nonneg _)).trans ?_
  unfold coeff
  rw [← Finset.sum_mul,← mul_assoc,fourier_cost hq,one_mul]

def HighBound (F : Bits n → Bits m) (r : ℕ) (ε : ℝ) :=
  ∀ q, Test 2 q → 2^r < (directions q).card → |avg (fun x => sign (q (F x)))| ≤ ε

/-- The two remaining estimates concern phases of rank above r and
parities of weight above w. The local part requires (r+1)w outputs. -/
theorem reduction (H : FiveHost n m) {ε : ℝ} (hp : 0 < ε)
    (ht : Real.sqrt ((1/2:ℝ)^r) ≤ ε)
    (hl : LocalQuadratic H ((r+1)*w) (ε/2))
    (hw : LongBound (generator tsa H) w (ε*Real.sqrt ((1/2:ℝ)^r)))
    (hh : HighBound (generator tsa H) r ε) :
    Small 2 (generator tsa H) ε := by
  intro q hq
  obtain ⟨d,hd⟩ := binary_card (binary_directions q)
  have he := spectrum_sum hq
  rw [← spectrum_card hq,hd,Nat.cast_pow,Nat.cast_ofNat] at he
  have hm : kernelMass q = (1/2:ℝ)^d := by
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm]
    exact he
  by_cases h : r < d
  · have hi := hh q hq (by rw [hd]; exact Nat.pow_lt_pow_right (by decide) h)
    have hu := uniform_bias hq
    rw [hm] at hu
    have hc := (Real.sqrt_le_sqrt (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h.le)).trans ht
    unfold gap
    linarith [abs_sub (avg (fun x => sign (q (generator tsa H x))))
      (avg (fun x => sign (q x)))]
  obtain ⟨S,hs,hS⟩ := replacement _ (by positivity) hw hq hd
  have hu := local_mix H hl S (hs.trans (Nat.mul_le_mul_right w (by omega))) hq
  have hle : Real.sqrt ((1/2:ℝ)^r) ≤ Real.sqrt (kernelMass q) := by
    rw [hm]
    exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hi := (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hS
  rw [mul_comm ε, mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt ((1/2:ℝ)^r))] at hi
  unfold gap
  linarith [abs_sub_le (avg (fun x => sign (q (generator tsa H x))))
    (mixedMean (generator tsa H) S q) (avg (fun x => sign (q x)))]


def TailEstimates (H : FiveHost n m) (r w : ℕ) (ε : ℝ) :=
  LongBound (generator tsa H) w (ε*Real.sqrt ((1/2:ℝ)^r)) ∧
  HighBound (generator tsa H) r ε

/-- Sufficiency in B follows from the indicated long-parity and high-rank
estimates. The support cutoff in this reduction concerns the product of
the two bounds, and does not restrict the final quadratic test. -/
theorem conditional_sufficiency (M r w : ℕ → ℕ) (hm : Below 3 M)
    (h2 : ∀ᶠ n in atTop, 2 ≤ (r n+1)*w n)
    (hr : ∀ᶠ n in atTop, (8*((r n+1)*w n))^120 ≤ n)
    (ht : Tendsto r atTop atTop)
    (hb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ TailEstimates H (r n) (w n) ε)))
        atTop (𝓝 0)) : Fools tsa 2 M := by
  intro ε hp
  have hl := (local_iff M (fun n => (r n+1)*w n) h2 hr).mpr hm (ε/2) (by positivity)
  have he := hl.add (hb ε hp)
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  obtain ⟨b,hb'⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2 by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [ht.eventually (eventually_ge_atTop b)] with n hn
  have hu : Real.sqrt ((1/2:ℝ)^(r n)) ≤ ε := Real.sqrt_le_iff.mpr
    ⟨hp.le,(pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hb'.le⟩
  rw [← addAvg]
  apply mono
  intro H
  have hi := fun (hs : LocalQuadratic H ((r n+1)*w n) (ε/2)) (h : TailEstimates H (r n) (w n) ε) =>
    reduction H hp hu hs h.1 h.2
  change flag (¬ Small 2 (generator tsa H) ε) ≤ _
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

end BooleanQuadratic.TriSum
