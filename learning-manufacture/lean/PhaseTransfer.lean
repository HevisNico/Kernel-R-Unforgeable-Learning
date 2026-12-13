module

public import WalshFamily
public import MeanGap
public import PrivateLabels

/-! # Quadratic phases and their Fourier cost (§3)

Use the fraction of directions in the polar kernel, equal to 2^(-rank),
so that the rank cutoff can be used without choosing a matrix basis.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical

variable {m n b : ℕ}

def zeroWord (m : ℕ) : Bits m := fun _ => false

lemma dot_zero (x : Bits m) : dot (zeroWord m) x = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dot, show Fin.tail (zeroWord (m+1)) = zeroWord m by rfl, ih]
    simp [zeroWord]

lemma dot_shift (a x z : Bits m) : dot a (shift z x) = (dot a x ^^ dot a z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dot]
    have he : Fin.tail (shift z x) = shift (Fin.tail z) (Fin.tail x) := rfl
    rw [he, ih]
    change (((a 0 && (x 0 ^^ z 0)) ^^ _) = _)
    cases a 0 <;> simp [Bool.xor_left_comm]

lemma dot_comm (a x : Bits m) : dot a x = dot x a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dot]
    rw [Bool.and_comm, ih]

lemma dot_unit (a : Bits m) (i : Fin m) : dot a (unitBit i) = a i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [dot]
    cases i using Fin.cases with
    | zero =>
      have he : Fin.tail (unitBit (0 : Fin (m+1))) = zeroWord m := by
        funext j
        simp [Fin.tail,unitBit,zeroWord]
      rw [he,dot_comm,dot_zero]
      simp [unitBit]
    | succ i =>
      have he : Fin.tail (unitBit i.succ) = unitBit i := by
        funext j
        simp [Fin.tail,unitBit]
      rw [he,ih]
      simp [unitBit,Ne.symm (Fin.succ_ne_zero i),Fin.tail]

lemma character_mean {a : Bits m} (ha : a ≠ zeroWord m) :
    avg (fun x => sign (dot a x)) = 0 := by
  have he : ∃ i, a i = true := by
    by_contra! h
    exact ha (funext fun i => by simpa [zeroWord] using h i)
  obtain ⟨i,hi⟩ := he
  apply balanced _ (unitBit i)
  intro x
  rw [dot_shift,dot_unit,hi,Bool.xor_true]

lemma orthogonal (a b : Bits m) :
    avg (fun x => sign (dot a x) * sign (dot b x)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp only [← sq, sign_sq,constAvg,↓reduceIte]
  have he : shift b a ≠ zeroWord m := by
    intro he
    apply h
    funext i
    have e := congrFun he i
    simpa [shift,zeroWord] using e
  rw [ite_eq_right h]
  have e := character_mean he
  have eq (x : Bits m) : sign (dot (shift b a) x) = sign (dot a x) * sign (dot b x) := by
    rw [dot_comm, dot_shift, sign_xor, dot_comm x a, dot_comm x b]
  simpa only [eq] using e

theorem inversion (f : Bits m → ℝ) (x : Bits m) :
    ∑ a, walsh f a * sign (dot a x) = f x := by
  simp only [walsh,avg,div_eq_mul_inv]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (y : Bits m) :
      ∑ a, sign (dot a y) * f y * (Fintype.card (Bits m) : ℝ)⁻¹ * sign (dot a x) =
        f y * avg (fun a => sign (dot y a) * sign (dot x a)) := by
    unfold avg
    rw [div_eq_mul_inv, Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [dot_comm a y,dot_comm a x]
    ring
  simp only [he,orthogonal]
  simp

lemma parseval_sign (q : Bits m → Bool) :
    ∑ a, walsh (fun x => sign (q x)) a ^ 2 = 1 := by
  let f := fun x => sign (q x)
  have he (a : Bits m) : walsh f a ^ 2 =
      avg (fun x => f x * (walsh f a * sign (dot a x))) := by
    have e (x : Bits m) : f x * (walsh f a * sign (dot a x)) =
        walsh f a * (sign (dot a x) * f x) := by ring
    simp only [e,scale]
    exact sq _
  change (∑ a, walsh f a ^ 2) = 1
  simp_rw [he]
  rw [← avg_sum]
  simp only [← Finset.mul_sum,inversion,← sq,f,sign_sq,constAvg]

def delta (q : Bits m → Bool) (z x : Bits m) := q (shift z x) ^^ q x

lemma affine_xor {f g : Bits m → Bool} (hf : Affine f) (hg : Affine g) :
    Affine (fun x => f x ^^ g x) := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  obtain ⟨b,hb⟩ := hg z
  refine ⟨a ^^ b,fun x => ?_⟩
  simp only [ha,hb]
  simp [Bool.xor_comm,Bool.xor_left_comm]

lemma affine_product {f g : Bits m → Bool} (hf : Affine f) (hg : Affine g) (z : Bits m) :
    Affine (delta (fun x => f x && g x) z) := by
  obtain ⟨a,ha⟩ := hf z
  obtain ⟨b,hb⟩ := hg z
  intro t
  obtain ⟨c,hc⟩ := hf t
  obtain ⟨d,hd⟩ := hg t
  refine ⟨(a && d) ^^ (c && b),fun x => ?_⟩
  have he : ∀ a b c d u v : Bool,
      ((((u ^^ c) ^^ a) && ((v ^^ d) ^^ b)) ^^ ((u ^^ c) && (v ^^ d))) =
      ((((u ^^ a) && (v ^^ b)) ^^ (u && v)) ^^ ((a && d) ^^ (c && b))) := by decide
  simp only [delta,shift,Equiv.coe_fn_mk,ha,hb,hc,hd]
  exact he a b c d (f x) (g x)

theorem derivative_affine {q : Bits m → Bool} (hq : Test b q) (hb : b ≤ 2) (z : Bits m) :
    Affine (delta q z) := by
  induction hq with
  | const a => exact fun _ => ⟨false, by simp [delta]⟩
  | bit i =>
    have he : delta (m := m) (fun y => y i) z = fun _ => z i := by
      funext y
      simp [delta,shift,Bool.xor_comm,Bool.xor_left_comm]
    rw [he]
    exact fun _ => ⟨false,by simp⟩
  | @xor b f g _ _ hf hg =>
    have he : delta (fun x => f x ^^ g x) z = fun x => delta f z x ^^ delta g z x := by
      funext x
      simp [delta,Bool.xor_comm,Bool.xor_left_comm]
    rw [he]
    exact affine_xor (hf hb) (hg hb)
  | @mul a b f g ft gt hf hg =>
    by_cases ha : a = 0
    · have he : f = fun _ => f (zeroWord m) :=
        funext fun _ => (linear_affine ft).1 ha _ _
      rw [he]
      cases f (zeroWord m)
      · simp only [Bool.false_and]
        exact fun _ => ⟨false,by simp [delta]⟩
      simp only [Bool.true_and]
      exact hg (by omega)
    by_cases he : b = 0
    · have hx : g = fun _ => g (zeroWord m) :=
        funext fun _ => (linear_affine gt).1 he _ _
      rw [hx]
      cases g (zeroWord m)
      · simp only [Bool.and_false]
        exact fun _ => ⟨false,by simp [delta]⟩
      simp only [Bool.and_true]
      exact hf (by omega)
    exact affine_product ((linear_affine ft).2 (by omega)) ((linear_affine gt).2 (by omega)) z
  | lift _ _ ih => exact ih (by omega)

def kernelDir (q : Bits m → Bool) (z : Bits m) := ∀ x y, delta q z x = delta q z y
def kernelMass (q : Bits m → Bool) := avg (fun z => flag (kernelDir q z))

lemma affine_zero {q : Bits m → Bool} (h : Affine q) (hn : ¬ ∀ x y, q x = q y) :
    avg (fun y => sign (q y)) = 0 := by
  push Not at hn
  obtain ⟨x,y,hxy⟩ := hn
  let z := shift x y
  obtain ⟨c,hc⟩ := h z
  have he : shift z x = y := by funext i; simp [z,shift,Bool.xor_comm,Bool.xor_left_comm]
  cases c
  · have hh : q (shift z x) = (q x ^^ false) := hc x
    rw [he,Bool.xor_false] at hh
    exact (hxy hh.symm).elim
  exact balanced q z (fun t => (hc t).trans (Bool.xor_true _))

lemma square_phase (q : Bits m → Bool) :
    avg (fun x => sign (q x)) ^ 2 = avg (fun z => avg (fun x => sign (delta q z x))) := by
  rw [exchange]
  have e (x : Bits m) : avg (fun z => sign (delta q z x)) =
      sign (q x) * avg (fun y => sign (q y)) := by
    have hh (z : Bits m) : sign (delta q z x) = sign (q x) * sign (q (shift x z)) := by
      have hz : shift z x = shift x z := by funext i; simp [shift,Bool.xor_comm]
      rw [delta, hz, sign_xor, mul_comm]
    simp only [hh,scale,changeVar (shift x) (fun y => sign (q y))]
  simp only [e]
  unfold avg
  rw [← Finset.sum_mul]
  ring

lemma flat_phase (q : Bits m → Bool) (ha : ∀ z, Affine (delta q z))
    (hne : avg (fun x => sign (q x)) ≠ 0) :
    avg (fun x => sign (q x)) ^ 2 = kernelMass q := by
  rw [square_phase]
  unfold kernelMass
  congr 1
  funext z
  by_cases hz : kernelDir q z
  · have he : ∀ x, delta q z x = false := by
      intro x
      cases h : delta q z x
      · rfl
      exfalso
      apply hne
      apply balanced q z
      intro y
      have h' := (hz y x).trans h
      unfold delta at h'
      cases h1 : q (shift z y) <;> cases h2 : q y <;> simp_all
    simp [he,sign,flag,hz,constAvg]
  rw [affine_zero (ha z) hz]
  simp [flag,hz]

def twist (a : Bits m) (q : Bits m → Bool) (x : Bits m) := dot a x ^^ q x

lemma delta_twist (a : Bits m) (q : Bits m → Bool) (z x : Bits m) :
    delta (twist a q) z x = (dot a z ^^ delta q z x) := by
  simp only [delta, twist, dot_shift]
  simp [Bool.xor_left_comm, Bool.xor_comm]

lemma flat_spectrum {q : Bits m → Bool} (hq : Test 2 q) (a : Bits m)
    (ha : walsh (fun x => sign (q x)) a ≠ 0) :
    walsh (fun x => sign (q x)) a ^ 2 = kernelMass q := by
  have he : walsh (fun x => sign (q x)) a = avg (fun x => sign (twist a q x)) := by
    simp only [walsh,twist,sign_xor]
  have h : ∀ z, Affine (delta (twist a q) z) := by
    intro z
    rw [show delta (twist a q) z = fun x => dot a z ^^ delta q z x from funext (delta_twist a q z)]
    exact affine_xor (fun _ => ⟨false,by simp⟩) (derivative_affine hq le_rfl z)
  rw [he,flat_phase _ h (he ▸ ha)]
  unfold kernelMass
  simp only [kernelDir,delta_twist,Bool.xor_right_inj]

theorem fourier_cost {q : Bits m → Bool} (hq : Test 2 q) :
    Real.sqrt (kernelMass q) * ∑ a, |walsh (fun x => sign (q x)) a| = 1 := by
  rw [Finset.mul_sum, ← parseval_sign q]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : walsh (fun x => sign (q x)) a = 0
  · rw [ha]
    simp
  rw [← flat_spectrum hq a ha, Real.sqrt_sq_eq_abs, ← sq, sq_abs]

lemma uniform_bias {q : Bits m → Bool} (hq : Test 2 q) :
    |avg (fun x => sign (q x))| ≤ Real.sqrt (kernelMass q) := by
  by_cases he : avg (fun x => sign (q x)) = 0
  · simp [he]
  rw [← flat_phase q (derivative_affine hq le_rfl) he,Real.sqrt_sq_eq_abs]

lemma expectation_expansion (F : Bits n → Bits m) (q : Bits m → Bool) :
    avg (fun x => sign (q (F x))) = ∑ a, walsh (fun x => sign (q x)) a *
      avg (fun x => sign (dot a (F x))) := by
  simp_rw [← scale]
  rw [← avg_sum]
  exact congrArg avg (funext fun x => (inversion (fun y => sign (q y)) (F x)).symm)

def ParityBound (F : Bits n → Bits m) (η : ℝ) :=
  ∀ a, a ≠ zeroWord m → |avg (fun x => sign (dot a (F x)))| ≤ η

/-- At polar rank r this is the Fourier cost 2^(r/2), in phase units. -/
theorem low_rank {F : Bits n → Bits m} {q : Bits m → Bool} {η : ℝ}
    (hq : Test 2 q) (hη : 0 ≤ η) (h : ParityBound F η) :
    Real.sqrt (kernelMass q) * (2 * gap F q) ≤ η := by
  have hu := expectation_expansion (fun x : Bits m => x) q
  unfold gap
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), expectation_expansion F q,hu,
    ← Finset.sum_sub_distrib]
  have he (a : Bits m) :
      |walsh (fun x => sign (q x)) a * avg (fun x => sign (dot a (F x))) -
        walsh (fun x => sign (q x)) a * avg (fun x => sign (dot a x))| ≤
          |walsh (fun x => sign (q x)) a| * η := by
    by_cases hz : a = zeroWord m
    · subst a
      simp only [dot_zero,constAvg,sub_self,abs_zero]
      exact mul_nonneg (abs_nonneg _) hη
    rw [character_mean hz,mul_zero,sub_zero,abs_mul]
    exact mul_le_mul_of_nonneg_left (h a hz) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => he a)) (Real.sqrt_nonneg _)).trans ?_
  rw [← Finset.sum_mul,← mul_assoc,fourier_cost hq,one_mul]

/-- Deterministic reduction. Above the cutoff only the planted phase
needs a separate estimate. Below it a parity estimate suffices. -/
theorem phase_transfer {F : Bits n → Bits m} {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 < t) (hte : t ≤ ε) (hp : ParityBound F (2*ε*t))
    (hh : ∀ q, Test 2 q → Real.sqrt (kernelMass q) < t →
      |avg (fun x => sign (q (F x)))| ≤ ε) : Small 2 F ε := by
  intro q hq
  by_cases hl : Real.sqrt (kernelMass q) < t
  · unfold gap
    linarith [abs_sub (avg (fun x => sign (q (F x)))) (avg (fun x => sign (q x))),
      uniform_bias hq,hh q hq hl]
  have he := low_rank hq (by positivity) hp
  have hu := mul_le_mul_of_nonneg_right (le_of_not_gt hl) (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (gap_nonneg F q))
  apply le_of_mul_le_mul_left _ ht
  linarith

end BooleanQuadratic
