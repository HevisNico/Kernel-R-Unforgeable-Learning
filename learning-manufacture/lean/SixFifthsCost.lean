module

public import SixFifthsCore
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Algebra.BigOperators.Intervals

/-! Lemma "Cost of hidden digits". A pair of alternatives is described by
two masks of toggled digits. The unchanged pair costs one. A change of
`y` alone is controlled by the oddness of `x`. A change of `x` has
valuation below `n-p`, and the remaining uniform digits supply all but
a few valuations from there on. Interval covers replace masks by the
integer changes they allow. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical symmDiff

variable {n p : ℕ}

/-! Masks and integer changes. -/

/-- The integer change of `x` when the digits in `m` are toggled. -/
def dX (x m : Word) : ℤ := (num (m \ x) : ℤ) - num (m ∩ x)

theorem num_symmDiff (x m : Word) : (num (x ∆ m) : ℤ) = num x + dX x m := by
  have hx : (num x : ℤ) = num (x \ m) + num (m ∩ x) := by
    rw [inter_comm]
    conv_lhs => rw [← sdiff_union_inter x m]
    rw [num_union (disjoint_sdiff_inter x m)]
    push_cast
    rfl
  rw [Finset.symmDiff_def,num_union disjoint_sdiff_sdiff,hx,dX]
  push_cast
  ring

theorem dX_eq_sum (x m : Word) :
    dX x m = ∑ i ∈ m, (if i ∈ x then -1 else 1) * (2:ℤ)^i := by
  rw [← sdiff_union_inter m x,sum_union (disjoint_sdiff_inter m x),dX,
    sdiff_union_inter m x]
  have h₁ : ∑ i ∈ m \ x, (if i ∈ x then -1 else 1) * (2:ℤ)^i = ∑ i ∈ m \ x, (2:ℤ)^i :=
    sum_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
  have h₂ : ∑ i ∈ m ∩ x, (if i ∈ x then -1 else 1) * (2:ℤ)^i = -∑ i ∈ m ∩ x, (2:ℤ)^i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [(mem_inter.mp hi).2]
  rw [h₁,h₂]
  simp [num,sub_eq_add_neg]

theorem dX_val (x : Word) {m : Word} (hm : m.Nonempty) :
    ∃ k, dX x m = 2^(m.min' hm) * (2*k+1) := by
  rw [dX_eq_sum]
  exact lead_odd m _ (fun i _ => by by_cases h : i ∈ x <;> simp [h]) (fun i => (2:ℤ)^i) id
    (fun i _ => ⟨0,by simp⟩) (fun _ _ _ _ h => h) (min'_mem m hm) (fun i hi => min'_le m i hi)

theorem dX_valLt (x : Word) {m : Word} (hm : m.Nonempty) {t : ℕ} (ht : m ⊆ range t) :
    ValLt (dX x m) t :=
  ⟨m.min' hm,mem_range.mp (ht (min'_mem m hm)),dX_val x hm⟩

theorem dX_empty (x : Word) : dX x ∅ = 0 := by simp [dX,num]

theorem dX_union (x : Word) {a b : Word} (h : Disjoint a b) :
    dX x (a ∪ b) = dX x a + dX x b := by
  have h₁ : (a ∪ b) \ x = (a \ x) ∪ (b \ x) := union_sdiff_distrib a b x
  have h₂ : (a ∪ b) ∩ x = (a ∩ x) ∪ (b ∩ x) := union_inter_distrib_right a b x
  have d₁ : Disjoint (a \ x) (b \ x) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset h)
  have d₂ : Disjoint (a ∩ x) (b ∩ x) :=
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left h)
  rw [dX,dX,dX,h₁,h₂,num_union d₁,num_union d₂]
  push_cast
  ring

theorem dX_split {a S m : Word} (ha : a ⊆ m) (hS : Disjoint S m) :
    dX (a ∪ S) m = (num (m \ a) : ℤ) - num a := by
  have h₁ : m \ (a ∪ S) = m \ a := by
    ext i
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨h,h'⟩; exact ⟨h,fun h'' => h' (Or.inl h'')⟩
    · rintro ⟨h,h'⟩; exact ⟨h,fun h'' => h''.elim h' (fun hs => disjoint_left.mp hS hs h)⟩
  have h₂ : m ∩ (a ∪ S) = a := by
    ext i
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨h,h' | h'⟩
      · exact h'
      · exact absurd h (disjoint_left.mp hS h')
    · intro h; exact ⟨ha h,Or.inl h⟩
  rw [dX,h₁,h₂]

theorem dX_inj {x m m' : Word} (h : dX x m = dX x m') : m = m' := by
  have he : (num (x ∆ m) : ℤ) = num (x ∆ m') := by rw [num_symmDiff,num_symmDiff,h]
  have := num_inj (Int.ofNat_inj.mp he)
  exact symmDiff_right_injective x this

/-! Interval covers. -/

/-- The union of the intervals `[d,d+l)` of a cover. -/
def covSet : List (ℕ × ℕ) → Word
  | [] => ∅
  | (d,l) :: r => Ico d (d+l) ∪ covSet r

/-- The total length of a cover. -/
def coverLength : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,l) :: r => l + coverLength r

/-- The integer changes allowed by a cover: on each interval `[d,d+l)`,
`2^d` times an integer of modulus below `2^l`. -/
def cands : List (ℕ × ℕ) → Finset ℤ
  | [] => {0}
  | (d,l) :: r => image₂ (· + ·) ((Ioo (-(2:ℤ)^l) (2^l)).image fun t => 2^d * t) (cands r)

theorem cands_card (cov : List (ℕ × ℕ)) :
    (cands cov).card ≤ 2^(coverLength cov + cov.length) := by
  induction cov with
  | nil => simp [cands,coverLength]
  | cons dl r ih =>
    obtain ⟨d,l⟩ := dl
    have hI : (Ioo (-(2:ℤ)^l) (2^l)).card ≤ 2^(l+1) := by
      rw [Int.card_Ioo,Int.toNat_le]
      push_cast
      rw [pow_succ]
      linarith
    calc (cands ((d,l) :: r)).card
        ≤ ((Ioo (-(2:ℤ)^l) (2^l)).image fun t => 2^d * t).card * (cands r).card :=
          card_image₂_le _ _ _
      _ ≤ 2^(l+1) * 2^(coverLength r + r.length) :=
          Nat.mul_le_mul (card_image_le.trans hI) ih
      _ = 2^(coverLength ((d,l) :: r) + ((d,l) :: r).length) := by
          rw [← pow_add]
          simp only [coverLength,List.length_cons]
          ring_nf

private theorem piece_mem {d l : ℕ} {S : Word} (hS : S ⊆ Ico d (d+l)) (σ : ℕ → ℤ)
    (hσ : ∀ i ∈ S, σ i = 1 ∨ σ i = -1) :
    ∑ i ∈ S, σ i * (2:ℤ)^i ∈ (Ioo (-(2:ℤ)^l) (2^l)).image fun t => 2^d * t := by
  refine mem_image.mpr ⟨∑ i ∈ S, σ i * (2:ℤ)^(i-d),?_,?_⟩
  · have hb : |∑ i ∈ S, σ i * (2:ℤ)^(i-d)| < 2^l := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      have h₁ : ∑ i ∈ S, |σ i * (2:ℤ)^(i-d)| ≤ ∑ i ∈ Ico d (d+l), (2:ℤ)^(i-d) := by
        refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_))
          (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity)
        rcases hσ i hi with h | h <;> simp [h,abs_of_pos]
      have h₂ : ∑ i ∈ Ico d (d+l), (2:ℤ)^(i-d) = (num (range l) : ℤ) := by
        rw [sum_Ico_eq_sum_range,num]
        push_cast
        exact sum_congr (by rw [Nat.add_sub_cancel_left]) fun k _ => by
          rw [Nat.add_sub_cancel_left]
      have h₃ : num (range l) < 2^l := num_lt (Subset.refl _)
      have : (num (range l) : ℤ) < 2^l := by exact_mod_cast h₃
      linarith
    exact mem_Ioo.mpr (abs_lt.mp hb)
  · rw [mul_sum]
    exact sum_congr rfl fun i hi => by
      have := (mem_Ico.mp (hS hi)).1
      rw [show (2:ℤ)^i = 2^d * 2^(i-d) by rw [← pow_add,Nat.add_sub_cancel' this]]
      ring

theorem sum_mem_cands (cov : List (ℕ × ℕ)) :
    ∀ S ⊆ covSet cov, ∀ σ : ℕ → ℤ, (∀ i ∈ S, σ i = 1 ∨ σ i = -1) →
      ∑ i ∈ S, σ i * (2:ℤ)^i ∈ cands cov := by
  induction cov with
  | nil =>
    intro S hS σ _
    rw [subset_empty.mp hS]
    simp [cands]
  | cons dl r ih =>
    obtain ⟨d,l⟩ := dl
    intro S hS σ hσ
    rw [← sum_inter_add_sum_sdiff S (Ico d (d+l))]
    refine mem_image₂_of_mem (piece_mem inter_subset_right σ
      (fun i hi => hσ i (mem_inter.mp hi).1)) (ih _ ?_ σ (fun i hi => hσ i (mem_sdiff.mp hi).1))
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have := hS h₁
    simp only [covSet,mem_union] at this
    exact this.resolve_left h₂

theorem dX_mem_cands {cov : List (ℕ × ℕ)} (x : Word) {m : Word} (hm : m ⊆ covSet cov) :
    dX x m ∈ cands cov := by
  rw [dX_eq_sum]
  exact sum_mem_cands cov m hm _ fun i _ => by by_cases h : i ∈ x <;> simp [h]

/-! A change of `y` alone, with `x` odd. -/

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag,hp,h hp]
  · exact (show flag P = 0 by simp [flag,hp]).le.trans (flag_nn _)

private theorem odd_class_empty {v : ℕ} {k : ℤ} {R : ℕ} (hR : R ≤ 2^v) (S : ℤ)
    (hS : (2:ℤ)^(v+1) ∣ S) :
    (Ioo (-(R:ℤ)) R).filter (fun d => d ≡ 2^v*(2*k+1) + S [ZMOD 2^(v+1)]) = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro d hd hmod
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hd
  obtain ⟨t,ht⟩ := hS
  obtain ⟨s,hs⟩ := (Int.ModEq.dvd hmod)
  have hd' : d = 2^v * (2*(k + t - s) + 1) := by
    rw [pow_succ] at ht hs
    linear_combination -hs + ht
  have hRz : (R:ℤ) ≤ 2^v := by exact_mod_cast hR
  have hp : (0:ℤ) < 2^v := by positivity
  rcases le_or_gt 0 (k+t-s) with h | h
  · nlinarith
  · nlinarith

private theorem odd_class_le {v R : ℕ} :
    (((if R ≤ 2^v then 0 else 2*R/2^(v+1) + 1 : ℕ)) : ℚ) ≤ 2*R/2^v := by
  by_cases hR : R ≤ 2^v
  · simp only [hR,ite_true,Nat.cast_zero]
    positivity
  · simp only [hR,ite_false]
    have hd : ((2*R/2^(v+1) : ℕ) : ℚ) ≤ 2*R/2^(v+1) := by
      have := Nat.cast_div_le (α := ℚ) (m := 2*R) (n := 2^(v+1))
      simpa using this
    have hR' : (2:ℚ)^v < R := by exact_mod_cast lt_of_not_ge hR
    have hp : (0:ℚ) < 2^v := by positivity
    have h1 : (1:ℚ) ≤ R/2^v := by rw [le_div_iff₀ hp]; linarith
    have h2 : (2:ℚ)*R/2^(v+1) = R/2^v := by rw [pow_succ]; field_simp
    have h3 : (2:ℚ)*R/2^v = 2*(R/2^v) := by ring
    push_cast
    linarith

private theorem powerset_zero : ({0} : Word).powerset = {∅,{0}} := by
  ext s
  simp [subset_singleton_iff]

/-- At a fixed nonzero change `d` of valuation below `n`, an odd uniform
`x` puts `x d` within `R` of zero with probability at most `2R/N`. -/
theorem odd_only {d : ℤ} (hd : ValLt d n) (R : ℕ) :
    𝔼 x ∈ words n, flag (0 ∈ x ∧ cabs (((num x * d : ℤ)) : G n) < R) ≤ 2*R/2^n := by
  obtain ⟨v,hv,k,rfl⟩ := hd
  have hn : 0 < n := by omega
  let Q := (range n).erase 0
  have hr : range n = {0} ∪ Q := by
    rw [← insert_eq,insert_erase (mem_range.mpr hn)]
  have hdisj : Disjoint ({0} : Word) Q := disjoint_singleton_left.mpr (notMem_erase 0 _)
  have hne : (∅ : Word) ≠ {0} := (singleton_ne_empty 0).symm
  rw [show words n = ({0} ∪ Q).powerset by rw [← hr],expect_powerset_union hdisj,
    powerset_zero,expect_eq_sum_div_card,sum_pair hne,card_pair hne]
  have h0 : 𝔼 S ∈ Q.powerset, flag (0 ∈ ∅ ∪ S ∧ cabs (((num (∅ ∪ S) * (2^v*(2*k+1)) : ℤ))
      : G n) < R) = 0 := by
    apply expect_eq_zero
    intro S hS
    have : 0 ∉ S := fun h => notMem_erase 0 (range n) (mem_powerset.mp hS h)
    simp [flag,this]
  rw [h0,zero_add]
  -- the odd branch
  let c := fun i : ℕ => 2^v*(2*k+1) * (2:ℤ)^i
  let e := fun i : ℕ => v + i
  let A := Q ∩ range (n-v)
  have hA : A ⊆ Q := inter_subset_left
  have hAcard : A.card = n-v-1 := by
    have : A = (range (n-v)).erase 0 := by
      ext i
      simp only [A,Q,mem_inter,mem_erase,mem_range]
      omega
    rw [this,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
  have hQcard : Q.card = n-1 := by
    rw [card_erase_of_mem (mem_range.mpr hn),card_range]
  have hc : ∀ i ∈ A, ∃ k', c i = 2^(e i)*(2*k'+1) :=
    fun i _ => ⟨k,by simp only [c,e,pow_add]; ring⟩
  have he : Set.InjOn e A := fun i _ j _ h => by simp only [e] at h; omega
  have hv' : ∀ i ∈ A, v+1 ≤ e i ∧ e i < n := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have := (mem_erase.mp h₁).1
    have := mem_range.mp h₂
    simp only [e]
    omega
  let B := if R ≤ 2^v then 0 else 2*R/2^(v+1) + 1
  have hB : ∀ S₀ ⊆ Q \ A, ((Ioo (-(R:ℤ)) R).filter
      fun d => d ≡ 2^v*(2*k+1) + ∑ i ∈ S₀, c i [ZMOD 2^(v+1)]).card ≤ B := by
    intro S₀ hS₀
    by_cases hR : R ≤ 2^v
    · have hdv : (2:ℤ)^(v+1) ∣ ∑ i ∈ S₀, c i := by
        apply dvd_sum
        intro i hi
        have := (mem_erase.mp (mem_sdiff.mp (hS₀ hi)).1).1
        exact Dvd.intro (2^(i-1)*(2*k+1)) (by
          simp only [c]
          rw [show (2:ℤ)^i = 2*2^(i-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)],
            pow_succ]
          ring)
      rw [odd_class_empty hR _ hdv,card_empty]
      exact Nat.zero_le _
    · simp only [B,hR,ite_false]
      have := class_count R (2^(v+1)) (by positivity) (2^v*(2*k+1) + ∑ i ∈ S₀, c i)
      push_cast at this
      exact this
  have hs := spread hA hc he hv' (by omega) (2^v*(2*k+1)) R B hB
  rw [hAcard,hQcard] at hs
  have hcnt : 𝔼 S ∈ Q.powerset, flag (0 ∈ {0} ∪ S ∧
      cabs (((num ({0} ∪ S) * (2^v*(2*k+1)) : ℤ)) : G n) < R) =
      ((Q.powerset.filter fun S => cabs (((2^v*(2*k+1) + ∑ i ∈ S, c i : ℤ)) : G n) < R).card
        : ℚ) / 2^(n-1) := by
    rw [flag_avg,card_powerset,hQcard,Nat.cast_pow,Nat.cast_ofNat]
    congr 2
    refine congrArg card (filter_congr ?_)
    intro S hS
    have h0 : 0 ∉ S := fun h => notMem_erase 0 (range n) (mem_powerset.mp hS h)
    have hnum : (num ({0} ∪ S) : ℤ) = 1 + ∑ i ∈ S, (2:ℤ)^i := by
      rw [num_union (disjoint_singleton_left.mpr h0)]
      simp [num]
    have hsum : (2^v*(2*k+1) + ∑ i ∈ S, c i : ℤ) = num ({0} ∪ S) * (2^v*(2*k+1)) := by
      rw [hnum]
      simp only [c,← mul_sum]
      ring
    simp only [mem_union,mem_singleton,true_or,true_and]
    rw [hsum]
  rw [hcnt]
  have hq : ((Q.powerset.filter fun S => cabs (((2^v*(2*k+1) + ∑ i ∈ S, c i : ℤ)) : G n) < R).card
        : ℚ) * 2^(n-v-1) ≤ 2^(n-1) * B := by exact_mod_cast hs
  have hB' : (B : ℚ) ≤ 2*R/2^v := odd_class_le
  have hpow : (2:ℚ)^n = 2^(n-v-1) * 2^v * 2 := by
    rw [← pow_add,← pow_succ,show n-v-1+v+1 = n by omega]
  have hpow' : (2:ℚ)^(n-1) * 2 = 2^n := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  set cnt := ((Q.powerset.filter fun S => cabs (((2^v*(2*k+1) + ∑ i ∈ S, c i : ℤ)) : G n) < R).card
        : ℚ)
  have hp1 : (0:ℚ) < 2^(n-v-1) := by positivity
  have hp2 : (0:ℚ) < 2^v := by positivity
  have hp3 : (0:ℚ) < 2^(n-1) := by positivity
  have key : cnt * 2^(n-v-1) ≤ 2^(n-1) * (2*R/2^v) :=
    hq.trans (mul_le_mul_of_nonneg_left hB' (by positivity))
  have h1 : (2:ℚ)^(n-1) = 2^(n-v-1) * 2^v := by rw [← pow_add]; congr 1; omega
  have hr2 : (2:ℚ)^(n-1) * (2*R/2^v) = 2*R * 2^(n-v-1) := by
    rw [h1]; field_simp
  rw [hr2] at key
  have hcnt2 : cnt ≤ 2*R := le_of_mul_le_mul_right key hp1
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [hpow']
  exact mul_le_mul_of_nonneg_right hcnt2 (by positivity)

/-! Alternatives as pairs of masks. -/

/-- The integer product difference after changes `Dx`, `Dy`. -/
def diffZ (x y : Word) (Dx Dy : ℤ) : ℤ := (num x + Dx) * (num y + Dy) - num x * num y

theorem product_sub (x y mx my : Word) :
    product n (x ∆ mx,y ∆ my) - product n (x,y) =
      ((diffZ x y (dX x mx) (dX y my) : ℤ) : G n) := by
  unfold diffZ
  rw [← num_symmDiff,← num_symmDiff]
  simp [product,MiddleBit.val]

theorem card_eq_sum_flag {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℚ) = ∑ a ∈ s, flag (P a) := by
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun a _ => by by_cases h : P a <;> simp [flag,h]

/-- `M(x,y)` counts pairs of masks on the hidden sets. -/
theorem alts_card {Hx Hy : Word} (hx : Hx ⊆ range n) (hy : Hy ⊆ range n) (W : ℕ)
    {z : Pair} (hz : z ∈ space n) :
    ((alts n W Hx Hy z).card : ℚ) = ∑ mx ∈ Hx.powerset, ∑ my ∈ Hy.powerset,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W) := by
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  have hz₁' := mem_powerset.mp hz₁
  have hz₂' := mem_powerset.mp hz₂
  rw [← sum_product' (f := fun mx my =>
    flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W)),
    ← card_eq_sum_flag]
  congr 1
  have mask {a b H : Word} (h : b \ H = a \ H) : a ∆ b ⊆ H := by
    intro i hi
    by_contra hH
    have e : i ∈ a ↔ i ∈ b := by
      have := congrArg (fun s => i ∈ s) h
      simp only [mem_sdiff,hH,not_false_eq_true,and_true] at this
      exact (iff_of_eq this).symm
    rcases mem_symmDiff.mp hi with h' | h'
    · exact h'.2 (e.mp h'.1)
    · exact h'.2 (e.mpr h'.1)
  have unmask {a m H : Word} (h : m ⊆ H) : (a ∆ m) \ H = a \ H := by
    ext i
    simp only [mem_sdiff,mem_symmDiff]
    by_cases hi : i ∈ H
    · simp [hi]
    · have : i ∉ m := fun h' => hi (h h')
      simp [hi,this]
  apply card_nbij' (fun z' => (z.1 ∆ z'.1,z.2 ∆ z'.2)) (fun m => (z.1 ∆ m.1,z.2 ∆ m.2))
  · intro z' hz'
    obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hz'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (mask h₁),
      mem_powerset.mpr (mask h₂)⟩,?_⟩
    have := product_sub (n := n) z.1 z.2 (z.1 ∆ z'.1) (z.2 ∆ z'.2)
    rw [symmDiff_symmDiff_cancel_left,symmDiff_symmDiff_cancel_left] at this
    unfold Within at h₃
    rw [this] at h₃
    exact h₃
  · intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    have h₁' := mem_powerset.mp h₁
    have h₂' := mem_powerset.mp h₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ((symmDiff_subset_union).trans
      (union_subset hz₁' (h₁'.trans hx))),mem_powerset.mpr ((symmDiff_subset_union).trans
      (union_subset hz₂' (h₂'.trans hy)))⟩,unmask h₁',unmask h₂',?_⟩
    unfold Within
    have := product_sub (n := n) z.1 z.2 m.1 m.2
    simp only at this ⊢
    rw [this]
    exact hc
  · intro z' _
    simp [symmDiff_symmDiff_cancel_left]
  · intro m _
    simp [symmDiff_symmDiff_cancel_left]

theorem sum_le_inj {α β : Type} {s : Finset α} {t : Finset β} (φ : α → β)
    (hφ : ∀ a ∈ s, φ a ∈ t) (hinj : Set.InjOn φ s) {f : α → ℚ} {g : β → ℚ}
    (hfg : ∀ a ∈ s, f a ≤ g (φ a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b :=
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (φ a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image φ, g b := (sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hφ)
        (fun b hb _ => hg b hb)

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

/-- Pointwise form of the multiplicity bound with an interval cover of most
`x` positions. A change of `x` is recorded by its exceptional mask and the
integer change on the cover. -/
theorem pointwise_cover {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hx : Hx ⊆ range (n-p))
    (hxn : Hx ⊆ range n) (hy : Hy ⊆ range n) (W : ℕ) {z : Pair} (hz : z ∈ space n) :
    flag (OddPair z) * ((alts n W Hx Hy z).card : ℚ) ≤
      1 + ∑ my ∈ Hy.powerset.erase ∅,
        flag (0 ∈ z.1 ∧ cabs (((num z.1 * dX z.2 my : ℤ)) : G n) < 2*W) +
      ∑ mE ∈ (Hx \ covSet cov).powerset, ∑ c ∈ cands cov, ∑ my ∈ Hy.powerset,
        flag (ValLt (c + dX z.1 mE) (n-p) ∧
          cabs (((diffZ z.1 z.2 (c + dX z.1 mE) (dX z.2 my) : ℤ)) : G n) < 2*W) := by
  rw [alts_card hxn hy W hz,← add_sum_erase _ _ (empty_mem_powerset Hx),
    ← add_sum_erase _ _ (empty_mem_powerset Hy),mul_add,mul_add]
  have h0 (my : Word) : diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 my) = num z.1 * dX z.2 my := by
    rw [dX_empty,diffZ]; ring
  have hnn : 0 ≤ ∑ mx ∈ Hx.powerset.erase ∅, ∑ my ∈ Hy.powerset,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _
  have hA : flag (OddPair z) * flag (cabs (((diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 ∅) : ℤ))
      : G n) < 2*W) ≤ 1 :=
    (mul_le_mul (flag_le_one _) (flag_le_one _) (flag_nn _) zero_le_one).trans (by norm_num)
  have hB : flag (OddPair z) * ∑ my ∈ Hy.powerset.erase ∅,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 my) : ℤ)) : G n) < 2*W) ≤
      ∑ my ∈ Hy.powerset.erase ∅,
        flag (0 ∈ z.1 ∧ cabs (((num z.1 * dX z.2 my : ℤ)) : G n) < 2*W) := by
    rw [mul_sum]
    refine sum_le_sum fun my _ => ?_
    by_cases ho : OddPair z
    · rw [show flag (OddPair z) = 1 by simp [flag,ho],one_mul,h0]
      exact flag_mono fun h => ⟨ho.1,h⟩
    · rw [show flag (OddPair z) = 0 by simp [flag,ho],zero_mul]
      exact flag_nn _
  have hC : flag (OddPair z) * ∑ mx ∈ Hx.powerset.erase ∅, ∑ my ∈ Hy.powerset,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W) ≤
      ∑ mE ∈ (Hx \ covSet cov).powerset, ∑ c ∈ cands cov, ∑ my ∈ Hy.powerset,
        flag (ValLt (c + dX z.1 mE) (n-p) ∧
          cabs (((diffZ z.1 z.2 (c + dX z.1 mE) (dX z.2 my) : ℤ)) : G n) < 2*W) := by
    refine (mul_le_of_le_one_left hnn (flag_le_one _)).trans ?_
    rw [← sum_product' (f := fun mE c => ∑ my ∈ Hy.powerset,
        flag (ValLt (c + dX z.1 mE) (n-p) ∧
          cabs (((diffZ z.1 z.2 (c + dX z.1 mE) (dX z.2 my) : ℤ)) : G n) < 2*W))]
    have hsplit (mx : Word) : dX z.1 (mx ∩ covSet cov) + dX z.1 (mx \ covSet cov) = dX z.1 mx := by
      rw [← dX_union _ (disjoint_sdiff_inter mx (covSet cov)).symm,union_comm,sdiff_union_inter]
    refine sum_le_inj (fun mx => (mx \ covSet cov,dX z.1 (mx ∩ covSet cov))) ?_ ?_ ?_ ?_
    · intro mx hmx
      have := mem_powerset.mp (mem_of_mem_erase hmx)
      exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff this (Subset.refl _)),
        dX_mem_cands _ inter_subset_right⟩
    · intro mx _ mx' _ he
      simp only [Prod.mk.injEq] at he
      apply dX_inj (x := z.1)
      rw [← hsplit mx,← hsplit mx',he.1,he.2]
    · intro mx hmx
      obtain ⟨hne,hmx⟩ := mem_erase.mp hmx
      have hmx' := mem_powerset.mp hmx
      refine sum_le_sum fun my _ => flag_mono fun h => ?_
      simp only
      rw [hsplit]
      exact ⟨dX_valLt _ (nonempty_iff_ne_empty.mpr hne) (hmx'.trans hx),h⟩
    · intro _ _
      exact sum_nonneg fun _ _ => flag_nn _
  linarith

/-- Splitting both words at fixed masks. -/
theorem expect_two_split {m m' : Word} (hm : m ⊆ range n) (hm' : m' ⊆ range n)
    (F : Word → Word → ℚ) :
    𝔼 x ∈ words n, 𝔼 y ∈ words n, F x y =
      𝔼 a ∈ m.powerset, 𝔼 b ∈ m'.powerset, 𝔼 S₁ ∈ (range n \ m).powerset,
        𝔼 S₂ ∈ (range n \ m').powerset, F (a ∪ S₁) (b ∪ S₂) := by
  have e1 (k : Word) (hk : k ⊆ range n) (g : Word → ℚ) :
      𝔼 x ∈ words n, g x = 𝔼 a ∈ k.powerset, 𝔼 S ∈ (range n \ k).powerset, g (a ∪ S) := by
    rw [show words n = (k ∪ (range n \ k)).powerset by rw [union_sdiff_of_subset hk]]
    exact expect_powerset_union disjoint_sdiff g
  rw [e1 m hm]
  simp_rw [e1 m' hm' (F _)]
  exact expect_congr rfl fun a _ => expect_comm _ _ _

theorem inter_range_card (m : Word) {k : ℕ} (hk : k ≤ n) :
    k ≤ ((range n \ m) ∩ range k).card + m.card := by
  have hsub : range k ⊆ ((range n \ m) ∩ range k) ∪ m := by
    intro i hi
    by_cases h : i ∈ m
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr
        (lt_of_lt_of_le (mem_range.mp hi) hk),h⟩,hi⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  rwa [card_range] at this

theorem low_range_card {m : Word} {k v : ℕ} (hm : ∀ i ∈ m, v ≤ i) (hkv : k ≤ v) (hk : k ≤ n) :
    ((range n \ m) ∩ range k).card = k := by
  rw [inter_eq_right.mpr,card_range]
  intro i hi
  have := mem_range.mp hi
  exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h => by have := hm i h; omega⟩

theorem num_union_int {a S : Word} (h : Disjoint a S) :
    (num (a ∪ S) : ℤ) = num a + num S := by
  rw [num_union h]; push_cast; rfl

private theorem final_le {v miss m : ℕ} (hv : v ≤ n - p) (hm : miss ≤ m) (R : ℕ) :
    ((2*R + 2^v) * 2^miss / 2^n : ℚ) ≤ 2^m * ((2*R + 2^(n-p))/2^n) := by
  have h₁ : (2:ℚ)^v ≤ 2^(n-p) := pow_le_pow_right₀ (by norm_num) hv
  have h₂ : (2:ℚ)^miss ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  rw [mul_div_assoc',div_le_div_iff_of_pos_right (by positivity)]
  calc (2*R + 2^v) * (2:ℚ)^miss ≤ (2*R + 2^(n-p)) * 2^m :=
        mul_le_mul (by linarith) h₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- One change of `x`, with an exceptional mask `mE` and a fixed integer
change `c` on the cover. -/
theorem g_bound {mE my : Word} (hE : mE ⊆ range n) (hY : my ⊆ range n) (c : ℤ) (R : ℕ) :
    𝔼 z ∈ space n, flag (ValLt (c + dX z.1 mE) (n-p) ∧
      cabs (((diffZ z.1 z.2 (c + dX z.1 mE) (dX z.2 my) : ℤ)) : G n) < R) ≤
      2^mE.card * ((2*R + 2^(n-p))/2^n) := by
  rw [expect_product,expect_two_split hE hY]
  refine expect_le (powerset_nonempty _) fun a ha => expect_le (powerset_nonempty _) fun b hb => ?_
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  set DE : ℤ := (num (mE \ a) : ℤ) - num a
  set Dy : ℤ := (num (my \ b) : ℤ) - num b
  set Dx := c + DE
  set K := Dx * num b + Dy * num a + Dx * Dy
  have hF : ∀ S₁ ∈ (range n \ mE).powerset, ∀ S₂ ∈ (range n \ my).powerset,
      flag (ValLt (c + dX (a ∪ S₁) mE) (n-p) ∧ cabs (((diffZ (a ∪ S₁) (b ∪ S₂)
        (c + dX (a ∪ S₁) mE) (dX (b ∪ S₂) my) : ℤ)) : G n) < R) =
      flag (ValLt Dx (n-p) ∧ cabs (((K + Dx * num S₂ + Dy * num S₁ : ℤ)) : G n) < R) := by
    intro S₁ h₁ S₂ h₂
    have h₁' : Disjoint S₁ mE := disjoint_of_subset_left (mem_powerset.mp h₁) sdiff_disjoint
    have h₂' : Disjoint S₂ my := disjoint_of_subset_left (mem_powerset.mp h₂) sdiff_disjoint
    rw [dX_split ha' h₁',dX_split hb' h₂',diffZ,
      num_union_int (disjoint_of_subset_left ha' h₁'.symm),
      num_union_int (disjoint_of_subset_left hb' h₂'.symm)]
    congr 3
    simp only [Dx,K,DE,Dy]
    ring_nf
  dsimp only
  rw [expect_congr rfl fun S₁ h₁ => expect_congr rfl fun S₂ h₂ => hF S₁ h₁ S₂ h₂]
  by_cases hv : ValLt Dx (n-p)
  swap
  · simp only [hv,false_and]
    simp only [flag,ite_false,expect_const_zero]
    positivity
  simp only [hv,true_and]
  obtain ⟨vx,hvx,kx,hkx⟩ := hv
  by_cases hmy : my = ∅
  · have hDy : Dy = 0 := by
      have : b = ∅ := subset_empty.mp (hmy ▸ hb')
      simp [Dy,this,hmy,num]
    have hc := core (n := n) (G₁ := range n \ mE) (G₂ := range n \ my) (D₁ := Dx) (D₂ := Dy)
      (K := K) (v₁ := vx) (v₂ := n) (miss := 0) ⟨kx,hkx⟩ (by omega) (by omega) le_rfl
      (fun h => absurd h (lt_irrefl n)) R (by
        have := inter_range_card (n := n) my (k := n - vx) (by omega)
        rw [hmy,card_empty] at this
        rw [hmy]
        omega)
    exact hc.trans (final_le (by omega) (Nat.zero_le _) R)
  have hne : my.Nonempty := nonempty_iff_ne_empty.mpr hmy
  have hDy : Dy = dX b my := by
    simp only [Dy,dX,inter_eq_right.mpr hb']
  obtain ⟨ky,hky⟩ := dX_val b hne
  rw [← hDy] at hky
  set vy := my.min' hne
  have hvy : vy < n := mem_range.mp (hY (min'_mem my hne))
  have hmin : ∀ i ∈ my, vy ≤ i := fun i hi => min'_le my i hi
  by_cases hlt : vx < vy
  · have hc := core (n := n) (G₁ := range n \ mE) (G₂ := range n \ my) (D₁ := Dx) (D₂ := Dy)
      (K := K) (v₁ := vx) (v₂ := vy) (miss := mE.card) ⟨kx,hkx⟩ (by omega) hlt.le hvy.le
      (fun _ => ⟨ky,hky⟩) R (by
        have h₁ := inter_range_card (n := n) mE (k := n - vy) (by omega)
        have h₂ := low_range_card (n := n) hmin (k := vy - vx) (by omega) (by omega)
        omega)
    exact hc.trans (final_le (by omega) le_rfl R)
  · rw [expect_comm]
    have he : ∀ S₂ ∈ (range n \ my).powerset, ∀ S₁ ∈ (range n \ mE).powerset,
        flag (cabs (((K + Dx * num S₂ + Dy * num S₁ : ℤ)) : G n) < R) =
        flag (cabs (((K + Dy * num S₁ + Dx * num S₂ : ℤ)) : G n) < R) := by
      intro _ _ _ _
      rw [add_right_comm]
    rw [expect_congr rfl fun S₂ h₂ => expect_congr rfl fun S₁ h₁ => he S₂ h₂ S₁ h₁]
    have hc := core (n := n) (G₁ := range n \ my) (G₂ := range n \ mE) (D₁ := Dy) (D₂ := Dx)
      (K := K) (v₁ := vy) (v₂ := n) (miss := mE.card) ⟨ky,hky⟩ hvy hvy.le le_rfl
      (fun h => absurd h (lt_irrefl n)) R (by
        have h₁ := inter_range_card (n := n) mE (k := n - vy) (by omega)
        omega)
    exact hc.trans (final_le (by omega) le_rfl R)

/-- A change of `y` alone, at a mask. -/
theorem y_only {my : Word} (hne : my.Nonempty) (hY : my ⊆ range n) (R : ℕ) :
    𝔼 z ∈ space n, flag (0 ∈ z.1 ∧ cabs (((num z.1 * dX z.2 my : ℤ)) : G n) < R) ≤
      2*R/2^n := by
  rw [expect_product,expect_comm]
  exact expect_le (powerset_nonempty _) fun y _ => odd_only (dX_valLt y hne hY) R

/-! The general row: a cover of length `L` by `k` intervals containing all
but `s₀` of the hidden positions of `x`. -/

theorem sum_three_le {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (g : α → β → γ → ℚ) {X : ℚ} (hg : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, g a b c ≤ X) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, g a b c ≤ s.card * (t.card * (u.card * X)) := by
  refine (sum_le_card_nsmul _ _ _ fun a ha => (sum_le_card_nsmul _ _ _ fun b hb =>
    (sum_le_card_nsmul _ _ _ fun c hc => hg a ha b hb c hc))).trans ?_
  simp [nsmul_eq_mul]

theorem cost_cover {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hx : Hx ⊆ range (n-p))
    (hy : Hy ⊆ range n) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^Hy.card * (4*W/2^n) +
      2^(Hy.card + 2*(Hx \ covSet cov).card + coverLength cov + cov.length) *
        ((4*W + 2^(n-p))/2^n) := by
  have hxn : Hx ⊆ range n := hx.trans (range_mono (Nat.sub_le n p))
  set Ex := Hx \ covSet cov
  have hEx : Ex ⊆ range n := sdiff_subset.trans hxn
  unfold oddMean
  refine (expect_le_expect fun z hz => pointwise_cover cov hx hxn hy W hz).trans ?_
  rw [expect_add_distrib,expect_add_distrib,expect_const (nonempty_product.mpr
    ⟨powerset_nonempty _,powerset_nonempty _⟩),expect_sum_comm]
  have hA : ∑ my ∈ Hy.powerset.erase ∅, 𝔼 z ∈ space n,
      flag (0 ∈ z.1 ∧ cabs (((num z.1 * dX z.2 my : ℤ)) : G n) < 2*W) ≤
      2^Hy.card * (4*W/2^n) := by
    have hb : ∀ my ∈ Hy.powerset.erase ∅, 𝔼 z ∈ space n,
        flag (0 ∈ z.1 ∧ cabs (((num z.1 * dX z.2 my : ℤ)) : G n) < 2*W) ≤ 4*W/2^n := by
      intro my hmy
      obtain ⟨hne,hmy⟩ := mem_erase.mp hmy
      have := y_only (n := n) (nonempty_iff_ne_empty.mpr hne)
        ((mem_powerset.mp hmy).trans hy) (2*W)
      rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℚ)*(2*W) = 4*W by ring] at this
      exact this
    refine (sum_le_card_nsmul _ _ _ hb).trans ?_
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := (card_erase_le (s := Hy.powerset) (a := ∅)).trans (le_of_eq (card_powerset Hy))
      exact_mod_cast this
  have hB : 𝔼 z ∈ space n, ∑ mE ∈ Ex.powerset, ∑ c ∈ cands cov, ∑ my ∈ Hy.powerset,
        flag (ValLt (c + dX z.1 mE) (n-p) ∧
          cabs (((diffZ z.1 z.2 (c + dX z.1 mE) (dX z.2 my) : ℤ)) : G n) < 2*W) ≤
      2^(Hy.card + 2*Ex.card + coverLength cov + cov.length) * ((4*W + 2^(n-p))/2^n) := by
    rw [expect_sum_comm]
    simp_rw [expect_sum_comm]
    refine (sum_three_le _ _ _ _ (X := 2^Ex.card * ((4*W + 2^(n-p))/2^n))
      fun mE hmE c _ my hmy => ?_).trans ?_
    · have := g_bound (n := n) (p := p) ((mem_powerset.mp hmE).trans hEx)
        ((mem_powerset.mp hmy).trans hy) c (2*W)
      rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℚ)*(2*W) = 4*W by ring] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_right₀ (by norm_num) (card_le_card (mem_powerset.mp hmE))
    · rw [card_powerset,card_powerset]
      have hc : ((cands cov).card : ℚ) ≤ 2^(coverLength cov + cov.length) := by
        exact_mod_cast cands_card cov
      have hX : (0:ℚ) ≤ (4*W + 2^(n-p))/2^n := by positivity
      push_cast
      calc (2:ℚ)^Ex.card * (((cands cov).card : ℚ) * (2^Hy.card *
            (2^Ex.card * ((4*W + 2^(n-p))/2^n))))
          ≤ 2^Ex.card * (2^(coverLength cov + cov.length) * (2^Hy.card *
            (2^Ex.card * ((4*W + 2^(n-p))/2^n)))) := by
            gcongr
        _ = _ := by
            rw [show Hy.card + 2*Ex.card + coverLength cov + cov.length =
              Ex.card + ((coverLength cov + cov.length) + (Hy.card + Ex.card)) by ring,
              pow_add,pow_add,pow_add]
            ring
  linarith

/-! The third row: an interval cover of the hidden positions of `y`. -/

/-- One change of `x` at a mask, with a fixed integer change `d` of `y`. -/
theorem g3_bound {mx : Word} (hne : mx.Nonempty) (hmx : mx ⊆ range (n-p)) (d : ℤ) (R : ℕ) :
    𝔼 z ∈ space n, flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) d : ℤ)) : G n) < R) ≤
      (2*R + 2^(n-p))/2^n := by
  have hmn : mx ⊆ range n := hmx.trans (range_mono (Nat.sub_le n p))
  rw [expect_product,expect_two_split hmn (empty_subset (range n))]
  refine expect_le (powerset_nonempty _) fun a ha => expect_le (powerset_nonempty _) fun b hb => ?_
  have ha' := mem_powerset.mp ha
  have hb0 : b = ∅ := subset_empty.mp (mem_powerset.mp hb)
  subst hb0
  set Dx : ℤ := (num (mx \ a) : ℤ) - num a
  set K := d * num a + Dx * d
  have hF : ∀ S₁ ∈ (range n \ mx).powerset, ∀ S₂ ∈ (range n \ ∅).powerset,
      flag (cabs (((diffZ (a ∪ S₁) (∅ ∪ S₂) (dX (a ∪ S₁) mx) d : ℤ)) : G n) < R) =
      flag (cabs (((K + Dx * num S₂ + d * num S₁ : ℤ)) : G n) < R) := by
    intro S₁ h₁ S₂ _
    have h₁' : Disjoint S₁ mx := disjoint_of_subset_left (mem_powerset.mp h₁) sdiff_disjoint
    rw [dX_split ha' h₁',diffZ,num_union_int (disjoint_of_subset_left ha' h₁'.symm),empty_union]
    congr 3
    simp only [Dx,K]
    ring_nf
  dsimp only
  rw [expect_congr rfl fun S₁ h₁ => expect_congr rfl fun S₂ h₂ => hF S₁ h₁ S₂ h₂]
  have hDx : Dx = dX a mx := by simp only [Dx,dX,inter_eq_right.mpr ha']
  obtain ⟨kx,hkx⟩ := dX_val a hne
  rw [← hDx] at hkx
  set vx := mx.min' hne
  have hvx : vx < n - p := mem_range.mp (hmx (min'_mem mx hne))
  have hmin : ∀ i ∈ mx, vx ≤ i := fun i hi => min'_le mx i hi
  have hfin (v : ℕ) (hv : v ≤ n - p) : ((2*R + 2^v) * 2^0 / 2^n : ℚ) ≤ (2*R + 2^(n-p))/2^n :=
    (final_le (n := n) (p := p) (m := 0) hv le_rfl R).trans_eq (by rw [pow_zero,one_mul])
  by_cases hlow : ∃ vy < vx, ∃ k, d = 2^vy*(2*k+1)
  · obtain ⟨vy,hvy,ky,hky⟩ := hlow
    rw [expect_comm]
    have he : ∀ S₂ ∈ (range n \ ∅).powerset, ∀ S₁ ∈ (range n \ mx).powerset,
        flag (cabs (((K + Dx * num S₂ + d * num S₁ : ℤ)) : G n) < R) =
        flag (cabs (((K + d * num S₁ + Dx * num S₂ : ℤ)) : G n) < R) := by
      intro _ _ _ _
      rw [add_right_comm]
    rw [expect_congr rfl fun S₂ h₂ => expect_congr rfl fun S₁ h₁ => he S₂ h₂ S₁ h₁]
    have hc := core (n := n) (G₁ := range n \ ∅) (G₂ := range n \ mx) (D₁ := d) (D₂ := Dx)
      (K := K) (v₁ := vy) (v₂ := vx) (miss := 0) ⟨ky,hky⟩ (by omega) hvy.le (by omega)
      (fun _ => ⟨kx,hkx⟩) R (by
        have h₁ := inter_range_card (n := n) (∅ : Word) (k := n - vx) (by omega)
        have h₂ := low_range_card (n := n) hmin (k := vx - vy) (by omega) (by omega)
        rw [card_empty] at h₁
        omega)
    exact hc.trans (hfin vy (by omega))
  · have hc := core (n := n) (G₁ := range n \ mx) (G₂ := range n \ ∅) (D₁ := Dx) (D₂ := d)
      (K := K) (v₁ := vx) (v₂ := n) (miss := 0) ⟨kx,hkx⟩ (by omega) (by omega) le_rfl
      (fun h => absurd h (lt_irrefl n)) R (by
        have h₁ := inter_range_card (n := n) (∅ : Word) (k := n - vx) (by omega)
        rw [card_empty] at h₁
        omega)
    exact hc.trans (hfin vx hvx.le)

/-- A change of `y` alone, by a fixed integer. -/
theorem yd_only (d : ℤ) (R : ℕ) :
    𝔼 z ∈ space n, flag (0 ∈ z.1 ∧ ValLt d n ∧ cabs (((num z.1 * d : ℤ)) : G n) < R) ≤
      2*R/2^n := by
  by_cases hd : ValLt d n
  · simp only [hd,true_and]
    rw [expect_product,expect_comm]
    exact expect_le (powerset_nonempty _) fun y _ => odd_only hd R
  · simp only [hd,false_and,and_false]
    simp only [flag,ite_false,expect_const_zero]
    positivity

theorem pointwise_ycover {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hxn : Hx ⊆ range n)
    (hy : Hy ⊆ range n) (hcov : Hy ⊆ covSet cov) (W : ℕ) {z : Pair} (hz : z ∈ space n) :
    flag (OddPair z) * ((alts n W Hx Hy z).card : ℚ) ≤
      1 + ∑ d ∈ cands cov, flag (0 ∈ z.1 ∧ ValLt d n ∧ cabs (((num z.1 * d : ℤ)) : G n) < 2*W) +
      ∑ mx ∈ Hx.powerset.erase ∅, ∑ d ∈ cands cov,
        flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) d : ℤ)) : G n) < 2*W) := by
  rw [alts_card hxn hy W hz,← add_sum_erase _ _ (empty_mem_powerset Hx),
    ← add_sum_erase _ _ (empty_mem_powerset Hy),mul_add,mul_add]
  have h0 (my : Word) : diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 my) = num z.1 * dX z.2 my := by
    rw [dX_empty,diffZ]; ring
  have hnn : 0 ≤ ∑ mx ∈ Hx.powerset.erase ∅, ∑ my ∈ Hy.powerset,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _
  have hA : flag (OddPair z) * flag (cabs (((diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 ∅) : ℤ))
      : G n) < 2*W) ≤ 1 :=
    (mul_le_mul (flag_le_one _) (flag_le_one _) (flag_nn _) zero_le_one).trans (by norm_num)
  have hinj : Set.InjOn (dX z.2) (Hy.powerset : Set Word) :=
    fun _ _ _ _ h => dX_inj h
  have hmem : ∀ my ∈ Hy.powerset, dX z.2 my ∈ cands cov :=
    fun my hmy => dX_mem_cands _ ((mem_powerset.mp hmy).trans hcov)
  have hB : flag (OddPair z) * ∑ my ∈ Hy.powerset.erase ∅,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 ∅) (dX z.2 my) : ℤ)) : G n) < 2*W) ≤
      ∑ d ∈ cands cov, flag (0 ∈ z.1 ∧ ValLt d n ∧ cabs (((num z.1 * d : ℤ)) : G n) < 2*W) := by
    rw [mul_sum]
    refine sum_le_inj (dX z.2) (fun my h => hmem my (mem_of_mem_erase h))
      (hinj.mono (coe_subset.mpr (erase_subset _ _))) (fun my hmy => ?_)
      (fun _ _ => flag_nn _)
    obtain ⟨hne,hmy⟩ := mem_erase.mp hmy
    by_cases ho : OddPair z
    · rw [show flag (OddPair z) = 1 by simp [flag,ho],one_mul,h0]
      exact flag_mono fun h => ⟨ho.1,dX_valLt _ (nonempty_iff_ne_empty.mpr hne)
        ((mem_powerset.mp hmy).trans hy),h⟩
    · rw [show flag (OddPair z) = 0 by simp [flag,ho],zero_mul]
      exact flag_nn _
  have hC : flag (OddPair z) * ∑ mx ∈ Hx.powerset.erase ∅, ∑ my ∈ Hy.powerset,
      flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) (dX z.2 my) : ℤ)) : G n) < 2*W) ≤
      ∑ mx ∈ Hx.powerset.erase ∅, ∑ d ∈ cands cov,
        flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) d : ℤ)) : G n) < 2*W) := by
    refine (mul_le_of_le_one_left hnn (flag_le_one _)).trans (sum_le_sum fun mx _ => ?_)
    exact sum_le_inj (dX z.2) hmem hinj (fun _ _ => le_rfl) (fun _ _ => flag_nn _)
  linarith

theorem cost_ycover {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hx : Hx ⊆ range (n-p))
    (hy : Hy ⊆ range n) (hcov : Hy ⊆ covSet cov) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^(coverLength cov + cov.length) * (4*W/2^n) +
      2^(Hx.card + coverLength cov + cov.length) * ((4*W + 2^(n-p))/2^n) := by
  have hxn : Hx ⊆ range n := hx.trans (range_mono (Nat.sub_le n p))
  unfold oddMean
  refine (expect_le_expect fun z hz => pointwise_ycover cov hxn hy hcov W hz).trans ?_
  rw [expect_add_distrib,expect_add_distrib,expect_const (nonempty_product.mpr
    ⟨powerset_nonempty _,powerset_nonempty _⟩),expect_sum_comm]
  have hc : ((cands cov).card : ℚ) ≤ 2^(coverLength cov + cov.length) := by
    exact_mod_cast cands_card cov
  have hA : ∑ d ∈ cands cov, 𝔼 z ∈ space n,
      flag (0 ∈ z.1 ∧ ValLt d n ∧ cabs (((num z.1 * d : ℤ)) : G n) < 2*W) ≤
      2^(coverLength cov + cov.length) * (4*W/2^n) := by
    have hb : ∀ d ∈ cands cov, 𝔼 z ∈ space n,
        flag (0 ∈ z.1 ∧ ValLt d n ∧ cabs (((num z.1 * d : ℤ)) : G n) < 2*W) ≤ 4*W/2^n := by
      intro d _
      have := yd_only (n := n) d (2*W)
      rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℚ)*(2*W) = 4*W by ring] at this
      exact this
    refine (sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hB : 𝔼 z ∈ space n, ∑ mx ∈ Hx.powerset.erase ∅, ∑ d ∈ cands cov,
        flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) d : ℤ)) : G n) < 2*W) ≤
      2^(Hx.card + coverLength cov + cov.length) * ((4*W + 2^(n-p))/2^n) := by
    rw [expect_sum_comm]
    simp_rw [expect_sum_comm]
    have hb : ∀ mx ∈ Hx.powerset.erase ∅, ∀ d ∈ cands cov, 𝔼 z ∈ space n,
        flag (cabs (((diffZ z.1 z.2 (dX z.1 mx) d : ℤ)) : G n) < 2*W) ≤
          (4*W + 2^(n-p))/2^n := by
      intro mx hmx d _
      obtain ⟨hne,hmx⟩ := mem_erase.mp hmx
      have := g3_bound (n := n) (p := p) (nonempty_iff_ne_empty.mpr hne)
        ((mem_powerset.mp hmx).trans hx) d (2*W)
      rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℚ)*(2*W) = 4*W by ring] at this
      exact this
    refine (sum_le_card_nsmul _ _ _ fun mx hmx => sum_le_card_nsmul _ _ _ (hb mx hmx)).trans ?_
    have he : ((Hx.powerset.erase ∅).card : ℚ) ≤ 2^Hx.card := by
      have := (card_erase_le (s := Hx.powerset) (a := ∅)).trans (le_of_eq (card_powerset Hx))
      exact_mod_cast this
    simp only [nsmul_eq_mul]
    rw [← mul_assoc,add_assoc,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul he hc (by positivity) (by positivity))
      (by positivity)
  linarith

/-! The four rows of the table in the paper. Here `s = |Hx|`, `h = |Hy|`,
a cover is a list of intervals `[d,d+l)`, `L` is its total length and the
number of intervals `k` enters the constant. -/

/-- Cost `h + 2s`. -/
theorem cost_row_one {Hx Hy : Word} (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^Hy.card * (4*W/2^n) +
      2^(Hy.card + 2*Hx.card) * ((4*W + 2^(n-p))/2^n) := by
  have := cost_cover [] hx hy W
  simpa [covSet,coverLength] using this

/-- Cost `h + L_x` for a cover of the `x` positions. -/
theorem cost_row_two {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hcov : Hx ⊆ covSet cov)
    (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^Hy.card * (4*W/2^n) +
      2^(Hy.card + coverLength cov + cov.length) * ((4*W + 2^(n-p))/2^n) := by
  have := cost_cover cov hx hy W
  rwa [sdiff_eq_empty_iff_subset.mpr hcov,card_empty,mul_zero,add_zero] at this

/-- Cost `s + L_y` for a cover of the `y` positions. -/
theorem cost_row_three {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hcov : Hy ⊆ covSet cov)
    (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^(coverLength cov + cov.length) * (4*W/2^n) +
      2^(Hx.card + coverLength cov + cov.length) * ((4*W + 2^(n-p))/2^n) :=
  cost_ycover cov hx hy hcov W

/-- Cost `h + L + 2s₀` when the cover misses at most `s₀` of the `x` positions. -/
theorem cost_row_four {Hx Hy : Word} (cov : List (ℕ × ℕ)) {s₀ : ℕ}
    (hs₀ : (Hx \ covSet cov).card ≤ s₀) (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) (W : ℕ) :
    oddMean n W Hx Hy ≤ 1 + 2^Hy.card * (4*W/2^n) +
      2^(Hy.card + coverLength cov + 2*s₀ + cov.length) * ((4*W + 2^(n-p))/2^n) := by
  refine (cost_cover cov hx hy W).trans ?_
  have : (2:ℚ)^(Hy.card + 2*(Hx \ covSet cov).card + coverLength cov + cov.length) ≤
      2^(Hy.card + coverLength cov + 2*s₀ + cov.length) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : (0:ℚ) ≤ (4*W + 2^(n-p))/2^n := by positivity
  nlinarith

/-! The table with `W = 2^(n-p+2C)`: every row gives `1 + 2^(2C+4+k) 2^λ / 2^p`,
where `k` is the number of intervals of the cover (zero for the first row). -/

theorem paper_scale {C a b lam k : ℕ} (hp : p ≤ n) (ha : a ≤ lam + k) (hb : b ≤ lam + k) :
    (1 + 2^a * (4*(targetW n p C : ℚ)/2^n) +
      2^b * ((4*(targetW n p C : ℚ) + 2^(n-p))/2^n) : ℚ) ≤
      1 + 2^(2*C+4+k) * 2^lam / 2^p := by
  have hn : (2:ℚ)^n = 2^(n-p) * 2^p := by rw [← pow_add,Nat.sub_add_cancel hp]
  have hW : ((targetW n p C : ℕ) : ℚ) = 2^(n-p) * 2^(2*C) := by
    rw [targetW,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hX : (0:ℚ) < 2^(n-p) := by positivity
  have hP : (0:ℚ) < 2^p := by positivity
  have e1 : 4*(targetW n p C : ℚ)/2^n = 4*2^(2*C)/2^p := by
    rw [hW,hn]; field_simp
  have e2 : (4*(targetW n p C : ℚ) + 2^(n-p))/2^n = (4*2^(2*C)+1)/2^p := by
    rw [hW,hn]; field_simp
  rw [e1,e2]
  have h1 : (2:ℚ)^a ≤ 2^lam * 2^k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) ha
  have h2 : (2:ℚ)^b ≤ 2^lam * 2^k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hb
  have hC : (1:ℚ) ≤ 2^(2*C) := one_le_pow₀ (by norm_num)
  have h4 : (2:ℚ)^(2*C+4+k) = 16 * 2^(2*C) * 2^k := by
    rw [pow_add,pow_add]; ring
  rw [h4,add_assoc,add_le_add_iff_left,mul_div_assoc',mul_div_assoc',← add_div,
    div_le_div_iff_of_pos_right hP]
  have hA : (0:ℚ) ≤ 4*2^(2*C) := by positivity
  have hB : (0:ℚ) ≤ 4*2^(2*C) + 1 := by positivity
  have hL : (0:ℚ) < 2^lam * 2^k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hA,mul_le_mul_of_nonneg_right h2 hB]

/-- Lemma Cost, cost `h + 2s`. -/
theorem cost_one {C : ℕ} {Hx Hy : Word} (hp : p ≤ n) (hx : Hx ⊆ range (n-p))
    (hy : Hy ⊆ range n) :
    oddMean n (targetW n p C) Hx Hy ≤
      1 + 2^(2*C+4) * 2^(Hy.card + 2*Hx.card) / 2^p :=
  (cost_row_one hx hy _).trans (paper_scale (k := 0) hp (by omega) (by omega))

/-- Lemma Cost, cost `h + L_x`, for a cover of the `x` positions by `k` intervals. -/
theorem cost_two {C : ℕ} {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hcov : Hx ⊆ covSet cov)
    (hp : p ≤ n) (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) :
    oddMean n (targetW n p C) Hx Hy ≤
      1 + 2^(2*C+4+cov.length) * 2^(Hy.card + coverLength cov) / 2^p :=
  (cost_row_two cov hcov hx hy _).trans (paper_scale hp (by omega) (by omega))

/-- Lemma Cost, cost `s + L_y`, for a cover of the `y` positions by `k` intervals. -/
theorem cost_three {C : ℕ} {Hx Hy : Word} (cov : List (ℕ × ℕ)) (hcov : Hy ⊆ covSet cov)
    (hp : p ≤ n) (hx : Hx ⊆ range (n-p)) (hy : Hy ⊆ range n) :
    oddMean n (targetW n p C) Hx Hy ≤
      1 + 2^(2*C+4+cov.length) * 2^(Hx.card + coverLength cov) / 2^p :=
  (cost_row_three cov hcov hx hy _).trans (paper_scale hp (by omega) (by omega))

/-- Lemma Cost, cost `h + L + 2s₀`, for a cover by `k` intervals missing at most `s₀`
of the `x` positions. -/
theorem cost_four {C s₀ : ℕ} {Hx Hy : Word} (cov : List (ℕ × ℕ))
    (hs₀ : (Hx \ covSet cov).card ≤ s₀) (hp : p ≤ n) (hx : Hx ⊆ range (n-p))
    (hy : Hy ⊆ range n) :
    oddMean n (targetW n p C) Hx Hy ≤
      1 + 2^(2*C+4+cov.length) * 2^(Hy.card + coverLength cov + 2*s₀) / 2^p :=
  (cost_row_four cov hs₀ hx hy _).trans (paper_scale hp (by omega) (by omega))

end SixFifths
