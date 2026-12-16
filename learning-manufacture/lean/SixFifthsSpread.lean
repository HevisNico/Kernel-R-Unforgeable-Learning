module

public import SixFifthsDefs
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Cast.Order.Field

/-! Distinct valuations. A signed sum of terms with distinct valuations has
the least one as valuation, so subset sums are distinct modulo `2^n`. The
values within distance `R` of zero then occupy one residue class. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical symmDiff

variable {n v : ℕ}

/-- The least exponent of a signed sum with distinct exponents is its valuation. -/
theorem lead_odd {α : Type} (s : Finset α) (σ : α → ℤ) (hσ : ∀ i ∈ s, σ i = 1 ∨ σ i = -1)
    (c : α → ℤ) (e : α → ℕ) (hc : ∀ i ∈ s, ∃ k, c i = 2^(e i) * (2*k+1))
    (he : Set.InjOn e s) {i₀ : α} (h₀ : i₀ ∈ s) (hmin : ∀ i ∈ s, e i₀ ≤ e i) :
    ∃ k, ∑ i ∈ s, σ i * c i = 2^(e i₀) * (2*k+1) := by
  have hrest : (2:ℤ)^(e i₀ + 1) ∣ ∑ i ∈ s.erase i₀, σ i * c i := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hlt : e i₀ < e i := lt_of_le_of_ne (hmin i hi) (fun h => hne (he hi h₀ h.symm))
    obtain ⟨k,hk⟩ := hc i hi
    rw [hk]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 hlt) _) _
  obtain ⟨M,hM⟩ := hrest
  obtain ⟨k,hk⟩ := hc i₀ h₀
  rw [← add_sum_erase _ _ h₀,hM,hk]
  rcases hσ i₀ h₀ with h | h
  · exact ⟨k+M,by rw [h,pow_succ]; ring⟩
  · exact ⟨-k-1+M,by rw [h,pow_succ]; ring⟩

theorem odd_not_dvd {e : ℕ} (he : e < n) (k : ℤ) : ¬ ((2:ℤ)^n ∣ 2^e*(2*k+1)) := by
  intro h
  have h2 : (2:ℤ)^e * 2 ∣ 2^e*(2*k+1) := by
    rw [← pow_succ]
    exact (pow_dvd_pow 2 he).trans h
  have := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^e ≠ 0)).mp h2
  omega

/-- An integer of valuation below `n`. -/
def ValLt (D : ℤ) (t : ℕ) : Prop := ∃ v < t, ∃ k, D = 2^v*(2*k+1)

theorem cast_ne_zero_of_val {D : ℤ} (h : ValLt D n) : (D : G n) ≠ 0 := by
  obtain ⟨v,hv,k,rfl⟩ := h
  intro h0
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  push_cast at this
  exact odd_not_dvd hv k this

/-- Subset sums with distinct valuations below `n` are distinct modulo `2^n`. -/
theorem sums_inj {α : Type} [DecidableEq α] {A : Finset α} {c : α → ℤ} {e : α → ℕ}
    (hc : ∀ i ∈ A, ∃ k, c i = 2^(e i)*(2*k+1)) (he : Set.InjOn e A)
    (hn : ∀ i ∈ A, e i < n) {T T' : Finset α} (hT : T ⊆ A) (hT' : T' ⊆ A)
    (h : ((∑ i ∈ T, c i : ℤ) : G n) = ((∑ i ∈ T', c i : ℤ) : G n)) : T = T' := by
  by_contra hne
  have hs : (T ∆ T').Nonempty := symmDiff_nonempty.mpr hne
  have sub : T ∆ T' ⊆ A := fun i hi => by
    rcases mem_symmDiff.mp hi with h | h
    · exact hT h.1
    · exact hT' h.1
  let σ := fun i => if i ∈ T then (1:ℤ) else -1
  have key : ∑ i ∈ T, c i - ∑ i ∈ T', c i = ∑ i ∈ T ∆ T', σ i * c i := by
    rw [← sum_sdiff_sub_sum_sdiff,Finset.symmDiff_def,sum_union disjoint_sdiff_sdiff]
    have h₁ : ∑ i ∈ T \ T', σ i * c i = ∑ i ∈ T \ T', c i :=
      sum_congr rfl fun i hi => by simp [σ,(mem_sdiff.mp hi).1]
    have h₂ : ∑ i ∈ T' \ T, σ i * c i = -∑ i ∈ T' \ T, c i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => by simp [σ,(mem_sdiff.mp hi).2]
    rw [h₁,h₂]
    ring
  obtain ⟨i₀,hi₀,hmin⟩ := exists_min_image (T ∆ T') e hs
  obtain ⟨k,hk⟩ := lead_odd (T ∆ T') σ (fun i _ => by by_cases h : i ∈ T <;> simp [σ,h])
    c e (fun i hi => hc i (sub hi)) (he.mono (coe_subset.mpr sub)) hi₀ hmin
  have hd : ((2^n : ℕ) : ℤ) ∣ ∑ i ∈ T, c i - ∑ i ∈ T', c i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  rw [key,hk] at hd
  push_cast at hd
  exact odd_not_dvd (hn i₀ (sub hi₀)) k hd

/-- Integers of absolute value below `R` in one residue class. -/
theorem class_count (R m : ℕ) (hm : 0 < m) (r : ℤ) :
    ((Ioo (-(R:ℤ)) R).filter fun d => d ≡ r [ZMOD m]).card ≤ 2*R/m + 1 := by
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  let f := fun d : ℤ => ((d + R) / m).toNat
  have hc : ((range (2*R/m + 1)).card) = 2*R/m + 1 := card_range _
  rw [← hc]
  apply card_le_card_of_injOn f
  · intro d hd
    obtain ⟨hd,-⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hd
    simp only [coe_range,Set.mem_Iio,f]
    have hq : (d + R) / m ≤ ((2*R : ℕ) : ℤ) / (m : ℤ) :=
      Int.ediv_le_ediv hmz (by push_cast; omega)
    have hn : 0 ≤ (d + R) / m := Int.ediv_nonneg (by omega) hmz.le
    rw [← Int.natCast_div] at hq
    omega
  intro d hd d' hd' he
  obtain ⟨hd,hdr⟩ := mem_filter.mp hd
  obtain ⟨hd',hdr'⟩ := mem_filter.mp hd'
  obtain ⟨h₁,-⟩ := mem_Ioo.mp hd
  obtain ⟨h₁',-⟩ := mem_Ioo.mp hd'
  have hn : 0 ≤ (d + R) / m := Int.ediv_nonneg (by omega) hmz.le
  have hn' : 0 ≤ (d' + R) / m := Int.ediv_nonneg (by omega) hmz.le
  have hq : (d + R) / m = (d' + R) / m := by
    simp only [f] at he
    omega
  have hmod : (d + R) % m = (d' + R) % m := by
    have := (hdr.trans hdr'.symm).add_right (R:ℤ)
    exact this
  have e₁ := Int.mul_ediv_add_emod (d + R) m
  have e₂ := Int.mul_ediv_add_emod (d' + R) m
  rw [hq,hmod] at e₁
  linarith

/-- The values of a cyclic quantity within distance `R` of zero, counted
through their least absolute representatives. -/
theorem cabs_rep {g : G n} {R : ℕ} (h : cabs g < R) :
    g.valMinAbs ∈ Ioo (-(R:ℤ)) R := by
  rw [cabs_eq] at h
  rw [mem_Ioo,← abs_lt,Int.abs_eq_natAbs]
  exact_mod_cast h

/-- Splitting a powerset over a disjoint union. -/
theorem sum_powerset_union {α β : Type} [DecidableEq α] [AddCommMonoid β] {P Q : Finset α}
    (h : Disjoint P Q) (f : Finset α → β) :
    ∑ S ∈ (P ∪ Q).powerset, f S = ∑ a ∈ P.powerset, ∑ b ∈ Q.powerset, f (a ∪ b) := by
  rw [← sum_product']
  refine sum_bij' (fun S _ => (S ∩ P,S ∩ Q)) (fun ab _ => ab.1 ∪ ab.2) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
  · intro S hS
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hS)]
  · intro ab hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    apply Prod.ext
    · ext i
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h₁ | h₁,h₂⟩
        · exact h₁
        · exact absurd h₂ (disjoint_right.mp h (hb' h₁))
      · intro h₁
        exact ⟨Or.inl h₁,ha' h₁⟩
    · ext i
      simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h₁ | h₁,h₂⟩
        · exact absurd h₂ (disjoint_left.mp h (ha' h₁))
        · exact h₁
      · intro h₁
        exact ⟨Or.inr h₁,hb' h₁⟩
  · intro S hS
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hS)]

theorem expect_powerset_union {α : Type} [DecidableEq α] {P Q : Finset α} (h : Disjoint P Q)
    (f : Finset α → ℚ) :
    𝔼 S ∈ (P ∪ Q).powerset, f S = 𝔼 a ∈ P.powerset, 𝔼 b ∈ Q.powerset, f (a ∪ b) := by
  simp only [expect_eq_sum_div_card,card_powerset]
  rw [sum_powerset_union h,card_union_of_disjoint h,pow_add]
  simp only [div_eq_mul_inv,← sum_mul]
  push_cast
  ring

theorem card_filter_powerset_union {α : Type} [DecidableEq α] {P Q : Finset α} (h : Disjoint P Q)
    (f : Finset α → Prop) [DecidablePred f] :
    ((P ∪ Q).powerset.filter f).card =
      ∑ a ∈ P.powerset, (Q.powerset.filter fun b => f (a ∪ b)).card := by
  rw [card_filter,sum_powerset_union h]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

/-- Counting lemma for distinct valuations: at most `B` subsets of `A`
on top of each fixed choice outside `A`. -/
theorem spread {α : Type} [DecidableEq α] {F A : Finset α} (hA : A ⊆ F) {c : α → ℤ} {e : α → ℕ}
    (hc : ∀ i ∈ A, ∃ k, c i = 2^(e i)*(2*k+1)) (he : Set.InjOn e A)
    (hv : ∀ i ∈ A, v ≤ e i ∧ e i < n) (hvn : v ≤ n) (K : ℤ) (R B : ℕ)
    (hB : ∀ S₀ ⊆ F \ A, ((Ioo (-(R:ℤ)) R).filter
      fun d => d ≡ K + ∑ i ∈ S₀, c i [ZMOD 2^v]).card ≤ B) :
    (F.powerset.filter fun S => cabs (((K + ∑ i ∈ S, c i : ℤ)) : G n) < R).card * 2^A.card ≤
      2^F.card * B := by
  have hd : Disjoint (F \ A) A := sdiff_disjoint
  have hF : F = (F \ A) ∪ A := (sdiff_union_of_subset hA).symm
  have hinner : ∀ S₀ ∈ (F \ A).powerset, (A.powerset.filter fun T =>
      cabs (((K + ∑ i ∈ S₀ ∪ T, c i : ℤ)) : G n) < R).card ≤ B := by
    intro S₀ hS₀
    have hS₀' := mem_powerset.mp hS₀
    refine le_trans ?_ (hB S₀ hS₀')
    let K' := K + ∑ i ∈ S₀, c i
    have hsum (T : Finset α) (hT : T ⊆ A) : K + ∑ i ∈ S₀ ∪ T, c i = K' + ∑ i ∈ T, c i := by
      rw [sum_union (disjoint_of_subset_left hS₀' hd |>.mono_right hT)]
      ring
    apply card_le_card_of_injOn (fun T => (((K' + ∑ i ∈ T, c i : ℤ)) : G n).valMinAbs)
    · intro T hT
      obtain ⟨hT,hcl⟩ := mem_filter.mp hT
      have hT' := mem_powerset.mp hT
      rw [hsum T hT'] at hcl
      refine mem_filter.mpr ⟨cabs_rep hcl,?_⟩
      apply Int.modEq_iff_dvd.mpr
      show (2:ℤ)^v ∣ K' - (((K' + ∑ i ∈ T, c i : ℤ)) : G n).valMinAbs
      generalize hg : (((K' + ∑ i ∈ T, c i : ℤ)) : G n) = g
      have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.valMinAbs (K' + ∑ i ∈ T, c i)
        (2^n)).mp (by rw [ZMod.coe_valMinAbs,hg])
      have h₁' : (2:ℤ)^n ∣ K' + ∑ i ∈ T, c i - g.valMinAbs := by exact_mod_cast h₁
      have h₂ : (2:ℤ)^v ∣ ∑ i ∈ T, c i := by
        apply dvd_sum
        intro i hi
        obtain ⟨k,hk⟩ := hc i (hT' hi)
        rw [hk]
        exact Dvd.dvd.mul_right (pow_dvd_pow 2 (hv i (hT' hi)).1) _
      have := dvd_sub ((pow_dvd_pow (2:ℤ) hvn).trans h₁') h₂
      rwa [show K' + ∑ i ∈ T, c i - g.valMinAbs - ∑ i ∈ T, c i = K' - g.valMinAbs by ring]
        at this
    · intro T hT T' hT' heq
      have hT₁ := mem_powerset.mp (mem_filter.mp hT).1
      have hT₂ := mem_powerset.mp (mem_filter.mp hT').1
      have hg := congrArg (fun d : ℤ => (d : G n)) heq
      simp only [ZMod.coe_valMinAbs,Int.cast_add] at hg
      exact sums_inj hc he (fun i hi => (hv i hi).2) hT₁ hT₂ (add_left_cancel hg)
  have hcount := card_filter_powerset_union hd
    (fun S => cabs (((K + ∑ i ∈ S, c i : ℤ)) : G n) < R)
  rw [← hF] at hcount
  rw [hcount]
  calc (∑ a ∈ (F \ A).powerset, _) * 2^A.card
      ≤ ((F \ A).powerset.card * B) * 2^A.card :=
        Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ hinner)
    _ = 2^F.card * B := by
        rw [card_powerset,mul_comm _ B,mul_assoc,← pow_add,card_sdiff_add_card_eq_card hA]
        ring

end SixFifths
