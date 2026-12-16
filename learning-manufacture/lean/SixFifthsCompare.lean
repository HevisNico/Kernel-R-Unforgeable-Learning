module

public import SixFifthsLift

/-! The deterministic part of Lemma "Comparison". Every probe section and
every pattern of free digits is a completion of the unread digits. For
two references with equal suffix and residual the product difference is
an affine function of the completion, and the outputs agree on every
completion. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ} {u v X Y : Word}

/-- The pair read from `z` outside the unread sets and from `b` on them. -/
def comp (u v : Word) (z b : Pair) : Pair := (fill z.1 u b.1, fill z.2 v b.2)

/-- The product at a completion. -/
def F (n : ℕ) (u v : Word) (z b : Pair) : G n := product n (comp u v z b)

theorem val_union_disj {a b : Word} (h : Disjoint a b) : val n (a ∪ b) = val n a + val n b := by
  simp only [MiddleBit.val,num_union h,Nat.cast_add]

theorem val_fill (x u b : Word) : val n (fill x u b) = val n (x \ u) + val n (b ∩ u) :=
  val_union_disj (disjoint_of_subset_right inter_subset_right sdiff_disjoint)

theorem F_eq (z b : Pair) : F n u v z b =
    (val n (z.1 \ u) + val n (b.1 ∩ u)) * (val n (z.2 \ v) + val n (b.2 ∩ v)) := by
  simp only [F,product,comp,val_fill]

/-- Equal residuals give equal outputs on every completion. -/
theorem F_agree {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair) :
    high (F n u v z b) ↔ high (F n u v z' b) := by
  have := congrFun hrow b
  simp only [row] at this
  exact iff_of_eq this

/-- The constant part of the difference. -/
def kap (n : ℕ) (u v : Word) (z z' : Pair) : G n :=
  val n (z'.1 \ u) * val n (z'.2 \ v) - val n (z.1 \ u) * val n (z.2 \ v)

/-- The change of the read part of `x`. -/
def dx (n : ℕ) (u : Word) (z z' : Pair) : G n := val n (z'.1 \ u) - val n (z.1 \ u)

/-- The change of the read part of `y`. -/
def dy (n : ℕ) (v : Word) (z z' : Pair) : G n := val n (z'.2 \ v) - val n (z.2 \ v)

/-- The product difference is affine in the completion. -/
theorem F_diff (z z' b : Pair) : F n u v z' b - F n u v z b =
    kap n u v z z' + val n (b.1 ∩ u) * dy n v z z' + val n (b.2 ∩ v) * dx n u z z' := by
  rw [F_eq,F_eq,kap,dx,dy]
  ring

/-- With equal suffixes the read changes are the word changes. -/
theorem dx_eq {z z' : Pair} (h : z.1 ∩ u = z'.1 ∩ u) :
    dx n u z z' = val n z'.1 - val n z.1 := by
  have e (x : Word) : val n x = val n (x \ u) + val n (x ∩ u) := by
    rw [← val_union_disj (disjoint_sdiff_inter x u),split_word]
  rw [dx,e z.1,e z'.1,h]
  ring

theorem dy_eq {z z' : Pair} (h : z.2 ∩ v = z'.2 ∩ v) :
    dy n v z z' = val n z'.2 - val n z.2 := by
  have e (x : Word) : val n x = val n (x \ v) + val n (x ∩ v) := by
    rw [← val_union_disj (disjoint_sdiff_inter x v),split_word]
  rw [dy,e z.2,e z'.2,h]
  ring

/-- The base completion of a reference. -/
def base (u v : Word) (z : Pair) : Pair := (z.1 ∩ u,z.2 ∩ v)

theorem comp_base (z : Pair) : comp u v z (base u v z) = z := by
  simp only [comp,base,fill,inter_assoc,inter_self,split_word]

/-- Replace the free digits of the first word by `P`. -/
def subX (X : Word) (b : Pair) (P : Word) : Pair := (b.1 \ X ∪ P,b.2)

/-- Replace the free digits of both words by `P` and `Q`. -/
def subXY (X Y : Word) (b : Pair) (P Q : Word) : Pair := (b.1 \ X ∪ P,b.2 \ Y ∪ Q)

theorem val_sub_union {a P : Word} (hP : P ⊆ X) (hX : X ⊆ u) :
    val n ((a \ X ∪ P) ∩ u) = val n ((a ∩ u) \ X) + val n P := by
  have : (a \ X ∪ P) ∩ u = ((a ∩ u) \ X) ∪ P := by
    ext i
    simp only [mem_inter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨h | h,hu⟩
      · exact Or.inl ⟨⟨h.1,hu⟩,h.2⟩
      · exact Or.inr h
    · rintro (⟨⟨h,hu⟩,hx⟩ | h)
      · exact ⟨Or.inl ⟨h,hx⟩,hu⟩
      · exact ⟨Or.inr h,hX (hP h)⟩
  rw [this,val_union_disj (disjoint_of_subset_right hP sdiff_disjoint)]

/-- Turning a free first-word digit from zero to one adds `2^i` times the
second word of the completion. -/
theorem F_insert (z b : Pair) {P : Word} {i : ℕ} (hP : P ⊆ X) (hX : X ⊆ u) (hi : i ∈ X)
    (hiP : i ∉ P) :
    F n u v z (subX X b (insert i P)) =
      F n u v z (subX X b P) + (2:G n)^i * (val n (z.2 \ v) + val n (b.2 ∩ v)) := by
  have hP' : insert i P ⊆ X := insert_subset hi hP
  rw [F_eq,F_eq]
  simp only [subX]
  rw [val_sub_union hP' hX,val_sub_union hP hX]
  have : val n (insert i P) = (2:G n)^i + val n P := by
    simp [MiddleBit.val,num,sum_insert hiP]
  rw [this]
  ring

theorem val_split (x w : Word) : val n (x \ w) + val n (x ∩ w) = val n x := by
  rw [← val_union_disj (disjoint_sdiff_inter x w),split_word]

/-- A first-word start: the coarse test with the start pinned to zero in
both references, equal outputs and equal half-circle labels give a
representative of `2^i (y' - y)` of modulus at most `2ηN`, `η = 2^-e`. -/
theorem start_coeff (hn : 1 ≤ n) (hX : X ⊆ u) {i : ℕ} (hi : i ∈ X) {z z' : Pair}
    (hrow : row n u v z = row n u v z') (hβ : base u v z = base u v z')
    (hlab : high ((2:G n)^i * val n z.2) ↔ high ((2:G n)^i * val n z'.2)) {e : ℕ}
    (hen : e ≤ n)
    (he : Discrepancy ((X.erase i).powerset) (fun P => F n u v z (subX X (base u v z) P)) (1/2^e))
    (he' : Discrepancy ((X.erase i).powerset) (fun P => F n u v z' (subX X (base u v z) P)) (1/2^e)) :
    cabs ((2:G n)^i * (val n z'.2 - val n z.2)) ≤ 2^(n-e+1) := by
  set s := (X.erase i).powerset
  set c : G n := (2:G n)^i * val n z.2
  set c' : G n := (2:G n)^i * val n z'.2
  have hy : val n (z.2 \ v) + val n ((base u v z).2 ∩ v) = val n z.2 := by
    simp only [base,inter_assoc,inter_self]; exact val_split _ _
  have hy' : val n (z'.2 \ v) + val n ((base u v z).2 ∩ v) = val n z'.2 := by
    rw [hβ]; simp only [base,inter_assoc,inter_self]; exact val_split _ _
  have hins : ∀ P ∈ s, ∀ w : Pair, (w = z ∨ w = z') →
      F n u v w (subX X (base u v z) (insert i P)) =
        F n u v w (subX X (base u v z) P) + (2:G n)^i * val n w.2 := by
    intro P hP w hw
    have hPX : P ⊆ X := (mem_powerset.mp hP).trans (erase_subset _ _)
    have hiP : i ∉ P := fun h => (mem_erase.mp (mem_powerset.mp hP h)).1 rfl
    rw [F_insert _ _ hPX hX hi hiP]
    rcases hw with rfl | rfl
    · rw [hy]
    · rw [hy']
  have hcount : (s.filter fun P => ¬ (high (F n u v z (subX X (base u v z) P)) ↔
        high (F n u v z (subX X (base u v z) P) + c))) =
      (s.filter fun P => ¬ (high (F n u v z' (subX X (base u v z) P)) ↔
        high (F n u v z' (subX X (base u v z) P) + c'))) := by
    refine filter_congr fun P hP => ?_
    rw [← hins P hP z (Or.inl rfl),← hins P hP z' (Or.inr rfl),F_agree hrow,F_agree hrow]
  have f1 := change_fraction hn he c
  have f2 := change_fraction hn he' c'
  rw [hcount] at f1
  have hN : (0:ℚ) < 2^n := by positivity
  have hb : |(2 * cabs c / 2^n : ℚ) - 2 * cabs c' / 2^n| ≤ 4 * (1/2^e) := by
    have := abs_sub_le (2 * cabs c / 2^n : ℚ)
      ((s.filter fun P => ¬ (high (F n u v z' (subX X (base u v z) P)) ↔
        high (F n u v z' (subX X (base u v z) P) + c'))).card / s.card) (2 * cabs c' / 2^n)
    rw [abs_sub_comm] at f1
    linarith
  have hpow : (2:ℚ)^n * (1/2^e) = 2^(n-e) := by
    rw [mul_one_div,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hen]
  have hq : |(cabs c : ℚ) - cabs c'| ≤ 2^(n-e+1) := by
    have h2 : (2 * cabs c / 2^n : ℚ) - 2 * cabs c' / 2^n = 2 * ((cabs c : ℚ) - cabs c') / 2^n := by
      ring
    rw [h2,abs_div,abs_mul,abs_two,abs_of_pos hN,div_le_iff₀ hN] at hb
    rw [pow_succ]
    nlinarith
  rw [abs_le] at hq
  have h₁ : cabs c ≤ cabs c' + 2^(n-e+1) := by
    have : (cabs c : ℚ) ≤ cabs c' + 2^(n-e+1) := by linarith
    exact_mod_cast this
  have h₂ : cabs c' ≤ cabs c + 2^(n-e+1) := by
    have : (cabs c' : ℚ) ≤ cabs c + 2^(n-e+1) := by linarith
    exact_mod_cast this
  have := same_branch hn hlab h₁ h₂
  rwa [show c' - c = (2:G n)^i * (val n z'.2 - val n z.2) by simp only [c,c']; ring] at this

theorem val_eq_sum (P : Word) : val n P = ∑ s ∈ P, (2:G n)^s := by
  simp [MiddleBit.val,num]

/-- Along a first-word section the difference is the constant at the
empty pattern plus the first-word coefficients. -/
theorem sect_affine (hX : X ⊆ u) (z z' b : Pair) {d : ℕ → ℤ}
    (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z') {P : Word} (hP : P ⊆ X) :
    F n u v z' (subX X b P) - F n u v z (subX X b P) =
      (F n u v z' (subX X b ∅) - F n u v z (subX X b ∅)) + ((∑ s ∈ P, d s : ℤ) : G n) := by
  rw [F_diff,F_diff]
  simp only [subX]
  rw [val_sub_union hP hX,val_sub_union (empty_subset X) hX,Int.cast_sum,
    sum_congr rfl fun s hs => hd s (hP hs),← sum_mul,← val_eq_sum]
  simp [MiddleBit.val,num]
  ring

/-- The constant difference of a first-word section is at most
`2D₁ + 3ηN` once the first-word coefficients sum to at most `D₁`. -/
theorem sect_bound (hX : X ⊆ u) {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair)
    {d : ℕ → ℤ} (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z') {D₁ : ℕ}
    (hD : ∑ s ∈ X, |d s| ≤ D₁) {e : ℕ} (hen : e ≤ n)
    (he : Discrepancy X.powerset (fun P => F n u v z (subX X b P)) (1/2^e))
    (he' : Discrepancy X.powerset (fun P => F n u v z' (subX X b P)) (1/2^e)) :
    |(F n u v z' (subX X b ∅) - F n u v z (subX X b ∅)).valMinAbs| ≤ 2*D₁ + 3*2^(n-e) := by
  set g := F n u v z' (subX X b ∅) - F n u v z (subX X b ∅)
  set r := g.valMinAbs
  have hr : (r : G n) = g := ZMod.coe_valMinAbs g
  have hrb := valMinAbs_bound g
  have hL : ∀ P ∈ X.powerset, |∑ s ∈ P, d s| ≤ D₁ := fun P hP =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hP)
      fun _ _ _ => abs_nonneg _).trans hD)
  have hpow : (3 * (1/2^e) * 2^n : ℚ) = 3 * 2^(n-e) := by
    rw [show (2:ℚ)^n = 2^(n-e) * 2^e by rw [← pow_add,Nat.sub_add_cancel hen]]
    field_simp
  rcases le_or_gt 0 r with h0 | h0
  · have hc := interval_excl (s := X.powerset) (f := fun P => F n u v z (subX X b P))
      (Δ := fun P => F n u v z' (subX X b P) - F n u v z (subX X b P)) (d := r.natAbs) (D₁ := D₁)
      he (fun P _ => by rw [add_sub_cancel]; exact F_agree hrow _)
      (fun P => ∑ s ∈ P, d s) (fun P hP => by
        rw [sect_affine hX z z' b hd (mem_powerset.mp hP),
          show F n u v z' (subX X b ∅) - F n u v z (subX X b ∅) = (r : G n) from hr.symm,
          Int.natCast_natAbs,abs_of_nonneg h0]
        push_cast
        ring) hL hrb
    rw [hpow] at hc
    have : (r.natAbs : ℤ) ≤ 2*D₁ + 3*2^(n-e) := by exact_mod_cast hc
    rw [Int.natCast_natAbs] at this
    exact this
  · have hc := interval_excl (s := X.powerset) (f := fun P => F n u v z' (subX X b P))
      (Δ := fun P => F n u v z (subX X b P) - F n u v z' (subX X b P)) (d := r.natAbs) (D₁ := D₁)
      he' (fun P _ => by rw [add_sub_cancel]; exact (F_agree hrow _).symm)
      (fun P => -∑ s ∈ P, d s) (fun P hP => by
        rw [← neg_sub,sect_affine hX z z' b hd (mem_powerset.mp hP),
          show F n u v z' (subX X b ∅) - F n u v z (subX X b ∅) = (r : G n) from hr.symm,
          Int.natCast_natAbs,abs_of_neg h0]
        push_cast
        ring)
      (fun P hP => by rw [abs_neg]; exact hL P hP) hrb
    rw [hpow] at hc
    have : (r.natAbs : ℤ) ≤ 2*D₁ + 3*2^(n-e) := by exact_mod_cast hc
    rw [Int.natCast_natAbs] at this
    exact this

/-- A target witness of one reference signs the difference, once the lift
is below `N/3` and `6W ≤ N`: if the output agrees, the other reference
would otherwise cross the half circle. -/
theorem target_sign {W : ℕ} {g gD : G n} {r : ℤ} (hr : (r : G n) = gD)
    (h3 : 3*|r| ≤ ((2^n : ℕ) : ℤ)) (hW : 6*W ≤ 2^n) (hagree : high g ↔ high (g + gD)) :
    (g.val < W → -(W:ℤ) ≤ r) ∧ (2^n ≤ g.val + W → r < W) := by
  have hp : (0:ℕ) < 2^n := Nat.two_pow_pos n
  have hg := ZMod.val_lt g
  have h3' : 3*r ≤ ((2^n : ℕ) : ℤ) ∧ -((2^n : ℕ) : ℤ) ≤ 3*r := by
    rcases abs_cases r with ⟨he,_⟩ | ⟨he,_⟩ <;> rw [he] at h3 <;> omega
  have hvd : (gD.val : ℤ) = if 0 ≤ r then r else ((2^n : ℕ) : ℤ) + r := by
    split_ifs with h0
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hk : k < 2^n := by
        rw [abs_of_nonneg h0] at h3
        omega
      rw [← hr]
      have : ((k:ℤ) : G n) = ((k : ℕ) : G n) := by push_cast; rfl
      rw [this,ZMod.val_natCast_of_lt hk]
    · push Not at h0
      obtain ⟨k,hk⟩ : ∃ k : ℕ, r = -(k:ℤ) := ⟨(-r).toNat,by omega⟩
      have hkb : k < 2^n := by
        rw [hk,abs_of_nonpos (by omega)] at h3
        omega
      have he : ((r:ℤ) : G n) = ((2^n - k : ℕ) : G n) := by
        have hc : ((2^n - k : ℕ) : G n) = ((2^n : ℕ) : G n) - ((k : ℕ) : G n) := by
          rw [Nat.cast_sub hkb.le]
        rw [hc,ZMod.natCast_self,hk]
        push_cast
        ring
      rw [← hr,he,ZMod.val_natCast_of_lt (by omega),hk]
      omega
  have hvs := ZMod.val_lt gD
  simp only [high,val_add'] at hagree
  split_ifs at hagree with hlt
  · split_ifs at hvd with h0 <;> constructor <;> intro h <;> omega
  · split_ifs at hvd with h0 <;> constructor <;> intro h <;> omega

/-- Inequality (3) for two retained references, from the affine lift and
the two target witnesses. `T` carries the marked digits, `K` is the
constant term of the lift and `d` its coefficients. -/
theorem near_of_targets {T : Word} (hT : T ⊆ X) (hX : X ⊆ u)
    {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair)
    {K : ℤ} (hK : (K : G n) = F n u v z' (subX X b ∅) - F n u v z (subX X b ∅))
    {d : ℕ → ℤ} (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z')
    (hB : 3 * ∑ s ∈ X \ T, |d s| ≤ ∑ s ∈ T, |d s|)
    (hthird : ∀ P ⊆ X, 3 * |K + ∑ s ∈ P, d s| ≤ ((2^n : ℕ) : ℤ))
    {W : ℕ} (hW : 6*W ≤ 2^n)
    (ht₁ : ∀ τ ⊆ T, ∃ σ ⊆ X \ T, (F n u v z (subX X b (τ ∪ σ))).val < W)
    (ht₂ : ∀ τ ⊆ T, ∃ σ ⊆ X \ T, 2^n ≤ (F n u v z (subX X b (τ ∪ σ))).val + W) :
    ∀ P ⊆ X, cabs (F n u v z' (subX X b P) - F n u v z (subX X b P)) < 2*W := by
  -- the representative of the difference at a pattern
  have hrep : ∀ P ⊆ X, ((K + ∑ s ∈ P, d s : ℤ) : G n) =
      F n u v z' (subX X b P) - F n u v z (subX X b P) := by
    intro P hP
    rw [sect_affine hX z z' b hd hP,Int.cast_add,hK]
  have hsign : ∀ P ⊆ X, ((F n u v z (subX X b P)).val < W → -(W:ℤ) ≤ K + ∑ s ∈ P, d s) ∧
      (2^n ≤ (F n u v z (subX X b P)).val + W → K + ∑ s ∈ P, d s < W) := by
    intro P hP
    refine target_sign (hrep P hP) (hthird P hP) hW ?_
    have hc : F n u v z (subX X b P) +
        (F n u v z' (subX X b P) - F n u v z (subX X b P)) = F n u v z' (subX X b P) := by ring
    rw [hc]
    exact F_agree hrow _
  have hdisj : ∀ τ ⊆ T, ∀ σ ⊆ X \ T, ∑ s ∈ τ ∪ σ, d s = ∑ s ∈ τ, d s + ∑ s ∈ σ, d s :=
    fun τ hτ σ hσ => sum_union (disjoint_of_subset_left hτ
      (disjoint_of_subset_right hσ disjoint_sdiff))
  have hsub : ∀ τ ⊆ T, ∀ σ ⊆ X \ T, τ ∪ σ ⊆ X :=
    fun τ hτ σ hσ => union_subset (hτ.trans hT) (hσ.trans sdiff_subset)
  have h₁ : ∀ τ ⊆ T, ∃ σ ⊆ X \ T, -(W:ℤ) ≤ K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s := by
    intro τ hτ
    obtain ⟨σ,hσ,hit⟩ := ht₁ τ hτ
    refine ⟨σ,hσ,?_⟩
    have := (hsign _ (hsub τ hτ σ hσ)).1 hit
    rwa [hdisj τ hτ σ hσ,← add_assoc] at this
  have h₂ : ∀ τ ⊆ T, ∃ σ ⊆ X \ T, K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s < W := by
    intro τ hτ
    obtain ⟨σ,hσ,hit⟩ := ht₂ τ hτ
    refine ⟨σ,hσ,?_⟩
    have := (hsign _ (hsub τ hτ σ hσ)).2 hit
    rwa [hdisj τ hτ σ hσ,← add_assoc] at this
  have hall := two_targets (T := T) (S := X \ T) d K W hB h₁ h₂
  intro P hP
  have hsplit : ∑ s ∈ P, d s = ∑ s ∈ P ∩ T, d s + ∑ s ∈ P \ T, d s :=
    (sum_inter_add_sum_sdiff P T d).symm
  obtain ⟨hlo,hhi⟩ := hall (P ∩ T) inter_subset_right (P \ T)
    (sdiff_subset_sdiff hP (subset_refl T))
  have hb : |K + ∑ s ∈ P, d s| < 2*W := by
    rw [abs_lt]
    rw [hsplit,← add_assoc]
    exact ⟨by linarith,by linarith⟩
  have := cabs_le_abs (hrep P hP)
  have h2 : ((2*W : ℕ) : ℤ) = 2*(W:ℤ) := by push_cast; ring
  omega

theorem subX_self (X : Word) (b : Pair) : subX X b (b.1 ∩ X) = b := by
  simp only [subX,split_word]

/-- At the base pattern the bound of `near_of_targets` is inequality (3). -/
theorem within_of_near {W : ℕ} {z z' : Pair} (hβ : base u v z = base u v z')
    (h : ∀ P ⊆ X, cabs (F n u v z' (subX X (base u v z) P) -
      F n u v z (subX X (base u v z) P)) < 2*W) :
    Within (n := n) W z z' := by
  have hb := h ((base u v z).1 ∩ X) inter_subset_right
  rw [subX_self] at hb
  have h1 : F n u v z (base u v z) = product n z := by rw [F,comp_base]
  have h2 : F n u v z' (base u v z) = product n z' := by rw [hβ,F,comp_base]
  rw [h1,h2] at hb
  exact hb

end SixFifths
