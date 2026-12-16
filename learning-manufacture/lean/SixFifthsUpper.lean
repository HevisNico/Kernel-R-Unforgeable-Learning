module

public import SixFifthsResidual

/-! The upper bound of Amano and Maruoka. In the pairwise ascending order
the residual of a prefix of length `2k` with `n ≤ 2k` is determined by
three residues modulo `2^(n-k)`. One node per residual at each level gives
a complete diagram with `O(2^(6n/5))` nodes. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

variable {n : ℕ}

/-- The pairwise ascending order `x_0,y_0,x_1,y_1,…`. -/
def asc (n : ℕ) : Order n where
  toFun
    | .inl i => ⟨2*i.val,by have := i.isLt; omega⟩
    | .inr i => ⟨2*i.val+1,by have := i.isLt; omega⟩
  invFun j := if j.val % 2 = 0 then .inl ⟨j.val/2,by have := j.isLt; omega⟩
    else .inr ⟨j.val/2,by have := j.isLt; omega⟩
  left_inv := by
    rintro (i|i)
    · have : 2*i.val % 2 = 0 := by omega
      simp only [this,ite_true,Sum.inl.injEq]
      exact Fin.ext (by simp)
    · have : (2*i.val+1) % 2 ≠ 0 := by omega
      simp only [this,ite_false,Sum.inr.injEq]
      exact Fin.ext (by simp; omega)
  right_inv := by
    intro j
    by_cases h : j.val % 2 = 0
    · simp only [h,ite_true]
      exact Fin.ext (by simp; omega)
    · simp only [h,ite_false]
      exact Fin.ext (by simp; omega)

@[simp] theorem asc_inl (i : Fin n) : (asc n (.inl i)).val = 2*i.val := rfl
@[simp] theorem asc_inr (i : Fin n) : (asc n (.inr i)).val = 2*i.val+1 := rfl

theorem mem_left_asc {k j : ℕ} : j ∈ left (asc n) (2*k) ↔ j < n ∧ k ≤ j := by
  constructor
  · intro hj
    have hjn := mem_range.mp (left_sub _ _ hj)
    have := (mem_left (asc n) (2*k) ⟨j,hjn⟩).mp hj
    simp only [asc_inl] at this
    exact ⟨hjn,by omega⟩
  rintro ⟨hj,hk⟩
  exact (mem_left (asc n) (2*k) ⟨j,hj⟩).mpr (by simp only [asc_inl]; omega)

theorem mem_right_asc {k j : ℕ} : j ∈ right (asc n) (2*k) ↔ j < n ∧ k ≤ j := by
  constructor
  · intro hj
    have hjn := mem_range.mp (right_sub _ _ hj)
    have := (mem_right (asc n) (2*k) ⟨j,hjn⟩).mp hj
    simp only [asc_inr] at this
    exact ⟨hjn,by omega⟩
  rintro ⟨hj,hk⟩
  exact (mem_right (asc n) (2*k) ⟨j,hj⟩).mpr (by simp only [asc_inr]; omega)

/-- Split a filled word into its read low part and its unread high part. -/
theorem num_fill {k : ℕ} {u x b : Word} (hu : ∀ j, j ∈ u ↔ j < n ∧ k ≤ j) (hx : x ⊆ range n) :
    num (fill x u b) = num x % 2^k + 2^k * (num (b ∩ u) / 2^k) := by
  have hd : Disjoint (x \ u) (b ∩ u) :=
    disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  have hl : x \ u = x ∩ range k := by
    ext j
    simp only [mem_sdiff,mem_inter,mem_range,hu]
    have : ∀ j ∈ x, j < n := fun j h => mem_range.mp (hx h)
    grind
  have hdv : 2^k ∣ num (b ∩ u) := by
    apply dvd_sum
    intro j hj
    exact pow_dvd_pow _ ((hu j).mp (mem_inter.mp hj).2).2
  rw [fill,num_union hd,hl,← low_num,Nat.mul_div_cancel' hdv]

theorem testBit_of_modEq {j a b : ℕ} (h : a ≡ b [MOD 2^(j+1)]) : a.testBit j = b.testBit j := by
  have ha : (a % 2^(j+1)).testBit j = a.testBit j := by simp [Nat.testBit_mod_two_pow]
  have hb : (b % 2^(j+1)).testBit j = b.testBit j := by simp [Nat.testBit_mod_two_pow]
  rw [← ha,← hb,h]

/-- With `x = A + 2^k X` and `y = B + 2^k Y`, bit `n-1` of `xy` depends on `A`
and `B` only through `⌊AB/2^k⌋`, `A` and `B` modulo `2^(n-k)`, when `n ≤ 2k`. -/
theorem triple_bit {k A B A' B' X Y : ℕ} (hk : k < n) (h2 : n ≤ 2*k)
    (hq : A*B/2^k ≡ A'*B'/2^k [MOD 2^(n-k)]) (ha : A ≡ A' [MOD 2^(n-k)])
    (hb : B ≡ B' [MOD 2^(n-k)]) :
    ((A + 2^k*X)*(B + 2^k*Y)).testBit (n-1) = ((A' + 2^k*X)*(B' + 2^k*Y)).testBit (n-1) := by
  have he (A B : ℕ) : (A + 2^k*X)*(B + 2^k*Y) = A*B + 2^k*(A*Y + B*X + 2^k*X*Y) := by ring
  have hs : n-1 = (n-1-k) + k := by omega
  have hj : n-1-k+1 = n-k := by omega
  rw [he,he,hs,← Nat.testBit_div_two_pow,← Nat.testBit_div_two_pow,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity)]
  apply testBit_of_modEq
  rw [hj]
  have hz : 2^k*X*Y ≡ 0 [MOD 2^(n-k)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  exact hq.add (((ha.mul_right Y).add (hb.mul_right X)).add (hz.trans hz.symm))

/-- If `F` factors through `T` on `s`, then `F` takes at most as many values. -/
theorem card_image_le_of_factor {α β γ : Type} [DecidableEq β] [DecidableEq γ] (s : Finset α) (F : α → β) (T : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, T a = T b → F a = F b) : (s.image F).card ≤ (s.image T).card := by
  have h1 : s.image F = (s.image fun a => (T a,F a)).image Prod.snd := by
    rw [image_image]
    rfl
  rw [h1]
  refine card_image_le.trans (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_image_of_mem _ ha
  intro p hp q hq he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  change T a = T b at he
  rw [he,h a ha b hb he]

/-- The count of triples of residues (Amano--Maruoka). -/
theorem rows_asc_triples (hn : 1 ≤ n) {k : ℕ} (hk : k < n) (h2 : n ≤ 2*k) :
    (rows n (left (asc n) (2*k)) (right (asc n) (2*k))).card ≤ 2^(3*(n-k)) := by
  let M := 2^(n-k)
  let T : Pair → ℕ × ℕ × ℕ := fun z =>
    (num z.1 % 2^k * (num z.2 % 2^k) / 2^k % M,num z.1 % 2^k % M,num z.2 % 2^k % M)
  have hT : ∀ z ∈ space n, ∀ z' ∈ space n, T z = T z' →
      row n (left (asc n) (2*k)) (right (asc n) (2*k)) z =
        row n (left (asc n) (2*k)) (right (asc n) (2*k)) z' := by
    intro z hz z' hz' he
    simp only [T,Prod.ext_iff] at he
    obtain ⟨hq,ha,hb⟩ := he
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hx',hy'⟩ := mem_product.mp hz'
    funext b
    unfold row
    rw [high_iff hn,high_iff hn]
    unfold productBit
    simp only
    rw [num_fill (fun _ => mem_left_asc) (mem_powerset.mp hx),num_fill (fun _ => mem_right_asc) (mem_powerset.mp hy),
      num_fill (fun _ => mem_left_asc) (mem_powerset.mp hx'),num_fill (fun _ => mem_right_asc) (mem_powerset.mp hy'),
      triple_bit hk h2 hq ha hb]
  have hs : (space n).image T ⊆ range M ×ˢ range M ×ˢ range M := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    have hM : 0 < M := by positivity
    simp only [T,mem_product,mem_range]
    exact ⟨Nat.mod_lt _ hM,Nat.mod_lt _ hM,Nat.mod_lt _ hM⟩
  calc (rows n (left (asc n) (2*k)) (right (asc n) (2*k))).card
      ≤ ((space n).image T).card := card_image_le_of_factor _ _ _ hT
    _ ≤ (range M ×ˢ range M ×ˢ range M).card := card_le_card hs
    _ = 2^(3*(n-k)) := by simp only [card_product,card_range,M]; ring

/-- Rows at depth `2k` in the ascending order. -/
theorem rows_asc_even (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    (rows n (left (asc n) (2*k)) (right (asc n) (2*k))).card ≤ 2^(min (2*k) (3*(n-k))) := by
  rcases min_cases (2*k) (3*(n-k)) with ⟨he,_⟩ | ⟨he,hlt⟩
  · rw [he]
    exact rows_card_le_pow hn _ _
  rw [he]
  exact rows_asc_triples hn hk (by omega)

/-- Rows at depth `2k+1` in the ascending order. -/
theorem rows_asc_odd (hn : 1 ≤ n) {k : ℕ} (hk : k < n) :
    (rows n (left (asc n) (2*k+1)) (right (asc n) (2*k+1))).card ≤
      2 * 2^(min (2*k) (3*(n-k))) :=
  (rows_succ_card hn _ _).trans (Nat.mul_le_mul_left _ (rows_asc_even hn hk))

theorem min_le_six_fifths (n k : ℕ) : min (2*k) (3*(n-k)) ≤ 6*n/5 := by
  omega

/-- The maximum residual count in the ascending order is `O(2^(6n/5))`. -/
theorem rows_asc_le (hn : 1 ≤ n) (h : ℕ) :
    (rows n (left (asc n) h) (right (asc n) h)).card ≤ 2 * 2^(6*n/5) := by
  have hp : 1 ≤ 2^(6*n/5) := Nat.one_le_two_pow
  by_cases hh : 2*n ≤ h
  · exact (rows_full_card hn _ hh).trans (by omega)
  have hm (k : ℕ) : 2^(min (2*k) (3*(n-k))) ≤ 2^(6*n/5) :=
    Nat.pow_le_pow_right (by decide) (min_le_six_fifths n k)
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' h
  · exact (rows_asc_even hn (by omega)).trans (by have := hm k; omega)
  · exact (rows_asc_odd hn (by omega)).trans (Nat.mul_le_mul_left _ (hm k))

/-! ### Summing over the levels -/

theorem sum_range_two_mul (a : ℕ → ℕ) (n : ℕ) :
    ∑ h ∈ range (2*n), a h = ∑ k ∈ range n, (a (2*k) + a (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      add_assoc]

theorem sum_two_pow_lt (m : ℕ) : ∑ i ∈ range m, 2^i < 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    omega

/-- A sum of powers of two with distinct exponents at most `m`. -/
theorem sum_pow_image_lt (s : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g s) {m : ℕ}
    (hm : ∀ k ∈ s, g k ≤ m) : ∑ k ∈ s, 2^(g k) < 2^(m+1) := by
  rw [← sum_image hg]
  refine lt_of_le_of_lt (sum_le_sum_of_subset ?_) (sum_two_pow_lt (m+1))
  intro v hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  exact mem_range.mpr (Nat.lt_succ_of_le (hm k hk))

/-- The two geometric sums on either side of `k = 3n/5`. -/
theorem peak_sum (n : ℕ) : ∑ k ∈ range n, 2^(min (2*k) (3*(n-k))) ≤ 4 * 2^(6*n/5) := by
  have h1 : ∑ k ∈ (range n).filter (fun k => 2*k ≤ 3*(n-k)), 2^(min (2*k) (3*(n-k))) <
      2^(6*n/5+1) := by
    rw [sum_congr rfl fun k hk => by rw [min_eq_left (mem_filter.mp hk).2]]
    refine sum_pow_image_lt _ (fun k => 2*k) (fun a _ b _ h => by simp at h; omega) ?_
    intro k hk
    have := (mem_filter.mp hk).2
    omega
  have h2 : ∑ k ∈ (range n).filter (fun k => ¬ 2*k ≤ 3*(n-k)), 2^(min (2*k) (3*(n-k))) <
      2^(6*n/5+1) := by
    rw [sum_congr rfl fun k hk => by rw [min_eq_right (le_of_not_ge (mem_filter.mp hk).2)]]
    refine sum_pow_image_lt _ (fun k => 3*(n-k)) (fun a ha b hb h => ?_) ?_
    · have := mem_range.mp (mem_filter.mp ha).1
      have := mem_range.mp (mem_filter.mp hb).1
      simp at h
      omega
    intro k hk
    have := (mem_filter.mp hk).2
    omega
  have he := sum_filter_add_sum_filter_not (range n) (fun k => 2*k ≤ 3*(n-k))
    (fun k => 2^(min (2*k) (3*(n-k))))
  rw [pow_succ] at h1 h2
  omega

/-- Total number of residuals over all levels of the ascending order. -/
theorem sum_rows_asc (hn : 1 ≤ n) :
    ∑ h ∈ range (2*n+1), (rows n (left (asc n) h) (right (asc n) h)).card ≤
      14 * 2^(6*n/5) := by
  rw [sum_range_succ,sum_range_two_mul]
  have hs : ∑ k ∈ range n, ((rows n (left (asc n) (2*k)) (right (asc n) (2*k))).card +
      (rows n (left (asc n) (2*k+1)) (right (asc n) (2*k+1))).card) ≤
      ∑ k ∈ range n, 3 * 2^(min (2*k) (3*(n-k))) := by
    apply sum_le_sum
    intro k hk
    have := rows_asc_even hn (mem_range.mp hk)
    have := rows_asc_odd hn (mem_range.mp hk)
    omega
  rw [← mul_sum] at hs
  have hp := peak_sum n
  have ht := rows_full_card hn (asc n) (le_refl (2*n))
  have h1 : 1 ≤ 2^(6*n/5) := Nat.one_le_two_pow
  omega

/-- Upper bound: an ordered diagram in the ascending order computing the
middle bit, testing every variable, with at most `14·2^⌊6n/5⌋` nodes
including the terminals. -/
theorem upper_bound (hn : 1 ≤ n) :
    ∃ (Node : Type) (_ : Fintype Node) (D : OBDD (asc n) Node),
      D.Computes (n-1) ∧ D.Levelled ∧ Fintype.card Node ≤ 14 * 2^(6*n/5) :=
  ⟨RNode (asc n) (middle n),inferInstance,residualOBDD (asc n) (middle n),
    middleOBDD_computes _,residualOBDD_levelled _ _,
    (middleOBDD_card hn _).trans_le (sum_rows_asc hn)⟩

end SixFifths
