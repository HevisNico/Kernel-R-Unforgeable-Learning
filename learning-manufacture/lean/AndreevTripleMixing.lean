module

public import AndreevTowerCharacters

/-! # Three products in a finite group

A set covering every square class and occupying almost half the group
cannot avoid a target of the same size under pair multiplication.
If every translate by a member misses almost all the target, quotients
almost preserve the set. Three translates of this size cannot be
disjoint. This controls every square, and then every group element.
-/

@[expose] public section
namespace Andreev.Mixing
open Finset

variable {G : Type} [CommGroup G]
variable (S T : Finset G) (a b : G)

def shift (a : G) (S : Finset G) := S.map (Equiv.mulLeft a).toEmbedding

@[simp] theorem mem_shift {x : G} : x ∈ shift a S ↔ ∃ y ∈ S, a*y = x := by
  exact Finset.mem_map

@[simp] theorem shift_card : (shift a S).card = S.card := card_map _

theorem shift_mul : shift (a*b) S = shift a (shift b S) := by
  ext
  simp [mul_assoc]

variable [DecidableEq G]

theorem diff_shift : (shift a S \ shift a T).card = (S \ T).card := by
  rw [shift, shift, ← map_sdiff, card_map]

omit [CommGroup G] in
theorem diff_triangle (U : Finset G) : (S \ U).card ≤ (S \ T).card + (T \ U).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hs, hu⟩ := mem_sdiff.mp hx
  by_cases ht : x ∈ T
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, hu⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, ht⟩)

def loss (S : Finset G) (g : G) := (shift g S \ S).card
def hits (S T : Finset G) (g : G) := (shift g S ∩ T).card

theorem loss_mul : loss S (a*b) ≤ loss S a + loss S b := by
  unfold loss
  rw [shift_mul, add_comm]
  exact (diff_triangle _ (shift a S) S).trans (by rw [diff_shift])

variable [Fintype G]

theorem loss_div : loss S (a/b) + S.card + T.card ≤
    Fintype.card G + hits S T a + hits S T b := by
  have eq : loss S (a/b) = (shift a S \ shift b S).card := by
    unfold loss
    rw [← diff_shift _ _ b, ← shift_mul, mul_div_cancel _ _]
  have h := diff_triangle (shift a S) (univ \ T) (shift b S)
  have f : shift a S \ (univ \ T) = shift a S ∩ T := by ext; simp
  have g : (univ \ T) \ shift b S = univ \ (shift b S ∪ T) := by ext; simp [and_comm]
  rw [f, g, card_sdiff_of_subset (subset_univ _), card_univ] at h
  have u := card_union_add_card_inter (shift b S) T
  rw [shift_card] at u
  have := card_le_univ (shift b S ∪ T)
  unfold hits
  omega

theorem two_shifts (large : Fintype.card G < 3*S.card) :
    ∃ x ∈ S, ∃ y ∈ S, a = x/y ∨ a^2 = x/y := by
  by_contra! h
  have empty (g : G) (hg : g = a ∨ g = a^2) : S ∩ shift g S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := (mem_shift S g).mp hx'
    have bad := h x hx y hy
    have e : g = x/y := by rw [← he, mul_div_cancel_right]
    rcases hg with rfl | rfl
    · exact bad.1 e
    · exact bad.2 e
  have fst := empty a (.inl rfl)
  have snd := empty (a^2) (.inr rfl)
  have next : shift a S ∩ shift (a^2) S = ∅ := by
    rw [sq, shift_mul]
    unfold shift
    rw [← map_inter]
    change (S ∩ shift a S).map _ = _
    rw [fst, map_empty]
  have add := card_union_add_card_inter S (shift a S)
  have both := card_union_add_card_inter (S ∪ shift a S) (shift (a^2) S)
  rw [fst, card_empty, shift_card] at add
  rw [union_inter_distrib_right, snd, next, union_empty, card_empty, shift_card] at both
  have := card_le_univ ((S ∪ shift a S) ∪ shift (a^2) S)
  omega

omit [Fintype G] in
theorem hits_le : hits S T a ≤ loss S (a/b) + hits S T b := by
  have sub : shift a S ∩ T ⊆ (shift a S \ shift b S) ∪ (shift b S ∩ T) := by
    intro x hx
    obtain ⟨hs, ht⟩ := mem_inter.mp hx
    by_cases h : x ∈ shift b S
    · exact mem_union_right _ (mem_inter.mpr ⟨h, ht⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, h⟩)
  unfold loss hits
  rw [← diff_shift (shift (a/b) S) S b, ← shift_mul, mul_div_cancel _ _]
  exact (card_le_card sub).trans (card_union_le _ _)

theorem average : (∑ g, hits S T g) = S.card * T.card := by
  let f (z : G × G) := z.2 / z.1
  have maps : Set.MapsTo f ↑(S ×ˢ T) ↑(univ : Finset G) :=
    fun z _ => mem_univ _
  rw [← card_product, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro g _
  symm
  apply card_bij (fun z _ => z.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    subst g
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    exact mem_inter.mpr ⟨(mem_shift _ _).mpr ⟨x, hx, div_mul_cancel y x⟩, hy⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ j (e : y = v)
    subst v
    have eq : y/x = y/u := (mem_filter.mp h).2.trans (mem_filter.mp j).2.symm
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj, inv_inj] at eq
    rw [eq]
  · intro y hy
    obtain ⟨hs, ht⟩ := mem_inter.mp hy
    obtain ⟨x, hx, rfl⟩ := (mem_shift S g).mp hs
    exact ⟨(x, g*x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, ht⟩, mul_div_cancel_right g x⟩, rfl⟩

/-- At least one multiplier has more than one percent of all possible
partners. The second set can be any set of the same or greater size. -/
theorem popular (dense : 49 * Fintype.card G ≤ 100 * S.card) (big : S.card ≤ T.card)
    (cover : ∀ g, ∃ y ∈ S, ∃ x : G, g/y = x^2) :
    ∃ a ∈ S, Fintype.card G < 100 * hits S T a := by
  by_contra! h
  let N := Fintype.card G
  have pos : 0 < N := Fintype.card_pos
  have quot (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) :
      100 * loss S (x/y) ≤ 4*N := by
    have := loss_div S T x y
    have := h x hx
    have := h y hy
    unfold N
    omega
  have square (z : G) : 100 * loss S (z^2) ≤ 8*N := by
    obtain ⟨x, hx, y, hy, e⟩ := two_shifts S z (by unfold N at pos; omega)
    have small := quot x hx y hy
    rcases e with e | e
    · have l := loss_mul S z z
      rw [← e] at small
      rw [sq]
      omega
    · rw [e]; omega
  have all (g : G) : 100 * hits S T g ≤ 9 * N := by
    obtain ⟨y, hy, z, eq⟩ := cover g
    have le := hits_le S T g y
    rw [eq] at le
    have := square z
    have := h y hy
    unfold N at *
    omega
  have total : 100 * (S.card * T.card) ≤ N * (9*N) := by
    rw [← average, mul_sum]
    simpa [N] using sum_le_card_nsmul (univ : Finset G) (fun g => 100 * hits S T g)
      (9*N) (fun g _ => all g)
  change 49*N ≤ 100*S.card at dense
  have lower := Nat.mul_le_mul dense (dense.trans (Nat.mul_le_mul_left 100 big))
  nlinarith

/-- Remove the popular multipliers, then apply the previous lemma
to the remaining set. This gives a quadratic number of pairs. -/
theorem triples (dense : 99 * Fintype.card G ≤ 200 * S.card) (big : S.card ≤ T.card)
    (spread : ∀ g : G, ∃ U ⊆ S, Fintype.card G < 200 * U.card ∧
      ∀ y ∈ U, ∃ x : G, g/y = x^2) :
    (Fintype.card G)^2 < 20000 * ∑ a ∈ S, hits S T a := by
  let N := Fintype.card G
  let A := S.filter fun a => 100 * hits S T a ≤ N
  let B := S \ A
  have sub : A ⊆ S := filter_subset _ _
  have split : B.card + A.card = S.card := card_sdiff_add_card_eq_card sub
  have many : N < 200 * B.card := by
    by_contra! h
    have low : 49 * Fintype.card G ≤ 100 * A.card := by unfold N at h; omega
    have cover (g : G) : ∃ y ∈ A, ∃ x : G, g/y = x^2 := by
      obtain ⟨U, us, card, ok⟩ := spread g
      obtain ⟨y, hu, hb⟩ := exists_mem_notMem_of_card_lt_card
        (show B.card < U.card by unfold N at h; omega)
      exact ⟨y, by_contra fun he => hb (mem_sdiff.mpr ⟨us hu, he⟩), ok y hu⟩
    obtain ⟨a, ha, large⟩ := popular A T low ((card_le_card sub).trans big) cover
    have le : hits A T a ≤ hits S T a :=
      card_le_card (inter_subset_inter (map_subset_map.mpr sub) (Subset.refl _))
    exact large.not_ge ((Nat.mul_le_mul_left _ le).trans (mem_filter.mp ha).2)
  have bd : B.card * N ≤ 100 * ∑ a ∈ S, hits S T a := by
    rw [mul_sum]
    calc
      _ = ∑ _a ∈ B, N := by simp
      _ ≤ ∑ a ∈ B, 100 * hits S T a := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hs, hn⟩ := mem_sdiff.mp ha
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hs, h⟩))
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have m := Nat.mul_lt_mul_of_pos_right many (show 0 < N from Fintype.card_pos)
  change N^2 < _
  nlinarith

end Andreev.Mixing
