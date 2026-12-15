module

public import MiddleBitGood

/-! Hidden digits. Count nearby alternatives before conditioning on a
suffix. We use open dyadic intervals in both directions. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r : ℕ} {x y H : Word}

def Near (r : ℕ) (h : G n) : Prop := h.val < 2^r ∨ (-h).val < 2^r

theorem near_of_gap {a b : G n} (h : |gap a b| < ↑(2^r : ℕ)) : Near r (b-a) := by
  unfold gap at h
  rw [abs_lt] at h
  by_cases hab : a.val ≤ b.val
  · exact Or.inl (by rw [ZMod.val_sub hab]; omega)
  exact Or.inr (by rw [neg_sub,ZMod.val_sub (le_of_not_ge hab)]; omega)

private theorem odd_small (hr : r < n) {h : G n} (hh : h ≠ 0) :
    prob univ (fun b : G n => (mult 0 b*h).val < 2^r) ≤ 1 / 2^(n-r) := by
  have he (b : G n) : mult 0 b = 2*b+1 := by simp [mult]
  unfold prob
  simp_rw [he]
  by_cases hd : down hr.le h = 0
  · have hnot (b : G n) : ¬ ((2*b+1)*h).val < 2^r := by
      intro hx
      have ha := congrArg ZMod.val (down_val hr.le ((2*b+1)*h))
      rw [map_mul,hd,mul_zero,ZMod.val_zero,ZMod.val_natCast_of_lt hx] at ha
      apply hh
      apply (odd_unit (by omega) b).mul_right_inj.mp
      rw [mul_zero,(ZMod.val_eq_zero _).mp ha.symm]
    simp only [flag,ite_eq_right (hnot _),expect_const_zero]
    positivity
  have ha := K_flat hr hd 0
  simp only [zero_add,K,← mul_expect] at ha
  exact ((eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact ha)).le

private theorem odd_near (hr : r < n) {h : G n} (hh : h ≠ 0) :
    prob univ (fun b : G n => Near r (mult 0 b*h)) ≤ 2 / 2^(n-r) := by
  have hneg := odd_small hr (neg_ne_zero.mpr hh)
  simp_rw [mul_neg] at hneg
  exact (union_two _ _ _).trans ((add_le_add (odd_small hr hh) hneg).trans
    (by rw [← add_div]; norm_num))

def alternatives (n : ℕ) (H x : Word) : Finset Word :=
  (words n).filter fun a => a \ H = x \ H

def nearby (r : ℕ) (H x : Word) (Y : G n) : Finset Word :=
  (alternatives n H x).filter fun a => Near r (Y*(val n a - val n x))

theorem split_word (x H : Word) : x \ H ∪ (x ∩ H) = x := by
  ext i
  simp only [mem_union,mem_inter,mem_sdiff]
  grind

theorem alternatives_card (n : ℕ) (H x : Word) :
    (alternatives n H x).card ≤ 2^H.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun a => a ∩ H)
  · exact fun _ _ => mem_powerset.mpr inter_subset_right
  intro a ha b hb he
  change a ∩ H = b ∩ H at he
  calc
    a = a \ H ∪ (a ∩ H) := (split_word _ _).symm
    _ = b \ H ∪ (b ∩ H) := by rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2,he]
    _ = b := split_word _ _

private theorem alternative_mean (hr : r < n) (hx : x ⊆ range n) (H : Word) :
    (𝔼 b : G n, ((nearby r H x (mult 0 b)).card : ℚ)) ≤
      1 + 2^H.card * (2 / 2^(n-r)) := by
  let s := alternatives n H x
  have hx' : x ∈ s := mem_filter.mpr ⟨mem_powerset.mpr hx,rfl⟩
  let P := fun (a : Word) (b : G n) => Near r (mult 0 b * (val n a - val n x))
  have he (b : G n) : ((nearby r H x (mult 0 b)).card : ℚ) = ∑ a ∈ s, flag (P a b) := by
    change ((s.filter (fun a => P a b)).card : ℚ) = _
    calc
      _ = ∑ _a ∈ s.filter (fun a => P a b), (1:ℚ) := by simp
      _ = _ := by
        rw [sum_filter]
        exact sum_congr rfl fun a _ => by by_cases h : P a b <;> simp [flag,h]
  simp_rw [he,expect_sum_comm]
  rw [← add_sum_erase _ _ hx']
  apply add_le_add
  · exact expect_le univ_nonempty fun _ _ => flag_le _
  have hb (a : Word) (ha : a ∈ s.erase x) : prob univ (P a) ≤ 2/2^(n-r) := by
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact odd_near hr (sub_ne_zero.mpr fun h => hne
      (val_inj (mem_powerset.mp (mem_filter.mp ha).1) hx h))
  have hc : ((s.erase x).card : ℚ) ≤ 2^H.card := by
    exact_mod_cast (show (s.erase x).card ≤ s.card from card_erase_le).trans (alternatives_card n H x)
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

def limit (p : Plan n) (H : Word) (z : Pair) : Prop :=
  (nearby (fineR n p.L.card + 3) H z.1 (val n z.2)).card ≤ 2^140

theorem heavy_bound (p : Plan n) (hc : H.card ≤ p.L.card) :
    prob (space n) (fun z => 0 ∈ z.2 ∧ ¬limit p H z) ≤ 1/64 := by
  unfold prob
  rw [expect_product]
  refine expect_le (powerset_nonempty _) fun x hx => ?_
  let r := fineR n p.L.card + 3
  let P := fun Y : G n => (2:ℕ)^140 < (nearby r H x Y).card
  apply le_trans _ ((on_layer 0 P).trans ?_)
  · exact prob_mono (fun y _ h => ⟨layer_odd h.1,lt_of_not_ge h.2⟩)
  let f := fun b : G n => ((nearby r H x (mult 0 b)).card : ℚ)
  have he : (𝔼 b, f b) ≤ (2:ℚ)^140 * (1/64) := by
    refine le_trans (alternative_mean p.fine_lt (mem_powerset.mp hx) H) ?_
    have ht : H.card ≤ 131 + (n-(fineR n p.L.card + 3)) := by
      have := p.half
      unfold fineR
      omega
    have hu : (2:ℚ)^H.card ≤ 2^131 * 2^(n-(fineR n p.L.card + 3)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) ht
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ (2:ℚ)/2^(n-(fineR n p.L.card + 3)))) 1) ?_
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
    norm_num
  refine le_trans (prob_mono ?_) (markov univ f (fun _ => by unfold f; positivity)
    (by positivity) he)
  intro b _ h
  unfold P at h
  unfold f
  exact_mod_cast h

end MiddleBit
