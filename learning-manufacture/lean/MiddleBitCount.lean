module

public import MiddleBitVisible
public import Mathlib.Data.Fintype.BigOperators

/-! Retain inputs before fixing the suffix. Counting all suffix fibres
at once gives the same estimate as choosing the largest one. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {n j : ℕ} {u v X Y H J : Word} {p : Plan n}

def retained (p : Plan n) (X Y H J : Word) (z : Pair) : Prop :=
  Good p X Y z ∧ limit p H z ∧ limit p J z.swap

theorem retained_card (p : Plan n) (hx : X ⊆ range n) (hy : Y ⊆ range n)
    (hc : X.card ≤ 24) (hd : Y.card ≤ 24) (hh : H.card ≤ p.L.card) (hj : J.card ≤ p.L.card) :
    2^(n+n) ≤ 32*((space n).filter (retained p X Y H J)).card := by
  let A := fun z : Pair => 0 ∈ z.2 ∧ ¬limit p H z
  let B := fun z : Pair => 0 ∈ z.1 ∧ ¬limit p J z.swap
  have ha : prob (space n) A ≤ 1/64 := heavy_bound p hh
  have hb : prob (space n) B ≤ 1/64 :=
    (swap_prob (fun z => 0 ∈ z.2 ∧ ¬limit p J z)).le.trans (heavy_bound p hj)
  have he : prob (space n) (Good p X Y) ≤ prob (space n) (retained p X Y H J) +
      (prob (space n) A + prob (space n) B) := by
    refine le_trans (prob_mono ?_) ((union_two _ _ _).trans (add_le_add_right
      (union_two _ A B) _))
    intro z _ h
    by_cases h₁ : limit p H z
    · by_cases h₂ : limit p J z.swap
      · exact Or.inl ⟨h,h₁,h₂⟩
      exact Or.inr (.inr ⟨h.oddX,h₂⟩)
    exact Or.inr (.inl ⟨h.oddY,h₁⟩)
  have ht : 1/32 ≤ prob (space n) (retained p X Y H J) := by
    linarith [good_mass p hx hy hc hd]
  unfold prob at ht
  rw [flag_avg,card_product,card_powerset,card_range,← pow_add,
    div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (32:ℚ)] at ht
  exact_mod_cast ht

private theorem group_bound (p : Plan n) (s : Finset Pair) (f : Pair → Pair)
    (hf : Function.Injective f) (hj : J.card ≤ j+1)
    (hb : ∀ z ∈ s, (f z).1 ⊆ range n ∧ limit p H (f z))
    (he : ∀ z ∈ s, ∀ z' ∈ s,
      (f z).1 \ H = (f z').1 \ H ∧ (f z).2 \ J = (f z').2 \ J ∧
      |gap (product n (f z)) (product n (f z'))| < 4*((2:ℤ)^fineR n p.L.card)) :
    s.card ≤ 2^140 * 2^(j+1) := by
  let key := fun z => (f z).2 ∩ J
  have hc : J.powerset.card ≤ 2^(j+1) := by
    rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hj
  refine le_trans (card_le_mul_card_image_of_maps_to (f := key) (t := J.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right) (2^140) ?_) (Nat.mul_le_mul_left _ hc)
  intro k _
  let a := s.filter (fun z => key z = k)
  rcases a.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · change a.card ≤ _
    rw [h,card_empty]; omega
  obtain ⟨hm,hk⟩ := mem_filter.mp hz
  have eq (z' : Pair) (hz' : z' ∈ a) : (f z').2 = (f z).2 := by
    obtain ⟨hm',hk'⟩ := mem_filter.mp hz'
    have h₁ : (f z').2 ∩ J = (f z).2 ∩ J := hk'.trans hk.symm
    calc
      _ = (f z').2 \ J ∪ ((f z').2 ∩ J) := (split_word _ _).symm
      _ = _ := by rw [(he z' hm' z hm).2.1,h₁,split_word]
  refine le_trans (card_le_card_of_injOn (fun z' => (f z').1) ?_ ?_) (hb z hm).2
  · intro z' hz'
    obtain ⟨hm',_⟩ := mem_filter.mp hz'
    obtain ⟨ho,_,hg⟩ := he z hm z' hm'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hb _ hm').1,ho.symm⟩,?_⟩
    have hh := near_of_gap (r := fineR n p.L.card+3) (a := product n (f z))
      (b := product n (f z')) (by
        rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
        linarith only [hg,show (0:ℤ) < 2^fineR n p.L.card by positivity])
    unfold product at hh
    rw [eq z' hz',← sub_mul,mul_comm] at hh
    exact hh
  intro b h₁ c h₂ h₃
  exact hf (Prod.ext h₃ ((eq b h₁).trans (eq c h₂).symm))

def code (p : Plan n) (u v X Y : Word) (z : Pair) :=
  (row n u v z,z.1 ∩ u,z.2 ∩ v,label p (val n z.2),
    stamps n p.L.card Y z.1,stamps n p.L.card X z.2)

private theorem fibre_bound (p : Plan n) (hl : p.L ⊆ u)
    (hx : Covers n p.L.card u X) (hy : Covers n p.L.card v Y)
    (hh : H = hidden n p.L.card u v) (hj : J = hidden n p.L.card v u)
    (hs : min H.card J.card ≤ j+1) (s : Finset Pair)
    (hr : ∀ z ∈ s, z ∈ space n ∧ retained p X Y H J z)
    (hc : ∀ z ∈ s, ∀ z' ∈ s, code p u v X Y z = code p u v X Y z') :
    s.card ≤ 2^140 * 2^(j+1) := by
  have he (z : Pair) (hz : z ∈ s) (z' : Pair) (hz' : z' ∈ s) :
      z.1 \ H = z'.1 \ H ∧ z.2 \ J = z'.2 \ J ∧
      |gap (product n z) (product n z')| < 4*((2:ℤ)^fineR n p.L.card) := by
    have heq := hc z hz z' hz'
    simp only [code,Prod.mk.injEq] at heq
    obtain ⟨hrow,ha,hb,hc',hd,he'⟩ := heq
    have ht : Together p u v X Y z z' :=
      ⟨⟨ha,hb,hrow⟩,hc',(hr z hz).2.1,(hr z' hz').2.1⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hr z hz).1
    obtain ⟨h₃,h₄⟩ := mem_product.mp (hr z' hz').1
    rw [hh,hj]
    exact ⟨outside_hidden p hy (mem_powerset.mp h₁) (mem_powerset.mp h₃) ha
      (fun _ hi => ht.closeX hl hy.1 hi) hd,
      outside_hidden p hx (mem_powerset.mp h₂) (mem_powerset.mp h₄) hb
        (fun _ hi => ht.closeY hl hx.1 hi) he',ht.base hl⟩
  by_cases h : J.card ≤ j+1
  · exact group_bound (H := H) p s id Function.injective_id h
      (fun z hz => ⟨mem_powerset.mp (mem_product.mp (hr z hz).1).1,(hr z hz).2.2.1⟩) he
  refine group_bound (H := J) (J := H) p s Prod.swap (fun _ _ h => by
    simpa using congrArg Prod.swap h) (by omega)
    (fun z hz => ⟨mem_powerset.mp (mem_product.mp (hr z hz).1).2,(hr z hz).2.2.2⟩) ?_
  intro z hz z' hz'
  obtain ⟨ha,hb,hc'⟩ := he z hz z' hz'
  exact ⟨hb,ha,by simpa only [product,Prod.fst_swap,Prod.snd_swap,mul_comm] using hc'⟩

private theorem tag_count (Q : Word) :
    (univ : Finset (Q → Tag)).card = 2^(135*Q.card) := by
  rw [card_univ,Fintype.card_fun,Fintype.card_coe]
  have h : Fintype.card Tag = 2^135 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    decide
  rw [h,pow_mul]

private theorem count_arithmetic {a b s x y R : ℕ} (h : j+a+b = n)
    (hs : s ≤ 12) (hx : x ≤ 24) (hy : y ≤ 24)
    (hcount : 2^(n+n) ≤ 32 * (2^140 * 2^(j+1) *
      (R * (2^a * (2^b * (2^s * (2^(135*y) * 2^(135*x)))))))) :
    2^n ≤ R * 2^6638 := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^n by positivity)
  rw [← pow_add]
  refine hcount.trans ?_
  let k := 5 + (140+(j+1)) + (a+(b+(s+(135*y+135*x))))
  calc
    _ = R * 2^k := by
      unfold k
      rw [show (32:ℕ) = 2^5 by decide]
      simp only [pow_add]
      ac_rfl
    _ ≤ R * 2^(n+6638) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by unfold k; omega))
    _ = _ := by rw [pow_add,mul_left_comm R]

/-- Count distinct residuals with the free set in the first factor. -/
theorem rows_of_plan (p : Plan n) (hl : p.L ⊆ u) (h : Cut n j p.L.card u v) :
    2^n ≤ (rows n u v).card * 2^6638 := by
  obtain ⟨X,hx⟩ := make_probes h.left_lt h.third
  obtain ⟨Y,hy⟩ := make_probes h.right_lt h.third
  let H := hidden n p.L.card u v
  let J := hidden n p.L.card v u
  let s := (space n).filter (retained p X Y H J)
  let t := rows n u v ×ˢ u.powerset ×ˢ v.powerset ×ˢ p.S.powerset ×ˢ
    (univ : Finset (Y → Tag)) ×ˢ (univ : Finset (X → Tag))
  have hc : s.card ≤ 2^140 * 2^(j+1) * t.card := by
    refine card_le_mul_card_image_of_maps_to (f := code p u v X Y) ?_ _ ?_
    · intro z hz
      have hrow : row n u v z ∈ rows n u v := mem_image_of_mem _ (mem_filter.mp hz).1
      have hlab : label p (val n z.2) ⊆ p.S := filter_subset _ _
      simp [t,code,hrow,hlab]
    intro b _
    refine fibre_bound p hl hx hy rfl rfl h.few _ ?_ ?_
    · exact fun _ hz => mem_filter.mp (mem_filter.mp hz).1
    exact fun _ hz _ hz' => (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
  have hb : 2^(n+n) ≤ 32*s.card :=
    retained_card p (hx.1.trans h.left_lt) (hy.1.trans h.right_lt) hx.2.1 hy.2.1
      (max_le_iff.mp h.bound).1 (max_le_iff.mp h.bound).2
  unfold t at hc
  simp only [card_product,card_powerset,tag_count] at hc
  exact count_arithmetic h.size p.sc hx.2.1 hy.2.1 (hb.trans (Nat.mul_le_mul_left _ hc))

theorem rows_swap (n : ℕ) (u v : Word) : (rows n v u).card ≤ (rows n u v).card := by
  apply card_le_card_of_injOn (fun f b => f (Prod.swap b))
  · intro f hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    have hm : z.swap ∈ space n := mem_product.mpr (mem_product.mp hz).symm
    refine mem_image.mpr ⟨z.swap,hm,?_⟩
    funext b
    simp [row,product,mul_comm]
  intro f _ g _ he
  funext b
  exact congrFun he b.swap

private theorem rows_of_cut {t : ℕ} (hn : 2048 ≤ n) (h : Cut n j t u v) (hu : t ≤ u.card) :
    2^n ≤ (rows n u v).card * 2^6638 := by
  obtain ⟨L,hs,hl⟩ := exists_subset_card_eq hu
  have he := h.third
  have ht := h.width
  unfold span at ht
  obtain ⟨p,hp⟩ := plan_exists hn (hs.trans h.left_lt) (by omega) (by omega)
  exact rows_of_plan p (hp.symm ▸ hs) (by rwa [hp,hl])

private theorem one_suffices {R k : ℕ} (h : n ≤ k) (hp : 0 < R) : 2^n ≤ R*2^k :=
  le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.le_mul_of_pos_left _ hp)

/-- Theorem 1 in denominator-free form. The cut is a prefix of the
given order, and row equality is extensional equality on all completions. -/
theorem middle_bit_rows (hn : 1 ≤ n) (π : Order n) :
    ∃ h ≤ 2*n, 2^n ≤ (rows n (left π h) (right π h)).card * 2^6638 := by
  by_cases hn' : 2048 ≤ n
  · obtain ⟨j,t,h⟩ := cut (by omega) π
    have hs := h.size
    refine ⟨n+j,by omega,?_⟩
    have he := h.width
    unfold span at he
    by_cases ha : t ≤ (left π (n+j)).card
    · exact rows_of_cut hn' h ha
    refine le_trans (rows_of_cut (j := j) (t := t) hn' ?_ (by omega))
      (Nat.mul_le_mul_right _ (rows_swap _ _ _))
    exact ⟨h.right_lt,h.left_lt,by omega,by rw [span,max_comm]; exact he,h.third,
      by rw [min_comm]; exact h.few,by rw [max_comm]; exact h.bound⟩
  refine ⟨0,by omega,?_⟩
  have hp : (rows n (left π 0) (right π 0)).Nonempty :=
    ((powerset_nonempty _).product (powerset_nonempty _)).image _
  exact one_suffices (by omega) hp.card_pos

end MiddleBit
