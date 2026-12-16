module

public import SixFifthsCost

/-! Section "Multiplicity at one common suffix", inequality (4). The
conclusion of Lemma "Comparison" is the structure `Comparison`. Together
with a bound on the odd-weighted multiplicity of hidden alternatives it
gives a lower bound on the number of residuals at the cut. All suffix
fibres are counted at once. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n W K : ℕ} {u v Hx Hy : Word}

/-- The data fixed in Lemma "Comparison": residual, suffix and label. -/
def key (n : ℕ) (u v : Word) (label : Pair → Word) (z : Pair) :=
  (row n u v z,z.1 ∩ u,z.2 ∩ v,label z)

/-- The visible digits of a pair: read digits outside the hidden sets. -/
def vis (n : ℕ) (u v Hx Hy : Word) (z : Pair) : Word × Word :=
  (z.1 ∩ ((range n \ u) \ Hx),z.2 ∩ ((range n \ v) \ Hy))

/-- The conclusion of Lemma "Comparison" at a cut with unread sets `u,v`
and hidden sets `Hx,Hy`: at least `2^(2n)/32` reference pairs with both
words odd, labels of at most 256 bits, at most `K` visible patterns for
fixed suffix, labels and residual, and inequality (3) between any two of
them with the same suffix, labels and residual. -/
structure Comparison (n W : ℕ) (u v Hx Hy : Word) (K : ℕ) where
  keep : Finset Pair
  sub : keep ⊆ space n
  large : 2^(2*n) ≤ 32 * keep.card
  odd : ∀ z ∈ keep, OddPair z
  label : Pair → Word
  label_sub : ∀ z, label z ⊆ range 256
  patterns : ∀ κ, ((keep.filter fun z => key n u v label z = κ).image (vis n u v Hx Hy)).card ≤ K
  near : ∀ z ∈ keep, ∀ z' ∈ keep, key n u v label z = key n u v label z' → Within (n := n) W z z'

/-- Outside the remaining hidden digits a pair is determined by its
suffix, its visible digits and the described digits. -/
theorem agree_outside {a b U Q H : Word} (ha : a ⊆ range n) (hb : b ⊆ range n)
    (h1 : a ∩ U = b ∩ U) (h2 : a ∩ ((range n \ U) \ H) = b ∩ ((range n \ U) \ H))
    (h3 : a ∩ Q = b ∩ Q) : b \ (H \ Q) = a \ (H \ Q) := by
  ext i
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hi,hiH⟩
    have hin : i ∈ range n := hb hi
    by_cases hU : i ∈ U
    · exact ⟨(agree_on h1 hU).mpr hi,hiH⟩
    by_cases hQ : i ∈ Q
    · exact ⟨(agree_on h3 hQ).mpr hi,hiH⟩
    have hH : i ∉ H := fun h => hiH ⟨h,hQ⟩
    exact ⟨(agree_on h2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hin,hU⟩,hH⟩)).mpr hi,hiH⟩
  · rintro ⟨hi,hiH⟩
    have hin : i ∈ range n := ha hi
    by_cases hU : i ∈ U
    · exact ⟨(agree_on h1 hU).mp hi,hiH⟩
    by_cases hQ : i ∈ Q
    · exact ⟨(agree_on h3 hQ).mp hi,hiH⟩
    have hH : i ∉ H := fun h => hiH ⟨h,hQ⟩
    exact ⟨(agree_on h2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hin,hU⟩,hH⟩)).mp hi,hiH⟩

/-- Markov's inequality for the multiplicity: few odd pairs have more than
`64 B` alternatives. -/
theorem few_heavy {B : ℕ} (hB : oddMean n W Hx Hy ≤ B) :
    64 * ((space n).filter fun z => OddPair z ∧ 64*B < (alts n W Hx Hy z).card).card ≤
      2^(2*n) := by
  set bad := (space n).filter fun z => OddPair z ∧ 64*B < (alts n W Hx Hy z).card
  have hsp : ((space n).card : ℚ) = 2^(2*n) := by
    rw [space,card_product,words,card_powerset,card_range]; push_cast; ring
  have hsum : ∑ z ∈ space n, flag (OddPair z) * ((alts n W Hx Hy z).card : ℚ) ≤
      2^(2*n) * B := by
    have := hB
    unfold oddMean at this
    rw [expect_eq_sum_div_card,hsp,div_le_iff₀ (by positivity),mul_comm] at this
    exact this
  have hbad : ∑ z ∈ bad, ((64*B + 1 : ℕ) : ℚ) ≤
      ∑ z ∈ space n, flag (OddPair z) * ((alts n W Hx Hy z).card : ℚ) := by
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun z _ _ => mul_nonneg (flag_nn _) (by positivity))
    obtain ⟨_,ho,hc⟩ := mem_filter.mp hz
    rw [show flag (OddPair z) = 1 by simp [flag,ho],one_mul]
    exact_mod_cast hc
  rw [sum_const,nsmul_eq_mul] at hbad
  have h := hbad.trans hsum
  have hn : (bad.card * (64*B+1) : ℕ) ≤ 2^(2*n) * B := by exact_mod_cast h
  by_cases hB0 : B = 0
  · subst hB0
    simp at hn
    simp [hn]
  have : 64*bad.card*B ≤ 2^(2*n)*B := by nlinarith
  exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero hB0)

/-- Inequality (4) in exponential form. The cost of the `q` described
digits `Qx ∪ Qy` is `2^q`, the residual count is `(rows n u v).card`. -/
theorem multiplicity {Qx Qy : Word} (c : Comparison n W u v Hx Hy K) {B : ℕ}
    (hB : oddMean n W (Hx \ Qx) (Hy \ Qy) ≤ B) :
    2^(2*n) ≤ 2^268 * B * K * 2^(Qx.card + Qy.card) * 2^(u.card + v.card) *
      (rows n u v).card := by
  have hbad := few_heavy hB
  set T := 64*B with hT
  set ret := c.keep.filter fun z => (alts n W (Hx \ Qx) (Hy \ Qy) z).card ≤ T
  have hret : 2^(2*n) ≤ 64 * ret.card := by
    have h1 : c.keep ⊆ ret ∪ (space n).filter fun z =>
        OddPair z ∧ T < (alts n W (Hx \ Qx) (Hy \ Qy) z).card := by
      intro z hz
      by_cases h : (alts n W (Hx \ Qx) (Hy \ Qy) z).card ≤ T
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨c.sub hz,c.odd z hz,by omega⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := c.large
    omega
  -- The keys of retained pairs.
  set keys := rows n u v ×ˢ u.powerset ×ˢ v.powerset ×ˢ (range 256).powerset
  have hmaps : ∀ z ∈ ret, key n u v c.label z ∈ keys := by
    intro z hz
    have hz' := c.sub (mem_filter.mp hz).1
    simp only [keys,key,mem_product,mem_powerset]
    exact ⟨mem_image_of_mem _ hz',inter_subset_right,inter_subset_right,c.label_sub z⟩
  have hfib : ∀ κ ∈ keys, (ret.filter fun z => key n u v c.label z = κ).card ≤
      T * (K * 2^(Qx.card + Qy.card)) := by
    intro κ _
    set S := ret.filter fun z => key n u v c.label z = κ
    set code := fun z : Pair => (vis n u v Hx Hy z,z.1 ∩ Qx,z.2 ∩ Qy)
    have hcode : ∀ z ∈ S, code z ∈ ((c.keep.filter fun z => key n u v c.label z = κ).image
        (vis n u v Hx Hy)) ×ˢ (Qx.powerset ×ˢ Qy.powerset) := by
      intro z hz
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      simp only [code,mem_product,mem_powerset]
      exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hz).1,hk⟩),
        inter_subset_right,inter_subset_right⟩
    have hcard := card_le_mul_card_image_of_maps_to hcode T (by
      intro w _
      set F := S.filter fun z => code z = w
      by_cases hF : F.Nonempty
      · obtain ⟨z,hzF⟩ := hF
        obtain ⟨hzS,hzw⟩ := mem_filter.mp hzF
        obtain ⟨hzr,hzk⟩ := mem_filter.mp hzS
        obtain ⟨hzk',hzT⟩ := mem_filter.mp hzr
        refine le_trans (card_le_card fun z' hz' => ?_) hzT
        obtain ⟨hz'S,hz'w⟩ := mem_filter.mp hz'
        obtain ⟨hz'r,hz'k⟩ := mem_filter.mp hz'S
        have hz'k' := (mem_filter.mp hz'r).1
        have hkey : key n u v c.label z = key n u v c.label z' := hzk.trans hz'k.symm
        have hcd : code z = code z' := hzw.trans hz'w.symm
        simp only [key,Prod.mk.injEq] at hkey
        simp only [code,vis,Prod.mk.injEq] at hcd
        obtain ⟨_,hsu,hsv,_⟩ := hkey
        obtain ⟨⟨hvx,hvy⟩,hqx,hqy⟩ := hcd
        have hsp := c.sub hzk'
        have hsp' := c.sub hz'k'
        have hx1 := mem_powerset.mp (mem_product.mp hsp).1
        have hy1 := mem_powerset.mp (mem_product.mp hsp).2
        have hx2 := mem_powerset.mp (mem_product.mp hsp').1
        have hy2 := mem_powerset.mp (mem_product.mp hsp').2
        refine mem_filter.mpr ⟨hsp',agree_outside hx1 hx2 hsu hvx hqx,
          agree_outside hy1 hy2 hsv hvy hqy,?_⟩
        exact c.near z hzk' z' hz'k' (hzk.trans hz'k.symm)
      · rw [not_nonempty_iff_eq_empty.mp hF,card_empty]
        exact Nat.zero_le _)
    refine hcard.trans (Nat.mul_le_mul_left _ ?_)
    rw [card_product,card_product,card_powerset,card_powerset,pow_add]
    exact Nat.mul_le_mul_right _ (c.patterns κ)
  have hall := card_le_mul_card_image_of_maps_to hmaps _ hfib
  have hkeys : keys.card = (rows n u v).card * 2^u.card * 2^v.card * 2^256 := by
    simp only [keys,card_product,card_powerset,card_range]
    ring
  rw [hkeys] at hall
  calc 2^(2*n) ≤ 64 * ret.card := hret
    _ ≤ 64 * (T * (K * 2^(Qx.card + Qy.card)) *
        ((rows n u v).card * 2^u.card * 2^v.card * 2^256)) := Nat.mul_le_mul_left _ hall
    _ = _ := by
      rw [hT,show 268 = 256 + 12 by norm_num,pow_add 2 256 12,pow_add 2 u.card v.card]
      generalize (2:ℕ)^256 = t
      ring

/-- Alternatives within a larger radius. -/
theorem oddMean_mono {W W' : ℕ} (hW : W ≤ W') (Hx Hy : Word) :
    oddMean n W Hx Hy ≤ oddMean n W' Hx Hy := by
  unfold oddMean
  refine expect_le_expect fun z _ => mul_le_mul_of_nonneg_left ?_ (flag_nn _)
  refine Nat.cast_le.mpr (card_le_card fun z' hz' => ?_)
  obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hz'
  exact mem_filter.mpr ⟨h1,h2,h3,lt_of_lt_of_le h4 (by omega)⟩

/-- One digit of slack: the radius at precision `p` is at most the radius
at precision `p+1` with `C` replaced by `C+1`. -/
theorem targetW_slack (n p C : ℕ) : targetW n p C ≤ targetW n (p+1) (C+1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Inequality (4) at a cut of an order: after reading `k` digits, the
number of residuals is at least `2^(k - q)` up to the constant. -/
theorem multiplicity_cut {π : Order n} {k : ℕ} (hk : k ≤ 2*n) {Qx Qy : Word}
    (c : Comparison n W (left π k) (right π k) Hx Hy K) {B : ℕ}
    (hB : oddMean n W (Hx \ Qx) (Hy \ Qy) ≤ B) :
    2^k ≤ 2^268 * B * K * 2^(Qx.card + Qy.card) *
      (rows n (left π k) (right π k)).card := by
  have h := multiplicity c hB
  rw [unread_card] at h
  have he : 2^(2*n) = 2^k * 2^(2*n-k) := by rw [← pow_add]; congr 1; omega
  rw [he] at h
  have hp : 0 < 2^(2*n-k) := by positivity
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (mul_right_comm _ _ _)) hp

theorem cost_nat {p C k lam c : ℕ} (h : lam ≤ p + c) :
    (1 + 2^(2*C+4+k) * 2^lam / 2^p : ℚ) ≤ ((1 + 2^(2*C+4+k+c) : ℕ) : ℚ) := by
  push_cast
  rw [add_le_add_iff_left,mul_div_assoc,pow_add _ (2*C+4+k) c]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Inequality (4) from a cost bound of the form of Lemma "Cost": if the
cost `λ` of the remaining hidden digits exceeds `p` by at most `c`, then
`log₂ R ≥ k - q - O_C(1)` at the cut after reading `k` digits. -/
theorem residuals_of_cost {π : Order n} {k p C k' lam c : ℕ} (hk : k ≤ 2*n) {Qx Qy : Word}
    (cmp : Comparison n (targetW n p C) (left π k) (right π k) Hx Hy K)
    (hcost : oddMean n (targetW n p C) (Hx \ Qx) (Hy \ Qy) ≤
      1 + 2^(2*C+4+k') * 2^lam / 2^p) (hlam : lam ≤ p + c) :
    2^k ≤ 2^268 * (1 + 2^(2*C+4+k'+c)) * K * 2^(Qx.card + Qy.card) *
      (rows n (left π k) (right π k)).card :=
  multiplicity_cut hk cmp (hcost.trans (cost_nat hlam))

/-! The hypotheses of the counting step in the shape used by the general
form of equation (4): a retained set, auxiliary data (labels and the
described digits), and visible digits. -/

/-- The retained references: at most `64 B` alternatives. -/
def retained (n W : ℕ) (Hx Hy : Word) (keep : Finset Pair) (B : ℕ) : Finset Pair :=
  keep.filter fun z => (alts n W Hx Hy z).card ≤ 64*B

/-- Labels together with the described digits. -/
def auxData (label : Pair → Word) (Qx Qy : Word) (z : Pair) : Word × Word × Word :=
  (label z,z.1 ∩ Qx,z.2 ∩ Qy)

theorem retained_subset {keep : Finset Pair} (hk : keep ⊆ space n) {B : ℕ} :
    retained n W Hx Hy keep B ⊆ space n := (filter_subset _ _).trans hk

/-- Markov: the retained references are at least a sixty-fourth of all pairs. -/
theorem retained_large {Qx Qy : Word} (c : Comparison n W u v Hx Hy K) {B : ℕ}
    (hB : oddMean n W (Hx \ Qx) (Hy \ Qy) ≤ B) :
    2^(2*n) ≤ 64 * (retained n W (Hx \ Qx) (Hy \ Qy) c.keep B).card := by
  have hbad := few_heavy hB
  have h1 : c.keep ⊆ retained n W (Hx \ Qx) (Hy \ Qy) c.keep B ∪
      (space n).filter fun z => OddPair z ∧ 64*B < (alts n W (Hx \ Qx) (Hy \ Qy) z).card := by
    intro z hz
    by_cases h : (alts n W (Hx \ Qx) (Hy \ Qy) z).card ≤ 64*B
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨c.sub hz,c.odd z hz,by omega⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := c.large
  omega

/-- At one suffix the auxiliary data take at most `2^(q+256)` values. Here
`suf` is any map constant on a suffix class. -/
theorem aux_card {Qx Qy : Word} (c : Comparison n W u v Hx Hy K) {B : ℕ} {z : Pair}
    (suf : Pair → Pair) :
    (((retained n W (Hx \ Qx) (Hy \ Qy) c.keep B).filter fun z' => suf z' = suf z).image
      (auxData c.label Qx Qy)).card ≤ 2^(Qx.card + Qy.card + 256) := by
  have hcard : ((range 256).powerset ×ˢ Qx.powerset ×ˢ Qy.powerset).card =
      2^(Qx.card + Qy.card + 256) := by
    rw [card_product,card_product,card_powerset,card_powerset,card_powerset,card_range,
      pow_add,pow_add]
    ring
  refine le_trans (card_le_card (image_subset_iff.mpr fun z' _ => ?_)) hcard.le
  simp only [auxData,mem_product,mem_powerset]
  exact ⟨c.label_sub z',inter_subset_right,inter_subset_right⟩

/-- At one suffix, residual and auxiliary datum the visible digits take at
most `K` values. -/
theorem vis_card {Qx Qy : Word} (c : Comparison n W u v Hx Hy K) {B : ℕ} {z : Pair}
    {suf : Pair → Pair} (hsuf : ∀ a b : Pair, suf a = suf b →
      a.1 ∩ u = b.1 ∩ u ∧ a.2 ∩ v = b.2 ∩ v) :
    (((retained n W (Hx \ Qx) (Hy \ Qy) c.keep B).filter fun z' =>
        suf z' = suf z ∧ row n u v z' = row n u v z ∧
        auxData c.label Qx Qy z' = auxData c.label Qx Qy z).image
      (vis n u v Hx Hy)).card ≤ K := by
  refine le_trans (card_le_card (image_subset_image fun z' hz' => ?_))
    (c.patterns (key n u v c.label z))
  obtain ⟨hz',hs,hr,ha⟩ := mem_filter.mp hz'
  obtain ⟨hs1,hs2⟩ := hsuf _ _ hs
  simp only [auxData,Prod.mk.injEq] at ha
  exact mem_filter.mpr ⟨(mem_filter.mp hz').1,by simp only [key,hr,hs1,hs2,ha.1]⟩

/-- Each class with suffix, residual, auxiliary datum and visible digits
fixed has at most `64 B` members. -/
theorem class_card {Qx Qy : Word} (c : Comparison n W u v Hx Hy K) {B : ℕ} {z : Pair}
    {suf : Pair → Pair} (hsuf : ∀ a b : Pair, suf a = suf b →
      a.1 ∩ u = b.1 ∩ u ∧ a.2 ∩ v = b.2 ∩ v)
    (hz : z ∈ retained n W (Hx \ Qx) (Hy \ Qy) c.keep B) :
    ((retained n W (Hx \ Qx) (Hy \ Qy) c.keep B).filter fun z' =>
      suf z' = suf z ∧ row n u v z' = row n u v z ∧
      auxData c.label Qx Qy z' = auxData c.label Qx Qy z ∧
      vis n u v Hx Hy z' = vis n u v Hx Hy z).card ≤ 64*B := by
  obtain ⟨hzk,hzT⟩ := mem_filter.mp hz
  refine le_trans (card_le_card fun z' hz' => ?_) hzT
  obtain ⟨hz'r,hs,hr,ha,hvis⟩ := mem_filter.mp hz'
  have hz'k := (mem_filter.mp hz'r).1
  obtain ⟨hs1,hs2⟩ := hsuf _ _ hs
  simp only [auxData,Prod.mk.injEq] at ha
  simp only [vis,Prod.mk.injEq] at hvis
  have hsp := c.sub hzk
  have hsp' := c.sub hz'k
  have hx1 := mem_powerset.mp (mem_product.mp hsp).1
  have hy1 := mem_powerset.mp (mem_product.mp hsp).2
  have hx2 := mem_powerset.mp (mem_product.mp hsp').1
  have hy2 := mem_powerset.mp (mem_product.mp hsp').2
  refine mem_filter.mpr ⟨hsp',agree_outside hx1 hx2 hs1.symm hvis.1.symm ha.2.1.symm,
    agree_outside hy1 hy2 hs2.symm hvis.2.symm ha.2.2.symm,?_⟩
  exact c.near z hzk z' hz'k (by simp only [key,hr,hs1,hs2,ha.1])

end SixFifths
