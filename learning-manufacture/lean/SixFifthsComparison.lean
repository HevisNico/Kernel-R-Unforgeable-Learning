module

public import SixFifthsBins
public import SixFifthsRetain

/-! Lemma "Comparison" (recovery.tex, le:compare). The probes, starts and
marked digits are chosen in 256 blocks per word. The retained references
have both words `3 mod 4`, pass both targets for every pattern on the
marked digits in the base section and in every probe section, and pass
the coarse tests. Two retained references with equal suffix, labels and
residual satisfy (3) in every tested section, which bounds the visible
patterns through the bins of the probes. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n q m : ℕ} {u v X Y : Word}

/-- The choices made before the draw: probes `Qx ⊆ u`, `Qy ⊆ v` (two per
block), starts `Sx`, `Sy` (one per block) and marked digits `Tx`, `Ty`
(two per block) of the free sets, with blocks of length `m`. -/
structure Setup (n q m : ℕ) (u v X Y : Word) where
  Qx : Word
  Qy : Word
  Sx : Word
  Tx : Word
  Sy : Word
  Ty : Word
  qx : Qx ⊆ u
  qy : Qy ⊆ v
  qxc : Qx.card ≤ 512
  qyc : Qy.card ≤ 512
  covx : ∀ i ∈ u, ∀ k, sees n q i k → ∃ j ∈ Qx, sees n q j k
  covy : ∀ i ∈ v, ∀ k, sees n q i k → ∃ j ∈ Qy, sees n q j k
  sx : Sx ⊆ X
  tx : Tx ⊆ X
  sxc : Sx.card ≤ 256
  txc : Tx.card ≤ 512
  selx : ∀ (c : G n) (A : ℤ), 0 ≤ A → 2 * (2:ℤ)^m * A < ↑(2^n : ℕ) →
    (∀ i ∈ Sx, SmallAt c A i) →
    weight (coef c) X ≤ 2*256*(2:ℤ)^m*A ∧ 4 * weight (coef c) (X \ Tx) ≤ weight (coef c) X
  sy : Sy ⊆ Y
  ty : Ty ⊆ Y
  syc : Sy.card ≤ 256
  tyc : Ty.card ≤ 512
  sely : ∀ (c : G n) (A : ℤ), 0 ≤ A → 2 * (2:ℤ)^m * A < ↑(2^n : ℕ) →
    (∀ i ∈ Sy, SmallAt c A i) →
    weight (coef c) Y ≤ 2*256*(2:ℤ)^m*A ∧ 4 * weight (coef c) (Y \ Ty) ≤ weight (coef c) Y

theorem setup_exists (hu : u ⊆ range n) (hv : v ⊆ range n) (hX : X ⊆ u) (hY : Y ⊆ v)
    (hm : n/256 ≤ q) : Nonempty (Setup n q (n/256+1) u v X Y) := by
  have hr : range n ⊆ range (256*(n/256+1)) := range_mono (by omega)
  obtain ⟨Qx,hqx,hqxc,covx⟩ := probes (k := 256) (hu.trans hr) (show n/256+1 ≤ q+1 by omega) n
  obtain ⟨Qy,hqy,hqyc,covy⟩ := probes (k := 256) (hv.trans hr) (show n/256+1 ≤ q+1 by omega) n
  obtain ⟨Sx,hsx,Tx,htx,hsxc,htxc,selx⟩ := select (k := 256) (hX.trans (hu.trans hr)) n
  obtain ⟨Sy,hsy,Ty,hty,hsyc,htyc,sely⟩ := select (k := 256) (hY.trans (hv.trans hr)) n
  exact ⟨⟨Qx,Qy,Sx,Tx,Sy,Ty,hqx,hqy,hqxc,hqyc,covx,covy,hsx,htx,hsxc,htxc,selx,
    hsy,hty,hsyc,htyc,sely⟩⟩

namespace Setup

variable (st : Setup n q m u v X Y)

/-- The sections: the base section and one section per probe outside the
free sets, obtained by flipping it. -/
def flips : Finset (Option (Bool × ℕ)) :=
  insert none ((st.Qx \ X).image (fun i => some (false,i)) ∪
    (st.Qy \ Y).image (fun j => some (true,j)))

/-- The target tests: every section, every pattern prescribed on the
marked digits. -/
def specs : Finset Spec :=
  (st.flips ×ˢ (st.Tx.powerset ×ˢ st.Ty.powerset)).image
    (fun x => (⟨x.1,st.Tx,st.Ty,x.2.1,x.2.2⟩ : Spec))

/-- The second words of the coarse tests: the reference, flipped at a
probe outside the free sets, or flipped at a start of the second word. -/
def mults : Finset (Option ℕ) := insert none (((st.Qy \ Y) ∪ st.Sy).image some)

/-- The rank of an element in a finite set. -/
def rank (S : Word) (i : ℕ) : ℕ := (S.filter (· < i)).card

/-- The labels: the half circle of `2^i y` at each start `i` of the first
word, indexed by the rank of the start. -/
def label (z : Pair) : Word :=
  (st.Sx.filter fun i => high ((2:G n)^i * val n z.2)).image (rank st.Sx)

/-- Retained references. -/
def Keep (W e : ℕ) (z : Pair) : Prop :=
  ((Mod4 z.1 ∧ Mod4 z.2) ∧ ∀ s ∈ st.specs, ∀ t : Bool, ¬ Missed n W X Y s t z) ∧
    CoarseAll n e X st.Sx st.mults z.2

theorem flips_card : st.flips.card ≤ 1025 := by
  refine (card_insert_le _ _).trans ?_
  have h1 := card_image_le (s := st.Qx \ X) (f := fun i => some (false,i))
  have h2 := card_image_le (s := st.Qy \ Y) (f := fun j => some (true,j))
  have h3 := card_le_card (sdiff_subset : st.Qx \ X ⊆ st.Qx)
  have h4 := card_le_card (sdiff_subset : st.Qy \ Y ⊆ st.Qy)
  have h5 := card_union_le ((st.Qx \ X).image (fun i => some (false,i)))
    ((st.Qy \ Y).image (fun j => some (true,j)))
  have := st.qxc
  have := st.qyc
  omega

theorem specs_card : 128 * st.specs.card ≤ 2^4000 := by
  set a := st.Tx.card + st.Ty.card
  have h1 : st.specs.card ≤ 1025 * 2^a := by
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_powerset,card_powerset,← pow_add]
    exact Nat.mul_le_mul_right _ st.flips_card
  have ha : a ≤ 1024 := by have := st.txc; have := st.tyc; omega
  have h2 : 128 * st.specs.card ≤ 2^(18+a) := by
    rw [pow_add]
    calc 128 * st.specs.card ≤ 128 * 1025 * 2^a := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ h1
      _ ≤ 2^18 * 2^a := Nat.mul_le_mul_right _ (by norm_num)
  have h3 : ∀ k : ℕ, 18 + a ≤ k → 2^(18+a) ≤ 2^k := fun k hk => Nat.pow_le_pow_right two_pos hk
  exact h2.trans (h3 4000 (by omega))

theorem mults_card : st.mults.card ≤ 769 := by
  refine (card_insert_le _ _).trans ?_
  have h1 := card_image_le (s := (st.Qy \ Y) ∪ st.Sy) (f := some)
  have h2 := card_union_le (st.Qy \ Y) st.Sy
  have h3 := card_le_card (sdiff_subset : st.Qy \ Y ⊆ st.Qy)
  have := st.qyc
  have := st.syc
  omega

theorem specs_adm : ∀ s ∈ st.specs, s.Admissible u v X Y := by
  intro s hs
  obtain ⟨⟨f,τ,τ'⟩,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hf,hτ⟩ := mem_product.mp hx
  obtain ⟨hτ,hτ'⟩ := mem_product.mp hτ
  have hf' : f = none ∨ (∃ i ∈ st.Qx \ X, f = some (false,i)) ∨
      (∃ j ∈ st.Qy \ Y, f = some (true,j)) := by
    rcases mem_insert.mp hf with h | h
    · exact Or.inl h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact Or.inr (Or.inl ⟨i,hi,rfl⟩)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨j,hj,rfl⟩)
  refine ⟨fun i hi => ?_,fun j hj => ?_,st.tx,st.ty,?_,mem_powerset.mp hτ,mem_powerset.mp hτ'⟩
  · change f = some (false,i) at hi
    rcases hf' with h | ⟨i',hi',h⟩ | ⟨j',hj',h⟩
    · rw [h] at hi; cases hi
    · rw [h] at hi
      cases hi
      exact ⟨st.qx (mem_sdiff.mp hi').1,(mem_sdiff.mp hi').2⟩
    · rw [h] at hi; cases hi
  · change f = some (true,j) at hj
    rcases hf' with h | ⟨i',hi',h⟩ | ⟨j',hj',h⟩
    · rw [h] at hj; cases hj
    · rw [h] at hj; cases hj
    · rw [h] at hj
      cases hj
      exact ⟨st.qy (mem_sdiff.mp hj').1,(mem_sdiff.mp hj').2⟩
  · change st.Tx.card + st.Ty.card ≤ 1024
    have := st.txc
    have := st.tyc
    omega

theorem rank_lt {S : Word} {i : ℕ} (hi : i ∈ S) : rank S i < S.card :=
  card_lt_card (filter_ssubset.mpr ⟨i,hi,lt_irrefl i⟩)

theorem rank_inj {S : Word} {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (h : rank S i = rank S j) :
    i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have : rank S i < rank S j := by
      refine card_lt_card ⟨fun k hk => ?_,fun hsub => ?_⟩
      · obtain ⟨hk,hki⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hki.trans hl⟩
      · have := hsub (mem_filter.mpr ⟨hi,hl⟩)
        exact lt_irrefl i (mem_filter.mp this).2
    omega
  · have : rank S j < rank S i := by
      refine card_lt_card ⟨fun k hk => ?_,fun hsub => ?_⟩
      · obtain ⟨hk,hkj⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hkj.trans hl⟩
      · have := hsub (mem_filter.mpr ⟨hj,hl⟩)
        exact lt_irrefl j (mem_filter.mp this).2
    omega

theorem label_sub (z : Pair) : st.label z ⊆ range 256 := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr ((rank_lt (mem_filter.mp hi).1).trans_le st.sxc)

theorem label_eq {z z' : Pair} (h : st.label z = st.label z') {i : ℕ} (hi : i ∈ st.Sx) :
    high ((2:G n)^i * val n z.2) ↔ high ((2:G n)^i * val n z'.2) := by
  have key : ∀ {a b : Pair}, st.label a = st.label b →
      high ((2:G n)^i * val n a.2) → high ((2:G n)^i * val n b.2) := by
    intro a b hab ha
    have hm : rank st.Sx i ∈ st.label b := by
      rw [← hab]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,ha⟩)
    obtain ⟨i',hi',he⟩ := mem_image.mp hm
    obtain ⟨hi's,hb⟩ := mem_filter.mp hi'
    rwa [rank_inj hi's hi he] at hb
  exact ⟨key h,key h.symm⟩

end Setup

/-! Sections. -/

/-- A flip of a digit inside the unread sets. -/
def Inside (u v : Word) (f : Option (Bool × ℕ)) : Prop :=
  (∀ i, f = some (false,i) → i ∈ u) ∧ (∀ j, f = some (true,j) → j ∈ v)

/-- The second-word part of a flip. -/
def mOf : Option (Bool × ℕ) → Option ℕ
  | some (true,j) => some j
  | _ => none

theorem toggle_out' {i : ℕ} {x : Word} (hi : i ∈ u) : toggle i x \ u = x \ u := by
  ext j
  by_cases he : j = i <;> simp [mem_toggle,he,hi]

theorem toggle_in' {i : ℕ} {x y : Word} (h : x ∩ u = y ∩ u) :
    toggle i x ∩ u = toggle i y ∩ u := by
  ext j
  by_cases hj : j ∈ u
  · simp [mem_toggle,hj,agree_on h hj]
  simp [hj]

theorem flip_out {f : Option (Bool × ℕ)} (hf : Inside u v f) (z : Pair) :
    (applyFlip f z).1 \ u = z.1 \ u ∧ (applyFlip f z).2 \ v = z.2 \ v := by
  match f with
  | none => exact ⟨rfl,rfl⟩
  | some (false,i) => exact ⟨toggle_out' (hf.1 i rfl),rfl⟩
  | some (true,j) => exact ⟨rfl,toggle_out' (hf.2 j rfl)⟩

theorem flip_base {f : Option (Bool × ℕ)} {z z' : Pair} (hs1 : z.1 ∩ u = z'.1 ∩ u)
    (hs2 : z.2 ∩ v = z'.2 ∩ v) :
    base u v (applyFlip f z) = base u v (applyFlip f z') := by
  match f with
  | none => simp only [applyFlip,base,hs1,hs2]
  | some (false,i) => simp only [applyFlip,flipX,base,toggle_in' hs1,hs2]
  | some (true,j) => simp only [applyFlip,flipY,base,hs1,toggle_in' hs2]

theorem flip_snd (f : Option (Bool × ℕ)) (z : Pair) : (applyFlip f z).2 = tog (mOf f) z.2 := by
  match f with
  | none => rfl
  | some (false,i) => rfl
  | some (true,j) => rfl

theorem flip_suffix {f : Option (Bool × ℕ)} (hf : Inside u v f) {z z' : Pair}
    (hs1 : z.1 ∩ u = z'.1 ∩ u) (hs2 : z.2 ∩ v = z'.2 ∩ v) :
    (applyFlip f z).1 ∩ u = (applyFlip f z').1 ∩ u ∧ (applyFlip f z).2 ∩ v = (applyFlip f z').2 ∩ v := by
  match f with
  | none => exact ⟨hs1,hs2⟩
  | some (false,i) => exact ⟨toggle_in' hs1,hs2⟩
  | some (true,j) => exact ⟨hs1,toggle_in' hs2⟩

theorem inside_none : Inside u v none := ⟨fun _ h => (by cases h),fun _ h => (by cases h)⟩

theorem inside_x {i : ℕ} (hi : i ∈ u) : Inside u v (some (false,i)) := by
  refine ⟨fun i' h => ?_,fun j h => ?_⟩
  · simp only [Option.some.injEq,Prod.mk.injEq,true_and] at h
    rw [← h]
    exact hi
  · simp at h

theorem inside_y {j : ℕ} (hj : j ∈ v) : Inside u v (some (true,j)) := by
  refine ⟨fun i h => ?_,fun j' h => ?_⟩
  · simp at h
  · simp only [Option.some.injEq,Prod.mk.injEq,true_and] at h
    rw [← h]
    exact hj

theorem Setup.flips_spec (st : Setup n q m u v X Y) {f : Option (Bool × ℕ)} (hf : f ∈ st.flips) :
    Inside u v f ∧ mOf f ∈ st.mults := by
  rcases mem_insert.mp hf with h | h
  · subst h; exact ⟨inside_none,mem_insert_self _ _⟩
  rcases mem_union.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨inside_x (st.qx (mem_sdiff.mp hi).1),mem_insert_self _ _⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨inside_y (st.qy (mem_sdiff.mp hj).1),
      mem_insert_of_mem (mem_image_of_mem _ (mem_union_left _ hj))⟩

/-- The coarse tests of a retained reference give the discrepancy bounds
in every section whose second word is one of the tested multipliers. -/
theorem disc_at {e : ℕ} (he : e + 1 ≤ n) {S : Word} {Ms : Finset (Option ℕ)} {z w : Pair}
    (hz : CoarseAll n e X S Ms z.2) (hX : X ⊆ u) (hY : Y ⊆ v)
    (h1 : w.1 \ u = z.1 \ u) (h2 : w.2 \ v = z.2 \ v) {m : Option ℕ} (hm : m ∈ Ms)
    (hw : w.2 = tog m z.2) :
    Discrepancy X.powerset (fun P => F n u v z (subX X (base u v w) P)) (1/2^e) ∧
      ∀ i ∈ S, Discrepancy (X.erase i).powerset
        (fun P => F n u v z (subX X (base u v w) P)) (1/2^e) := by
  have hok := hz m hm
  rw [← hw] at hok
  exact disc_of_coarse he hok (val n w.2 * val n (w.1 \ X))
    (fun P hP => F_affine h1 h2 hX hY hP)

theorem key_eq {label : Pair → Word} {z z' : Pair}
    (hk : key n u v label z = key n u v label z') :
    row n u v z = row n u v z' ∧ z.1 ∩ u = z'.1 ∩ u ∧ z.2 ∩ v = z'.2 ∩ v ∧ label z = label z' := by
  simpa [key] using hk

theorem coef_cast (c : G n) (s : ℕ) : ((coef c s : ℤ) : G n) = 2^s * c := by
  rw [coef,ZMod.coe_valMinAbs,mul_comm]

/-- Inequality (3) for two retained references with equal key, on every
common pattern of both words, in the base section and in every probe
section. -/
theorem Setup.class_bounds (st : Setup n q m u v X Y) (hF : FreeSets n u v X Y) {W e : ℕ}
    (he : e + 1 ≤ n)
    (hs1 : 2 * (2:ℤ)^m * 2^(n-e+1) < ↑(2^n : ℕ))
    (hs2 : 2 * (2:ℤ)^m * (4 * ((512 * 2^m * 2^(n-e+1) : ℕ) : ℤ) + 6 * 2^(n-e)) < ↑(2^n : ℕ))
    (h3 : 3 * (3 * (512 * 2^m * 2^(n-e+1)) + 3 * 2^(n-e) +
      2 * (512 * 2^m * (4 * (512 * 2^m * 2^(n-e+1)) + 6 * 2^(n-e)))) ≤ 2^n)
    (hW : 6 * W ≤ 2^n)
    {z z' : Pair} (hz : st.Keep W e z) (hz' : st.Keep W e z')
    (hk : key n u v st.label z = key n u v st.label z') :
    ∀ f ∈ st.flips, ∀ P ⊆ X, ∀ Q ⊆ Y,
      cabs (F n u v z' (subXY X Y (base u v (applyFlip f z)) P Q) -
        F n u v z (subXY X Y (base u v (applyFlip f z)) P Q)) < 2*W := by
  obtain ⟨hrow,hsx,hsy,hlab⟩ := key_eq hk
  have hβ : base u v z = base u v z' := by simp only [base,hsx,hsy]
  have hX := hF.subX
  have hY := hF.subY
  have hen : e ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set D₁ : ℕ := 512 * 2^m * 2^(n-e+1) with hD₁
  set D₂ : ℕ := 512 * 2^m * (4 * D₁ + 6 * 2^(n-e)) with hD₂
  have hnone : none ∈ st.mults := mem_insert_self _ _
  -- discrepancy in the base section, for both references
  have db := disc_at he hz.2 hX hY (w := z) rfl rfl hnone rfl
  have db' := disc_at he hz'.2 hX hY (w := z') rfl rfl hnone rfl
  rw [← hβ] at db'
  -- the starts of the first word
  have hsmallx : ∀ i ∈ st.Sx, SmallAt (dy n v z z') (2^(n-e+1)) i := by
    intro i hi
    have hc := start_coeff hn1 hX (st.sx hi) hrow hβ (st.label_eq hlab hi) hen
      (db.2 i hi) (db'.2 i hi)
    refine ⟨((2:G n)^i * (val n z'.2 - val n z.2)).valMinAbs,?_,?_⟩
    · rw [ZMod.coe_valMinAbs,dy_eq hsy]
      ring
    · rw [Int.abs_eq_natAbs,← cabs_eq]
      exact_mod_cast hc
  obtain ⟨hwx,hdx⟩ := st.selx (dy n v z z') (2^(n-e+1)) (by positivity) hs1 hsmallx
  have hd : ∀ s ∈ X, ((coef (dy n v z z') s : ℤ) : G n) = 2^s * dy n v z z' :=
    fun s _ => coef_cast _ s
  have hD1 : ∑ s ∈ X, |coef (dy n v z z') s| ≤ (D₁ : ℤ) := by
    have : (D₁ : ℤ) = 2*256*(2:ℤ)^m*2^(n-e+1) := by simp only [hD₁]; push_cast; ring
    rw [this]
    exact hwx
  -- the starts of the second word
  have hsmally : ∀ j ∈ st.Sy, SmallAt (dx n u z z') (4*(D₁:ℤ) + 6*2^(n-e)) j := by
    intro j hj
    have hjv : j ∈ v := hY (st.sy hj)
    have hm : some j ∈ st.mults :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ hj))
    have dj := disc_at he hz.2 hX hY (w := flipY j z) rfl (toggle_out' hjv) hm rfl
    have dj' := disc_at he hz'.2 hX hY (w := flipY j z') rfl (toggle_out' hjv) hm rfl
    have hb : base u v (flipY j z') = base u v (flipY j z) :=
      (flip_base (f := some (true,j)) hsx hsy).symm
    rw [hb] at dj'
    exact ystart_coeff hX hrow hjv hd hD1 hen db.1 db'.1 dj.1 dj'.1
  obtain ⟨hwy,hdy⟩ := st.sely (dx n u z z') (4*(D₁:ℤ) + 6*2^(n-e)) (by positivity) hs2 hsmally
  have hc : ∀ t ∈ Y, ((coef (dx n u z z') t : ℤ) : G n) = 2^t * dx n u z z' :=
    fun t _ => coef_cast _ t
  have hD2 : ∑ t ∈ Y, |coef (dx n u z z') t| ≤ (D₂ : ℤ) := by
    have : (D₂ : ℤ) = 2*256*(2:ℤ)^m*(4*(D₁:ℤ) + 6*2^(n-e)) := by
      simp only [hD₂]; push_cast; ring
    rw [this]
    exact hwy
  have hB : 3 * (∑ s ∈ X \ st.Tx, |coef (dy n v z z') s| + ∑ t ∈ Y \ st.Ty, |coef (dx n u z z') t|) ≤
      ∑ s ∈ st.Tx, |coef (dy n v z z') s| + ∑ t ∈ st.Ty, |coef (dx n u z z') t| := by
    have e1 := sum_sdiff (f := fun s => |coef (dy n v z z') s|) st.tx
    have e2 := sum_sdiff (f := fun t => |coef (dx n u z z') t|) st.ty
    unfold weight at hdx hdy
    linarith
  -- every tested section
  intro f hf
  obtain ⟨hin,hmf⟩ := st.flips_spec hf
  obtain ⟨ho1,ho2⟩ := flip_out hin z
  obtain ⟨ho1',ho2'⟩ := flip_out hin z'
  have df := disc_at he hz.2 hX hY ho1 ho2 hmf (flip_snd f z)
  have df' := disc_at he hz'.2 hX hY ho1' ho2' hmf (flip_snd f z')
  have hbf : base u v (applyFlip f z') = base u v (applyFlip f z) :=
    (flip_base hsx hsy).symm
  rw [hbf] at df'
  have hwit : ∀ t : Bool, ∀ τ ⊆ st.Tx, ∀ τ' ⊆ st.Ty, ∃ σ ⊆ X \ st.Tx, ∃ σ' ⊆ Y \ st.Ty,
      Hit W t (F n u v z (subXY X Y (base u v (applyFlip f z)) (τ ∪ σ) (τ' ∪ σ'))) := by
    intro t τ hτ τ' hτ'
    have hs : (⟨f,st.Tx,st.Ty,τ,τ'⟩ : Spec) ∈ st.specs := by
      unfold Setup.specs
      exact mem_image.mpr ⟨(f,τ,τ'),mem_product.mpr ⟨hf,mem_product.mpr
        ⟨mem_powerset.mpr hτ,mem_powerset.mpr hτ'⟩⟩,rfl⟩
    have hm := hz.1.2 _ hs t
    simp only [Missed,not_forall,not_not] at hm
    obtain ⟨σ,hσ,σ',hσ',hit⟩ := hm
    refine ⟨σ,hσ,σ',hσ',?_⟩
    have hP : τ ∪ σ ⊆ X := union_subset (hτ.trans st.tx) (hσ.trans sdiff_subset)
    have hQ : τ' ∪ σ' ⊆ Y := union_subset (hτ'.trans st.ty) (hσ'.trans sdiff_subset)
    rw [F_sect ho1 ho2 hX hY hP hQ]
    simpa only [tested,union_assoc] using hit
  exact sect_lift st.tx st.ty hX hY hrow _ hd hc hD1 hD2 hB hen df.1 df'.1 h3 hW
    (fun τ hτ τ' hτ' => hwit false τ hτ τ' hτ') (fun τ hτ τ' hτ' => hwit true τ hτ τ' hτ')

/-! Inequality (3) at the reference patterns and at the probes. -/

/-- The completion of a section by the free digits of a pair `c` that
agrees with the section outside the free digits is `c` itself. -/
theorem F_complete {z w c : Pair} (h1 : w.1 \ u = z.1 \ u) (h2 : w.2 \ v = z.2 \ v)
    (hX : X ⊆ u) (hY : Y ⊆ v) (hc1 : c.1 \ X = w.1 \ X) (hc2 : c.2 \ Y = w.2 \ Y) :
    F n u v z (subXY X Y (base u v w) (c.1 ∩ X) (c.2 ∩ Y)) = product n c := by
  rw [F_sect h1 h2 hX hY inter_subset_right inter_subset_right,← hc1,← hc2,split_word,split_word]

theorem inter_free {x x' : Word} (h : x ∩ u = x' ∩ u) (hX : X ⊆ u) : x ∩ X = x' ∩ X := by
  rw [← inter_eq_right.mpr hX,← inter_assoc,h,inter_assoc]

/-- A pair `c` completing a tested section of the first reference, and the
pair `c'` with the same free digits completing it for the second, obey (3). -/
theorem Setup.near_at (st : Setup n q m u v X Y) (hF : FreeSets n u v X Y) {W : ℕ} {z z' : Pair}
    (hsx : z.1 ∩ u = z'.1 ∩ u) (hsy : z.2 ∩ v = z'.2 ∩ v)
    (hb : ∀ f ∈ st.flips, ∀ P ⊆ X, ∀ Q ⊆ Y,
      cabs (F n u v z' (subXY X Y (base u v (applyFlip f z)) P Q) -
        F n u v z (subXY X Y (base u v (applyFlip f z)) P Q)) < 2*W)
    {f : Option (Bool × ℕ)} (hf : f ∈ st.flips) {c c' : Pair}
    (hc1 : c.1 \ X = (applyFlip f z).1 \ X) (hc2 : c.2 \ Y = (applyFlip f z).2 \ Y)
    (hc1' : c'.1 \ X = (applyFlip f z').1 \ X) (hc2' : c'.2 \ Y = (applyFlip f z').2 \ Y)
    (he1 : c.1 ∩ X = c'.1 ∩ X) (he2 : c.2 ∩ Y = c'.2 ∩ Y) :
    cabs (product n c' - product n c) < 2*W := by
  have hX := hF.subX
  have hY := hF.subY
  have hin := (st.flips_spec hf).1
  obtain ⟨ho1,ho2⟩ := flip_out hin z
  obtain ⟨ho1',ho2'⟩ := flip_out hin z'
  have h := hb f hf (c.1 ∩ X) inter_subset_right (c.2 ∩ Y) inter_subset_right
  rw [F_complete ho1 ho2 hX hY hc1 hc2,flip_base hsx hsy,he1,he2,
    F_complete ho1' ho2' hX hY hc1' hc2'] at h
  exact h

theorem toggle_sdiff {i : ℕ} {x : Word} (hi : i ∈ X) : toggle i x \ X = x \ X :=
  toggle_out' hi

/-- The outcome of the comparison for two retained references with equal
key: (3) itself, and (3) after toggling any probe of either word. -/
theorem Setup.class_out (st : Setup n q m u v X Y) (hF : FreeSets n u v X Y) {W e : ℕ}
    (he : e + 1 ≤ n)
    (hs1 : 2 * (2:ℤ)^m * 2^(n-e+1) < ↑(2^n : ℕ))
    (hs2 : 2 * (2:ℤ)^m * (4 * ((512 * 2^m * 2^(n-e+1) : ℕ) : ℤ) + 6 * 2^(n-e)) < ↑(2^n : ℕ))
    (h3 : 3 * (3 * (512 * 2^m * 2^(n-e+1)) + 3 * 2^(n-e) +
      2 * (512 * 2^m * (4 * (512 * 2^m * 2^(n-e+1)) + 6 * 2^(n-e)))) ≤ 2^n)
    (hW : 6 * W ≤ 2^n)
    {z z' : Pair} (hz : st.Keep W e z) (hz' : st.Keep W e z')
    (hk : key n u v st.label z = key n u v st.label z') :
    Within (n := n) W z z' ∧
      (∀ i ∈ st.Qx, cabs (product n (flipX i z') - product n (flipX i z)) < 2*W) ∧
      (∀ j ∈ st.Qy, cabs (product n (flipY j z') - product n (flipY j z)) < 2*W) := by
  have hb := st.class_bounds hF he hs1 hs2 h3 hW hz hz' hk
  obtain ⟨-,hsx,hsy,-⟩ := key_eq hk
  have hX := hF.subX
  have hY := hF.subY
  have hnone : (none : Option (Bool × ℕ)) ∈ st.flips := mem_insert_self _ _
  have hxX := inter_free hsx hX
  have hyY := inter_free hsy hY
  refine ⟨st.near_at hF hsx hsy hb hnone rfl rfl rfl rfl hxX hyY,fun i hi => ?_,fun j hj => ?_⟩
  · by_cases hiX : i ∈ X
    · exact st.near_at hF hsx hsy hb hnone (toggle_sdiff hiX) rfl (toggle_sdiff hiX) rfl
        (toggle_in' hxX) hyY
    · have hf : some (false,i) ∈ st.flips :=
        mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,hiX⟩)))
      exact st.near_at hF hsx hsy hb hf rfl rfl rfl rfl (toggle_in' hxX) hyY
  · by_cases hjY : j ∈ Y
    · exact st.near_at hF hsx hsy hb hnone rfl (toggle_sdiff hjY) rfl (toggle_sdiff hjY)
        hxX (toggle_in' hyY)
    · have hf : some (true,j) ∈ st.flips :=
        mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,hjY⟩)))
      exact st.near_at hF hsx hsy hb hf rfl rfl rfl rfl hxX (toggle_in' hyY)

/-- Subtracting (3) before and after toggling a probe `j` of the second
word bounds `|2^j (x - x₀)|_N` by `4W`. -/
theorem close_flipY {W : ℕ} {z₀ z : Pair} {j : ℕ} (hj : j ∈ v) (hs : z₀.2 ∩ v = z.2 ∩ v)
    (h0 : cabs (product n z - product n z₀) < 2*W)
    (h1 : cabs (product n (flipY j z) - product n (flipY j z₀)) < 2*W) :
    cabs (val n z.1 * 2^j - val n z₀.1 * 2^j) < 4*W := by
  have ha := agree_on hs hj
  simp only [product,flipY,val_toggle] at h1
  simp only [product] at h0
  by_cases hz : j ∈ z.2
  · have hz₀ : j ∈ z₀.2 := ha.mpr hz
    simp only [hz,hz₀,↓reduceIte] at h1
    have he : val n z.1 * 2^j - val n z₀.1 * 2^j =
        (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2) -
        (val n z.1 * (val n z.2 + -2^j) - val n z₀.1 * (val n z₀.2 + -2^j)) := by ring
    rw [he]
    have := cabs_sub_le (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2)
      (val n z.1 * (val n z.2 + -2^j) - val n z₀.1 * (val n z₀.2 + -2^j))
    omega
  · have hz₀ : j ∉ z₀.2 := fun h => hz (ha.mp h)
    simp only [hz,hz₀,↓reduceIte] at h1
    have he : val n z.1 * 2^j - val n z₀.1 * 2^j =
        (val n z.1 * (val n z.2 + 2^j) - val n z₀.1 * (val n z₀.2 + 2^j)) -
        (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2) := by ring
    rw [he]
    have := cabs_sub_le (val n z.1 * (val n z.2 + 2^j) - val n z₀.1 * (val n z₀.2 + 2^j))
      (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2)
    omega

/-- The same for a probe `i` of the first word: `|2^i (y - y₀)|_N < 4W`. -/
theorem close_flipX {W : ℕ} {z₀ z : Pair} {i : ℕ} (hi : i ∈ u) (hs : z₀.1 ∩ u = z.1 ∩ u)
    (h0 : cabs (product n z - product n z₀) < 2*W)
    (h1 : cabs (product n (flipX i z) - product n (flipX i z₀)) < 2*W) :
    cabs (val n z.2 * 2^i - val n z₀.2 * 2^i) < 4*W := by
  have ha := agree_on hs hi
  simp only [product,flipX,val_toggle] at h1
  simp only [product] at h0
  by_cases hz : i ∈ z.1
  · have hz₀ : i ∈ z₀.1 := ha.mpr hz
    simp only [hz,hz₀,↓reduceIte] at h1
    have he : val n z.2 * 2^i - val n z₀.2 * 2^i =
        (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2) -
        ((val n z.1 + -2^i) * val n z.2 - (val n z₀.1 + -2^i) * val n z₀.2) := by ring
    rw [he]
    have := cabs_sub_le (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2)
      ((val n z.1 + -2^i) * val n z.2 - (val n z₀.1 + -2^i) * val n z₀.2)
    omega
  · have hz₀ : i ∉ z₀.1 := fun h => hz (ha.mp h)
    simp only [hz,hz₀,↓reduceIte] at h1
    have he : val n z.2 * 2^i - val n z₀.2 * 2^i =
        ((val n z.1 + 2^i) * val n z.2 - (val n z₀.1 + 2^i) * val n z₀.2) -
        (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2) := by ring
    rw [he]
    have := cabs_sub_le ((val n z.1 + 2^i) * val n z.2 - (val n z₀.1 + 2^i) * val n z₀.2)
      (val n z.1 * val n z.2 - val n z₀.1 * val n z₀.2)
    omega

/-! Numerics for `e = n/64` (so `η = 2^(-e)`) and blocks of length
`m = n/256 + 1`. -/

theorem pow_split {n m e : ℕ} (he : 2*m+26 ≤ e) (hen : e ≤ n) :
    2^n = 2^(n-e) * (2^(e-(2*m+26)) * (2^m * 2^m * 2^26)) := by
  rw [← pow_add,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

theorem num_s1 {n m e : ℕ} (he : 2*m+26 ≤ e) (hen : e ≤ n) :
    2 * (2:ℤ)^m * 2^(n-e+1) < ↑(2^n : ℕ) := by
  have key : 2 * 2^m * 2^(n-e+1) < 2^n := by
    rw [pow_split he hen,pow_succ]
    have hA : 1 ≤ 2^(n-e) := Nat.one_le_two_pow
    have hM : 1 ≤ 2^m := Nat.one_le_two_pow
    have hR : 1 ≤ 2^(e-(2*m+26)) := Nat.one_le_two_pow
    have h1 : 2^m * 2^(n-e) ≤ 2^m * 2^m * 2^(n-e) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hM)
    have h2 : 2^m * 2^m * 2^(n-e) ≤ 2^(e-(2*m+26)) * (2^m * 2^m * 2^(n-e)) :=
      Nat.le_mul_of_pos_left _ hR
    have h3 : 1 ≤ 2^m * 2^(n-e) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  exact_mod_cast key

theorem num_s2 {n m e : ℕ} (he : 2*m+26 ≤ e) (hen : e ≤ n) :
    2 * (2:ℤ)^m * (4 * ((512 * 2^m * 2^(n-e+1) : ℕ) : ℤ) + 6 * 2^(n-e)) < ↑(2^n : ℕ) := by
  have key : 2 * 2^m * (4 * (512 * 2^m * 2^(n-e+1)) + 6 * 2^(n-e)) < 2^n := by
    rw [pow_split he hen,pow_succ]
    have hM : 1 ≤ 2^m := Nat.one_le_two_pow
    have hR : 1 ≤ 2^(e-(2*m+26)) := Nat.one_le_two_pow
    have h1 : 2^m * 2^(n-e) ≤ 2^m * 2^m * 2^(n-e) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hM)
    have h2 : 2^m * 2^m * 2^(n-e) ≤ 2^(e-(2*m+26)) * (2^m * 2^m * 2^(n-e)) :=
      Nat.le_mul_of_pos_left _ hR
    have h3 : 1 ≤ 2^m * 2^(n-e) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  exact_mod_cast key

theorem num_3_aux (A M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) :
    3 * (3 * (512 * M * (A * 2)) + 3 * A +
      2 * (512 * M * (4 * (512 * M * (A * 2)) + 6 * A))) ≤ A * (R * (M * M * 2^26)) := by
  have h0 : A ≤ M * A := Nat.le_mul_of_pos_left _ hM
  have h1 : M * A ≤ M * M * A := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hM)
  have h2 : M * M * A ≤ R * (M * M * A) := Nat.le_mul_of_pos_left _ hR
  nlinarith

theorem num_3 {n m e : ℕ} (he : 2*m+26 ≤ e) (hen : e ≤ n) :
    3 * (3 * (512 * 2^m * 2^(n-e+1)) + 3 * 2^(n-e) +
      2 * (512 * 2^m * (4 * (512 * 2^m * 2^(n-e+1)) + 6 * 2^(n-e)))) ≤ 2^n := by
  rw [pow_split he hen,pow_succ]
  exact num_3_aux _ _ _ Nat.one_le_two_pow Nat.one_le_two_pow

theorem num_W {n p C : ℕ} (hC : 2*C+3 ≤ p) (hpn : p < n) : 6 * targetW n p C ≤ 2^n := by
  have h : 2^n = targetW n p C * 2^(p-2*C) := by
    rw [targetW,← pow_add]; congr 1; omega
  have h8 : 8 ≤ 2^(p-2*C) := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^(p-2*C) := Nat.pow_le_pow_right two_pos (by omega)
  rw [h]
  nlinarith [Nat.zero_le (targetW n p C)]

theorem coarse_small {k s c e : ℕ} (hk : k ≤ 769) (hs : s ≤ 256) (hc : 3*e+30 ≤ c) :
    ((k * (s+1) : ℕ) : ℚ) * (2 * (2^(3*e+4) / 2^(c-1))) ≤ 1/64 := by
  have h1 : (2:ℚ)^(c-1) = 2^(3*e+4) * 2^(c-1-(3*e+4)) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2:ℚ)^(3*e+4) / 2^(c-1) = 1 / 2^(c-1-(3*e+4)) := by
    rw [h1]; field_simp
  have h3 : (2:ℚ)^25 ≤ 2^(c-1-(3*e+4)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((k*(s+1) : ℕ) : ℚ) ≤ 769*257 := by
    have : k*(s+1) ≤ 769*257 := Nat.mul_le_mul hk (by omega)
    exact_mod_cast this
  rw [h2]
  have h5 : (1:ℚ) / 2^(c-1-(3*e+4)) ≤ 1/2^25 := one_div_le_one_div_of_le (by positivity) h3
  have h6 : 0 ≤ (1:ℚ) / 2^(c-1-(3*e+4)) := by positivity
  calc ((k*(s+1) : ℕ) : ℚ) * (2 * (1/2^(c-1-(3*e+4)))) ≤ 769*257 * (2 * (1/2^25)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ ≤ 1/64 := by norm_num

theorem bins_exact {n p C : ℕ} (hpn : p < n) :
    2 * (4 * targetW n p C) = 2^(n-p-1) * 2^(2*C+4) := by
  rw [targetW,← pow_add,show 2 * (4 * 2^(n-p+2*C)) = 2^(n-p+2*C+3) by ring]
  congr 1
  omega

/-! Lemma "Comparison" when the first word has at least `n/20` free digits. -/

/-- Lemma "Comparison" when the first word has at least `n/20` free
digits: hidden sets at precision `p`, `W = 2^(n-p+2C)` and
`K = (2^(2C+4)+1)^1024`. -/
theorem comparison_large {p C : ℕ} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hn : 16384 ≤ n) (hp : n/256 ≤ p) (hpn : p < n) (hC : 2*C+3 ≤ p)
    (ht : Targets n (targetW n p C) u v X Y) (hlarge : n ≤ 20 * X.card) :
    Nonempty (Comparison n (targetW n p C) u v (hiddenX n p u v) (hiddenY n p u v)
      ((2^(2*C+4)+1)^1024)) := by
  have hF := ht.1
  obtain ⟨st⟩ := setup_exists hu hv hF.subX hF.subY hp
  have he : n/64 + 1 ≤ n := by omega
  have hme : 2*(n/256+1)+26 ≤ n/64 := by omega
  have hen : n/64 ≤ n := by omega
  have hM : ∀ m ∈ st.mults, ∀ j, m = some j → j < n := by
    intro m hm j hj
    subst hj
    rcases mem_insert.mp hm with h | h
    · cases h
    obtain ⟨j',hj',hjj⟩ := mem_image.mp h
    cases hjj
    rcases mem_union.mp hj' with h | h
    · exact mem_range.mp (hv (st.qy (mem_sdiff.mp h).1))
    · exact mem_range.mp (hv (hF.subY (st.sy h)))
  have hcoarse : prob (words n)
      (fun y => Mod4 y ∧ ¬ CoarseAll n (n/64) X st.Sx st.mults y) ≤ 1/64 :=
    (coarse_fail he (hF.subX.trans hu) st.mults hM).trans
      (coarse_small st.mults_card st.sxc (by omega))
  have hlg := retain_all (by omega) ht st.specs st.specs_adm st.specs_card _ hcoarse
  have hcls : ∀ {z z' : Pair}, st.Keep (targetW n p C) (n/64) z →
      st.Keep (targetW n p C) (n/64) z' → key n u v st.label z = key n u v st.label z' → _ :=
    fun hz hz' hk => st.class_out hF he (num_s1 hme hen) (num_s2 hme hen) (num_3 hme hen)
      (num_W hC hpn) hz hz' hk
  have hbins := bins_exact (C := C) hpn
  have hR : 2 * (4 * targetW n p C) ≤ 2^n := by
    rw [hbins,← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨{
    keep := _
    sub := filter_subset _ _
    large := hlg
    odd := ?_
    label := st.label
    label_sub := st.label_sub
    patterns := ?_
    near := ?_ }⟩
  · intro z hz
    obtain ⟨⟨⟨h1,h2⟩,-⟩,-⟩ := (mem_filter.mp hz).2
    exact ⟨h1.1,h2.1⟩
  · intro κ
    set S := ((space n).filter fun z => ((Mod4 z.1 ∧ Mod4 z.2) ∧
      ∀ s ∈ st.specs, ∀ t : Bool, ¬ Missed n (targetW n p C) X Y s t z) ∧
        CoarseAll n (n/64) X st.Sx st.mults z.2).filter
      (fun z => key n u v st.label z = κ) with hSdef
    rcases S.eq_empty_or_nonempty with hS | ⟨z₀,hz₀⟩
    · rw [hS,image_empty,card_empty]
      exact Nat.zero_le _
    obtain ⟨hz₀k,hz₀κ⟩ := mem_filter.mp hz₀
    have hout : ∀ z ∈ S, _ := fun z hz => by
      obtain ⟨hzk,hzκ⟩ := mem_filter.mp hz
      exact hcls (mem_filter.mp hz₀k).2 (mem_filter.mp hzk).2 (hz₀κ.trans hzκ.symm)
    have hkey : ∀ z ∈ S, key n u v st.label z₀ = key n u v st.label z := fun z hz =>
      hz₀κ.trans (mem_filter.mp hz).2.symm
    have hx : ∀ z ∈ S, ∀ j ∈ st.Qy,
        cabs (val n z.1 * 2^j - val n z₀.1 * 2^j) < 4 * targetW n p C := by
      intro z hz j hj
      obtain ⟨h0,-,h2⟩ := hout z hz
      exact close_flipY (st.qy hj) (key_eq (hkey z hz)).2.2.1 h0 (h2 j hj)
    have hy : ∀ z ∈ S, ∀ i ∈ st.Qx,
        cabs (val n z.2 * 2^i - val n z₀.2 * 2^i) < 4 * targetW n p C := by
      intro z hz i hi
      obtain ⟨h0,h1,-⟩ := hout z hz
      exact close_flipX (st.qx hi) (key_eq (hkey z hz)).2.1 h0 (h1 i hi)
    have hc := vis_count hpn hu hv st.covx st.covy hR ⟨2^(2*C+4),hbins⟩ S z₀ hx hy
    rw [hbins,Nat.mul_div_cancel_left _ (by positivity)] at hc
    have hpow : ∀ k : ℕ, st.Qy.card + st.Qx.card ≤ k →
        (2^(2*C+4)+1)^(st.Qy.card + st.Qx.card) ≤ (2^(2*C+4)+1)^k :=
      fun k hk => Nat.pow_le_pow_right (by positivity) hk
    have := st.qxc
    have := st.qyc
    exact hc.trans (hpow 1024 (by omega))
  · intro z hz z' hz' hk
    exact (hcls (mem_filter.mp hz).2 (mem_filter.mp hz').2 hk).1

/-! Interchanging the words. -/

/-- The flip of a specification after interchanging the words. -/
def swapFlip (f : Option (Bool × ℕ)) : Option (Bool × ℕ) := f.map fun g => (!g.1,g.2)

/-- A specification after interchanging the words. -/
def Spec.swap (s : Spec) : Spec := ⟨swapFlip s.flip,s.pinY,s.pinX,s.valY,s.valX⟩

theorem applyFlip_swap (f : Option (Bool × ℕ)) (z : Pair) :
    applyFlip (swapFlip f) z.swap = (applyFlip f z).swap := by
  rcases f with _ | ⟨_ | _,i⟩ <;> rfl

theorem product_swap (z : Pair) : product n z.swap = product n z := mul_comm _ _

theorem tested_swap (s : Spec) (z : Pair) (a b : Word) :
    tested Y X s.swap z.swap a b = (tested X Y s z b a).swap := by
  simp only [tested,Spec.swap,applyFlip_swap]
  rfl

theorem missed_swap {W : ℕ} (s : Spec) (t : Bool) (z : Pair) :
    Missed n W Y X s.swap t z.swap ↔ Missed n W X Y s t z := by
  unfold Missed
  constructor
  · intro h a ha b hb
    have := h b hb a ha
    rwa [tested_swap,product_swap] at this
  · intro h a ha b hb
    rw [tested_swap,product_swap]
    exact h b hb a ha

theorem missEvent_swap {W : ℕ} (s : Spec) (t : Bool) (z : Pair) :
    MissEvent n W Y X s.swap t z.swap ↔ MissEvent n W X Y s t z := by
  unfold MissEvent
  rw [missed_swap]
  simp only [Spec.swap,applyFlip_swap,Prod.fst_swap,Prod.snd_swap]
  tauto

theorem adm_swap {s : Spec} (h : s.Admissible v u Y X) : s.swap.Admissible u v X Y where
  flipX i hi := by
    rcases s with ⟨_ | ⟨_ | _,j⟩,a,b,c,d⟩ <;> simp [Spec.swap,swapFlip] at hi
    cases hi
    exact h.flipY _ rfl
  flipY i hi := by
    rcases s with ⟨_ | ⟨_ | _,j⟩,a,b,c,d⟩ <;> simp [Spec.swap,swapFlip] at hi
    cases hi
    exact h.flipX _ rfl
  pinX := h.pinY
  pinY := h.pinX
  pins := by have := h.pins; simp only [Spec.swap]; omega
  valX := h.valY
  valY := h.valX

/-- Condition (2) is symmetric in the two words. -/
theorem targets_swap {W : ℕ} (ht : Targets n W u v X Y) : Targets n W v u Y X := by
  obtain ⟨hF,h⟩ := ht
  refine ⟨⟨hF.subY,hF.subX,hF.zeroY,hF.oneY,hF.zeroX,hF.oneX,hF.large.symm⟩,fun s hs t => ?_⟩
  have he : prob (space n) (MissEvent n W Y X s t) =
      prob (space n) (fun z => MissEvent n W X Y s.swap t z.swap) := by
    congr 1
    funext z
    rw [← missEvent_swap (X := Y) (Y := X)]
  rw [he,swap_prob]
  exact h s.swap (adm_swap hs) t

theorem row_swap (z b : Pair) : row n v u z.swap b = row n u v z b.swap := by
  simp only [row,product,Prod.fst_swap,Prod.snd_swap,mul_comm]

theorem key_swap {label : Pair → Word} {z z' : Pair}
    (hk : key n u v (fun w => label w.swap) z = key n u v (fun w => label w.swap) z') :
    key n v u label z.swap = key n v u label z'.swap := by
  obtain ⟨h1,h2,h3,h4⟩ := key_eq hk
  have hr : row n v u z.swap = row n v u z'.swap := by
    funext b
    rw [row_swap,row_swap,h1]
  simp only [key,Prod.fst_swap,Prod.snd_swap,hr,h2,h3,h4]

theorem vis_swap {Hx Hy : Word} (z : Pair) : vis n u v Hy Hx z = (vis n v u Hx Hy z.swap).swap := rfl

/-- The conclusion of Lemma "Comparison" is symmetric in the two words. -/
def Comparison.swap {W K : ℕ} {Hx Hy : Word} (c : Comparison n W v u Hx Hy K) :
    Comparison n W u v Hy Hx K where
  keep := c.keep.image Prod.swap
  sub := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp (c.sub hw)
    exact mem_product.mpr ⟨h2,h1⟩
  large := by rw [card_image_of_injective _ Prod.swap_injective]; exact c.large
  odd := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨(c.odd w hw).2,(c.odd w hw).1⟩
  label := fun z => c.label z.swap
  label_sub := fun z => c.label_sub z.swap
  patterns := by
    intro κ
    set S := (c.keep.image Prod.swap).filter fun z => key n u v (fun w => c.label w.swap) z = κ
    rcases S.eq_empty_or_nonempty with hS | ⟨z₀,hz₀⟩
    · rw [hS,image_empty,card_empty]
      exact Nat.zero_le _
    have hsub : S.image (vis n u v Hy Hx) ⊆
        ((c.keep.filter fun w => key n v u c.label w = key n v u c.label z₀.swap).image
          (vis n v u Hx Hy)).image Prod.swap := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨hzk,hzκ⟩ := mem_filter.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hzk
      refine mem_image.mpr ⟨vis n v u Hx Hy w,mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,?_⟩,rfl⟩,?_⟩
      · have := key_swap (hzκ.trans (mem_filter.mp hz₀).2.symm)
        rwa [Prod.swap_swap] at this
      · rw [vis_swap,Prod.swap_swap]
    exact (card_le_card hsub).trans (card_image_le.trans (c.patterns _))
  near := by
    intro z hz z' hz' hk
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨w',hw',rfl⟩ := mem_image.mp hz'
    have := c.near w hw w' hw' (by have := key_swap hk; rwa [Prod.swap_swap,Prod.swap_swap] at this)
    unfold Within at this ⊢
    rwa [product_swap,product_swap]

/-- Lemma "Comparison" (recovery.tex, le:compare): if the cut satisfies
the target condition at precision `p` with `W = 2^(n-p+2C)`, there are at
least `2^(2n)/32` retained reference pairs, both words odd, with labels of
at most 256 bits, with at most `K = (2^(2C+4)+1)^1024` visible patterns
for fixed suffix, residual and labels, and any two of them with equal
suffix, residual and labels satisfy (3). Standing assumptions: `n ≥ 2^14`,
block length `n/256+1 ≤ p+1`, `p < n` and `2C+3 ≤ p`. -/
theorem comparison {p C : ℕ} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hn : 16384 ≤ n) (hp : n/256 ≤ p) (hpn : p < n) (hC : 2*C+3 ≤ p)
    (ht : TargetCondition n p C u v) :
    Nonempty (Comparison n (targetW n p C) u v (hiddenX n p u v) (hiddenY n p u v)
      ((2^(2*C+4)+1)^1024)) := by
  obtain ⟨X,Y,ht⟩ := ht
  rcases ht.1.large with h | h
  · exact comparison_large hu hv hn hp hpn hC ht h
  · obtain ⟨c⟩ := comparison_large hv hu hn hp hpn hC (targets_swap ht) h
    have h1 : hiddenY n p v u = hiddenX n p u v := by
      rw [hiddenY_eq hv hu,hiddenX_eq hv]
    have h2 : hiddenX n p v u = hiddenY n p u v := by
      rw [hiddenX_eq hu,hiddenY_eq hu hv]
    rw [← h1,← h2]
    exact ⟨c.swap⟩

/-- Inequality (4) at a cut satisfying the target condition, given a cost
bound of the form of Lemma "Cost" for the remaining hidden sets. -/
theorem residuals_of_target {π : Order n} {k p C k' lam c : ℕ} (hk : k ≤ 2*n)
    (hn : 16384 ≤ n) (hp : n/256 ≤ p) (hpn : p < n) (hC : 2*C+3 ≤ p)
    (ht : TargetCondition n p C (left π k) (right π k)) {Qx Qy : Word}
    (hcost : oddMean n (targetW n p C) (hiddenX n p (left π k) (right π k) \ Qx)
      (hiddenY n p (left π k) (right π k) \ Qy) ≤ 1 + 2^(2*C+4+k') * 2^lam / 2^p)
    (hlam : lam ≤ p + c) :
    2^k ≤ 2^268 * (1 + 2^(2*C+4+k'+c)) * (2^(2*C+4)+1)^1024 * 2^(Qx.card + Qy.card) *
      (rows n (left π k) (right π k)).card := by
  obtain ⟨cmp⟩ := comparison (left_sub π k) (right_sub π k) hn hp hpn hC ht
  exact residuals_of_cost hk cmp hcost hlam

end SixFifths
