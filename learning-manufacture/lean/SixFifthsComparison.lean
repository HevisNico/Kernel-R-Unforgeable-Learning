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

end SixFifths
