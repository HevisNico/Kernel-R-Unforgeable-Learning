module

public import SixFifthsDefs
public import SixFifthsFejer
public import SixFifthsDiag

/-! The Fejér reduction stated against the target condition (2) of
`SixFifthsDefs`: the miss probability of an admissible specification is at
most the discarded part of `𝒱`, four times the second moment (9) on `𝒱 ∩ 𝒢`,
and a kernel tail `2^{#pins} · 4 · N/(HK)`, where `W = 2K`. The glue consists
of: a miss puts every product at cyclic distance at least `W/2` from the
centre `±W/2`; removing pins costs a factor two per pinned digit; for a
multiplier of valuation at most one the product has density at most two. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

/-! ### Products of uniform words -/

theorem image_val_words : (words n).image (MiddleBit.val n) = univ := by
  refine eq_univ_of_card _ ?_
  rw [card_image_of_injOn (fun x hx y hy h => val_inj (mem_powerset.mp hx) (mem_powerset.mp hy) h),
    card_powerset,card_range,ZMod.card]

theorem expect_words_val (F : G n → ℝ) : 𝔼 y ∈ words n, F (MiddleBit.val n y) = 𝔼 w : G n, F w := by
  rw [← image_val_words,expect_image (fun x hx y hy h =>
    val_inj (mem_powerset.mp hx) (mem_powerset.mp hy) h)]

theorem expect_unit_mul {u : G n} (hu : IsUnit u) (F : G n → ℝ) :
    𝔼 w : G n, F (u * w) = 𝔼 w : G n, F w := by
  simp only [expect_eq_sum_div_card]
  congr 1
  exact Equiv.sum_comp (Units.mulLeft hu.unit) F

theorem two_mul_eq_zero {d : G n} (h : 2 * d = 0) : d = 0 ∨ d = ((2^(n-1) : ℕ) : G n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    have h := ZMod.val_lt d
    have h' : d.val < 1 := lt_of_lt_of_eq h (pow_zero 2)
    exact (ZMod.val_eq_zero d).mp (by omega)
  have hd : ((d.val : ℕ) : G n) = d := ZMod.natCast_zmod_val d
  have h2 : ((2 * d.val : ℕ) : G n) = 0 := by push_cast; rw [hd]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hpow : (2:ℕ)^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
  have hlt := ZMod.val_lt d
  obtain ⟨c,hc⟩ := h2
  generalize d.val = a at hc hlt hd
  rw [hpow] at hc hlt
  generalize 2^(n-1) = P at hc hlt
  rcases c with _ | _ | c
  · left; rw [← hd]; have : a = 0 := by omega
    rw [this]; simp
  · right; rw [← hd]; congr 1; omega
  · nlinarith

theorem card_double_fibre (v : G n) : (univ.filter fun w : G n => 2 * w = v).card ≤ 2 := by
  rcases (univ.filter fun w : G n => 2 * w = v).eq_empty_or_nonempty with he | ⟨w0,hw0⟩
  · rw [he]; simp
  have hsub : (univ.filter fun w : G n => 2 * w = v) ⊆ {w0,w0 + ((2^(n-1) : ℕ) : G n)} := by
    intro w hw
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hw0).2
    have : 2 * (w - w0) = 0 := by rw [mul_sub,h1,h2,sub_self]
    rcases two_mul_eq_zero this with h | h
    · rw [sub_eq_zero] at h; simp [h]
    · rw [sub_eq_iff_eq_add] at h; simp [h,add_comm]
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem expect_double_le (F : G n → ℝ) (hF : ∀ w, 0 ≤ F w) :
    𝔼 w : G n, F (2 * w) ≤ 2 * 𝔼 w : G n, F w := by
  simp only [expect_eq_sum_div_card]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun w : G n => 2 * w)
    (fun _ _ => mem_univ _),mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2],sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_double_fibre v) (hF v)

theorem num_odd_of_zero {x : Word} (h0 : 0 ∈ x) : Odd (num x) := by
  have hx : x = insert 0 (x.erase 0) := (insert_erase h0).symm
  have h2 : 2 ∣ num (x.erase 0) := by
    have := pow_dvd_num (s := x.erase 0) (m := 1) fun i hi => by
      have := ne_of_mem_erase hi; omega
    simpa using this
  rw [hx,num,sum_insert (notMem_erase 0 x)]
  obtain ⟨k,hk⟩ := h2
  refine ⟨k,?_⟩
  change 2^0 + num (x.erase 0) = 2 * k + 1
  rw [hk]; ring

theorem num_two_odd {x : Word} (h0 : 0 ∉ x) (h1 : 1 ∈ x) : ∃ m, Odd m ∧ num x = 2 * m := by
  have hx : x = insert 1 (x.erase 1) := (insert_erase h1).symm
  have h4 : 4 ∣ num (x.erase 1) := by
    have := pow_dvd_num (s := x.erase 1) (m := 2) fun i hi => by
      have := ne_of_mem_erase hi
      have : i ≠ 0 := fun h => h0 (h ▸ mem_of_mem_erase hi)
      omega
    simpa using this
  obtain ⟨k,hk⟩ := h4
  refine ⟨2 * k + 1,odd_two_mul_add_one k,?_⟩
  rw [hx,num,sum_insert (notMem_erase 1 x)]
  change 2^1 + num (x.erase 1) = 2 * (2 * k + 1)
  rw [hk]; ring

theorem isUnit_odd {m : ℕ} (hm : Odd m) : IsUnit (m : G n) := by
  refine (ZMod.isUnit_iff_coprime m (2^n)).mpr (Nat.Coprime.pow_right n ?_)
  refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
  exact fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)

/-- At a fixed multiplier of valuation at most one, the product with a uniform
word has density at most two. -/
theorem lowval_density {x : Word} (hx : LowVal x) (F : G n → ℝ) (hF : ∀ w, 0 ≤ F w) :
    𝔼 y ∈ words n, F (MiddleBit.val n x * MiddleBit.val n y) ≤ 2 * 𝔼 w : G n, F w := by
  rw [expect_words_val (fun w => F (MiddleBit.val n x * w))]
  have hE : 0 ≤ 𝔼 w : G n, F w := expect_nonneg fun w _ => hF w
  by_cases h0 : 0 ∈ x
  · rw [expect_unit_mul (by unfold MiddleBit.val; exact isUnit_odd (num_odd_of_zero h0)) F]
    linarith
  · have h1 : 1 ∈ x := hx.resolve_left h0
    obtain ⟨m,hm,he⟩ := num_two_odd h0 h1
    have hval : MiddleBit.val n x = 2 * (m : G n) := by unfold MiddleBit.val; rw [he]; push_cast; ring
    have : 𝔼 w : G n, F (MiddleBit.val n x * w) = 𝔼 w : G n, F (2 * ((m : G n) * w)) := by
      simp_rw [hval,mul_assoc]
    rw [this,expect_unit_mul (isUnit_odd hm) (fun w => F (2 * w))]
    exact expect_double_le F hF

/-! ### A miss is far from the centre -/

/-- The centre of the target: `W/2` for `[0,W)` and `-W/2` for `[-W,0)`. -/
def centre (n K : ℕ) (t : Bool) : G n := if t then -(K : G n) else (K : G n)

/-- A product missing the target of width `W = 2K` is at cyclic distance at
least `K` from the centre. -/
theorem far_of_not_hit {K : ℕ} (hK : 2 * K < 2^n) {t : Bool} {w : G n}
    (h : ¬ Hit (2 * K) t w) : K ≤ zdist (w - centre n K t) := by
  have hKv : (K : G n).val = K := ZMod.val_natCast_of_lt (by omega)
  have hw := ZMod.val_lt w
  unfold zdist centre
  cases t with
  | false =>
    simp only [Hit,Bool.false_eq_true,↓reduceIte,not_lt] at h ⊢
    rw [ZMod.val_sub (by rw [hKv]; omega),hKv]
    omega
  | true =>
    simp only [Hit,↓reduceIte,not_le] at h ⊢
    rw [sub_neg_eq_add,ZMod.val_add_of_lt (by rw [hKv]; omega),hKv]
    omega

/-! ### Flips and pins -/

theorem toggle_avg_real {i : ℕ} (hi : i < n) (f : Word → ℝ) :
    𝔼 x ∈ words n, f (toggle i x) = 𝔼 x ∈ words n, f x := by
  have hin (x : Word) (hx : x ∈ words n) := mem_powerset.mpr (toggle_sub hi (mem_powerset.mp hx))
  have inv (x : Word) : toggle i (toggle i x) = x := by
    ext j
    simp only [mem_toggle]
    split <;> simp
  exact expect_bij' (fun x _ => toggle i x) (fun x _ => toggle i x)
    hin hin (fun x _ => inv x) (fun x _ => inv x) (fun _ _ => rfl)

/-- Flips of an unread digit preserve the uniform reference law. -/
theorem flip_avg {f : Option (Bool × ℕ)} (hf : ∀ b i, f = some (b,i) → i < n)
    (Φ : Pair → ℝ) : 𝔼 z ∈ space n, Φ (applyFlip f z) = 𝔼 z ∈ space n, Φ z := by
  rcases f with _ | ⟨b,i⟩
  · rfl
  have hi := hf b i rfl
  rw [expect_product,expect_product]
  cases b with
  | false =>
    simp only [applyFlip,flipX]
    calc 𝔼 x ∈ words n, 𝔼 y ∈ words n, Φ (toggle i x, y)
        = 𝔼 y ∈ words n, 𝔼 x ∈ words n, Φ (toggle i x, y) := expect_comm _ _ _
      _ = 𝔼 y ∈ words n, 𝔼 x ∈ words n, Φ (x, y) :=
          expect_congr rfl fun y _ => toggle_avg_real hi (fun x => Φ (x,y))
      _ = _ := expect_comm _ _ _
  | true =>
    simp only [applyFlip,flipY]
    exact expect_congr rfl fun x _ => toggle_avg_real hi (fun y => Φ (x,y))

theorem single_le_expect {α : Type*} {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    {a : α} (ha : a ∈ s) : f a ≤ s.card * 𝔼 x ∈ s, f x := by
  rw [expect_eq_sum_div_card,mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr ⟨a,ha⟩).ne')]
  exact single_le_sum hf ha

/-- Removing the pins on one word: prescribing the digits of `P` to `D`
costs at most `2^{|P|}` against uniform digits. -/
theorem pin_one {X P D : Word} (hX : X ⊆ range n) (hP : P ⊆ X) (hD : D ⊆ P)
    (g : Word → ℝ) (hg : ∀ x, 0 ≤ g x) :
    𝔼 x ∈ words n, 𝔼 a ∈ (X \ P).powerset, g (x \ X ∪ D ∪ a) ≤
      2^P.card * 𝔼 x ∈ words n, g x := by
  have hw : words n = ((range n \ X) ∪ X).powerset := by rw [sdiff_union_of_subset hX]
  have hX' : X = (X \ P) ∪ P := (sdiff_union_of_subset hP).symm
  rw [hw,expect_union sdiff_disjoint,expect_union sdiff_disjoint,mul_expect]
  refine expect_le_expect fun c hc => ?_
  have hc' : Disjoint c X := disjoint_of_subset_left (mem_powerset.mp hc) sdiff_disjoint
  have hL : 𝔼 d ∈ X.powerset, 𝔼 a ∈ (X \ P).powerset, g ((c ∪ d) \ X ∪ D ∪ a) =
      𝔼 a ∈ (X \ P).powerset, g (c ∪ D ∪ a) := by
    have hin : ∀ d ∈ X.powerset, 𝔼 a ∈ (X \ P).powerset, g ((c ∪ d) \ X ∪ D ∪ a) =
        𝔼 a ∈ (X \ P).powerset, g (c ∪ D ∪ a) := by
      intro d hd
      refine expect_congr rfl fun a _ => ?_
      rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hc',
        sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hd),union_empty]
    rw [expect_congr rfl hin,expect_const X.powerset_nonempty]
  rw [hL]
  conv_rhs => rw [hX',expect_union sdiff_disjoint,mul_expect]
  refine expect_le_expect fun a ha => ?_
  have hDP : D ∈ P.powerset := mem_powerset.mpr hD
  have := single_le_expect (s := P.powerset) (f := fun d => g (c ∪ (a ∪ d)))
    (fun _ _ => hg _) hDP
  rw [card_powerset] at this
  push_cast at this
  calc g (c ∪ D ∪ a) = g (c ∪ (a ∪ D)) := by
        congr 1; rw [union_assoc,union_comm D a]
    _ ≤ _ := this

/-- Removing the pins on both words. -/
theorem pin_two {X Y PX PY DX DY : Word} (hX : X ⊆ range n) (hY : Y ⊆ range n)
    (hPX : PX ⊆ X) (hPY : PY ⊆ Y) (hDX : DX ⊆ PX) (hDY : DY ⊆ PY)
    (Φ : Pair → ℝ) (hΦ : ∀ z, 0 ≤ Φ z) :
    𝔼 z ∈ space n, 𝔼 ab ∈ (X \ PX).powerset ×ˢ (Y \ PY).powerset,
      Φ (z.1 \ X ∪ DX ∪ ab.1, z.2 \ Y ∪ DY ∪ ab.2) ≤
        2^PX.card * 2^PY.card * 𝔼 z ∈ space n, Φ z := by
  set A := (X \ PX).powerset
  set B := (Y \ PY).powerset
  have h1 : 𝔼 z ∈ space n, 𝔼 ab ∈ A ×ˢ B, Φ (z.1 \ X ∪ DX ∪ ab.1, z.2 \ Y ∪ DY ∪ ab.2) =
      𝔼 x ∈ words n, 𝔼 a ∈ A, 𝔼 y ∈ words n, 𝔼 b ∈ B,
        Φ (x \ X ∪ DX ∪ a, y \ Y ∪ DY ∪ b) := by
    simp only [expect_product]
    exact expect_congr rfl fun x _ => expect_comm _ _ _
  have h2 : ∀ x a, 𝔼 y ∈ words n, 𝔼 b ∈ B, Φ (x \ X ∪ DX ∪ a, y \ Y ∪ DY ∪ b) ≤
      2^PY.card * 𝔼 y ∈ words n, Φ (x \ X ∪ DX ∪ a, y) := fun x a =>
    pin_one hY hPY hDY (fun y => Φ (x \ X ∪ DX ∪ a, y)) fun _ => hΦ _
  have h3 : ∀ y, 𝔼 x ∈ words n, 𝔼 a ∈ A, Φ (x \ X ∪ DX ∪ a, y) ≤
      2^PX.card * 𝔼 x ∈ words n, Φ (x, y) := fun y =>
    pin_one hX hPX hDX (fun x => Φ (x, y)) fun _ => hΦ _
  rw [h1,expect_product]
  calc
    _ ≤ 𝔼 x ∈ words n, 𝔼 a ∈ A, 2^PY.card * 𝔼 y ∈ words n, Φ (x \ X ∪ DX ∪ a, y) :=
        expect_le_expect fun x _ => expect_le_expect fun a _ => h2 x a
    _ = 2^PY.card * 𝔼 x ∈ words n, 𝔼 a ∈ A, 𝔼 y ∈ words n, Φ (x \ X ∪ DX ∪ a, y) := by
        rw [mul_expect]
        exact expect_congr rfl fun x _ => (mul_expect _ _ _).symm
    _ = 2^PY.card * 𝔼 y ∈ words n, 𝔼 x ∈ words n, 𝔼 a ∈ A, Φ (x \ X ∪ DX ∪ a, y) := by
        rw [expect_comm3 (words n) A (words n),expect_comm3 A (words n) (words n)]
    _ ≤ 2^PY.card * 𝔼 y ∈ words n, 2^PX.card * 𝔼 x ∈ words n, Φ (x, y) :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun y _ => h3 y) (by positivity)
    _ = _ := by
        rw [← mul_expect,expect_comm (words n) (words n)]; ring

/-! ### The kernel tail over references and patterns -/

/-- The varying patterns of a specification. -/
def patterns (X Y : Word) (s : Spec) : Finset (Word × Word) :=
  (X \ s.pinX).powerset ×ˢ (Y \ s.pinY).powerset

/-- The event `𝒱`: both flipped reference words have valuation at most one. -/
def Vflip (s : Spec) (z : Pair) : Prop :=
  LowVal (applyFlip s.flip z).1 ∧ LowVal (applyFlip s.flip z).2

theorem lowval_tested {u v X Y : Word} {s : Spec} (hF : FreeSets n u v X Y)
    {z : Pair} (a b : Word) (h : LowVal (applyFlip s.flip z).1) :
    LowVal (tested X Y s z a b).1 := by
  simp only [tested,LowVal,mem_union,mem_sdiff] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl ⟨h,hF.zeroX⟩))
  · exact Or.inr (Or.inl (Or.inl ⟨h,hF.oneX⟩))

theorem flip_lt {u v X Y : Word} {s : Spec} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hs : s.Admissible u v X Y) : ∀ b i, s.flip = some (b,i) → i < n := by
  intro b i h
  cases b with
  | false => exact mem_range.mp (hu (hs.flipX i h).1)
  | true => exact mem_range.mp (hv (hs.flipY i h).1)

/-- The tail term of the Fejér reduction, against the uniform law: pins cost
`2^{#pins}` and the product has density at most two. -/
theorem tail_le {u v X Y : Word} {s : Spec} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hF : FreeSets n u v X Y) (hs : s.Admissible u v X Y) (F : G n → ℝ) (hF0 : ∀ w, 0 ≤ F w) :
    𝔼 z ∈ space n, (if Vflip s z then
      𝔼 ab ∈ patterns X Y s, F (MiddleBit.product n (tested X Y s z ab.1 ab.2)) else 0) ≤
      2^s.pinX.card * 2^s.pinY.card * (2 * 𝔼 w : G n, F w) := by
  set Φ : Pair → ℝ := fun z' => if LowVal z'.1 then F (MiddleBit.product n z') else 0 with hΦ
  have hΦ0 : ∀ z', 0 ≤ Φ z' := fun z' => by simp only [hΦ]; split_ifs <;> [exact hF0 _; rfl]
  have h1 : ∀ z ∈ space n, (if Vflip s z then
      𝔼 ab ∈ patterns X Y s, F (MiddleBit.product n (tested X Y s z ab.1 ab.2)) else 0) ≤
      𝔼 ab ∈ patterns X Y s, Φ (tested X Y s z ab.1 ab.2) := by
    intro z _
    split_ifs with hV
    · refine le_of_eq (expect_congr rfl fun ab _ => ?_)
      simp only [hΦ]
      rw [ite_pos' (lowval_tested hF ab.1 ab.2 hV.1)]
    · exact expect_nonneg fun _ _ => hΦ0 _
  have h2 : 𝔼 z ∈ space n, 𝔼 ab ∈ patterns X Y s, Φ (tested X Y s z ab.1 ab.2) =
      𝔼 z ∈ space n, 𝔼 ab ∈ patterns X Y s,
        Φ (z.1 \ X ∪ s.valX ∪ ab.1, z.2 \ Y ∪ s.valY ∪ ab.2) :=
    flip_avg (flip_lt hu hv hs) (fun w => 𝔼 ab ∈ patterns X Y s,
      Φ (w.1 \ X ∪ s.valX ∪ ab.1, w.2 \ Y ∪ s.valY ∪ ab.2))
  have h3 := pin_two (hF.subX.trans hu) (hF.subY.trans hv) hs.pinX hs.pinY hs.valX hs.valY Φ hΦ0
  have h4 : 𝔼 z ∈ space n, Φ z ≤ 2 * 𝔼 w : G n, F w := by
    rw [expect_product]
    have hE : 0 ≤ 𝔼 w : G n, F w := expect_nonneg fun w _ => hF0 w
    calc 𝔼 x ∈ words n, 𝔼 y ∈ words n, Φ (x,y) ≤ 𝔼 x ∈ words n, 2 * 𝔼 w : G n, F w := by
          refine expect_le_expect fun x _ => ?_
          simp only [hΦ]
          by_cases hx : LowVal x
          · simp only [hx,↓reduceIte]
            exact lowval_density hx F hF0
          · simp only [hx,↓reduceIte,expect_const_zero]
            linarith
      _ = _ := expect_const (powerset_nonempty _) _
  calc _ ≤ 𝔼 z ∈ space n, 𝔼 ab ∈ patterns X Y s, Φ (tested X Y s z ab.1 ab.2) :=
        expect_le_expect h1
    _ ≤ 2^s.pinX.card * 2^s.pinY.card * 𝔼 z ∈ space n, Φ z := by rw [h2]; exact h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### The miss probability and the second moment (9) -/

theorem prob_real {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (prob s P : ℝ) = ((s.filter P).card : ℝ) / s.card := by
  unfold prob; rw [flag_avg]; push_cast; rfl

/-- **Fejér reduction** against the target condition (2): for an admissible
specification and either target `t`, with `W = 2K`, the miss probability is at
most `P(𝒱 \ 𝒢) + 4 E[1_{𝒱∩𝒢} |Σ_{0<|h|<H} c_h M_h|^2] + 2^{#pins} · 4 N/(HK)`.
Here `M_h` averages `e(h x y/N)` over the varying patterns. -/
theorem miss_le {u v X Y : Word} {s : Spec} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hF : FreeSets n u v X Y) (hs : s.Admissible u v X Y) (t : Bool) {H K : ℕ}
    (hH : 0 < H) (hK : 0 < K) (hKN : 2 * K < 2^n) (Gd : Pair → Prop) :
    (prob (space n) (MissEvent n (2 * K) X Y s t) : ℝ) ≤
      (prob (space n) (fun z => Vflip s z ∧ ¬ Gd z) : ℝ) +
      4 * 𝔼 z ∈ space n, (if Vflip s z ∧ Gd z then
        ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, SixFifths.coef H (centre n K t) h *
          Mfam (patterns X Y s) (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2
        else 0) +
      2^(s.pinX.card + s.pinY.card) * 4 * ((2:ℝ)^n / (H * K)) := by
  have hne : (patterns X Y s).Nonempty := ⟨(∅,∅),by simp [patterns]⟩
  have hmono : (prob (space n) (MissEvent n (2 * K) X Y s t) : ℝ) ≤
      (prob (space n) (fun z => Vflip s z ∧ ∀ ab ∈ patterns X Y s,
        K ≤ zdist (MiddleBit.product n (tested X Y s z ab.1 ab.2) - centre n K t)) : ℝ) := by
    have : prob (space n) (MissEvent n (2 * K) X Y s t) ≤
        prob (space n) (fun z => Vflip s z ∧ ∀ ab ∈ patterns X Y s,
          K ≤ zdist (MiddleBit.product n (tested X Y s z ab.1 ab.2) - centre n K t)) := by
      refine prob_mono fun z _ hz => ⟨⟨hz.1,hz.2.1⟩,fun ab hab => ?_⟩
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact far_of_not_hit hKN (hz.2.2 ab.1 (mem_powerset.mp ha) ab.2 (mem_powerset.mp hb))
    exact_mod_cast this
  have hred := fejer_reduction (space n) hne hH
    (fun z ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) (centre n K t) K (Vflip s) Gd
  rw [← prob_real,← prob_real] at hred
  have htail := tail_le hu hv hF hs
    (fun w => fejer H ((w - centre n K t).val / ((2^n : ℕ) : ℝ)) *
      (if K ≤ zdist (w - centre n K t) then 1 else 0))
    (fun w => mul_nonneg (fejer_nonneg _ _) (by split_ifs <;> norm_num))
  have hft := fejer_tail (N := 2^n) hH hK (centre n K t)
  have hcast : ((2^n : ℕ) : ℝ) = (2:ℝ)^n := by push_cast; rfl
  rw [hcast] at hft
  refine (hmono.trans hred).trans (add_le_add (le_refl _) ?_)
  calc 2 * 𝔼 z ∈ space n, (if Vflip s z then 𝔼 ab ∈ patterns X Y s,
        fejer H ((MiddleBit.product n (tested X Y s z ab.1 ab.2) - centre n K t).val /
          ((2^n : ℕ) : ℝ)) * (if K ≤ zdist (MiddleBit.product n (tested X Y s z ab.1 ab.2) -
            centre n K t) then 1 else 0) else 0)
      ≤ 2 * (2^s.pinX.card * 2^s.pinY.card * (2 * ((2:ℝ)^n / (H * K)))) := by
        refine mul_le_mul_of_nonneg_left (htail.trans ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (by positivity)
        simpa [hcast] using hft
    _ = 2^(s.pinX.card + s.pinY.card) * 4 * ((2:ℝ)^n / (H * K)) := by rw [pow_add]; ring

theorem lt_of_real_lt {q : ℚ} {k : ℕ} (h : (q : ℝ) < 1 / 2^k) : q < 1 / 2^k := by
  have e : ((1 / 2^k : ℚ) : ℝ) = 1 / 2^k := by
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  rw [← e] at h
  exact Rat.cast_lt.mp h

/-- The target condition (2) for given free sets follows once, for every
admissible specification and target, the discarded part of `𝒱`, the second
moment (9) and the kernel tail sum to less than `2^{-4000}`. -/
theorem targets_of_moment {u v X Y : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hF : FreeSets n u v X Y) {H K : ℕ} (hH : 0 < H) (hK : 0 < K) (hKN : 2 * K < 2^n)
    (Gd : Spec → Bool → Pair → Prop)
    (hsmall : ∀ s : Spec, s.Admissible u v X Y → ∀ t : Bool,
      (prob (space n) (fun z => Vflip s z ∧ ¬ Gd s t z) : ℝ) +
      4 * 𝔼 z ∈ space n, (if Vflip s z ∧ Gd s t z then
        ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, SixFifths.coef H (centre n K t) h *
          Mfam (patterns X Y s) (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2
        else 0) +
      2^(s.pinX.card + s.pinY.card) * 4 * ((2:ℝ)^n / (H * K)) < 1 / 2^4000) :
    Targets n (2 * K) u v X Y := by
  refine ⟨hF,fun s hs t => ?_⟩
  have h1 := (miss_le hu hv hF hs t hH hK hKN (Gd s t)).trans_lt (hsmall s hs t)
  exact lt_of_real_lt h1

end SixFifths
