module

public import SixFifthsTestHBase

/-! The exclusion (15) in the proof of test H. A reference word `y` is good if
`|2^{R-1} k y|_{N/2} ≥ 2D` for every integer `k ≠ 0` with `|2^{R-1} k| < 2H`,
that is, for every possible difference of two distinct frequencies in a class
modulo `2^{R-1}`. For `y` of valuation at most one the residue is an odd
multiple of `2^{R-1+ν(k)+ν(y)}`, which bounds the probability of a bad `y`
by `O(H D/(2^{R-1} N))`. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators Classical

/-- The good event `𝒢` of test H: the complement of the exclusion (15). -/
def GoodY (n R H D : ℕ) (y : Word) : Prop :=
  ∀ k : ℤ, k ≠ 0 → k.natAbs * 2^(R-1) < 2 * H → 2 * D ≤ icd (2^(n-1)) (2^(R-1) * k * num y)

/-- The event `𝒢` depends only on the digits below the top `R`. -/
theorem goodY_top {n R H D : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) {yl yt : Word}
    (hyt : yt ⊆ Ico (n - R) n) (hdis : Disjoint yl yt) :
    GoodY n R H D (yl ∪ yt) ↔ GoodY n R H D yl := by
  obtain ⟨q,hq⟩ : 2^(n-R) ∣ num yt := pow_dvd_num fun i hi => (mem_Ico.mp (hyt hi)).1
  have key (k : ℤ) : icd (2^(n-1)) (2^(R-1) * k * num (yl ∪ yt)) =
      icd (2^(n-1)) (2^(R-1) * k * num yl) := by
    rw [num_union hdis,hq]
    have : (2:ℤ)^(R-1) * k * ((num yl + 2^(n-R) * q : ℕ) : ℤ) =
        2^(R-1) * k * num yl + (k * q) * ((2^(n-1) : ℕ) : ℤ) := by
      have h2 : (2:ℤ)^(n-1) = 2^(R-1) * 2^(n-R) := by rw [← pow_add]; congr 1; omega
      push_cast; rw [h2]; ring
    rw [this,icd_add_mul]
  unfold GoodY
  simp_rw [key]

/-- Counting the bad words for one multiplier `2^E k_o`, `k_o` odd. -/
theorem count_bad {n E : ℕ} (hE : E + 3 ≤ n) {ko : ℤ} (hko : Odd ko) (T : ℕ) :
    ((words n).filter fun y => LowVal y ∧ icd (2^(n-1)) (2^E * ko * num y) < T).card ≤ 4 * T := by
  set M : ℕ := 2^(n-1-E) with hM
  have hMpos : 0 < M := by positivity
  have : NeZero M := ⟨hMpos.ne'⟩
  have hNM : (2:ℕ)^(n-1) = 2^E * M := by rw [hM,← pow_add]; congr 1; omega
  obtain ⟨T',hT'⟩ : ∃ T' : ℕ, T' = (T - 1) / 2^E := ⟨_,rfl⟩
  let φ : Word → ℤ := fun y => ((ko * num y : ℤ) : ZMod M).valMinAbs
  let ψ : Word → ℕ := fun y => num y / M
  set S := (words n).filter fun y => LowVal y ∧ icd (2^(n-1)) (2^E * ko * num y) < T
  have hmaps : ∀ y ∈ S, (φ y,ψ y) ∈ ((Icc (-(T':ℤ)) T').erase 0) ×ˢ range (2^(E+1)) := by
    intro y hy
    obtain ⟨hyw,hlow,hlt⟩ := mem_filter.mp hy
    have hyn : num y < 2^n := num_lt (mem_powerset.mp hyw)
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,?_⟩,mem_range.mpr ?_⟩
    · -- the residue is not zero
      intro h0
      have h0' : ((ko * num y : ℤ) : ZMod M) = 0 := (ZMod.valMinAbs_eq_zero _).mp h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
      obtain ⟨e,o,ho,he,hyo⟩ : ∃ e o : ℕ, Odd o ∧ e ≤ 1 ∧ num y = 2^e * o := by
        rcases lv_of_lowVal hlow with h | h
        · obtain ⟨o,ho,hyo⟩ := lv_num h; exact ⟨0,o,ho,by omega,hyo⟩
        · obtain ⟨o,ho,hyo⟩ := lv_num h; exact ⟨1,o,ho,le_refl _,hyo⟩
      have h2 : ((2^(e+1) : ℕ) : ℤ) ∣ (M : ℤ) := by
        rw [hM]; push_cast; exact pow_dvd_pow 2 (by omega)
      have h3 := h2.trans h0'
      rw [hyo] at h3
      push_cast at h3
      have h4 : (2:ℤ)^(e+1) ∣ 2^e * (ko * o) := by
        have : ko * (2^e * (o : ℤ)) = 2^e * (ko * o) := by ring
        rwa [this] at h3
      rw [pow_succ] at h4
      have h5 := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^e ≠ 0)).mp h4
      have h6 : Odd (ko * (o : ℤ)) := hko.mul (by exact_mod_cast ho)
      exact (Int.not_even_iff_odd.mpr h6) (even_iff_two_dvd.mpr h5)
    · -- the residue is small
      have h1 := icd_scale (M := M) E (ko * num y)
      rw [← hNM] at h1
      have h2 : (2^E * ko * num y : ℤ) = 2^E * (ko * num y) := by ring
      have h1' : 2^E * icd M (ko * num y) < T := by
        have : icd (2^(n-1)) ((2^E * (ko * num y) : ℤ)) < T := by
          rw [← h2]; exact_mod_cast hlt
        exact lt_of_le_of_lt (by exact_mod_cast h1) this
      have h3 : icd M (ko * num y) ≤ T' := by
        rw [hT',Nat.le_div_iff_mul_le (by positivity)]
        have := Nat.le_sub_one_of_lt h1'
        linarith [mul_comm (2^E) (icd M (ko * num y))]
      have h4 : (φ y).natAbs ≤ T' := h3
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · have : num y < M * 2^(E+1) := by
        rw [hM,← pow_add]; exact hyn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Nat.div_lt_of_lt_mul this
  have hinj : Set.InjOn (fun y => (φ y,ψ y)) S := by
    intro y hy y' hy' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1,he2⟩ := he
    have hc : ((ko * num y : ℤ) : ZMod M) = ((ko * num y' : ℤ) : ZMod M) :=
      ZMod.valMinAbs_inj.mp he1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
    have hcop : IsCoprime ko (M : ℤ) := by
      rw [hM]; push_cast; exact hko.isCoprime_two.pow_right
    have hd : (M : ℤ) ∣ (num y' : ℤ) - num y := by
      have : ko * num y' - ko * num y = ko * ((num y' : ℤ) - num y) := by ring
      rw [this] at hc
      exact hcop.symm.dvd_of_dvd_mul_left hc
    have hmod : num y % M = num y' % M := by
      have h1 : ((num y' : ℤ)) % M = (num y : ℤ) % M := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd hd)
      exact_mod_cast h1.symm
    have : num y = num y' := by
      rw [← Nat.div_add_mod (num y) M,← Nat.div_add_mod (num y') M,hmod]
      simp only [ψ] at he2
      rw [he2]
    exact num_inj this
  calc S.card = (S.image fun y => (φ y,ψ y)).card := (card_image_of_injOn hinj).symm
    _ ≤ (((Icc (-(T':ℤ)) T').erase 0) ×ˢ range (2^(E+1))).card := card_le_card fun q hq => by
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hq; exact hmaps y hy
    _ = 2 * T' * 2^(E+1) := by
        rw [card_product,card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc,
          card_range]
        congr 1; omega
    _ ≤ 4 * T := by
        have : T' * 2^E ≤ T - 1 := hT' ▸ Nat.div_mul_le_self _ _
        rw [pow_succ]
        have : 2 * T' * (2^E * 2) = 4 * (T' * 2^E) := by ring
        omega

/-- The bad words among those of valuation at most one. -/
theorem count_not_good {n R H D : ℕ} (hR : 1 ≤ R) (hH : 2 * H * 8 ≤ 2^n) :
    (((words n).filter fun y => LowVal y ∧ ¬ GoodY n R H D y).card : ℝ) ≤
      4 * H / 2^(R-1) * (8 * D) := by
  set K := ((Icc (-(2 * H : ℤ)) (2 * H)).filter fun k : ℤ => k ≠ 0 ∧ k.natAbs * 2^(R-1) < 2 * H)
  have hsub : ((words n).filter fun y => LowVal y ∧ ¬ GoodY n R H D y) ⊆
      K.biUnion fun k => (words n).filter fun y =>
        LowVal y ∧ icd (2^(n-1)) (2^(R-1) * k * num y) < 2 * D := by
    intro y hy
    obtain ⟨hyw,hlow,hbad⟩ := mem_filter.mp hy
    simp only [GoodY,not_forall,not_le] at hbad
    obtain ⟨k,hk0,hkH,hlt⟩ := hbad
    refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hk0,hkH⟩,
      mem_filter.mpr ⟨hyw,hlow,hlt⟩⟩
    · have : k.natAbs ≤ k.natAbs * 2^(R-1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    · have : k.natAbs ≤ k.natAbs * 2^(R-1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
  have hk : ∀ k ∈ K, ((words n).filter fun y =>
      LowVal y ∧ icd (2^(n-1)) (2^(R-1) * k * num y) < 2 * D).card ≤ 4 * (2 * D) := by
    intro k hkK
    obtain ⟨-,hk0,hkH⟩ := mem_filter.mp hkK
    obtain ⟨ko,hko,he⟩ := nu_spec hk0
    set v := nu k with hv
    have hE : (R - 1 + v) + 3 ≤ n := by
      have h1 := pow_nu_le hk0
      have h2 : 2^(R - 1 + v) < 2 * H := by
        rw [pow_add]
        calc 2^(R-1) * 2^v ≤ 2^(R-1) * k.natAbs := Nat.mul_le_mul_left _ h1
          _ = k.natAbs * 2^(R-1) := mul_comm _ _
          _ < 2 * H := hkH
      have h3 : 2^(R - 1 + v) < 2^(n-2) := by
        have : 2^(n-2) * 4 = 2^n := by
          rw [show (4:ℕ) = 2^2 by norm_num,← pow_add]; congr 1
          by_contra hc
          have : n ≤ 2 := by omega
          have : 2^n ≤ 4 := by
            calc 2^n ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) this
              _ = 4 := by norm_num
          have : 0 < H := by
            by_contra h0
            have : H = 0 := by omega
            subst this; simp at hkH
          omega
        omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
      omega
    have hrw : ∀ y : Word, (2:ℤ)^(R-1) * k * num y = 2^(R - 1 + v) * ko * num y := by
      intro y; rw [he,pow_add]; ring
    simp_rw [hrw]
    exact count_bad hE hko (2 * D)
  have hKc : (K.card : ℝ) ≤ 2 * (2 * H) / 2^(R-1) := by
    have hinj : Set.InjOn (fun k : ℤ => 2^(R-1) * k) K := by
      intro a _ b _ hab
      exact mul_left_cancel₀ (by positivity) hab
    rw [← card_image_of_injOn hinj]
    have := card_mult_le (K.image fun k : ℤ => 2^(R-1) * k) (R-1) (2 * H) (by
      intro q hq
      obtain ⟨k,hkK,rfl⟩ := mem_image.mp hq
      obtain ⟨-,hk0,hkH⟩ := mem_filter.mp hkK
      refine ⟨mul_ne_zero (by positivity) hk0,dvd_mul_right _ _,?_⟩
      rw [Int.natAbs_mul,Int.natAbs_pow]
      simpa [mul_comm] using hkH)
    push_cast at this
    exact this
  calc (((words n).filter fun y => LowVal y ∧ ¬ GoodY n R H D y).card : ℝ)
      ≤ ((K.biUnion fun k => (words n).filter fun y =>
          LowVal y ∧ icd (2^(n-1)) (2^(R-1) * k * num y) < 2 * D).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ k ∈ K, (((words n).filter fun y =>
          LowVal y ∧ icd (2^(n-1)) (2^(R-1) * k * num y) < 2 * D).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ K, ((4 * (2 * D) : ℕ) : ℝ) := sum_le_sum fun k hk' => by exact_mod_cast hk k hk'
    _ = K.card * (8 * D) := by rw [sum_const,nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * (2 * H) / 2^(R-1) * (8 * D) := by gcongr
    _ = 4 * H / 2^(R-1) * (8 * D) := by ring

/-- The probability of `𝒱 \ 𝒢`, with `𝒢` read on the flipped reference. -/
theorem prob_excl {n R H D : ℕ} (hR : 1 ≤ R) (hH : 2 * H * 8 ≤ 2^n) {s : Spec}
    (hf : ∀ b i, s.flip = some (b,i) → i < n) :
    (prob (space n) (fun z => Vflip s z ∧ ¬ GoodY n R H D (applyFlip s.flip z).2) : ℝ) ≤
      4 * H / 2^(R-1) * (8 * D) / 2^n := by
  have h1 : (prob (space n) (fun z => Vflip s z ∧ ¬ GoodY n R H D (applyFlip s.flip z).2) : ℝ) =
      𝔼 z ∈ space n, (fun w : Pair => if LowVal w.1 ∧ LowVal w.2 ∧
        ¬ GoodY n R H D w.2 then (1:ℝ) else 0) (applyFlip s.flip z) := by
    rw [prob_real,expect_eq_sum_div_card,sum_boole]
    simp only [Vflip,and_assoc]
  rw [h1,flip_avg hf (fun w : Pair => if LowVal w.1 ∧ LowVal w.2 ∧
        ¬ GoodY n R H D w.2 then (1:ℝ) else 0)]
  have h2 : ∀ z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 ∧ ¬ GoodY n R H D z.2 then (1:ℝ) else 0) ≤
      (if LowVal z.2 ∧ ¬ GoodY n R H D z.2 then (1:ℝ) else 0) := by
    intro z _
    split_ifs with ha hb
    · exact le_refl _
    · exact absurd ⟨ha.2.1,ha.2.2⟩ hb
    · norm_num
    · exact le_refl _
  have h3 : ∀ x ∈ words n, 𝔼 y ∈ words n,
      (if LowVal (x,y).2 ∧ ¬ GoodY n R H D (x,y).2 then (1:ℝ) else 0) =
      (((words n).filter fun y => LowVal y ∧ ¬ GoodY n R H D y).card : ℝ) / 2^n := by
    intro x _
    rw [expect_eq_sum_div_card,sum_boole,card_powerset,card_range]
    push_cast
    rfl
  calc _ ≤ 𝔼 z ∈ space n, (if LowVal z.2 ∧ ¬ GoodY n R H D z.2 then (1:ℝ) else 0) :=
        expect_le_expect h2
    _ = (((words n).filter fun y => LowVal y ∧ ¬ GoodY n R H D y).card : ℝ) / 2^n := by
        rw [expect_product,expect_congr rfl h3,expect_const (powerset_nonempty _)]
    _ ≤ _ := div_le_div_of_nonneg_right (count_not_good hR hH) (by positivity)

end SixFifths.HTest
