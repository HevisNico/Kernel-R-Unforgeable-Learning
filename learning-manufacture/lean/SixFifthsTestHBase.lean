module

public import SixFifthsMiss
public import SixFifthsSumm

/-! Basic tools for the proof of test H of the six-fifths paper ("Separating
different frequencies"). We restate the numerical hypothesis `TestH` of the cut
part verbatim, and collect the arithmetic used in the proof: the cyclic distance
of an integer to the multiples of a modulus, the 2-adic valuation of a
frequency, the average of a character over a dyadic block of digits, the
expansion of a mean square over characters, and the average `M_h` written with
an integer frequency `h`. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators ComplexConjugate

/-! ### The numerical hypothesis of test H, as in the cut part -/

/-- The number of elements of `S` in `[lo,hi)` (verbatim copy of `countIn`). -/
def countIn (S : Finset ℕ) (lo hi : ℕ) : ℕ := (S.filter fun i => lo ≤ i ∧ i < hi).card

/-- Test H (5): for `p/2 ≤ R ≤ n`, the sets `U ∩ [R,n)` and
`V ∩ [max(R,2p-R), min(n,R+p))` have total count at least `p`
(verbatim copy of the cut part's `TestH`). -/
def TestH (n p R : ℕ) (U V : Finset ℕ) : Prop :=
  p ≤ 2 * R ∧ R ≤ n ∧ p ≤ countIn U R n + countIn V (max R (2 * p - R)) (min n (R + p))

/-! ### Cyclic distance of an integer -/

/-- The distance `|a|_M` of the integer `a` to the nearest multiple of `M`. -/
def icd (M : ℕ) (a : ℤ) : ℕ := ((a : ZMod M).valMinAbs).natAbs

variable {M : ℕ}

theorem icd_le [NeZero M] (a k : ℤ) : icd M a ≤ (a - k * M).natAbs := by
  unfold icd
  apply ZMod.natAbs_min_of_le_div_two M
  · rw [ZMod.coe_valMinAbs]; push_cast; simp
  · exact ZMod.natAbs_valMinAbs_le _

theorem icd_le_natAbs [NeZero M] (a : ℤ) : icd M a ≤ a.natAbs := by
  simpa using icd_le (M := M) a 0

theorem icd_le_half [NeZero M] (a : ℤ) : icd M a ≤ M / 2 := ZMod.natAbs_valMinAbs_le _

theorem icd_add_le (a b : ℤ) : icd M (a + b) ≤ icd M a + icd M b := by
  unfold icd
  rw [Int.cast_add]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem icd_neg (a : ℤ) : icd M (-a) = icd M a := by
  unfold icd; rw [Int.cast_neg,ZMod.natAbs_valMinAbs_neg]

theorem icd_congr {a b : ℤ} (h : (a : ZMod M) = b) : icd M a = icd M b := by
  unfold icd; rw [h]

theorem icd_add_mul (a q : ℤ) : icd M (a + q * M) = icd M a := by
  apply icd_congr; push_cast; simp

theorem icd_sub_le [NeZero M] (a b : ℤ) : icd M a ≤ icd M (a + b) + b.natAbs := by
  have h := icd_add_le (M := M) (a + b) (-b)
  rw [add_neg_cancel_right,icd_neg] at h
  exact h.trans (Nat.add_le_add_left (icd_le_natAbs b) _)

/-- A representative of minimal modulus. -/
theorem icd_rep [NeZero M] (a : ℤ) :
    ∃ r k : ℤ, r.natAbs = icd M a ∧ r.natAbs ≤ M / 2 ∧ a = r + k * M := by
  have h : (((a : ZMod M).valMinAbs : ℤ) : ZMod M) = (a : ZMod M) := ZMod.coe_valMinAbs _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k,hk⟩ := h
  exact ⟨(a : ZMod M).valMinAbs,k,rfl,ZMod.natAbs_valMinAbs_le _,by linarith⟩

theorem icd_le_double [NeZero M] (a : ℤ) : icd M a ≤ icd (2 * M) a := by
  have : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩
  obtain ⟨r,k,hr,-,he⟩ := icd_rep (M := 2 * M) a
  rw [← hr]
  have := icd_le (M := M) a (2 * k)
  rw [he] at this ⊢
  convert this using 2
  push_cast; ring

/-- Scaling by `2^E` scales the cyclic distance modulo `2^E M`. -/
theorem icd_scale [NeZero M] (E : ℕ) (a : ℤ) :
    2^E * icd M a ≤ icd (2^E * M) (2^E * a) := by
  have : NeZero (2^E * M) := ⟨by have := NeZero.ne M; positivity⟩
  obtain ⟨r,k,hr,-,he⟩ := icd_rep (M := 2^E * M) (2^E * a)
  have hd : (2:ℤ)^E ∣ r := ⟨a - k * M,by push_cast at he; linarith⟩
  obtain ⟨r',rfl⟩ := hd
  have h1 := icd_le (M := M) a k
  have h2 : a - k * M = r' := by
    have : (2:ℤ)^E * (a - k * M) = 2^E * r' := by push_cast at he; linarith
    exact mul_left_cancel₀ (by positivity) this
  rw [h2] at h1
  rw [← hr,Int.natAbs_mul,Int.natAbs_pow]
  simpa using Nat.mul_le_mul_left (2^E) h1

/-! ### The 2-adic valuation of a frequency -/

/-- The 2-adic valuation `ν(h)` of a nonzero integer. -/
def nu (h : ℤ) : ℕ := h.natAbs.factorization 2

theorem nu_spec {h : ℤ} (hh : h ≠ 0) : ∃ h' : ℤ, Odd h' ∧ h = 2^(nu h) * h' := by
  have hm : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have hd : (2:ℤ)^(nu h) ∣ h := by
    have : ((2^(nu h) : ℕ) : ℤ) ∣ h := Int.natCast_dvd.mpr (by simpa [nu] using Nat.ordProj_dvd h.natAbs 2)
    simpa using this
  obtain ⟨h',he⟩ := hd
  refine ⟨h',?_,he⟩
  rw [← Int.natAbs_odd]
  have h1 := Nat.ordProj_mul_ordCompl_eq_self h.natAbs 2
  have h2 : h.natAbs = 2^(nu h) * h'.natAbs := by
    have := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_pow] at this
    simpa using this
  have h3 : h'.natAbs = ordCompl[2] h.natAbs := by
    have hp : 0 < 2^(nu h) := by positivity
    have : 2^(nu h) * h'.natAbs = 2^(nu h) * ordCompl[2] h.natAbs := by
      rw [← h2]; exact h1.symm
    exact Nat.eq_of_mul_eq_mul_left hp this
  rw [h3,Nat.odd_iff]
  have := Nat.not_dvd_ordCompl Nat.prime_two hm
  omega

theorem nu_dvd (h : ℤ) : (2:ℤ)^(nu h) ∣ h := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact dvd_zero _
  obtain ⟨h',-,he⟩ := nu_spec hh
  exact ⟨h',he⟩

theorem pow_nu_le {h : ℤ} (hh : h ≠ 0) : 2^(nu h) ≤ h.natAbs := by
  obtain ⟨h',ho,he⟩ := nu_spec hh
  have : h'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h0 => by rw [h0] at ho; exact Int.not_odd_zero ho)
  have h2 : h.natAbs = 2^(nu h) * h'.natAbs := by
    have := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_pow] at this
    simpa using this
  rw [h2]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)

/-- The band `s` of a frequency: `2^s ≤ |h| < 2^{s+1}`. -/
def band (h : ℤ) : ℕ := Nat.log 2 h.natAbs

theorem band_spec {h : ℤ} (hh : h ≠ 0) : 2^(band h) ≤ h.natAbs ∧ h.natAbs < 2^(band h + 1) :=
  ⟨Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hh),Nat.lt_pow_succ_log_self (by norm_num) _⟩

theorem nu_le_band {h : ℤ} (hh : h ≠ 0) : nu h ≤ band h := by
  have h1 := pow_nu_le hh
  have h2 := (band_spec hh).2
  have : 2^(nu h) < 2^(band h + 1) := lt_of_le_of_lt h1 h2
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  omega

/-- Nonzero multiples of `2^v` below `M` in modulus number at most `2M/2^v`. -/
theorem card_mult_le (S : Finset ℤ) (v K : ℕ)
    (hS : ∀ h ∈ S, h ≠ 0 ∧ (2:ℤ)^v ∣ h ∧ h.natAbs < K) :
    (S.card : ℝ) ≤ 2 * K / 2^v := by
  obtain ⟨T,hTdef⟩ : ∃ T : ℕ, T = (K - 1) / 2^v := ⟨_,rfl⟩
  have hinj : Set.InjOn (fun h : ℤ => h / 2^v) S := by
    intro a ha b hb hab
    simp only at hab
    have h1 := Int.ediv_mul_cancel (hS a ha).2.1
    have h2 := Int.ediv_mul_cancel (hS b hb).2.1
    rw [← h1,← h2,hab]
  have himg : S.image (fun h : ℤ => h / 2^v) ⊆ (Icc (-(T:ℤ)) T).erase 0 := by
    intro q hq
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hq
    obtain ⟨h0,⟨m,hm⟩,hlt⟩ := hS h hh
    have hpos : (0:ℤ) < 2^v := by positivity
    have hq' : h / 2^v = m := by rw [hm]; exact Int.mul_ediv_cancel_left _ hpos.ne'
    rw [hq']
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact h0 hm
    have hmT : m.natAbs ≤ T := by
      have : h.natAbs = 2^v * m.natAbs := by rw [hm,Int.natAbs_mul,Int.natAbs_pow]; rfl
      rw [hTdef,Nat.le_div_iff_mul_le (by positivity)]
      rw [this] at hlt
      have := Nat.le_sub_one_of_lt hlt
      linarith [mul_comm (2^v) m.natAbs]
    refine mem_erase.mpr ⟨hm0,mem_Icc.mpr ⟨?_,?_⟩⟩ <;> omega
  have hc : S.card ≤ 2 * T := by
    rw [← card_image_of_injOn hinj]
    refine (card_le_card himg).trans ?_
    rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩),Int.card_Icc]
    omega
  have hT : (T : ℝ) * 2^v ≤ K := by
    have : T * 2^v ≤ K := hTdef ▸ (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * 2^v ≤ (2 * T : ℕ) * 2^v := by gcongr
    _ = 2 * (T * 2^v) := by push_cast; ring
    _ ≤ 2 * K := by linarith

/-! ### Valuations of words -/

/-- The word `x` has valuation exactly `e`. -/
def Lv (e : ℕ) (x : Word) : Prop := e ∈ x ∧ ∀ i < e, i ∉ x

theorem lv_of_lowVal {x : Word} (h : LowVal x) : Lv 0 x ∨ Lv 1 x := by
  by_cases h0 : 0 ∈ x
  · exact Or.inl ⟨h0,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rcases h with h | h
    · exact absurd h h0
    · refine Or.inr ⟨h,fun i hi => ?_⟩
      have : i = 0 := by omega
      rw [this]; exact h0

theorem lv_num {e : ℕ} {x : Word} (h : Lv e x) : ∃ o : ℕ, Odd o ∧ num x = 2^e * o := by
  have hx : x = insert e (x.erase e) := (insert_erase h.1).symm
  have hgt : ∀ i ∈ x.erase e, e + 1 ≤ i := by
    intro i hi
    have hie := ne_of_mem_erase hi
    have := mem_of_mem_erase hi
    by_contra hc
    exact h.2 i (by omega) this
  obtain ⟨q,hq⟩ : 2^(e+1) ∣ num (x.erase e) := dvd_sum fun i hi => pow_dvd_pow 2 (hgt i hi)
  refine ⟨1 + 2 * q,⟨q,by ring⟩,?_⟩
  rw [hx,num,sum_insert (notMem_erase e x)]
  change 2^e + num (x.erase e) = _
  rw [hq,pow_succ]
  ring

theorem lv_union {e : ℕ} {x b : Word} (h : Lv e x) (hb : ∀ i ∈ b, e < i) : Lv e (x ∪ b) :=
  ⟨mem_union_left _ h.1,fun i hi hm => by
    rcases mem_union.mp hm with hm | hm
    · exact h.2 i hi hm
    · have := hb i hm; omega⟩

/-! ### Characters over a dyadic block -/

/-- The average of `e(k·num T/2^{a+r})` over the words `T` supported on
`[a,a+r)` is the indicator of `2^r ∣ k`. -/
theorem avg_block (a r : ℕ) (k : ℤ) :
    𝔼 T ∈ (Ico a (a + r)).powerset, e (k * num T / 2^(a+r)) =
      if (2:ℤ)^r ∣ k then 1 else 0 := by
  have hrw : ∀ T ∈ (Ico a (a + r)).powerset, e (k * num T / 2^(a+r)) =
      e ((k / 2^(a+r) : ℝ) * num T) := fun T _ => by congr 1; ring
  rw [expect_congr rfl hrw]
  change avgE _ _ = _
  rw [avgE_prod]
  split_ifs with hd
  · obtain ⟨q,rfl⟩ := hd
    refine prod_eq_one fun i hi => ?_
    have hi' := mem_Ico.mp hi
    have : ((2^r * q : ℤ) : ℝ) / 2^(a+r) * 2^i = ((q * 2^(i - a) : ℤ) : ℝ) := by
      have h2 : (2:ℝ)^i = 2^a * 2^(i-a) := by rw [← pow_add]; congr 1; omega
      push_cast
      rw [h2,pow_add]
      field_simp
    rw [this,e_intCast]
    norm_num
  · have hk : k ≠ 0 := fun h0 => hd (h0 ▸ dvd_zero _)
    obtain ⟨k',hk',he⟩ := nu_spec hk
    set v := nu k with hv
    have hj : v < r := by
      by_contra hc
      exact hd (he ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _)
    refine prod_eq_zero (i := a + r - 1 - v) (mem_Ico.mpr ⟨by omega,by omega⟩) ?_
    have : (k : ℝ) / 2^(a+r) * 2^(a + r - 1 - v) = (k' : ℝ) / 2 := by
      have h2 : (2:ℝ)^(a+r) = 2^(a + r - 1 - v) * 2^v * 2 := by
        rw [← pow_add,← pow_succ]; congr 1; omega
      rw [he,h2]
      push_cast
      field_simp
    rw [this,e_odd_half hk']
    ring

/-- `2^R` divides `d · 2^{ex} o` with `o` odd iff `2^{R-ex}` divides `d`. -/
theorem pow_dvd_mul_odd {R ex : ℕ} (hex : ex ≤ R) {o : ℤ} (ho : Odd o) (d : ℤ) :
    (2:ℤ)^R ∣ d * (2^ex * o) ↔ (2:ℤ)^(R - ex) ∣ d := by
  have hR : (2:ℤ)^R = 2^(R - ex) * 2^ex := by rw [← pow_add]; congr 1; omega
  constructor
  · intro h
    have hc : IsCoprime ((2:ℤ)^R) o := (ho.isCoprime_two.pow_right (n := R)).symm
    have h1 : (2:ℤ)^R ∣ d * 2^ex := by
      have : d * (2^ex * o) = (d * 2^ex) * o := by ring
      rw [this] at h
      exact hc.dvd_of_dvd_mul_right h
    rw [hR] at h1
    exact (mul_dvd_mul_iff_right (by positivity)).mp h1
  · rintro ⟨q,rfl⟩
    exact ⟨q * o,by rw [hR]; ring⟩

/-! ### Mean squares over characters -/

/-- The mean square of a trigonometric sum is a quadratic form in the averaged
characters. -/
theorem expect_sq_sum {ι : Type*} (T : Finset ι) (F : Finset ℤ) (a : ℤ → ℂ) (φ : ι → ℝ) :
    𝔼 t ∈ T, ‖∑ h ∈ F, a h * e (h * φ t)‖^2 =
      (∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') * 𝔼 t ∈ T, e ((h - h') * φ t)).re := by
  have hsq (t : ι) : ‖∑ h ∈ F, a h * e (h * φ t)‖^2 =
      (∑ h ∈ F, ∑ h' ∈ F, a h * conj (a h') * e ((h - h') * φ t)).re := by
    rw [← Complex.ofReal_re (‖_‖^2),Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
    congr 1
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [map_mul,conj_e,mul_mul_mul_comm,← e_add]
    congr 2
    ring
  simp_rw [hsq]
  rw [← re_expect,expect_sum_comm]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun h' _ => ?_
  rw [mul_expect]

/-! ### `M_h` with an integer frequency -/

/-- `M_h` at fixed common digits with the integer frequency `h`:
`x = x₀ + x_c + x_A`, `y = y_c + y_B`. -/
def Mz (n : ℕ) (h : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) : ℂ :=
  𝔼 a ∈ VA.powerset, 𝔼 b ∈ VB.powerset,
    e (h * ((x0 : ℝ) + num xc + num a) * ((num yc : ℝ) + num b) / 2^n)

theorem Mz_eq_Mh (n v : ℕ) (h' : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) :
    Mz n (2^v * h') VA VB x0 xc yc = Mh n v h' VA VB x0 xc yc := by
  unfold Mz Mh freq
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  congr 1; push_cast; ring

theorem Mz_expand (n : ℕ) (h : ℤ) (VA VB : Finset ℕ) (x0 : ℤ) (xc yc : Finset ℕ) :
    Mz n h VA VB x0 xc yc = 𝔼 b ∈ VB.powerset,
      e (h * ((x0 : ℝ) + num xc) * ((num yc : ℝ) + num b) / 2^n) *
        avgE VA (h * ((num yc : ℝ) + num b) / 2^n) := by
  unfold Mz avgE
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [← e_add]
  congr 1; ring

/-- The top `R` common digits of `y` contribute the phase `e(h x₀ Y/2^n)`. -/
theorem Mz_top {n R : ℕ} (hRn : R ≤ n) (h : ℤ) {VA : Finset ℕ} (hVA : VA ⊆ Ico R n)
    (VB : Finset ℕ) (x0 : ℤ) {xc : Finset ℕ} (hxc : xc ⊆ Ico R n) {yc yt : Finset ℕ}
    (hyt : yt ⊆ Ico (n - R) n) (hdis : Disjoint yc yt) :
    Mz n h VA VB x0 xc (yc ∪ yt) = e (h * x0 * num yt / 2^n) * Mz n h VA VB x0 xc yc := by
  unfold Mz
  rw [mul_expect]
  refine expect_congr rfl fun a ha => ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  have ha' := mem_powerset.mp ha
  obtain ⟨q1,hq1⟩ : 2^R ∣ num xc := pow_dvd_num fun i hi => (mem_Ico.mp (hxc hi)).1
  obtain ⟨q2,hq2⟩ : 2^R ∣ num a := pow_dvd_num fun i hi => (mem_Ico.mp (hVA (ha' hi))).1
  obtain ⟨q3,hq3⟩ : 2^(n-R) ∣ num yt := pow_dvd_num fun i hi => (mem_Ico.mp (hyt hi)).1
  have hn : (2:ℝ)^n = 2^R * 2^(n-R) := by rw [← pow_add]; congr 1; omega
  rw [num_union_of_disjoint hdis,← e_add]
  have : (h:ℝ) * ((x0:ℝ) + num xc + num a) * ((num yc : ℝ) + num yt + num b) / 2^n =
      h * x0 * num yt / 2^n + h * ((x0:ℝ) + num xc + num a) * ((num yc : ℝ) + num b) / 2^n +
        ((h * (q1 + q2) * q3 : ℤ) : ℝ) := by
    rw [hq1,hq2,hq3,hn]
    push_cast
    field_simp
    ring
  rw [this,e_add_int]

/-- The modulus of `M_h` ignores the top `R` digits of `y`. -/
theorem norm_Mz_top {n R : ℕ} (hRn : R ≤ n) (h : ℤ) {VA : Finset ℕ} (hVA : VA ⊆ Ico R n)
    (VB : Finset ℕ) (x0 : ℤ) {xc : Finset ℕ} (hxc : xc ⊆ Ico R n) {yc yt : Finset ℕ}
    (hyt : yt ⊆ Ico (n - R) n) (hdis : Disjoint yc yt) :
    ‖Mz n h VA VB x0 xc (yc ∪ yt)‖ = ‖Mz n h VA VB x0 xc yc‖ := by
  rw [Mz_top hRn h hVA VB x0 hxc hyt hdis,norm_mul,norm_e,one_mul]

/-- On `ν(y) = e`, `P(hy)` vanishes, and so does `M_h`, if `n-1-ν(h)-e` is a varying
digit of `x`. -/
theorem Mz_zero {n e : ℕ} {h : ℤ} (hh : h ≠ 0) {VA VB : Finset ℕ} (x0 : ℤ) (xc yc : Finset ℕ)
    (hy : ∀ b ⊆ VB, ∃ o : ℤ, Odd o ∧ ((num yc : ℤ) + num b) = 2^e * o)
    (hv : nu h + e < n) (hA : n - 1 - nu h - e ∈ VA) : Mz n h VA VB x0 xc yc = 0 := by
  rw [Mz_expand]
  obtain ⟨h',ho,he⟩ := nu_spec hh
  set v := nu h with hvdef
  refine expect_eq_zero fun b hb => ?_
  obtain ⟨o,hoo,hyo⟩ := hy b (mem_powerset.mp hb)
  have : (h:ℝ) * ((num yc : ℝ) + num b) / 2^n = freq n v h' * ((2^e * o : ℤ) : ℝ) := by
    rw [← hyo]; unfold freq; rw [he]; push_cast; ring
  rw [this,avgE_eq_zero ho hoo (by omega) hA,mul_zero]

end SixFifths.HTest
