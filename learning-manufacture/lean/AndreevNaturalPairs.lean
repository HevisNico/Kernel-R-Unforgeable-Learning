module

public import AndreevRoughMass

/-! # Summing divisor convolutions on an initial segment

The first moment is an ordinary sum. The second includes the weighted
single terms and the ordered pairs under the product cutoff. The same
calculation applies to the full and prime-only coefficients.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

theorem divisor_pairs {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ d ∈ Icc 1 n, ∑ r ∈ Icc 1 (n/d), f d r =
      ∑ m ∈ Icc 1 n, ∑ z ∈ m.divisorsAntidiagonal, f z.1 z.2 := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun z _ => ⟨z.1*z.2,(z.1,z.2)⟩)
  · rintro ⟨d,r⟩ h
    obtain ⟨hd,hr⟩ := mem_sigma.mp h
    obtain ⟨dp,_⟩ := mem_Icc.mp hd
    obtain ⟨rp,lim⟩ := mem_Icc.mp hr
    have pos : 0 < d*r := Nat.mul_pos dp rp
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,?_⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,pos.ne'⟩⟩
    change d*r ≤ n
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp lim
  · rintro ⟨d,r⟩ _ ⟨p,q⟩ _ eq
    have same : (d,r) = (p,q) := congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  · rintro ⟨m,d,r⟩ h
    obtain ⟨hm,hz⟩ := mem_sigma.mp h
    have eq : d*r = m := (Nat.mem_divisorsAntidiagonal.mp hz).1
    subst m
    obtain ⟨hd,hr⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hz
    have lim : d*r ≤ n := (mem_Icc.mp hm).2
    have dp : 0 < d := Nat.pos_of_ne_zero hd
    have rp : 0 < r := Nat.pos_of_ne_zero hr
    refine ⟨⟨d,r⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨dp,(Nat.le_mul_of_pos_right d rp).trans lim⟩,
      mem_Icc.mpr ⟨rp,(Nat.le_div_iff_mul_le dp).mpr ?_⟩⟩,rfl⟩
    change r*d ≤ n
    rwa [mul_comm]
  · intros; rfl

variable {K : Type} [Field K]

def partialSum (f : ℕ → K) (n : ℕ) := ∑ m ∈ Icc 1 n, f m

def doubleSum (L f : ℕ → K) (n : ℕ) :=
  ∑ m ∈ Icc 1 n, f m * (L m + partialSum f (n/m))

def factors (L f : ℕ → K) (n : ℕ) :=
  f n * L n + ∑ z ∈ n.divisorsAntidiagonal, f z.1 * f z.2

theorem coefficient_factors (Y : ℕ) (L f : ℕ → K) (n : ℕ) :
    coefficient Y (factors L f) n = factors L (coefficient Y f) n := by
  unfold factors coefficient
  by_cases hn : n.Coprime Y.factorial
  · rw [ite_eq_left hn, ite_eq_left hn, add_div, div_mul_eq_mul_div, div_eq_mul_inv
      (∑ z ∈ n.divisorsAntidiagonal, f z.1 * f z.2), sum_mul]
    congr 1
    apply sum_congr rfl
    intro z hz
    have e := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [← e] at hn ⊢
    obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_left.mp hn
    rw [ite_eq_left hl, ite_eq_left hr, Nat.cast_mul, div_mul_div_comm, div_eq_mul_inv]
  · rw [ite_eq_right hn, ite_eq_right hn, zero_mul, zero_add]
    symm
    apply sum_eq_zero
    intro z hz
    rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1, Nat.coprime_mul_iff_left] at hn
    by_cases h : z.1.Coprime Y.factorial
    · rw [ite_eq_right (show ¬z.2.Coprime Y.factorial from fun e => hn ⟨h,e⟩), mul_zero]
    · rw [ite_eq_right h, zero_mul]

theorem sum_factors (L f : ℕ → K) (n : ℕ) :
    partialSum (factors L f) n = doubleSum L f n := by
  unfold partialSum factors doubleSum
  rw [sum_add_distrib, ← divisor_pairs n (fun d r => f d * f r), ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [mul_add, partialSum, mul_sum]

theorem harmonic_total {k Y : ℕ} (large : step k ≤ Y) (n : ℕ) (f : ℕ → K) :
    ∑ a : GroupAt k, harmonic Y n a f = partialSum (coefficient Y f) n := by
  unfold harmonic progression partialSum
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases h : m.Coprime Y.factorial
  · have co := h.of_dvd_right (Nat.dvd_factorial (Nat.zero_lt_of_lt (step_large k)) large)
    obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime _ _).mpr co
    rw [sum_eq_single_of_mem x (mem_univ _), ite_eq_left hx.symm]
    intro b _ ne
    exact ite_eq_right fun e => ne (Units.ext (e.symm.trans hx.symm))
  · simp [coefficient, h]

theorem divisor_sum (n : ℕ) (f L : ℕ → K) (h : ∀ m : ℕ, ∑ d ∈ m.divisors, f d = L m) :
    ∑ d ∈ Icc 1 n, ((n/d : ℕ) : K) * f d = partialSum L n := by
  have key := divisor_pairs n (fun d _ => f d)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at key
  rw [key]
  apply sum_congr rfl
  intro m _
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => f d), h]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem partial_mono {f : ℕ → K} (pos : ∀ d, 0 ≤ f d) {m n : ℕ} (le : m ≤ n) :
    partialSum f m ≤ partialSum f n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl le) fun d _ _ => pos d

theorem factors_mono {L f g : ℕ → K} (hl : ∀ m, 0 ≤ L m)
    (pos : ∀ d, 0 ≤ f d) (le : ∀ d, f d ≤ g d) (m : ℕ) :
    factors L f m ≤ factors L g m := by
  apply add_le_add (mul_le_mul_of_nonneg_right (le m) (hl m))
  exact sum_le_sum fun z _ => mul_le_mul (le _) (le _) (pos _) ((pos _).trans (le _))

theorem double_error {L f g : ℕ → K} (inc : Monotone L)
    (pos : ∀ d, 0 ≤ f d) (le : ∀ d, f d ≤ g d) (n : ℕ) :
    doubleSum L g n - doubleSum L f n ≤
      (partialSum g n - partialSum f n) * (L n + 2 * partialSum g n) := by
  let e (i : ℕ) := g i - f i
  have ep (i : ℕ) : 0 ≤ e i := sub_nonneg.mpr (le i)
  have gp (i : ℕ) := (pos i).trans (le i)
  have total (m : ℕ) : partialSum e m = partialSum g m - partialSum f m := sum_sub_distrib g f
  have bound (m : ℕ) (hm : m ∈ Icc 1 n) :
      g m * (L m + partialSum g (n/m)) - f m * (L m + partialSum f (n/m)) ≤
        e m * (L n + partialSum g n) + g m * partialSum e n := by
    have div := Nat.div_le_self n m
    have a := mul_le_mul_of_nonneg_left
      (add_le_add (inc (mem_Icc.mp hm).2) (partial_mono gp div)) (ep m)
    have b := mul_le_mul (le m) (partial_mono ep div)
      (show 0 ≤ partialSum e (n/m) from sum_nonneg fun i _ => ep i) (gp m)
    rw [total (n/m)] at b
    unfold e at a ⊢
    linarith only [a,b]
  unfold doubleSum
  rw [← sum_sub_distrib]
  apply (sum_le_sum bound).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  change partialSum e n * (L n + partialSum g n) + partialSum g n * partialSum e n ≤ _
  rw [total]
  exact le_of_eq (by ring)

theorem harmonic_error {k : ℕ} (a : GroupAt k) (Y n : ℕ) {L f g : ℕ → K}
    (inc : Monotone L) (hl : ∀ m, 0 ≤ L m)
    (pos : ∀ d, 0 ≤ coefficient Y f d) (le : ∀ d, coefficient Y f d ≤ coefficient Y g d) :
    |harmonic Y n a (factors L f) - harmonic Y n a (factors L g)| ≤
      (partialSum (coefficient Y g) n - partialSum (coefficient Y f) n) *
        (L n + 2 * partialSum (coefficient Y g) n) := by
  apply le_trans _ (double_error inc pos le n)
  rw [← sum_factors, ← sum_factors, abs_sub_comm]
  unfold harmonic partialSum
  simp_rw [coefficient_factors]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  have ok (m : ℕ) := sub_nonneg.mpr (factors_mono hl pos le m)
  rw [abs_of_nonneg (sum_nonneg (fun m _ => ok m))]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => ok m

theorem floor_bounds {d n : ℕ} (dp : 0 < d) {x : K} (pos : 0 ≤ x) :
    ((n/d : ℕ) : K) * x ≤ n * (x / d) ∧ n * (x / d) ≤ ((n/d : ℕ) : K) * x + x := by
  have large : 0 < (d : K) := by exact_mod_cast dp
  have lo : ((n/d : ℕ) : K) * d ≤ (n : K) := by exact_mod_cast Nat.div_mul_le_self n d
  have hi : (n : K) ≤ ((n/d : ℕ) : K) * d + d := by
    exact_mod_cast (Nat.lt_div_mul_add (a := n) dp).le
  rw [← mul_div_assoc, le_div_iff₀ large, div_le_iff₀ large]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo pos]
  · linarith only [mul_le_mul_of_nonneg_right hi pos]

theorem sum_bounds (n : ℕ) (f L : ℕ → K)
    (h : ∀ m : ℕ, ∑ d ∈ m.divisors, f d = L m) (pos : ∀ d, 0 ≤ f d) :
    partialSum L n ≤ n * partialSum (fun d => f d / d) n ∧
    n * partialSum (fun d => f d / d) n ≤ partialSum L n + partialSum f n := by
  rw [← divisor_sum n f L h]
  unfold partialSum
  rw [mul_sum, ← sum_add_distrib]
  exact ⟨sum_le_sum fun d hd => (floor_bounds (n := n) (mem_Icc.mp hd).1 (pos d)).1,
    sum_le_sum fun d hd => (floor_bounds (n := n) (mem_Icc.mp hd).1 (pos d)).2⟩

end Andreev.Tower
