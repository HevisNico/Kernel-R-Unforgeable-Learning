import IrrevCyclicTest
import IrrevCyclicPaths

/-!
# Mixing of the two rules with flip noise

Paragraph "Noise, mixing and inference" of `arrow.tex`: after `t` steps every coordinate carries
the parity of `t` independent flips, and a product coupling bounds the distance to uniform by
`3m (1 - 2/32)^t / 2`.  We prove the analogous statement for the two kernels (9) on `(𝔽₂^m)³`
with the noise law of (11) (a uniform code word plus flips of probability `p`, any code):

`tvUnif_kRev_codeNoise_le`, `tvUnif_kCyc_codeNoise_le`:
`d_TV(P^t(x, ·), uniform) ≤ 3m |1 - 2p|^t / 2` from every initial state `x`, at every time `t`.

The proof uses convolution powers (`convPow`): the `t`-step law of a translation kernel is the
`t`-fold convolution of its noise law, convolving with a law does not increase the distance to
uniform, flips of rate `p` compose to flips of rate `(1 - (1 - 2p)^t)/2`, and the `L¹` distance
of a product law to uniform is at most the sum of the coordinate distances.
-/

namespace Irrev
namespace Cyclic

open Finset

/-! ### Convolution on a finite abelian group -/

section Conv
variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Convolution: the law of `X + Y` for independent `X ∼ f`, `Y ∼ g`. -/
def conv (f g : V → ℝ) : V → ℝ := fun w => ∑ z, f z * g (w - z)

/-- `L¹` distance to the uniform law (twice the total variation distance). -/
noncomputable def l1Unif (f : V → ℝ) : ℝ := ∑ w, |f w - unif V w|

lemma conv_comm (f g : V → ℝ) : conv f g = conv g f := by
  funext w
  unfold conv
  rw [← Equiv.sum_comp (Equiv.subLeft w)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

lemma conv_assoc (f g h : V → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  funext w
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_addRight, add_sub_cancel_right, show w - (v + u) = w - u - v by abel]
  ring

lemma isLaw_conv {f g : V → ℝ} (hf : IsLaw f) (hg : IsLaw g) : IsLaw (conv f g) := by
  refine ⟨fun w => Finset.sum_nonneg fun z _ => mul_nonneg (hf.1 z) (hg.1 _), ?_⟩
  simp only [conv]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have : ∀ z : V, ∑ w, g (w - z) = 1 := fun z => by
    exact (Equiv.sum_comp (Equiv.subRight z) g).trans hg.2
  simp [this, hf.2]

/-- Convolving with a law does not increase the distance to uniform. -/
lemma l1Unif_conv_le {f : V → ℝ} (hf : IsLaw f) (g : V → ℝ) :
    l1Unif (conv f g) ≤ l1Unif g := by
  have hrow : ∀ w, conv f g w - unif V w = ∑ z, f z * (g (w - z) - unif V (w - z)) := by
    intro w
    simp only [conv, mul_sub, Finset.sum_sub_distrib, unif, ← Finset.sum_mul, hf.2, one_mul]
  have hz : ∀ z : V, ∑ w, |g (w - z) - unif V (w - z)| = l1Unif g := fun z =>
    Equiv.sum_comp (Equiv.subRight z) (fun w => |g w - unif V w|)
  calc l1Unif (conv f g) = ∑ w, |∑ z, f z * (g (w - z) - unif V (w - z))| := by
        simp only [l1Unif, hrow]
    _ ≤ ∑ w, ∑ z, f z * |g (w - z) - unif V (w - z)| := by
        refine Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact le_of_eq (Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (hf.1 z)])
    _ = l1Unif g := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hz, ← Finset.sum_mul, hf.2, one_mul]

variable [DecidableEq V]

/-- The point mass at `0`. -/
def delta0 : V → ℝ := fun w => if w = 0 then 1 else 0

/-- Convolution powers `ν^{*t}`, the law of a sum of `t` independent draws from `ν`. -/
def convPow (ν : V → ℝ) : ℕ → V → ℝ
  | 0 => delta0
  | t + 1 => conv (convPow ν t) ν

lemma conv_delta0 (f : V → ℝ) : conv delta0 f = f := by
  funext w
  simp [conv, delta0]

lemma isLaw_delta0 : IsLaw (delta0 : V → ℝ) :=
  ⟨fun w => by unfold delta0; split_ifs <;> norm_num, by simp [delta0]⟩

lemma isLaw_convPow {ν : V → ℝ} (hν : IsLaw ν) (t : ℕ) : IsLaw (convPow ν t) := by
  induction t with
  | zero => exact isLaw_delta0
  | succ t ih => exact isLaw_conv ih hν

lemma convPow_conv (a b : V → ℝ) (t : ℕ) :
    convPow (conv a b) t = conv (convPow a t) (convPow b t) := by
  induction t with
  | zero => exact (conv_delta0 _).symm
  | succ t ih =>
    simp only [convPow, ih]
    rw [conv_assoc, ← conv_assoc (convPow b t) a b, conv_comm (convPow b t) a, conv_assoc a,
      ← conv_assoc]

/-- The `t`-step law of the translation kernel `P(x, y) = ν(y - x)`. -/
lemma nstep_translation (ν : V → ℝ) (t : ℕ) (x y : V) :
    nstep (fun x y => ν (y - x)) t x y = convPow ν t (y - x) := by
  induction t generalizing y with
  | zero =>
    simp only [nstep, convPow, delta0, sub_eq_zero]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  | succ t ih =>
    simp only [nstep, ih, convPow, conv]
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, show y - (v + x) = y - x - v by abel]

lemma tvUnif_translation (ν : V → ℝ) (t : ℕ) (x : V) :
    tvUnif (fun x y => ν (y - x)) t x = (1 / 2) * l1Unif (convPow ν t) := by
  simp only [tvUnif, l1Unif, nstep_translation]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight x) (fun w => |convPow ν t w - unif V w|)

end Conv

/-! ### Products -/

section Products

/-- `‖a ⊗ b - c ⊗ d‖₁ ≤ ‖a - c‖₁ + ‖b - d‖₁` for laws `b`, `c`. -/
lemma l1_prod_le {α β : Type*} [Fintype α] [Fintype β] {a c : α → ℝ} {b d : β → ℝ}
    (hb : IsLaw b) (hc : IsLaw c) :
    ∑ x, ∑ y, |a x * b y - c x * d y| ≤ ∑ x, |a x - c x| + ∑ y, |b y - d y| := by
  have key : ∀ x y, |a x * b y - c x * d y| ≤ |a x - c x| * b y + c x * |b y - d y| := by
    intro x y
    have : a x * b y - c x * d y = (a x - c x) * b y + c x * (b y - d y) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hb.1 y), abs_of_nonneg (hc.1 x)]
  calc ∑ x, ∑ y, |a x * b y - c x * d y|
      ≤ ∑ x, ∑ y, (|a x - c x| * b y + c x * |b y - d y|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y
    _ = ∑ x, |a x - c x| + ∑ y, |b y - d y| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb.2, mul_one, ← Finset.sum_mul,
          hc.2, one_mul]

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [Fintype A] in
lemma prodLaw_delta0 (n : ℕ) : prodLaw (ι := Fin n) (delta0 : A → ℝ) = delta0 := by
  funext e
  simp only [prodLaw, delta0, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

omit [DecidableEq A] in
lemma conv_prodLaw (n : ℕ) (b₁ b₂ : A → ℝ) :
    conv (prodLaw (ι := Fin n) b₁) (prodLaw b₂) = prodLaw (conv b₁ b₂) := by
  funext w
  simp only [conv, prodLaw]
  rw [Fintype.prod_sum (fun i a => b₁ a * b₂ (w i - a))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]
  rfl

lemma convPow_prodLaw (n : ℕ) (b : A → ℝ) (t : ℕ) :
    convPow (prodLaw (ι := Fin n) b) t = prodLaw (convPow b t) := by
  induction t with
  | zero => exact (prodLaw_delta0 n).symm
  | succ t ih => simp only [convPow, ih, conv_prodLaw]

omit [AddCommGroup A] [DecidableEq A] in
lemma unif_word_eq (n : ℕ) : unif (Fin n → A) = prodLaw (unif A) := by
  funext e
  simp [unif, prodLaw]

omit [DecidableEq A] in
/-- `‖b^{⊗n} - λ‖₁ ≤ n ‖b - λ‖₁` for a law `b`. -/
lemma l1Unif_prodLaw_le {b : A → ℝ} (hb : IsLaw b) (n : ℕ) :
    l1Unif (prodLaw (ι := Fin n) b) ≤ n * l1Unif b := by
  induction n with
  | zero =>
    have : l1Unif (prodLaw (ι := Fin 0) b) = 0 := by
      simp [l1Unif, prodLaw, unif]
    rw [this]; simp
  | succ n ih =>
    have hsplit : l1Unif (prodLaw (ι := Fin (n + 1)) b)
        = ∑ a, ∑ e : Fin n → A, |b a * prodLaw b e - unif A a * unif (Fin n → A) e| := by
      rw [l1Unif, ← Equiv.sum_comp (Fin.consEquiv fun _ => A), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
      rw [unif_word_eq, unif_word_eq]
      simp [prodLaw, Fin.prod_univ_succ]
    rw [hsplit]
    refine (l1_prod_le (isLaw_prodLaw hb) isLaw_unif).trans ?_
    have h2 : ∑ e : Fin n → A, |prodLaw b e - unif (Fin n → A) e| ≤ n * l1Unif b := ih
    simp only [l1Unif] at h2 ⊢
    push_cast
    linarith

lemma unif_tri_noise3 {G : Type*} [Fintype G] : unif (Tri G) = noise3 (unif G) := by
  funext z
  simp [unif, noise3_apply, Fintype.card_prod]
  ring

/-- `‖Z‖₁` distance for three independent groups. -/
lemma l1Unif_noise3_le {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ} (hf : IsLaw f) :
    l1Unif (noise3 f) ≤ 3 * l1Unif f := by
  have hu : IsLaw (unif G) := isLaw_unif
  have h2 : ∑ y : G × G, |joint f (fun _ => f) y - joint (unif G) (fun _ => unif G) y|
      ≤ l1Unif f + l1Unif f := by
    rw [Fintype.sum_prod_type]
    exact l1_prod_le hf hu
  have hJ : IsLaw (joint f (fun _ => f)) :=
    ⟨fun y => mul_nonneg (hf.1 _) (hf.1 _), by
      simp [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hf.2]⟩
  have h3 : l1Unif (noise3 f)
      ≤ l1Unif f + ∑ y : G × G, |joint f (fun _ => f) y - joint (unif G) (fun _ => unif G) y| := by
    rw [l1Unif, unif_tri_noise3, Fintype.sum_prod_type]
    exact l1_prod_le (a := f) (c := unif G) (b := joint f (fun _ => f))
      (d := joint (unif G) (fun _ => unif G)) hJ hu
  linarith

end Products

/-! ### Three groups -/

section Tri
variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma noise3_conv (a b : G → ℝ) : noise3 (conv a b) = conv (noise3 a) (noise3 b) := by
  funext w
  simp only [conv, noise3_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ =>
    Finset.sum_congr rfl fun u₃ _ => ?_
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

variable [DecidableEq G]

omit [Fintype G] in
lemma noise3_delta0 : noise3 (delta0 : G → ℝ) = delta0 := by
  funext w
  rcases w with ⟨a, b, c⟩
  simp only [noise3_apply, delta0, Prod.mk_eq_zero]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

lemma convPow_noise3 (f : G → ℝ) (t : ℕ) : convPow (noise3 f) t = noise3 (convPow f t) := by
  induction t with
  | zero => exact noise3_delta0.symm
  | succ t ih => simp only [convPow, ih, noise3_conv]

end Tri

/-! ### Flips -/

section Flips

lemma bern_zero_eq_delta0 : bern 0 = (delta0 : ZMod 2 → ℝ) := by
  funext a; simp [bern, delta0]

lemma conv_bern (r p : ℝ) : conv (bern r) (bern p) = bern (r + p - 2 * r * p) := by
  funext w
  simp only [conv, sum_zmod_two, bern_zero, bern_one, sub_zero]
  rcases (show w = 0 ∨ w = 1 by revert w; decide) with h | h <;> subst h
  · have h1 : (0 : ZMod 2) - 1 = 1 := by decide
    rw [h1, bern_zero, bern_one, bern_zero]; ring
  · have h1 : (1 : ZMod 2) - 1 = 0 := by decide
    rw [h1, bern_one, bern_zero, bern_one]; ring

/-- Flips compose: `t` independent flips of rate `p` give a flip of rate `(1 - (1-2p)^t)/2`. -/
lemma convPow_bern (p : ℝ) (t : ℕ) : convPow (bern p) t = bern ((1 - (1 - 2 * p) ^ t) / 2) := by
  induction t with
  | zero => simp [convPow, bern_zero_eq_delta0]
  | succ t ih =>
    rw [convPow, ih, conv_bern]
    congr 1
    ring

lemma l1Unif_bern (r : ℝ) : l1Unif (bern r) = 2 * |r - 1 / 2| := by
  have hc : unif (ZMod 2) = fun _ => 1 / 2 := by funext a; simp [unif, ZMod.card]
  rw [l1Unif, hc, sum_zmod_two, bern_zero, bern_one,
    show 1 - r - 1 / 2 = -(r - 1 / 2) by ring, abs_neg]
  ring

variable {m : ℕ}

/-- `d_TV(flips of rate r on 3m coordinates, uniform) ≤ 3m |r - 1/2|`. -/
lemma l1Unif_noise3_flipLaw_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    l1Unif (noise3 (flipLaw m r)) ≤ 3 * m * (2 * |r - 1 / 2|) := by
  have hb := isLaw_bern h0 h1
  calc l1Unif (noise3 (flipLaw m r)) ≤ 3 * l1Unif (flipLaw m r) :=
        l1Unif_noise3_le (isLaw_flipLaw h0 h1)
    _ ≤ 3 * (m * l1Unif (bern r)) := by
        have := l1Unif_prodLaw_le hb m
        rw [flipLaw]; linarith
    _ = 3 * m * (2 * |r - 1 / 2|) := by rw [l1Unif_bern]; ring

/-- The uniform law on a code (counted with multiplicity). -/
noncomputable def codeUnif {ι : Type*} [Fintype ι] (c : ι → Word m) : Word m → ℝ :=
  fun u => ∑ i, (Fintype.card ι : ℝ)⁻¹ * if c i = u then 1 else 0

lemma isLaw_codeUnif {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Word m) :
    IsLaw (codeUnif c) := by
  refine ⟨fun u => Finset.sum_nonneg fun i _ => mul_nonneg (isLaw_unif.1 i)
    (by split_ifs <;> norm_num), ?_⟩
  simp only [codeUnif]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  exact isLaw_unif.2

lemma codeNoise_eq_conv {ι : Type*} [Fintype ι] (c : ι → Word m) (p : ℝ) :
    codeNoise c p = conv (codeUnif c) (flipLaw m p) := by
  funext z
  simp only [codeNoise, conv, codeUnif, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma flip_rate_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    0 ≤ (1 - (1 - 2 * p) ^ t) / 2 ∧ (1 - (1 - 2 * p) ^ t) / 2 ≤ 1 := by
  have hε : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : |(1 - 2 * p) ^ t| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hε
  obtain ⟨hl, hr⟩ := abs_le.mp hpow
  constructor <;> linarith

/-- Mixing of the reversible rule with the noise of (11): from every initial state,
`d_TV(P^t(x, ·), uniform) ≤ 3m |1 - 2p|^t / 2`. -/
theorem tvUnif_kRev_codeNoise_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Word m) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) (x : Tri (Word m)) :
    tvUnif (kRev (codeNoise c p)) t x ≤ 3 * m * |1 - 2 * p| ^ t / 2 := by
  have hk : kRev (codeNoise c p) = fun x y => noise3 (codeNoise c p) (y - x) := rfl
  rw [hk, tvUnif_translation, codeNoise_eq_conv, noise3_conv, convPow_conv]
  have hA : IsLaw (convPow (noise3 (codeUnif c)) t) :=
    isLaw_convPow (isLaw_noise3 (isLaw_codeUnif c)) t
  refine (mul_le_mul_of_nonneg_left (l1Unif_conv_le hA _) (by norm_num)).trans ?_
  rw [convPow_noise3, flipLaw, convPow_prodLaw, convPow_bern, ← flipLaw]
  obtain ⟨hr0, hr1⟩ := flip_rate_mem h0 h1 t
  have := l1Unif_noise3_flipLaw_le (m := m) hr0 hr1
  have habs : |(1 - (1 - 2 * p) ^ t) / 2 - 1 / 2| = |1 - 2 * p| ^ t / 2 := by
    rw [show (1 - (1 - 2 * p) ^ t) / 2 - 1 / 2 = -((1 - 2 * p) ^ t / 2) by ring, abs_neg,
      abs_div, abs_pow, abs_two]
  rw [habs] at this
  linarith

/-- The same bound for the cyclic rule (via the frame-wise relabelling). -/
theorem tvUnif_kCyc_codeNoise_le {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Word m) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) (x : Tri (Word m)) :
    tvUnif (kCyc (codeNoise c p)) t x ≤ 3 * m * |1 - 2 * p| ^ t / 2 := by
  rw [tvUnif_kCyc_eq]; exact tvUnif_kRev_codeNoise_le c h0 h1 t x

/-- With the subspace noise of (11) (flip rate `1/32`), both rules are within
`3m (1 - 2/32)^t / 2` of uniform after `t` steps, from every initial state; in particular they
reach distance `1/4` as soon as `6m ≤ (16/15)^t`, i.e. after `O(log m)` steps. -/
theorem mixing_subspaceNoise (W : Submodule (ZMod 2) (Word m)) [DecidablePred (· ∈ W)] (t : ℕ)
    (x : Tri (Word m)) :
    tvUnif (kRev (subspaceNoise W)) t x ≤ 3 * m * (1 - 2 / 32) ^ t / 2 ∧
    tvUnif (kCyc (subspaceNoise W)) t x ≤ 3 * m * (1 - 2 / 32) ^ t / 2 ∧
    (6 * (m : ℝ) ≤ (16 / 15 : ℝ) ^ t →
      tvUnif (kRev (subspaceNoise W)) t x ≤ 1 / 4 ∧ tvUnif (kCyc (subspaceNoise W)) t x ≤ 1 / 4) := by
  have e : |1 - 2 * (1 / 32 : ℝ)| = 1 - 2 / 32 := by norm_num [abs_of_pos]
  have h1 := tvUnif_kRev_codeNoise_le (m := m) (fun w : W => (w : Word m))
    (p := 1 / 32) (by norm_num) (by norm_num) t x
  have h2 := tvUnif_kCyc_codeNoise_le (m := m) (fun w : W => (w : Word m))
    (p := 1 / 32) (by norm_num) (by norm_num) t x
  rw [e] at h1 h2
  refine ⟨h1, h2, fun hT => ?_⟩
  have key : 3 * (m : ℝ) * (1 - 2 / 32) ^ t / 2 ≤ 1 / 4 := by
    have hpos : (0 : ℝ) < (16 / 15) ^ t := by positivity
    have hprod : ((1 : ℝ) - 2 / 32) ^ t * (16 / 15) ^ t = 1 := by
      rw [← mul_pow]; norm_num
    have hq : (0 : ℝ) ≤ (1 - 2 / 32) ^ t := by positivity
    nlinarith
  exact ⟨h1.trans key, h2.trans key⟩

end Flips

end Cyclic
end Irrev
