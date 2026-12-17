import IrrevCyclicBasic
import Mathlib.Data.ZMod.Basic

/-!
# The reversible and cyclic rules (9) and Lemma 4

Section "Converting spatial dependence into a time arrow" of `arrow.tex`.  The state consists of
three groups `X = (X₁, X₂, X₃) ∈ G³` (the paper takes `G = 𝔽₂^m`, see `Word`).  Given a strictly
positive noise law `q` on `G`, let `Z` be three independent draws from `q`.  The two rules are

* reversible: `Y = X + Z`  (`kRev q`),
* cyclic:     `Y = T X + Z` with `T(x₁, x₂, x₃) = (x₃, x₁, x₂)`  (`kCyc q`).

We prove that both kernels are Markov and preserve the uniform law, that the reversible one
satisfies detailed balance (hence `σ = 0`) over `𝔽₂^m`, and Lemma 4:
`I(X;Y) = 3 (log₂|G| - H(q))` for both rules and
`KL(J ‖ J^rev) = 3 (KL(q ‖ λ) + KL(λ ‖ q))` for the cyclic rule (equation (10)).
-/

namespace Irrev
namespace Cyclic

open Finset Real

/-- The three groups of sites: states `(x₁, x₂, x₃) ∈ G × G × G`. -/
abbrev Tri (G : Type*) := G × G × G

/-- Binary words of length `m`, `𝔽₂^m`. -/
abbrev Word (m : ℕ) := Fin m → ZMod 2

variable {G : Type*}

section Rot
variable [AddCommGroup G]

/-- The cyclic shift of the three groups, `T(x₁, x₂, x₃) = (x₃, x₁, x₂)`. -/
def rot : Tri G ≃+ Tri G where
  toFun x := (x.2.2, x.1, x.2.1)
  invFun x := (x.2.1, x.2.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma rot_apply (x : Tri G) : rot x = (x.2.2, x.1, x.2.1) := rfl

@[simp] lemma rot_symm_apply (x : Tri G) : rot.symm x = (x.2.1, x.2.2, x.1) := rfl

end Rot

section NoiseDef

/-- The law of `Z = (Z₁, Z₂, Z₃)`, three independent draws from `q`. -/
def noise3 (q : G → ℝ) : Tri G → ℝ := joint q (fun _ => joint q (fun _ => q))

lemma noise3_apply (q : G → ℝ) (z : Tri G) : noise3 q z = q z.1 * (q z.2.1 * q z.2.2) := rfl

end NoiseDef

/-! ### Basic properties of the noise law -/

section NoiseLaw
variable [Fintype G] {q : G → ℝ}

lemma isLaw_noise3 (hq : IsLaw q) : IsLaw (noise3 q) := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [noise3_apply]; exact mul_nonneg (hq.1 _) (mul_nonneg (hq.1 _) (hq.1 _))
  · simp [noise3, joint, Fintype.sum_prod_type, ← Finset.mul_sum, hq.2]

omit [Fintype G] in
lemma noise3_pos (hq : ∀ a, 0 < q a) (z : Tri G) : 0 < noise3 q z := by
  rw [noise3_apply]; exact mul_pos (hq _) (mul_pos (hq _) (hq _))

/-- `H(Z) = 3 H(q)`. -/
lemma ent_noise3 (hq : IsLaw q) : ent (noise3 q) = 3 * ent q := by
  have h1 : ∀ _ : G, ∑ b, q b = 1 := fun _ => hq.2
  have h2 : ∀ _ : G, ∑ b, joint q (fun _ => q) b = 1 := fun _ => by
    simp [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hq.2]
  rw [noise3, ent_joint h2, ent_joint h1, ← Finset.sum_mul, ← Finset.sum_mul, hq.2]
  ring

end NoiseLaw

section NoiseRot
variable [AddCommGroup G] {q : G → ℝ}

lemma noise3_rot (z : Tri G) : noise3 q (rot z) = noise3 q z := by
  simp only [noise3_apply, rot_apply]; ring

lemma noise3_rot_symm (z : Tri G) : noise3 q (rot.symm z) = noise3 q z := by
  simp only [noise3_apply, rot_symm_apply]; ring

end NoiseRot

variable [AddCommGroup G] [Fintype G]

/-- The reversible rule `Y = X + Z` of (9): `P(y ∣ x) = Pr[Z = y - x]`. -/
def kRev (q : G → ℝ) (x y : Tri G) : ℝ := noise3 q (y - x)

/-- The cyclic rule `Y = T X + Z` of (9): `P(y ∣ x) = Pr[Z = y - T x]`. -/
def kCyc (q : G → ℝ) (x y : Tri G) : ℝ := noise3 q (y - rot x)

/-! ### The kernels are the laws of `X + Z` and `T X + Z` -/

lemma kRev_eq_pushLaw [DecidableEq G] (q : G → ℝ) (x : Tri G) :
    kRev q x = pushLaw (noise3 q) (fun z => x + z) := by
  funext y
  simp only [pushLaw, kRev]
  have : ∀ z : Tri G, (x + z = y) ↔ z = y - x := fun z => by
    constructor <;> intro h <;> subst h <;> abel
  simp [this]

lemma kCyc_eq_pushLaw [DecidableEq G] (q : G → ℝ) (x : Tri G) :
    kCyc q x = pushLaw (noise3 q) (fun z => rot x + z) := by
  funext y
  simp only [pushLaw, kCyc]
  have : ∀ z : Tri G, (rot x + z = y) ↔ z = y - rot x := fun z => by
    constructor <;> intro h <;> subst h <;> abel
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]


/-! ### Translation invariance of sums -/

lemma sum_comp_sub_right {M : Type*} [AddCommMonoid M] (g : Tri G → M) (a : Tri G) :
    ∑ y, g (y - a) = ∑ z, g z :=
  Equiv.sum_comp (Equiv.subRight a) g

lemma sum_comp_sub_rot {M : Type*} [AddCommMonoid M] (g : Tri G → M) (y : Tri G) :
    ∑ x, g (y - rot x) = ∑ z, g z :=
  Equiv.sum_comp (rot.toEquiv.trans (Equiv.subLeft y)) g

lemma sum_comp_sub_left {M : Type*} [AddCommMonoid M] (g : Tri G → M) (y : Tri G) :
    ∑ x, g (y - x) = ∑ z, g z :=
  Equiv.sum_comp (Equiv.subLeft y) g

/-! ### Markov property and stationarity of the uniform law -/

section Kernels
variable {q : G → ℝ}

lemma kRev_row_sum (hq : IsLaw q) (x : Tri G) : ∑ y, kRev q x y = 1 := by
  simp only [kRev]; rw [sum_comp_sub_right (noise3 q) x]; exact (isLaw_noise3 hq).2

lemma kCyc_row_sum (hq : IsLaw q) (x : Tri G) : ∑ y, kCyc q x y = 1 := by
  simp only [kCyc]; rw [sum_comp_sub_right (noise3 q) (rot x)]; exact (isLaw_noise3 hq).2

lemma isLaw_kRev (hq : IsLaw q) (x : Tri G) : IsLaw (kRev q x) :=
  ⟨fun _ => (isLaw_noise3 hq).1 _, kRev_row_sum hq x⟩

lemma isLaw_kCyc (hq : IsLaw q) (x : Tri G) : IsLaw (kCyc q x) :=
  ⟨fun _ => (isLaw_noise3 hq).1 _, kCyc_row_sum hq x⟩

/-- The reversible rule preserves the uniform law. -/
lemma kRev_stationary (hq : IsLaw q) (y : Tri G) :
    ∑ x, unif (Tri G) x * kRev q x y = unif (Tri G) y := by
  simp only [unif, kRev, ← Finset.mul_sum]
  rw [sum_comp_sub_left (noise3 q) y, (isLaw_noise3 hq).2, mul_one]

/-- The cyclic rule preserves the uniform law. -/
lemma kCyc_stationary (hq : IsLaw q) (y : Tri G) :
    ∑ x, unif (Tri G) x * kCyc q x y = unif (Tri G) y := by
  simp only [unif, kCyc, ← Finset.mul_sum]
  rw [sum_comp_sub_rot (noise3 q) y, (isLaw_noise3 hq).2, mul_one]

lemma sndLaw_joint_kRev (hq : IsLaw q) : sndLaw (joint (unif (Tri G)) (kRev q)) = unif (Tri G) :=
  funext fun y => kRev_stationary hq y

lemma sndLaw_joint_kCyc (hq : IsLaw q) : sndLaw (joint (unif (Tri G)) (kCyc q)) = unif (Tri G) :=
  funext fun y => kCyc_stationary hq y

lemma fstLaw_joint_kRev (hq : IsLaw q) : fstLaw (joint (unif (Tri G)) (kRev q)) = unif (Tri G) :=
  fstLaw_joint (kRev_row_sum hq)

lemma fstLaw_joint_kCyc (hq : IsLaw q) : fstLaw (joint (unif (Tri G)) (kCyc q)) = unif (Tri G) :=
  fstLaw_joint (kCyc_row_sum hq)

omit [Fintype G] in
/-- Over a group of exponent two (e.g. `𝔽₂^m`) the reversible kernel is symmetric:
addition and subtraction agree. -/
lemma kRev_symm (hG : ∀ g : G, -g = g) (x y : Tri G) : kRev q x y = kRev q y x := by
  have : ∀ w : Tri G, -w = w := fun w => Prod.ext (hG _) (Prod.ext (hG _) (hG _))
  rw [kRev, kRev, ← neg_sub, this]

/-- Detailed balance for the reversible rule with the uniform law. -/
lemma kRev_detailed_balance (hG : ∀ g : G, -g = g) (x y : Tri G) :
    unif (Tri G) x * kRev q x y = unif (Tri G) y * kRev q y x := by
  rw [kRev_symm hG x y]; rfl

lemma kl_self {α : Type*} [Fintype α] (p : α → ℝ) : kl p p = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases eq_or_ne (p a) 0 with h | h
  · simp [h]
  · simp [div_self h]

/-- The reversible rule has no time asymmetry: `σ = 0`. -/
theorem asym_kRev (hG : ∀ g : G, -g = g) : asym (joint (unif (Tri G)) (kRev q)) = 0 := by
  have : rev (joint (unif (Tri G)) (kRev q)) = joint (unif (Tri G)) (kRev q) := by
    funext z; exact (kRev_detailed_balance hG z.1 z.2).symm
  rw [asym, this, kl_self]

/-! ### Entropy rates -/

lemma ent_kRev_row (x : Tri G) : ent (kRev q x) = ent (noise3 q) := by
  simp only [ent, kRev]; rw [sum_comp_sub_right (fun z => noise3 q z * logb 2 (noise3 q z)) x]

lemma ent_kCyc_row (x : Tri G) : ent (kCyc q x) = ent (noise3 q) := by
  simp only [ent, kCyc]
  rw [sum_comp_sub_right (fun z => noise3 q z * logb 2 (noise3 q z)) (rot x)]

/-- `H(Y ∣ X) = 3 H(q)` for the reversible rule. -/
theorem condEnt_kRev (hq : IsLaw q) : condEnt (joint (unif (Tri G)) (kRev q)) = 3 * ent q := by
  rw [condEnt_joint (kRev_row_sum hq)]
  simp only [ent_kRev_row, ← Finset.sum_mul, (isLaw_unif (α := Tri G)).2, ent_noise3 hq, one_mul]

/-- `H(Y ∣ X) = 3 H(q)` for the cyclic rule. -/
theorem condEnt_kCyc (hq : IsLaw q) : condEnt (joint (unif (Tri G)) (kCyc q)) = 3 * ent q := by
  rw [condEnt_joint (kCyc_row_sum hq)]
  simp only [ent_kCyc_row, ← Finset.sum_mul, (isLaw_unif (α := Tri G)).2, ent_noise3 hq, one_mul]

/-- The two rules have the same entropy rate `h`. -/
theorem condEnt_kCyc_eq_kRev (hq : IsLaw q) :
    condEnt (joint (unif (Tri G)) (kCyc q)) = condEnt (joint (unif (Tri G)) (kRev q)) := by
  rw [condEnt_kCyc hq, condEnt_kRev hq]

lemma logb_card_tri : logb 2 (Fintype.card (Tri G)) = 3 * logb 2 (Fintype.card G) := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [logb_mul hc (mul_ne_zero hc hc), logb_mul hc hc]; ring

omit [AddCommGroup G] in
lemma mutualInfo_eq_of_unif {P : Tri G → Tri G → ℝ} (hP : ∀ x, ∑ y, P x y = 1)
    (hs : sndLaw (joint (unif (Tri G)) P) = unif (Tri G)) :
    mutualInfo (joint (unif (Tri G)) P) = ent (unif (Tri G)) - condEnt (joint (unif (Tri G)) P) := by
  rw [mutualInfo, condEnt, hs, fstLaw_joint hP]; ring

/-- Lemma 4, first identity, reversible rule: `I(X;Y) = 3 (log₂|G| - H(q))`. -/
theorem mutualInfo_kRev (hq : IsLaw q) :
    mutualInfo (joint (unif (Tri G)) (kRev q)) = 3 * (logb 2 (Fintype.card G) - ent q) := by
  rw [mutualInfo_eq_of_unif (kRev_row_sum hq) (sndLaw_joint_kRev hq), condEnt_kRev hq, ent_unif,
    logb_card_tri]
  ring

/-- Lemma 4, first identity, cyclic rule: `I(X;Y) = 3 (log₂|G| - H(q))`. -/
theorem mutualInfo_kCyc (hq : IsLaw q) :
    mutualInfo (joint (unif (Tri G)) (kCyc q)) = 3 * (logb 2 (Fintype.card G) - ent q) := by
  rw [mutualInfo_eq_of_unif (kCyc_row_sum hq) (sndLaw_joint_kCyc hq), condEnt_kCyc hq, ent_unif,
    logb_card_tri]
  ring

end Kernels

/-! ### Equation (10): the time asymmetry of the cyclic rule -/

section Asym
variable {q : G → ℝ}

omit [Fintype G] in
/-- The backward residual `X - T Y` in terms of the forward noise `Z = Y - T X`: its coordinates
are `X_i - X_{i-2} - Z_{i-1}` (indices mod 3; over `𝔽₂` this is `X_i + Y_{i-1} =
X_i + X_{i-2} + Z_{i-1}` in the paper). -/
lemma sub_rot_add_rot (x z : Tri G) :
    x - rot (z + rot x) = (x.1 - x.2.1 - z.2.2, x.2.1 - x.2.2 - z.1, x.2.2 - x.1 - z.2.1) := by
  simp only [map_add, rot_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> abel

lemma sum_sub_left_G (g : G → ℝ) (b : G) : ∑ x, g (b - x) = ∑ u, g u :=
  Equiv.sum_comp (Equiv.subLeft b) g

lemma sum_sub_right_G (g : G → ℝ) (b : G) : ∑ x, g (x - b) = ∑ u, g u :=
  Equiv.sum_comp (Equiv.subRight b) g

/-- Under the uniform law each coordinate of the backward residual is uniform. -/
lemma sum_tri_coord1 (g : G → ℝ) (a : G) :
    ∑ x : Tri G, g (x.1 - x.2.1 - a) = (Fintype.card G : ℝ) ^ 2 * ∑ u, g u := by
  have h : ∀ x1 : G, ∑ x2 : G, g (x1 - x2 - a) = ∑ u, g u := fun x1 => by
    rw [← sum_sub_left_G g (x1 - a)]
    exact Finset.sum_congr rfl fun x2 _ => by rw [sub_right_comm]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, h]
  ring

lemma sum_tri_coord2 (g : G → ℝ) (a : G) :
    ∑ x : Tri G, g (x.2.1 - x.2.2 - a) = (Fintype.card G : ℝ) ^ 2 * ∑ u, g u := by
  have h : ∀ x2 : G, ∑ x3 : G, g (x2 - x3 - a) = ∑ u, g u := fun x2 => by
    rw [← sum_sub_left_G g (x2 - a)]
    exact Finset.sum_congr rfl fun x3 _ => by rw [sub_right_comm]
  simp only [Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_tri_coord3 (g : G → ℝ) (a : G) :
    ∑ x : Tri G, g (x.2.2 - x.1 - a) = (Fintype.card G : ℝ) ^ 2 * ∑ u, g u := by
  have h : ∀ x1 : G, ∑ x3 : G, g (x3 - x1 - a) = ∑ u, g u := fun x1 => by
    rw [← sum_sub_right_G g (x1 + a)]
    exact Finset.sum_congr rfl fun x3 _ => by rw [sub_sub]
  simp only [Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [AddCommGroup G] [Fintype G] in
lemma logb_noise3 (hpos : ∀ a, 0 < q a) (w : Tri G) :
    logb 2 (noise3 q w) = logb 2 (q w.1) + logb 2 (q w.2.1) + logb 2 (q w.2.2) := by
  rw [noise3_apply, logb_mul (hpos _).ne' (mul_pos (hpos _) (hpos _)).ne',
    logb_mul (hpos _).ne' (hpos _).ne']
  ring

lemma sum_logb_residual (hpos : ∀ a, 0 < q a) (z : Tri G) :
    ∑ x : Tri G, logb 2 (noise3 q (x - rot (z + rot x)))
      = (Fintype.card G : ℝ) ^ 2 * (3 * ∑ u, logb 2 (q u)) := by
  simp only [sub_rot_add_rot, logb_noise3 hpos, Finset.sum_add_distrib]
  rw [sum_tri_coord1 (fun u => logb 2 (q u)), sum_tri_coord2 (fun u => logb 2 (q u)),
    sum_tri_coord3 (fun u => logb 2 (q u))]
  ring

omit [AddCommGroup G] in
lemma unif_tri_eq : unif (Tri G) = fun _ => ((Fintype.card G : ℝ) ^ 3)⁻¹ := by
  funext x; simp [unif, Fintype.card_prod]; ring

/-- Equation (10) of Lemma 4: for the cyclic rule with a strictly positive noise law `q`,
`n σ = KL(J ‖ J^rev) = 3 (KL(q ‖ λ) + KL(λ ‖ q))`, `λ` the uniform law on `G`. -/
theorem asym_kCyc (hq : IsLaw q) (hpos : ∀ a, 0 < q a) :
    asym (joint (unif (Tri G)) (kCyc q)) = 3 * (kl q (unif G) + kl (unif G) q) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ((Fintype.card G : ℝ) ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hN)
  have hn := noise3_pos (G := G) hpos
  -- the log-likelihood ratio
  have step : asym (joint (unif (Tri G)) (kCyc q))
      = ∑ x : Tri G, ∑ y : Tri G, ((Fintype.card G : ℝ) ^ 3)⁻¹ * noise3 q (y - rot x) *
          (logb 2 (noise3 q (y - rot x)) - logb 2 (noise3 q (x - rot y))) := by
    simp only [asym, kl, rev, joint, kCyc, unif_tri_eq, Prod.fst_swap, Prod.snd_swap]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_div_mul_left _ _ hc, logb_div (hn _).ne' (hn _).ne']
  have S1 : ∀ x : Tri G, ∑ y : Tri G, noise3 q (y - rot x) * logb 2 (noise3 q (y - rot x))
      = -(3 * ent q) := fun x => by
    rw [sum_comp_sub_right (fun z => noise3 q z * logb 2 (noise3 q z)) (rot x), ← ent_noise3 hq,
      ent, neg_neg]
  have S2 : ∀ x : Tri G, ∑ y : Tri G, noise3 q (y - rot x) * logb 2 (noise3 q (x - rot y))
      = ∑ z : Tri G, noise3 q z * logb 2 (noise3 q (x - rot (z + rot x))) := fun x => by
    rw [← Equiv.sum_comp (Equiv.addRight (rot x))]
    simp
  have S2' : ∑ x : Tri G, ∑ z : Tri G, noise3 q z * logb 2 (noise3 q (x - rot (z + rot x)))
      = (Fintype.card G : ℝ) ^ 2 * (3 * ∑ u, logb 2 (q u)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_logb_residual hpos, ← Finset.sum_mul, (isLaw_noise3 hq).2,
      one_mul]
  have lhs : asym (joint (unif (Tri G)) (kCyc q))
      = -(3 * ent q) - (Fintype.card G : ℝ)⁻¹ * (3 * ∑ u, logb 2 (q u)) := by
    rw [step]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, S1, S2]
    rw [S2', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_prod]
    push_cast
    field_simp
  have klr : kl (unif G) q = -logb 2 (Fintype.card G) - (Fintype.card G : ℝ)⁻¹ *
      ∑ u, logb 2 (q u) := by
    simp only [kl, unif]
    have : ∀ u, ((Fintype.card G : ℝ))⁻¹ * logb 2 ((Fintype.card G : ℝ)⁻¹ / q u)
        = (Fintype.card G : ℝ)⁻¹ * (-logb 2 (Fintype.card G)) -
          (Fintype.card G : ℝ)⁻¹ * logb 2 (q u) := fun u => by
      rw [logb_div (inv_ne_zero hN) (hpos u).ne', logb_inv]; ring
    rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  rw [lhs, kl_unif hq, klr]
  ring

end Asym

/-! ### Specialization to `G = 𝔽₂^m` -/

section Word
variable {m : ℕ} {q : Word m → ℝ}

lemma word_neg (g : Word m) : -g = g := by
  funext i; exact ZMod.neg_eq_self_mod_two (g i)

lemma logb_card_word : logb 2 (Fintype.card (Word m)) = m := by
  simp [ZMod.card, logb_pow]

/-- Lemma 4 and items 1–2 of "Converting spatial dependence into a time arrow" for the reversible
rule on `(𝔽₂^m)³`: the uniform law is stationary, detailed balance holds (so `σ = 0`),
`H(Y ∣ X) = 3 H(q)` and `I(X;Y) = 3 (m - H(q))`. -/
theorem lemma4_rev (hq : IsLaw q) :
    (∀ y, ∑ x, unif (Tri (Word m)) x * kRev q x y = unif (Tri (Word m)) y) ∧
    (∀ x y, unif (Tri (Word m)) x * kRev q x y = unif (Tri (Word m)) y * kRev q y x) ∧
    asym (joint (unif (Tri (Word m))) (kRev q)) = 0 ∧
    condEnt (joint (unif (Tri (Word m))) (kRev q)) = 3 * ent q ∧
    mutualInfo (joint (unif (Tri (Word m))) (kRev q)) = 3 * (m - ent q) := by
  refine ⟨kRev_stationary hq, kRev_detailed_balance word_neg, asym_kRev word_neg,
    condEnt_kRev hq, ?_⟩
  rw [mutualInfo_kRev hq, logb_card_word]

/-- Lemma 4 for the cyclic rule on `(𝔽₂^m)³` with a strictly positive noise law `q`: the uniform
law is stationary, `H(Y ∣ X) = 3 H(q)`, `I(X;Y) = 3 (m - H(q))` and equation (10),
`KL(J ‖ J^rev) = 3 (KL(q ‖ λ) + KL(λ ‖ q))`. -/
theorem lemma4_cyc (hq : IsLaw q) (hpos : ∀ a, 0 < q a) :
    (∀ y, ∑ x, unif (Tri (Word m)) x * kCyc q x y = unif (Tri (Word m)) y) ∧
    condEnt (joint (unif (Tri (Word m))) (kCyc q)) = 3 * ent q ∧
    mutualInfo (joint (unif (Tri (Word m))) (kCyc q)) = 3 * (m - ent q) ∧
    asym (joint (unif (Tri (Word m))) (kCyc q))
      = 3 * (kl q (unif (Word m)) + kl (unif (Word m)) q) := by
  refine ⟨kCyc_stationary hq, condEnt_kCyc hq, ?_, asym_kCyc hq hpos⟩
  rw [mutualInfo_kCyc hq, logb_card_word]

/-- `KL(q ‖ λ) = m - H(q)` on `𝔽₂^m`. -/
lemma kl_unif_word (hq : IsLaw q) : kl q (unif (Word m)) = m - ent q := by
  rw [kl_unif hq, logb_card_word]

end Word

end Cyclic
end Irrev
