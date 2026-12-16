import LeakReduceAnchor
import Mathlib.LinearAlgebra.Lagrange

/-! # Compiling an affine lookup into shifts (consensus.tex, §20, and the masks of §21)

Over a field `E` with an additive functional `π : E → 𝔽₂`, `π(1) = 1`, the requested bit
`π(P(Ax + Cv + a))` is the XOR over `D` good points `z` of balanced shifted tables
`T_z(x + M_z u)`, where `B_z x = ((A + zJ)x, h(x))` is bijective,
`M_z u = B_z^{-1}(Cv + R(z), π(ω_z S(z)))`, `T_z(b) = π(ω_z P(y + a)) + e` for `(y, e) = B_z b`,
`ω_z` are the Lagrange weights at zero, and `R`, `S` are zero-constant mask polynomials of
degree at most `t`.

Main results
* `lagrange_zero`, `lw_ne_zero`: `∑_z ω_z f(z) = f(0)` for `deg f < D`; `ω_z ≠ 0` when `0 ∉ Z`.
* `natDegree_aeval_le`: `P` of total degree `≤ d₀` along a curve of degree `≤ t` has degree
  `≤ t d₀`.
* `compile_xor`: the XOR identity, exact for every `x`, `v` and masks (`D` even,
  `t d₀ < D`, `t < D`).
* `table_balanced`: each `T_z` takes the value `1` on exactly half of its inputs.
* `expect_surj_hom`: a surjective additive map sends the uniform law to the uniform law (used
  for Vandermonde evaluation and for truncation of field elements to mask blocks).
* `evalVec_surjective`, `evalVec0_surjective`: evaluation of polynomials of degree `< t`
  (resp. zero-constant of degree `≤ t`) at `s ≤ t` distinct (resp. distinct nonzero) points is
  onto.
* `shifts_uniform`: for fixed `v`, the shifts `M_z u` at any `s ≤ t` distinct good points are
  independent and uniform over the masks (the full joint rank of §20).
* `blocks_uniform`: mask blocks obtained by evaluating one uniform polynomial of degree `< t` at
  distinct lookup labels and truncating are independent and uniform in every set of at most `t`
  lookups, across all groups (§21).
* `exists_good_choice`, `prod_survival`: the greedy choice of the columns of `J`; the product of
  the survival fractions `∏_{j=1}^{n}(1 - 2^{-j})` exceeds `1/4`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

/-! ### Uniform laws under surjective additive maps -/

/-- A surjective additive map between finite groups sends the uniform law to the uniform law. -/
theorem expect_surj_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (φ : G →+ H) (hφ : Function.Surjective φ) (f : H → ℝ) :
    𝔼 g, f (φ g) = 𝔼 h, f h := by
  have hfib : ∀ h : H, (univ.filter fun g => φ g = h).card = (univ.filter fun g => φ g = 0).card :=
    fun h => by
      have := AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ h) (hφ 0)
      simpa [Finset.filter] using this
  set c := (univ.filter fun g => φ g = 0).card
  have hcard : Fintype.card G = c * Fintype.card H := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum : ∑ g, f (φ g) = c * ∑ h, f h := by
    rw [← Finset.sum_fiberwise univ φ (fun g => f (φ g)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast hfib h
  have hc : (c : ℝ) ≠ 0 := by
    intro h0
    have : (Fintype.card G : ℝ) = 0 := by rw [hcard]; push_cast; rw [h0, zero_mul]
    exact Fintype.card_ne_zero (by exact_mod_cast this)
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, Finset.card_univ,
    Finset.card_univ, hcard]
  push_cast
  field_simp

variable {E : Type*} [Field E] [DecidableEq E]

/-! ### Lagrange weights at zero -/

/-- The Lagrange weight `ω_z` at zero for the node set `Z`. -/
def lw (Z : Finset E) (z : E) : E := (Lagrange.basis Z id z).eval 0

theorem lagrange_zero (Z : Finset E) {f : E[X]} (hf : f.natDegree < Z.card) :
    ∑ z ∈ Z, lw Z z * f.eval z = f.eval 0 := by
  have hinj : Set.InjOn (id : E → E) ↑Z := Set.injOn_id _
  have hdeg : f.degree < Z.card := (degree_le_natDegree).trans_lt (by exact_mod_cast hf)
  conv_rhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [lw, mul_comm]

theorem lw_ne_zero {Z : Finset E} {z : E} (hz : z ∈ Z) (h0 : (0 : E) ∉ Z) : lw Z z ≠ 0 := by
  have hinj : Set.InjOn (id : E → E) ↑Z := Set.injOn_id _
  have hz0 : (0 : E) ≠ id z := fun h => h0 (h ▸ hz)
  unfold lw
  rw [Lagrange.eval_basis_not_at_node hz hz0, Lagrange.eval_nodal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    (mul_ne_zero (Lagrange.nodalWeight_ne_zero hinj hz) (inv_ne_zero (sub_ne_zero.mpr hz0)))
  exact sub_ne_zero.mpr fun h => h0 (h ▸ hi)

/-! ### Degree along a polynomial curve -/

omit [DecidableEq E] in
theorem natDegree_aeval_le {ℓ : ℕ} (p : MvPolynomial (Fin ℓ) E) {d₀ t : ℕ}
    (hp : p.totalDegree ≤ d₀) (γ : Fin ℓ → E[X]) (hγ : ∀ i, (γ i).natDegree ≤ t) :
    (MvPolynomial.aeval γ p).natDegree ≤ t * d₀ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hsum : ∑ i, ((γ i) ^ m i).natDegree ≤ ∑ i, t * m i :=
    Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (by rw [mul_comm]; gcongr; exact hγ i)
  have htot := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htot
  calc ((algebraMap E E[X]) (p.coeff m) * ∏ i, (γ i) ^ m i).natDegree
      ≤ (∏ i, (γ i) ^ m i).natDegree := by
        rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        exact natDegree_C_mul_le _ _
    _ ≤ ∑ i, ((γ i) ^ m i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, t * m i := hsum
    _ = t * ∑ i, m i := by rw [Finset.mul_sum]
    _ ≤ t * d₀ := Nat.mul_le_mul_left t (by omega)

/-! ### The XOR identity -/

/-- The shifted table `T_z(b) = π(ω_z P(y + a)) + e` with `(y, e) = B_z b`. -/
def tableT {Inp : Type*} [AddCommGroup Inp] {ℓ : ℕ} (Z : Finset E) (π : E →+ ZMod 2) (p : MvPolynomial (Fin ℓ) E)
    (B : E → Inp ≃+ (Fin ℓ → E) × ZMod 2) (a : Fin ℓ → E) (z : E) (b : Inp) : ZMod 2 :=
  π (lw Z z * MvPolynomial.eval ((B z b).1 + a) p) + (B z b).2

/-- The shift `M_z u = B_z^{-1}(Cv + R(z), π(ω_z S(z)))`. -/
def shiftM {Inp : Type*} [AddCommGroup Inp] {ℓ : ℕ} (Z : Finset E) (π : E →+ ZMod 2)
    (B : E → Inp ≃+ (Fin ℓ → E) × ZMod 2) (R : Fin ℓ → E[X]) (S : E[X]) (c : Fin ℓ → E)
    (z : E) : Inp :=
  (B z).symm (c + fun i => (R i).eval z, π (lw Z z * S.eval z))

/-- **The XOR identity** (§20). For an even number `D = |Z|` of points with `t d₀ < D` and
`t < D`, the XOR of the shifted tables is the requested bit, for every `x`, `Cv` and masks. -/
theorem compile_xor {Inp : Type*} [AddCommGroup Inp] {ℓ : ℕ} (Z : Finset E) (hZ : Even Z.card)
    (π : E →+ ZMod 2) (p : MvPolynomial (Fin ℓ) E) {d₀ t : ℕ} (hp : p.totalDegree ≤ d₀)
    (hD : t * d₀ < Z.card) (htD : t < Z.card) (ht : 1 ≤ t)
    (B : E → Inp ≃+ (Fin ℓ → E) × ZMod 2) (Amap Jmap : Inp →+ (Fin ℓ → E)) (h : Inp →+ ZMod 2)
    (hB : ∀ z ∈ Z, ∀ x, B z x = (Amap x + z • Jmap x, h x))
    (R : Fin ℓ → E[X]) (hR : ∀ i, (R i).natDegree ≤ t) (hR0 : ∀ i, (R i).eval 0 = 0)
    (S : E[X]) (hS : S.natDegree ≤ t) (hS0 : S.eval 0 = 0) (c a : Fin ℓ → E) (x : Inp) :
    ∑ z ∈ Z, tableT Z π p B a z (x + shiftM Z π B R S c z) =
      π (MvPolynomial.eval (Amap x + c + a) p) := by
  let γ : Fin ℓ → E[X] := fun i => C (Amap x i + c i + a i) + C (Jmap x i) * X + R i
  have hγ : ∀ i, (γ i).natDegree ≤ t := by
    intro i
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
      (hR i))
    · rw [natDegree_C]; exact Nat.zero_le _
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact ht)
  let G := MvPolynomial.aeval γ p
  have hGdeg : G.natDegree < Z.card := lt_of_le_of_lt (natDegree_aeval_le p hp γ hγ) hD
  have hBM : ∀ z ∈ Z, B z (x + shiftM Z π B R S c z) =
      (Amap x + z • Jmap x + (c + fun i => (R i).eval z), h x + π (lw Z z * S.eval z)) := by
    intro z hz
    rw [map_add, hB z hz x]
    unfold shiftM
    rw [AddEquiv.apply_symm_apply]
    rfl
  have hGz : ∀ z, G.eval z =
      MvPolynomial.eval (Amap x + z • Jmap x + (c + fun i => (R i).eval z) + a) p := by
    intro z
    have hpt : (fun i => (γ i).eval z) = Amap x + z • Jmap x + (c + fun i => (R i).eval z) + a := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ, eval_add, eval_C, eval_mul, eval_X]
      ring
    rw [eval_aeval, hpt]
  have hG0 : G.eval 0 = MvPolynomial.eval (Amap x + c + a) p := by
    have hpt : (fun i => (γ i).eval 0) = Amap x + c + a := by
      funext i
      simp [γ, hR0]
    rw [eval_aeval, hpt]
  have hpar : Z.card • h x = 0 := by
    obtain ⟨r, hr⟩ := hZ
    rw [hr, add_nsmul, CharTwo.add_self_eq_zero]
  calc ∑ z ∈ Z, tableT Z π p B a z (x + shiftM Z π B R S c z)
      = ∑ z ∈ Z, (π (lw Z z * G.eval z) + (h x + π (lw Z z * S.eval z))) :=
        Finset.sum_congr rfl fun z hz => by unfold tableT; rw [hBM z hz, hGz z]
    _ = π (∑ z ∈ Z, lw Z z * G.eval z) + (Z.card • h x + π (∑ z ∈ Z, lw Z z * S.eval z)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, map_sum, map_sum]
    _ = π (MvPolynomial.eval (Amap x + c + a) p) := by
        rw [lagrange_zero Z hGdeg, lagrange_zero Z (lt_of_le_of_lt hS htD), hS0, map_zero,
          add_zero, hpar, add_zero, hG0]

/-- **Balance.** Each shifted table takes the value `1` on exactly half of its inputs. -/
theorem table_balanced {Inp : Type*} [AddCommGroup Inp] [Fintype Inp] {ℓ : ℕ} [Fintype E]
    (Z : Finset E) (π : E →+ ZMod 2) (p : MvPolynomial (Fin ℓ) E)
    (B : E → Inp ≃+ (Fin ℓ → E) × ZMod 2) (a : Fin ℓ → E) (z : E) :
    pr (fun b => tableT Z π p B a z b = 1) = 1 / 2 := by
  unfold pr tableT
  rw [Fintype.expect_equiv (B z).toEquiv
    (fun b => ind (π (lw Z z * MvPolynomial.eval ((B z b).1 + a) p) + (B z b).2 = 1))
    (fun ye => ind (π (lw Z z * MvPolynomial.eval (ye.1 + a) p) + ye.2 = 1)) (fun _ => rfl)]
  rw [expect_prod]
  have : ∀ y : Fin ℓ → E, 𝔼 e : ZMod 2, ind (π (lw Z z * MvPolynomial.eval (y + a) p) + e = 1) =
      1 / 2 := by
    intro y
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card]
    have hsum : ∀ w : ZMod 2, ∑ e : ZMod 2, ind (w + e = 1) = 1 := by
      intro w
      rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
      rcases zmod2_cases w with rfl | rfl
      · rw [ind_neg (by decide), ind_pos (by decide)]; norm_num
      · rw [ind_pos (by decide), ind_neg (by decide)]; norm_num
    rw [hsum]; norm_num
  simp_rw [this]
  exact Fintype.expect_const _

/-! ### Vandermonde: evaluations at distinct points are onto -/

/-- Evaluation of the polynomial with coefficients `c` at the points `zs`. -/
def evalVec {s t : ℕ} (zs : Fin s → E) : (Fin t → E) →+ (Fin s → E) where
  toFun c k := ∑ m : Fin t, c m * zs k ^ (m : ℕ)
  map_zero' := by funext k; simp
  map_add' c c' := by funext k; simp [add_mul, Finset.sum_add_distrib]

/-- Evaluation of the zero-constant polynomial `∑ c_m X^{m+1}` at the points `zs`. -/
def evalVec0 {s t : ℕ} (zs : Fin s → E) : (Fin t → E) →+ (Fin s → E) where
  toFun c k := ∑ m : Fin t, c m * zs k ^ ((m : ℕ) + 1)
  map_zero' := by funext k; simp
  map_add' c c' := by funext k; simp [add_mul, Finset.sum_add_distrib]

omit [DecidableEq E] in
theorem evalVec_surjective {s t : ℕ} (hst : s ≤ t) (zs : Fin s → E)
    (hz : Function.Injective zs) : Function.Surjective (evalVec (t := t) zs) := by
  intro vals
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; exact ⟨0, funext fun k => k.elim0⟩
  have hinj : Set.InjOn zs ↑(univ : Finset (Fin s)) := fun i _ j _ h => hz h
  let f := Lagrange.interpolate univ zs vals
  have hdeg : f.degree < s := by
    have := Lagrange.degree_interpolate_lt (s := univ) (r := vals) hinj
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hnat : f.natDegree < t := by
    rcases eq_or_ne f 0 with h0 | h0
    · rw [h0, natDegree_zero]; omega
    · rw [degree_eq_natDegree h0] at hdeg
      exact lt_of_lt_of_le (by exact_mod_cast hdeg) hst
  refine ⟨fun m => f.coeff m, ?_⟩
  funext k
  simp only [evalVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Fin.sum_univ_eq_sum_range (fun m => f.coeff m * zs k ^ m) t, ← eval_eq_sum_range' hnat,
    Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_univ k)]

omit [DecidableEq E] in
theorem evalVec0_surjective {s t : ℕ} (hst : s ≤ t) (zs : Fin s → E)
    (hz : Function.Injective zs) (h0 : ∀ k, zs k ≠ 0) :
    Function.Surjective (evalVec0 (t := t) zs) := by
  intro vals
  obtain ⟨c, hc⟩ := evalVec_surjective hst zs hz (fun k => vals k / zs k)
  refine ⟨c, funext fun k => ?_⟩
  have := congrFun hc k
  simp only [evalVec, evalVec0, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this ⊢
  have hk := h0 k
  calc ∑ m : Fin t, c m * zs k ^ ((m : ℕ) + 1) = zs k * ∑ m : Fin t, c m * zs k ^ (m : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ = vals k := by rw [this]; field_simp

/-! ### Joint rank of the shifts -/

omit [DecidableEq E] in
/-- **Shifts are independent and uniform** (§20). For fixed `Cv`, the shifts at `s ≤ t` distinct
nonzero points with nonzero weights are independent and uniform over the mask coefficients. -/
theorem shifts_uniform [Fintype E] {Inp : Type*} [AddCommGroup Inp] [Fintype Inp] [DecidableEq Inp]
    {ℓ t s : ℕ} (hst : s ≤ t) (zs : Fin s → E) (hz : Function.Injective zs)
    (h0 : ∀ k, zs k ≠ 0) (π : E →+ ZMod 2) (hπ : π 1 = 1) (ω : E → E)
    (hω : ∀ k, ω (zs k) ≠ 0) (B : E → Inp ≃+ (Fin ℓ → E) × ZMod 2) (cv : Fin ℓ → E)
    (f : (Fin s → Inp) → ℝ) :
    𝔼 rs : (Fin ℓ → Fin t → E) × (Fin t → E),
      f (fun k => (B (zs k)).symm (cv + (fun i => evalVec0 zs (rs.1 i) k),
        π (ω (zs k) * evalVec0 zs rs.2 k))) = 𝔼 xs : Fin s → Inp, f xs := by
  let Pv : (Fin ℓ → Fin t → E) × (Fin t → E) → Fin s → (Fin ℓ → E) × ZMod 2 :=
    fun rs k => ((fun i => evalVec0 zs (rs.1 i) k), π (ω (zs k) * evalVec0 zs rs.2 k))
  have hP0 : Pv 0 = 0 := by
    funext k
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp [Pv]
  have hPadd : ∀ rs rs', Pv (rs + rs') = Pv rs + Pv rs' := by
    intro rs rs'
    funext k
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp [Pv, mul_add]
  let Φ : (Fin ℓ → Fin t → E) × (Fin t → E) →+ (Fin s → Inp) :=
    { toFun := fun rs k => (B (zs k)).symm (Pv rs k)
      map_zero' := by funext k; rw [hP0]; simp
      map_add' := fun rs rs' => by
        funext k
        rw [hPadd]
        simp }
  have hΦ : Function.Surjective Φ := by
    intro xs
    let ye : Fin s → (Fin ℓ → E) × ZMod 2 := fun k => B (zs k) (xs k)
    have hR : ∀ i, ∃ c : Fin t → E, evalVec0 zs c = fun k => (ye k).1 i := fun i =>
      evalVec0_surjective hst zs hz h0 _
    choose cR hcR using hR
    obtain ⟨cS, hcS⟩ := evalVec0_surjective (t := t) hst zs hz h0
      (fun k => (ω (zs k))⁻¹ * (if (ye k).2 = 1 then 1 else 0))
    refine ⟨(cR, cS), funext fun k => ?_⟩
    simp only [Φ, Pv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hcS]
    rw [AddEquiv.symm_apply_eq]
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [hcR, ye]
    · simp only [ye]
      rw [← mul_assoc, mul_inv_cancel₀ (hω k), one_mul]
      rcases zmod2_cases (B (zs k) (xs k)).2 with h | h <;> rw [h] <;> simp [hπ]
  let c0 : Fin s → Inp := fun k => (B (zs k)).symm (cv, 0)
  have hsplit : ∀ rs : (Fin ℓ → Fin t → E) × (Fin t → E),
      (fun k => (B (zs k)).symm (cv + (fun i => evalVec0 zs (rs.1 i) k),
        π (ω (zs k) * evalVec0 zs rs.2 k))) = Φ rs + c0 := by
    intro rs
    funext k
    simp only [Φ, Pv, c0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
    rw [← map_add]
    congr 1
    ext <;> simp [add_comm]
  simp_rw [hsplit]
  rw [expect_surj_hom Φ hΦ (fun xs => f (xs + c0))]
  exact Fintype.expect_equiv (Equiv.addRight c0) _ _ (fun _ => rfl)

/-- **Mask blocks across all groups** (§21). Evaluate one uniform polynomial of degree `< t` over
a field `F` at distinct labels of the lookups and truncate by a surjective additive map. The
blocks of any `s ≤ t` distinct lookups are independent and uniform. -/
theorem blocks_uniform {F M : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup M]
    [Fintype M] [DecidableEq M] {s t : ℕ} (hst : s ≤ t) (labs : Fin s → F)
    (hl : Function.Injective labs) (trunc : F →+ M) (htr : Function.Surjective trunc)
    (f : (Fin s → M) → ℝ) :
    𝔼 coef : Fin t → F, f (fun k => trunc (evalVec labs coef k)) = 𝔼 w : Fin s → M, f w := by
  let T : (Fin s → F) →+ (Fin s → M) :=
    { toFun := fun v k => trunc (v k), map_zero' := by funext k; simp
      map_add' := fun v v' => by funext k; simp }
  have hT : Function.Surjective T := by
    intro w
    choose g hg using fun k => htr (w k)
    exact ⟨g, funext fun k => hg k⟩
  have h1 := expect_surj_hom (T.comp (evalVec (t := t) labs))
    (hT.comp (evalVec_surjective hst labs hl)) f
  exact h1

/-! ### Greedy choice of the columns of `J` -/

/-- **One greedy step.** If every surviving point survives a uniform choice with probability at
least `1 - ε`, some choice keeps at least a `1 - ε` fraction of the survivors. -/
theorem exists_good_choice {α C : Type*} [Fintype C] [Nonempty C] (Zs : Finset α)
    (good : C → α → Prop) [∀ c, DecidablePred (good c)] {ε : ℝ}
    (h : ∀ z ∈ Zs, 1 - ε ≤ pr (fun c => good c z)) :
    ∃ c, (1 - ε) * Zs.card ≤ ((Zs.filter (good c)).card : ℝ) := by
  by_contra hc
  push Not at hc
  have havg : 𝔼 c, ((Zs.filter (good c)).card : ℝ) = ∑ z ∈ Zs, pr (fun c => good c z) := by
    have : ∀ c, ((Zs.filter (good c)).card : ℝ) = ∑ z ∈ Zs, ind (good c z) := by
      intro c
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : good c z
      · rw [ind_pos hz, ite_eq_left hz]
      · rw [ind_neg hz, ite_eq_right hz]
    simp_rw [this]
    rw [Finset.expect_sum_comm]
    rfl
  have hlow : (1 - ε) * Zs.card ≤ 𝔼 c, ((Zs.filter (good c)).card : ℝ) := by
    rw [havg]
    calc (1 - ε) * Zs.card = ∑ _z ∈ Zs, (1 - ε) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum h
  have hup : 𝔼 c, ((Zs.filter (good c)).card : ℝ) < (1 - ε) * Zs.card := by
    calc 𝔼 c, ((Zs.filter (good c)).card : ℝ) < 𝔼 _c : C, (1 - ε) * Zs.card :=
          Finset.expect_lt_expect (fun c _ => (hc c).le)
            (⟨Classical.arbitrary C, Finset.mem_univ _, hc _⟩)
      _ = (1 - ε) * Zs.card := Fintype.expect_const _
  linarith

/-- `∏_{j=2}^{n+1} (1 - 2^{-j}) ≥ 1/2 + 2^{-(n+1)}`. -/
theorem prod_survival_aux (n : ℕ) :
    (1 / 2 : ℝ) + (1 / 2) ^ (n + 1) ≤ ∏ j : Fin n, (1 - (1 / 2 : ℝ) ^ ((j : ℕ) + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (0 : ℝ) ≤ 1 - (1 / 2) ^ (n + 2) := by
      have : ((1 : ℝ) / 2) ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc (1 / 2 : ℝ) + (1 / 2) ^ (n + 1 + 1)
        ≤ ((1 / 2) + (1 / 2) ^ (n + 1)) * (1 - (1 / 2) ^ (n + 2)) := by
          have hp : ((1 : ℝ) / 2) ^ (2 * n + 3) ≤ (1 / 2) ^ (n + 3) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have e1 : ((1 : ℝ) / 2) ^ (n + 1) * (1 / 2) ^ (n + 2) = (1 / 2) ^ (2 * n + 3) := by
            rw [← pow_add]; ring_nf
          have e2 : ((1 : ℝ) / 2) ^ (n + 1 + 1) = (1 / 2) ^ (n + 1) / 2 := by
            rw [pow_succ]; ring
          have e3 : ((1 : ℝ) / 2) ^ (n + 2) = (1 / 2) ^ (n + 1) / 2 := by
            rw [pow_succ]; ring
          have e4 : ((1 : ℝ) / 2) ^ (n + 3) = (1 / 2) ^ (n + 1) / 4 := by
            rw [show n + 3 = n + 1 + 2 by ring, pow_add]; ring
          nlinarith
      _ ≤ (∏ j : Fin n, (1 - (1 / 2 : ℝ) ^ ((j : ℕ) + 2))) * (1 - (1 / 2) ^ (n + 2)) :=
          mul_le_mul_of_nonneg_right ih h1

/-- **The greedy product** (§20). `∏_{j=1}^{n+1} (1 - 2^{-j}) > 1/4`: the greedy choice keeps more
than a quarter of the nonzero points. -/
theorem prod_survival (n : ℕ) :
    (1 / 4 : ℝ) < ∏ j : Fin (n + 1), (1 - (1 / 2 : ℝ) ^ ((j : ℕ) + 1)) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  have h := prod_survival_aux n
  have hpos : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have : ∀ j : Fin n, (1 - (1 / 2 : ℝ) ^ ((j : ℕ) + 1 + 1)) = 1 - (1 / 2) ^ ((j : ℕ) + 2) :=
    fun j => rfl
  simp_rw [this]
  norm_num
  linarith

end

end Leak.Reduce
