import LeakReduceBase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # Algebra for local recovery: binary characters, list recovery and Welch–Berlekamp

Formalises the algebraic steps of §§17–18 of consensus.tex.

* `Pairing K`: a biadditive form `K × K → 𝔽₂`, nondegenerate on both sides (the paper's binary
  inner product in a fixed binary basis is one, see `dotPairing`). `chi ψ b c = (-1)^{⟨b,c⟩}`.
* `parseval`, `card_list_le`: for `|w| ≤ 1`, at most `1/θ²` values `c` have
  `|𝔼_b w(b) (-1)^{⟨b,c⟩}| ≥ θ`; with `θ = η/2` this is the bound `|S_z| ≤ 4/η²`.
* `sudan_exists`, `sudan_root`, `sudan_list`: if the prescribed pairs are fewer than the
  monomials of `(1,d)`-weighted degree below `T`, some nonzero `R(X,Y)` of weighted degree below
  `T` vanishes on all of them; every `g` of degree at most `d` meeting the pairs in at least `T`
  parameters satisfies `R(X, g(X)) = 0`; hence there are at most `(T-1)/d` such `g`.
* `sq_le_card_monos`: `T² ≤ 2 d · #monomials`, the count `T²/(2d)` of the paper.
* `wbDec_eq`: Welch–Berlekamp decoding at zero returns `p(0)` when at most `e` of the `q-1`
  nonzero parameters are wrong and `q - 1 - e > d + e`.
* `card_agree_le`, `eq_of_eval_eq`: distinct polynomials of degree at most `d` agree in at most
  `d` points; polynomials of degree below `q` are determined by their values.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

/-! ### Binary characters -/

/-- The sign `(-1)^x` of `x ∈ 𝔽₂`. -/
def sgnZ (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem z11 : (1 : ZMod 2) + 1 = 0 := rfl

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact this x

theorem sgnZ_add (x y : ZMod 2) : sgnZ (x + y) = sgnZ x * sgnZ y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [sgnZ, z11]

theorem sgnZ_sub (x y : ZMod 2) : sgnZ (x - y) = sgnZ x * sgnZ y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [sgnZ]

theorem sgnZ_mul_self (x : ZMod 2) : sgnZ x * sgnZ x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [sgnZ]

theorem abs_sgnZ (x : ZMod 2) : |sgnZ x| = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp [sgnZ]

theorem eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (zmod2_cases x).resolve_left h

/-- A biadditive form with values in `𝔽₂`, nondegenerate in both arguments. -/
structure Pairing (K : Type*) [AddCommGroup K] where
  ip : K →+ K →+ ZMod 2
  left : ∀ b : K, b ≠ 0 → ∃ c, ip b c ≠ 0
  right : ∀ c : K, c ≠ 0 → ∃ b, ip b c ≠ 0

section Characters
variable {K : Type*}

/-- The paper's binary inner product in coordinates is a pairing. -/
def dotPairing (a : ℕ) : Pairing (Fin a → ZMod 2) where
  ip := AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun c => ∑ i, b i * c i)
      (fun c c' => by simp [mul_add, Finset.sum_add_distrib]))
    (fun b b' => by ext c; simp [add_mul, Finset.sum_add_distrib])
  left b hb := by
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h; simp only [not_exists, not_not] at h; exact hb (funext h)
    refine ⟨Pi.single i 1, ?_⟩
    simpa [Pi.single_apply] using hi
  right c hc := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; simp only [not_exists, not_not] at h; exact hc (funext h)
    refine ⟨Pi.single i 1, ?_⟩
    simpa [Pi.single_apply] using hi

/-- Transport of a pairing along an additive equivalence (a choice of binary basis). -/
def Pairing.comap {K L : Type*} [AddCommGroup K] [AddCommGroup L] (ψ : Pairing L)
    (e : K ≃+ L) : Pairing K where
  ip := AddMonoidHom.mk' (fun b => (ψ.ip (e b)).comp e.toAddMonoidHom)
    (fun b b' => by ext c; simp)
  left b hb := by
    obtain ⟨c, hc⟩ := ψ.left (e b) (by simpa using hb)
    exact ⟨e.symm c, by simpa using hc⟩
  right c hc := by
    obtain ⟨b, hb⟩ := ψ.right (e c) (by simpa using hc)
    exact ⟨e.symm b, by simpa using hb⟩

variable [AddCommGroup K] (ψ : Pairing K)

/-- The character `(-1)^{⟨b,c⟩}`. -/
def chi (b c : K) : ℝ := sgnZ (ψ.ip b c)

theorem chi_add_right (b c c' : K) : chi ψ b (c + c') = chi ψ b c * chi ψ b c' := by
  simp [chi, sgnZ_add]

theorem chi_sub_left (b b' c : K) : chi ψ (b - b') c = chi ψ b c * chi ψ b' c := by
  simp [chi, map_sub, AddMonoidHom.sub_apply, sgnZ_sub]

theorem abs_chi (b c : K) : |chi ψ b c| = 1 := abs_sgnZ _

theorem chi_zero_left (c : K) : chi ψ 0 c = 1 := by simp [chi, sgnZ]

variable [Fintype K] [DecidableEq K]

/-- Orthogonality of the characters. -/
theorem sum_chi (b : K) : ∑ c, chi ψ b c = if b = 0 then (Fintype.card K : ℝ) else 0 := by
  split_ifs with hb
  · subst hb; simp [chi_zero_left]
  · obtain ⟨c₀, hc₀⟩ := ψ.left b hb
    have h1 : chi ψ b c₀ = -1 := by simp [chi, sgnZ, hc₀]
    have h2 : ∑ c, chi ψ b c = ∑ c, chi ψ b (c + c₀) :=
      (Fintype.sum_equiv (Equiv.addRight c₀) _ _ (fun c => rfl)).symm
    simp_rw [chi_add_right, h1, mul_neg_one, Finset.sum_neg_distrib] at h2
    linarith

/-- **Parseval** for the binary characters. -/
theorem parseval (w : K → ℝ) :
    ∑ c, (∑ b, w b * chi ψ b c) ^ 2 = (Fintype.card K : ℝ) * ∑ b, w b ^ 2 := by
  have hexp : ∀ c, (∑ b, w b * chi ψ b c) ^ 2 =
      ∑ b, ∑ b', w b * w b' * chi ψ (b - b') c := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [chi_sub_left]; ring
  calc ∑ c, (∑ b, w b * chi ψ b c) ^ 2 = ∑ c, ∑ b, ∑ b', w b * w b' * chi ψ (b - b') c :=
        Finset.sum_congr rfl fun c _ => hexp c
    _ = ∑ b, ∑ b', ∑ c, w b * w b' * chi ψ (b - b') c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ b', w b * w b' * (if b - b' = 0 then (Fintype.card K : ℝ) else 0) := by
        simp_rw [← Finset.mul_sum, sum_chi]
    _ = ∑ b, w b * w b * (Fintype.card K : ℝ) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [sub_eq_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]; simp
    _ = (Fintype.card K : ℝ) * ∑ b, w b ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

/-- **The list bound.** At most `𝔼 w² / θ²` values `c` correlate with `w` by at least `θ`. -/
theorem card_list_le (w : K → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ((univ.filter fun c => θ ≤ |𝔼 b, w b * chi ψ b c|).card : ℝ) * θ ^ 2 ≤ 𝔼 b, w b ^ 2 := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hpar : ∑ c, (𝔼 b, w b * chi ψ b c) ^ 2 = 𝔼 b, w b ^ 2 := by
    simp_rw [Fintype.expect_eq_sum_div_card, div_pow]
    rw [← Finset.sum_div, parseval]
    field_simp
  rw [← hpar]
  calc ((univ.filter fun c => θ ≤ |𝔼 b, w b * chi ψ b c|).card : ℝ) * θ ^ 2
      = ∑ c ∈ univ.filter (fun c => θ ≤ |𝔼 b, w b * chi ψ b c|), θ ^ 2 := by simp
    _ ≤ ∑ c ∈ univ.filter (fun c => θ ≤ |𝔼 b, w b * chi ψ b c|), (𝔼 b, w b * chi ψ b c) ^ 2 :=
        Finset.sum_le_sum fun c hc => by
          rw [Finset.mem_filter] at hc
          calc θ ^ 2 ≤ |𝔼 b, w b * chi ψ b c| ^ 2 := pow_le_pow_left₀ hθ.le hc.2 2
            _ = _ := sq_abs _
    _ ≤ ∑ c, (𝔼 b, w b * chi ψ b c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun c _ _ => sq_nonneg _)

/-- With `|w| ≤ 1`: the list `S = {c : |𝔼 w χ_c| ≥ θ}` has at most `1/θ²` elements. -/
theorem card_list_le_one (w : K → ℝ) (hw : ∀ b, |w b| ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    ((univ.filter fun c => θ ≤ |𝔼 b, w b * chi ψ b c|).card : ℝ) * θ ^ 2 ≤ 1 := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  refine (card_list_le ψ w hθ).trans ?_
  calc (𝔼 b, w b ^ 2) ≤ 𝔼 _b : K, (1 : ℝ) :=
        Finset.expect_le_expect fun b _ => by
          calc w b ^ 2 = |w b| ^ 2 := (sq_abs _).symm
            _ ≤ 1 := pow_le_one₀ (abs_nonneg _) (hw b)
    _ = 1 := Fintype.expect_const 1

end Characters

/-! ### Univariate facts -/

section Univariate
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- Polynomials of degree below `q = |K|` are determined by their values. -/
theorem eq_of_eval_eq {g g₀ : K[X]} (hg : g.natDegree < Fintype.card K)
    (hg₀ : g₀.natDegree < Fintype.card K) (h : ∀ β, g.eval β = g₀.eval β) : g = g₀ := by
  have hz : g - g₀ = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ (fun β _ => by simp [h β]) ?_
    rw [Finset.card_univ]
    exact (natDegree_sub_le _ _).trans_lt (max_lt hg hg₀)
  exact sub_eq_zero.mp hz

/-- **Root counting.** Distinct polynomials of degree at most `d` agree in at most `d` points. -/
theorem card_agree_le {g g₀ : K[X]} {d : ℕ} (hg : g.natDegree ≤ d) (hg₀ : g₀.natDegree ≤ d)
    (hne : g ≠ g₀) : (univ.filter fun β => g.eval β = g₀.eval β).card ≤ d := by
  have hD : g - g₀ ≠ 0 := sub_ne_zero.mpr hne
  refine (card_le_degree_of_subset_roots (p := g - g₀) ?_).trans
    ((natDegree_sub_le _ _).trans (max_le hg hg₀))
  intro β hβ
  rw [mem_roots hD, IsRoot.def, eval_sub, sub_eq_zero]
  exact (Finset.mem_filter.mp hβ).2

end Univariate

/-! ### List recovery on one line (Sudan) -/

section Sudan
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Monomials `X^i Y^j` of `(1,d)`-weighted degree below `T`. -/
def monos (T d : ℕ) : Finset (ℕ × ℕ) :=
  (range T ×ˢ range T).filter (fun m => m.1 + d * m.2 < T)

/-- Bivariate evaluation `R(ξ, c)` of `R ∈ K[X][Y]`. -/
def bivEval (R : K[X][X]) (ξ c : K) : K := (R.map (evalRingHom ξ)).eval c

/-- `R` has `(1,d)`-weighted degree below `T`. -/
def WDeg (R : K[X][X]) (d T : ℕ) : Prop := ∀ j i, (R.coeff j).coeff i ≠ 0 → i + d * j < T

omit [Fintype K] [DecidableEq K] in
theorem eval_eval_eq_bivEval (R : K[X][X]) (g : K[X]) (ξ : K) :
    (R.eval g).eval ξ = bivEval R ξ (g.eval ξ) := by
  have h := hom_eval₂ R (RingHom.id K[X]) (evalRingHom ξ) g
  rw [bivEval, eval_map]
  simpa using h

omit [Fintype K] [DecidableEq K] in
theorem natDegree_eval_lt {R : K[X][X]} {d T : ℕ} (hR : WDeg R d T) (hT : 0 < T) {g : K[X]}
    (hg : g.natDegree ≤ d) : (R.eval g).natDegree < T := by
  rw [eval_eq_sum_range]
  have : (∑ i ∈ range (R.natDegree + 1), R.coeff i * g ^ i).natDegree ≤ T - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    by_cases hc : R.coeff j = 0
    · simp [hc]
    have hlead : (R.coeff j).coeff (R.coeff j).natDegree ≠ 0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hc
    have h1 := hR j _ hlead
    calc (R.coeff j * g ^ j).natDegree ≤ (R.coeff j).natDegree + (g ^ j).natDegree :=
          natDegree_mul_le
      _ ≤ (R.coeff j).natDegree + j * g.natDegree :=
          Nat.add_le_add_left natDegree_pow_le _
      _ ≤ (R.coeff j).natDegree + d * j := by
          rw [mul_comm d j]; exact Nat.add_le_add_left (Nat.mul_le_mul_left j hg) _
      _ ≤ T - 1 := by omega
  omega

omit [DecidableEq K] in
/-- **Interpolation step of Sudan's algorithm.** Fewer prescribed pairs than monomials give a
nonzero `R` of weighted degree below `T` vanishing on every pair. -/
theorem sudan_exists (Pp : Finset (K × K)) (T d : ℕ) (h : Pp.card < (monos T d).card) :
    ∃ R : K[X][X], R ≠ 0 ∧ WDeg R d T ∧ ∀ p ∈ Pp, bivEval R p.1 p.2 = 0 := by
  classical
  let ι := {m // m ∈ monos T d}
  let κ := {p // p ∈ Pp}
  let Φ : (ι → K) →ₗ[K] (κ → K) :=
    { toFun := fun f p => ∑ m : ι, f m * p.1.1 ^ m.1.1 * p.1.2 ^ m.1.2
      map_add' := fun f f' => by
        funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        funext p; simp [Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank K (κ → K) < Module.finrank K (ι → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    exact h
  obtain ⟨f, hf, hf0⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  rw [LinearMap.mem_ker] at hf
  let R : K[X][X] := ∑ m : ι, monomial m.1.2 (monomial m.1.1 (f m))
  have hcoeff : ∀ j i, (R.coeff j).coeff i = ∑ m : ι, if m.1 = (i, j) then f m else 0 := by
    intro j i
    simp only [R, finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_monomial]
    by_cases h2 : m.1.2 = j
    · by_cases h1 : m.1.1 = i
      · simp [h1, h2, Prod.ext_iff]
      · simp [h1, h2, coeff_monomial, Prod.ext_iff]
    · simp [h2, Prod.ext_iff]
  refine ⟨R, ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hf0
    intro hR
    have h0 := hcoeff m₀.1.2 m₀.1.1
    rw [hR, coeff_zero, coeff_zero, Finset.sum_eq_single m₀] at h0
    · simp at h0; exact hm₀ h0.symm
    · intro m _ hm
      have : m.1 ≠ (m₀.1.1, m₀.1.2) := fun he => hm (Subtype.ext he)
      simp [this]
    · simp
  · intro j i hji
    rw [hcoeff] at hji
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hji
    have hmi : m.1 = (i, j) := by by_contra hc; exact hm (by simp [hc])
    have := (Finset.mem_filter.mp m.2).2
    rw [hmi] at this; exact this
  · intro p hp
    have hΦ := congrFun hf ⟨p, hp⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hΦ
    simp only [bivEval, R, Polynomial.map_sum, map_monomial, eval_finsetSum, eval_monomial,
      coe_evalRingHom]
    rw [← hΦ]

/-- Every polynomial of degree at most `d` meeting the prescribed pairs in at least `T`
parameters is a root `Y = g(X)` of the interpolating `R`. -/
theorem sudan_root {Pp : Finset (K × K)} {T d : ℕ} {R : K[X][X]} (hR : WDeg R d T) (hT : 0 < T)
    (hPp : ∀ p ∈ Pp, bivEval R p.1 p.2 = 0) {g : K[X]} (hg : g.natDegree ≤ d)
    (hagree : T ≤ (univ.filter fun ξ => (ξ, g.eval ξ) ∈ Pp).card) : R.eval g = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (univ.filter fun ξ => (ξ, g.eval ξ) ∈ Pp) (fun ξ hξ => ?_) ?_
  · rw [eval_eval_eq_bivEval]
    exact hPp _ (Finset.mem_filter.mp hξ).2
  · exact (natDegree_eval_lt hR hT hg).trans_le hagree

/-- **List recovery on one line.** If the prescribed pairs are fewer than the monomials of
weighted degree below `T`, then at most `(T-1)/d` polynomials of degree at most `d` meet them in
`T` or more parameters. -/
theorem sudan_list (Pp : Finset (K × K)) {T d : ℕ} (hd : 1 ≤ d) (hT : 0 < T)
    (h : Pp.card < (monos T d).card) (F : Finset K[X])
    (hF : ∀ g ∈ F, g.natDegree ≤ d ∧ T ≤ (univ.filter fun ξ => (ξ, g.eval ξ) ∈ Pp).card) :
    F.card ≤ (T - 1) / d := by
  obtain ⟨R, hR0, hRw, hRPp⟩ := sudan_exists Pp T d h
  have hroots : F.val ⊆ R.roots := by
    intro g hg
    have hg' : g ∈ F := Finset.mem_val.mp hg
    rw [mem_roots hR0, IsRoot.def]
    exact sudan_root hRw hT hRPp (hF g hg').1 (hF g hg').2
  refine (card_le_degree_of_subset_roots hroots).trans ?_
  have hlead : R.coeff R.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hR0
  have hlead2 : (R.coeff R.natDegree).coeff (R.coeff R.natDegree).natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hlead
  have h1 := hRw _ _ hlead2
  rw [Nat.le_div_iff_mul_le (by omega)]
  rw [mul_comm]
  omega

theorem card_monos_eq (T d : ℕ) : (monos T d).card =
    ∑ i ∈ range T, ((range T).filter fun j => i + d * j < T).card := by
  rw [monos, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

theorem two_mul_sum_range_sub (T : ℕ) : 2 * ∑ i ∈ range T, (T - i) = T * (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ i ∈ range T, (T + 1 - i) = ∑ i ∈ range T, (T - i) + T := by
      rw [show ∑ i ∈ range T, (T + 1 - i) = ∑ i ∈ range T, ((T - i) + 1) from
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega]
      rw [Finset.sum_add_distrib]; simp
    rw [h, show T + 1 - T = 1 by omega]
    nlinarith [ih]

/-- **The monomial count** `#monomials ≥ T²/(2d)`. -/
theorem sq_le_card_monos {T d : ℕ} (hd : 1 ≤ d) : T ^ 2 ≤ 2 * d * (monos T d).card := by
  rw [card_monos_eq, Finset.mul_sum]
  have hi : ∀ i ∈ range T, T - i ≤ d * ((range T).filter fun j => i + d * j < T).card := by
    intro i hi
    have hiT := Finset.mem_range.mp hi
    have hsub : range ((T - i + d - 1) / d) ⊆ (range T).filter fun j => i + d * j < T := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      have h1 : (j + 1) * d ≤ T - i + d - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hj
      have h2 : j ≤ d * j := Nat.le_mul_of_pos_left j hd
      have h1' : d * j + d ≤ T - i + d - 1 := by
        have : (j + 1) * d = d * j + d := by ring
        omega
      constructor
      · generalize d * j = x at h1' h2; omega
      · generalize d * j = x at h1' h2; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hdiv := Nat.div_add_mod (T - i + d - 1) d
    have hmod := Nat.mod_lt (T - i + d - 1) (by omega : d > 0)
    have := Nat.mul_le_mul_left d hcard
    omega
  calc T ^ 2 ≤ 2 * ∑ i ∈ range T, (T - i) := by rw [two_mul_sum_range_sub]; nlinarith
    _ ≤ 2 * ∑ i ∈ range T, d * ((range T).filter fun j => i + d * j < T).card :=
        Nat.mul_le_mul_left 2 (Finset.sum_le_sum hi)
    _ = ∑ i ∈ range T, 2 * d * ((range T).filter fun j => i + d * j < T).card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end Sudan

/-! ### Welch–Berlekamp decoding at zero -/

section WB
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A Welch–Berlekamp solution: `R(ξ) = S'(ξ) a(ξ)` at every nonzero parameter, with
`deg R ≤ d + e`, `deg S' ≤ e`, not both zero. -/
def WBSol (d e : ℕ) (a : K → K) (R S : K[X]) : Prop :=
  R.natDegree ≤ d + e ∧ S.natDegree ≤ e ∧ (R ≠ 0 ∨ S ≠ 0) ∧
    ∀ ξ : K, ξ ≠ 0 → R.eval ξ = S.eval ξ * a ξ

open Classical in
/-- Welch–Berlekamp decoding of the received values `a(ξ)`, `ξ ≠ 0`, evaluated at zero; zero on
failure. -/
def wbDec (d e : ℕ) (a : K → K) : K :=
  if h : ∃ RS : K[X] × K[X], WBSol d e a RS.1 RS.2 then (h.choose.1 / h.choose.2).eval 0 else 0

/-- Every Welch–Berlekamp solution gives the correct quotient when at most `e` nonzero parameters
are wrong and `q - 1 - e > d + e`. -/
theorem wb_unique {d e : ℕ} {a : K → K} {p : K[X]}
    (herr : (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ ≠ p.eval ξ).card ≤ e)
    (hp : p.natDegree ≤ d) (hq : d + 2 * e + 1 < Fintype.card K) {R S : K[X]}
    (h : WBSol d e a R S) : S ≠ 0 ∧ R = S * p := by
  obtain ⟨hR, hS, hne, hev⟩ := h
  have hgood : d + e < (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ = p.eval ξ).card := by
    have h1 : (univ : Finset K) ⊆ insert 0 ((univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ ≠ p.eval ξ) ∪
        (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ = p.eval ξ)) := by
      intro ξ _
      by_cases h0 : ξ = 0
      · simp [h0]
      · by_cases ha : a ξ = p.eval ξ <;> simp [h0, ha]
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ] at h2
    have h3 := (Finset.card_insert_le (0 : K) _).trans (Nat.succ_le_succ (Finset.card_union_le
      (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ ≠ p.eval ξ)
      (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ = p.eval ξ)))
    omega
  have hD : R - S * p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ = p.eval ξ) (fun ξ hξ => ?_) ?_
    · obtain ⟨h0, ha⟩ := (Finset.mem_filter.mp hξ).2
      rw [eval_sub, eval_mul, hev ξ h0, ha, sub_self]
    · calc (R - S * p).natDegree ≤ max R.natDegree (S * p).natDegree := natDegree_sub_le _ _
        _ ≤ d + e := max_le hR (natDegree_mul_le.trans (by omega))
        _ < _ := hgood
  have hRS : R = S * p := sub_eq_zero.mp hD
  refine ⟨fun hS0 => ?_, hRS⟩
  rcases hne with hR0 | hS0'
  · exact hR0 (by rw [hRS, hS0, zero_mul])
  · exact hS0' hS0

/-- **Welch–Berlekamp decoding** returns `p(0)` when at most `e` of the nonzero parameters are
wrong and `q - 1 - e > d + e`. -/
theorem wbDec_eq {d e : ℕ} {a : K → K} {p : K[X]}
    (herr : (univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ ≠ p.eval ξ).card ≤ e)
    (hp : p.natDegree ≤ d) (hq : d + 2 * e + 1 < Fintype.card K) : wbDec d e a = p.eval 0 := by
  have hex : ∃ RS : K[X] × K[X], WBSol d e a RS.1 RS.2 := by
    let E := univ.filter fun ξ : K => ξ ≠ 0 ∧ a ξ ≠ p.eval ξ
    let S : K[X] := ∏ ξ ∈ E, (X - C ξ)
    have hSdeg : S.natDegree = E.card := natDegree_finsetProd_X_sub_C_eq_card E id
    have hSm : S.Monic := monic_prod_of_monic _ _ fun ξ _ => monic_X_sub_C ξ
    refine ⟨(S * p, S), ?_, ?_, Or.inr hSm.ne_zero, ?_⟩
    · have hE : E.card ≤ e := herr
      exact natDegree_mul_le.trans (by rw [hSdeg]; omega)
    · exact hSdeg.le.trans herr
    · intro ξ hξ
      simp only [eval_mul]
      by_cases hE : ξ ∈ E
      · have : S.eval ξ = 0 := by
          simp only [S, eval_prod]
          exact Finset.prod_eq_zero hE (by simp)
        rw [this, zero_mul, zero_mul]
      · have : a ξ = p.eval ξ := by
          by_contra hc; exact hE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ, hc⟩)
        rw [this]
  obtain ⟨hS0, hRS⟩ := wb_unique herr hp hq hex.choose_spec
  unfold wbDec
  rw [dite_eq_left_of_eq_true (eq_true hex), hRS, mul_div_cancel_left₀ _ hS0]

end WB

end

end Leak.Reduce
