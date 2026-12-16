module

public import QuantSmallPoly
public import QuantSmallChar
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Evaluation rank, the finite-degree closure and its probability

Sections "From sparse supports to circuits" and "How much can the polynomial change?" of the
note. For `k ≥ 0`, `v_k(x)` is the evaluation row of the reduced monomials (individual
exponents below `q`) of total degree at most `k`; `N_k(n)` is its length,
`V_k(B) = span {v_k(x) : x ∈ B}`, `ρ_k(B) = dim V_k(B) / N_k(n)` and
`cl_k(B) = {x : v_k(x) ∈ V_k(B)}`.

Main results:
* `exists_dot_evalRow`: reduction by `x^q = x` never increases total degree, so every function
  of degree at most `k` is `c ⬝ᵥ v_k(x)` for a coefficient vector `c`;
* `span_evalRow_eq_top`: the reduced monomials are independent as functions;
* `probU_clk_le`: `Pr[U ∈ cl_k(B)] ≤ ρ_k(B)` (first step of the proof of Theorem `robust`);
* the rank estimates of "Estimating the rank": subadditivity, and images of `u` parameters under
  polynomial maps of degree at most `r` cost at most `N_{rk}(u)` dimensions. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type u} [Field F] [Fintype F]

variable (F) in
/-- Exponent vectors of the reduced monomials (individual exponents below `q`) of total degree at
most `k` in `n` variables. -/
abbrev RedMon (n k : ℕ) : Type _ := {α : Fin n → Fin (Fintype.card F) // ∑ i, (α i : ℕ) ≤ k}

variable (F) in
/-- `N_k(n)`, the number of reduced monomials of total degree at most `k`. -/
def Nk (n k : ℕ) : ℕ := Fintype.card (RedMon F n k)

/-- The evaluation row `v_k(x)` of the reduced monomials of degree at most `k`. -/
def evalRow {n : ℕ} (k : ℕ) (x : Fin n → F) : RedMon F n k → F :=
  fun α => ∏ i, x i ^ (α.1 i : ℕ)

/-- `V_k(B) = span {v_k(x) : x ∈ B}`. -/
def Vk {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : Submodule F (RedMon F n k → F) :=
  Submodule.span F (evalRow k '' B)

/-- `ρ_k(B) = dim V_k(B) / N_k(n)`. -/
def rhok {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : ℝ :=
  (Module.finrank F (Vk k B) : ℝ) / (Nk F n k : ℝ)

/-- The finite-degree closure `cl_k(B) = {x : v_k(x) ∈ V_k(B)}`. -/
def clk {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : Set (Fin n → F) :=
  {x | evalRow k x ∈ Vk k B}

theorem subset_clk {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : B ⊆ clk k B :=
  fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩

theorem Nk_pos (n k : ℕ) : 0 < Nk F n k := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  let α0 : RedMon F n k := ⟨fun _ => (⟨0, hq⟩ : Fin (Fintype.card F)), by simp⟩
  exact Fintype.card_pos_iff.mpr ⟨α0⟩

/-! ### Reduction by `x^q = x` -/

/-- Reduced exponent: `x^e = x^(redExp q e)` on a field with `q` elements. -/
def redExp (q e : ℕ) : ℕ := if e = 0 then 0 else (e - 1) % (q - 1) + 1

theorem redExp_lt {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : redExp q e < q := by
  unfold redExp
  split_ifs
  · omega
  · have := Nat.mod_lt (e - 1) (show 0 < q - 1 by omega)
    omega

theorem redExp_le (q e : ℕ) : redExp q e ≤ e := by
  unfold redExp
  split_ifs with h
  · omega
  · have := Nat.mod_le (e - 1) (q - 1)
    omega

theorem pow_redExp (x : F) (e : ℕ) : x ^ redExp (Fintype.card F) e = x ^ e := by
  unfold redExp
  split_ifs with he
  · rw [he]
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by omega), zero_pow he]
  · have h1 := FiniteField.pow_card_sub_one_eq_one x hx
    have hdec : e = (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) +
        (e - 1) % (Fintype.card F - 1) + 1 := by
      have := Nat.div_add_mod (e - 1) (Fintype.card F - 1)
      omega
    calc x ^ ((e - 1) % (Fintype.card F - 1) + 1)
        = (x ^ (Fintype.card F - 1)) ^ ((e - 1) / (Fintype.card F - 1)) *
            x ^ ((e - 1) % (Fintype.card F - 1)) * x := by rw [h1, one_pow, one_mul, pow_succ]
      _ = x ^ e := by rw [← pow_mul, ← pow_add, ← pow_succ, ← hdec]

/-- The function of a coefficient vector: `x ↦ c ⬝ᵥ v_k(x)`. -/
theorem isPolyFn_dot_evalRow {n k : ℕ} (c : RedMon F n k → F) :
    IsPolyFn k (fun x : Fin n → F => c ⬝ᵥ evalRow k x) := by
  simp only [dotProduct, evalRow]
  refine IsPolyFn.sum _ fun α _ => ?_
  exact ((IsPolyFn.monomialFn (F := F) fun i => (α.1 i : ℕ)).const_mul (c α)).mono α.2

/-- Reduction by `x^q = x` never increases total degree: every function of degree at most `k`
is `x ↦ c ⬝ᵥ v_k(x)` for some coefficient vector `c`. -/
theorem exists_dot_evalRow {n k : ℕ} {f : (Fin n → F) → F} (hf : IsPolyFn k f) :
    ∃ c : RedMon F n k → F, ∀ x, f x = c ⬝ᵥ evalRow k x := by
  obtain ⟨s, c, hs, hf⟩ := hf.exists_expansion
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let red : (Fin n →₀ ℕ) → RedMon F n k := fun m =>
    if hm : m ∈ s then
      ⟨fun i => ⟨redExp (Fintype.card F) (m i), redExp_lt hq _⟩,
        (Finset.sum_le_sum fun i _ => redExp_le _ _).trans (hs m hm)⟩
    else ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  have hred : ∀ m ∈ s, ∀ x : Fin n → F, ∏ i, x i ^ m i = evalRow k x (red m) := by
    intro m hm x
    simp only [red, hm, ↓reduceDIte, evalRow, pow_redExp]
  refine ⟨fun α => ∑ m ∈ s with red m = α, c m, fun x => ?_⟩
  rw [hf x, dotProduct]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise s red (fun m => c m * ∏ i, x i ^ m i)]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_filter] at hm
  rw [hred m hm.1, hm.2]

/-- The exponent vector of a reduced monomial as a `Finsupp`. -/
def RedMon.toFinsupp {n k : ℕ} (α : RedMon F n k) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α.1 i : ℕ)

omit [Field F] in
theorem RedMon.toFinsupp_injective {n k : ℕ} :
    Function.Injective (RedMon.toFinsupp (F := F) (n := n) (k := k)) := by
  intro α β h
  apply Subtype.ext
  funext i
  have := DFunLike.congr_fun h i
  simp only [RedMon.toFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply] at this
  exact Fin.ext this

/-- A reduced polynomial vanishing everywhere has zero coefficients (repeated univariate
interpolation, via the combinatorial Nullstellensatz). -/
theorem eq_zero_of_dot_evalRow {n k : ℕ} {c : RedMon F n k → F}
    (h : ∀ x : Fin n → F, c ⬝ᵥ evalRow k x = 0) : c = 0 := by
  let P : MvPolynomial (Fin n) F := ∑ α, MvPolynomial.monomial α.toFinsupp (c α)
  have heval : ∀ x, MvPolynomial.eval x P = c ⬝ᵥ evalRow k x := by
    intro x
    simp only [P, map_sum, MvPolynomial.eval_monomial, dotProduct, evalRow]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [RedMon.toFinsupp]
  have hdeg : ∀ i, MvPolynomial.degreeOf i P < (Finset.univ : Finset F).card := by
    intro i
    rw [Finset.card_univ, MvPolynomial.degreeOf_lt_iff Fintype.card_pos]
    intro m hm
    obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have := MvPolynomial.support_monomial_subset hα
    rw [Finset.mem_singleton] at this
    subst this
    simp [RedMon.toFinsupp]
  have hP : P = 0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ)
    hdeg fun x _ => by rw [heval]; exact h x
  funext α
  have hc := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff α.toFinsupp) hP
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
  rw [Finset.sum_eq_single α] at hc
  · simpa using hc
  · intro β _ hβ
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (RedMon.toFinsupp_injective h) hβ
  · simp

omit [Fintype F] in
theorem linearMap_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → F) →ₗ[F] F) (w : ι → F) :
    f w = (fun i => f (Pi.single i 1)) ⬝ᵥ w := by
  conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : F) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, dotProduct, mul_comm]

/-- The evaluation rows span the whole coefficient space. -/
theorem span_evalRow_eq_top {n k : ℕ} :
    Submodule.span F (Set.range (evalRow (F := F) (n := n) k)) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have hc : (fun α => f (Pi.single α 1)) = 0 := by
    refine eq_zero_of_dot_evalRow fun x => ?_
    rw [show (fun α => f (Pi.single α 1)) ⬝ᵥ evalRow k x = f (evalRow k x) from
      (linearMap_eq_dot f _).symm]
    exact hf (Submodule.subset_span ⟨x, rfl⟩)
  refine LinearMap.ext fun w => ?_
  rw [linearMap_eq_dot f w, hc, LinearMap.zero_apply, zero_dotProduct]

/-- Translation preserves independence of evaluation rows. -/
theorem linearIndependent_evalRow_add {n k : ℕ} {ι : Type*} [Fintype ι] {p : ι → Fin n → F}
    (hp : LinearIndependent F fun i => evalRow k (p i)) (y : Fin n → F) :
    LinearIndependent F fun i => evalRow k (p i + y) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro g hg
  refine hp g ?_
  funext α
  -- the shifted monomial `z ↦ v_k(z - y)_α` is a reduced polynomial of degree at most `k`
  have hR : IsPolyFn k (fun z : Fin n → F => evalRow k (z - y) α) := by
    have h1 := isPolyFn_dot_evalRow (F := F) (n := n) (k := k) (Pi.single α 1)
    have h2 := h1.comp (φ := fun z : Fin n → F => z - y) (r := 1) fun i => by
      simpa [sub_eq_add_neg] using (IsPolyFn.coord (F := F) i).add (IsPolyFn.const (-y i))
    simpa [dotProduct_single_one] using h2
  obtain ⟨c, hc⟩ := exists_dot_evalRow hR
  have key : ∀ i, evalRow k (p i) α = c ⬝ᵥ evalRow k (p i + y) := fun i => by
    rw [← hc]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simp_rw [key]
  have := congrArg (fun w => c ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, mul_comm] using this

/-- Points with independent rows meet the closure in at most `dim V_k(B)` points. -/
theorem card_mem_clk_le {n k : ℕ} {ι : Type*} [Fintype ι] {p : ι → Fin n → F}
    (hp : LinearIndependent F fun i => evalRow k (p i)) (B : Set (Fin n → F)) :
    (Finset.univ.filter fun i => p i ∈ clk k B).card ≤ Module.finrank F (Vk k B) := by
  let ι' := {i : ι // p i ∈ clk k B}
  have h1 : LinearIndependent F fun i : ι' => evalRow k (p i.1) :=
    hp.comp _ Subtype.val_injective
  have h2 : LinearIndependent F fun i : ι' => (⟨evalRow k (p i.1), i.2⟩ : Vk k B) :=
    LinearIndependent.of_comp (Vk k B).subtype h1
  have := h2.fintype_card_le_finrank
  rwa [Fintype.card_subtype] at this

/-- Some `N_k(n)` points have independent evaluation rows. -/
theorem exists_independent_rows (n k : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → Fin n → F),
      Fintype.card ι = Nk F n k ∧ LinearIndependent F fun i => evalRow k (p i) := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent F (Set.range (evalRow (F := F) (n := n) k))
  have hfin : Fintype b := Fintype.ofFinite _
  let p : b → Fin n → F := fun w => Classical.choose (hb w.2)
  have hp : ∀ w, evalRow k (p w) = w.1 := fun w => Classical.choose_spec (hb w.2)
  have hcard : Fintype.card b = Nk F n k := by
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, span_evalRow_eq_top, finrank_top,
      Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  refine ⟨b, hfin, p, hcard, ?_⟩
  simp_rw [hp]
  exact hli

/-- First step of the proof of Theorem `robust`: `Pr[U ∈ cl_k(B)] ≤ ρ_k(B)`. -/
theorem probU_clk_le {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : probU (clk k B) ≤ rhok k B := by
  obtain ⟨ι, _, p, hcard, hp⟩ := exists_independent_rows (F := F) n k
  set Z := clk k B
  set w := Module.finrank F (Vk k B)
  have hcount : ∀ y : Fin n → F, (Finset.univ.filter fun i => p i + y ∈ Z).card ≤ w :=
    fun y => card_mem_clk_le (linearIndependent_evalRow_add hp y) B
  have hsum : ∑ y : Fin n → F, (Finset.univ.filter fun i => p i + y ∈ Z).card =
      Fintype.card ι * (Finset.univ.filter fun x => x ∈ Z).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_equiv (Equiv.addLeft (p i)) _ _ fun y => rfl
  have hle : Fintype.card ι * (Finset.univ.filter fun x => x ∈ Z).card ≤
      Fintype.card (Fin n → F) * w := by
    rw [← hsum, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y _ => hcount y
  rw [probU, prob_eq_card, rhok, ← hcard]
  have hN : (0 : ℝ) < Fintype.card ι := by
    rw [hcard]; exact_mod_cast Nk_pos n k
  have hQ : (0 : ℝ) < Fintype.card (Fin n → F) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hQ hN]
  have : ((Fintype.card ι * (Finset.univ.filter fun x => x ∈ Z).card : ℕ) : ℝ) ≤
      ((Fintype.card (Fin n → F) * w : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at this
  simp only [id]
  linarith

/-! ### Estimating the rank -/

theorem Vk_mono {n k : ℕ} {B B' : Set (Fin n → F)} (h : B ⊆ B') : Vk k B ≤ Vk k B' :=
  Submodule.span_mono (Set.image_mono h)

theorem finrank_Vk_mono {n k : ℕ} {B B' : Set (Fin n → F)} (h : B ⊆ B') :
    Module.finrank F (Vk k B) ≤ Module.finrank F (Vk k B') :=
  Submodule.finrank_mono (Vk_mono h)

theorem finrank_Vk_union_le {n k : ℕ} (B B' : Set (Fin n → F)) :
    Module.finrank F (Vk k (B ∪ B')) ≤ Module.finrank F (Vk k B) + Module.finrank F (Vk k B') := by
  have : Vk k (B ∪ B') = Vk k B ⊔ Vk k B' := by
    rw [Vk, Set.image_union, Submodule.span_union]
    rfl
  rw [this]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Subadditivity of the evaluation rank over finite unions. -/
theorem finrank_Vk_biUnion_le {n k : ℕ} {ι : Type*} (s : Finset ι) (B : ι → Set (Fin n → F)) :
    Module.finrank F (Vk k (⋃ i ∈ s, B i)) ≤ ∑ i ∈ s, Module.finrank F (Vk k (B i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⋃ i ∈ (∅ : Finset ι), B i) = ∅ := by ext; simp
    rw [h0, Finset.sum_empty, Vk, Set.image_empty, Submodule.span_empty, finrank_bot]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (finrank_Vk_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- An image of `u` parameters under a polynomial map of degree at most `r` costs at most
`N_{rk}(u)` dimensions. -/
theorem finrank_Vk_range_le {n u k r : ℕ} {φ : (Fin u → F) → Fin n → F}
    (hφ : ∀ i, IsPolyFn r fun s => φ s i) :
    Module.finrank F (Vk k (Set.range φ)) ≤ Nk F u (r * k) := by
  have hmon : ∀ α : RedMon F n k, IsPolyFn (r * k) fun s => evalRow k (φ s) α := by
    intro α
    have := IsPolyFn.prod (F := F) (Finset.univ : Finset (Fin n))
      (g := fun i s => φ s i ^ (α.1 i : ℕ)) (d := fun i => (α.1 i : ℕ) * r)
      (fun i _ => (hφ i).pow _)
    refine this.mono ?_
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ α.2
  choose c hc using fun α => exists_dot_evalRow (hmon α)
  let T : (RedMon F u (r * k) → F) →ₗ[F] (RedMon F n k → F) := Matrix.mulVecLin (fun α => c α)
  have hT : ∀ s, evalRow k (φ s) = T (evalRow (r * k) s) := by
    intro s
    funext α
    rw [hc α s]
    rfl
  have hle : Vk k (Set.range φ) ≤ LinearMap.range T := by
    rw [Vk, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨_, (hT s).symm⟩
  calc Module.finrank F (Vk k (Set.range φ)) ≤ Module.finrank F (LinearMap.range T) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank F (RedMon F u (r * k) → F) := LinearMap.finrank_range_le T
    _ = Nk F u (r * k) := Module.finrank_fintype_fun_eq_card F

end Quant.Small
