module

public import LeakLocal
public import Mathlib.LinearAlgebra.Lagrange

/-! An application to Shamir sharing (§vector). The secret index `x ∈ F_{2^n}` is the constant
term of a random polynomial `x + Σ_{i<t} c_i z^{i+1}`, the shares are its values at `b`
distinct nonzero points, and one Boolean function is applied to each share. The seed is the
coefficient vector `c ∈ F_{2^n}^t`. Vandermonde gives the rank promise for `t`, `t + 1` full
shares recover `x` by interpolation, and (eq:fiber) bounds the distance between the output laws
of any two messages `a = A((x')^7)`. The message is encoded by a uniform `x` with
`A((x')^7) = a`, so its output law is `L(Z | D = a)`. Proved here for balanced share
functions (the case of Theorem 1 that is formalized). -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure Polynomial
open scoped BigOperators Classical

theorem tv_comm {α : Type} [Fintype α] (P Q : α → ℝ) : tv P Q = tv Q P := by
  unfold tv; congr 1; exact sum_congr rfl fun a _ => abs_sub_comm _ _

theorem tv_triangle {α : Type} [Fintype α] (P Q R : α → ℝ) : tv P R ≤ tv P Q + tv Q R := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (by norm_num)
  exact abs_sub_le _ _ _

section Shamir
variable {K : Type} [Field K] [Fintype K] [Algebra F K] {b : ℕ}

/-- The random part of a share: `R(z) = Σ_{i<t} c_i z^{i+1}`, binary linear in the seed `c`. -/
def shareShift (t : ℕ) (z : K) : (Fin t → K) →ₗ[F] K where
  toFun c := ∑ i, c i * z ^ (i.1 + 1)
  map_add' c c' := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_mul_assoc, RingHom.id_apply, smul_sum]

/-- Shamir sharing at the points `α k` with share functions `T k`: the read `k` is
`T_k(x + R(α_k))`. -/
def shamir (t : ℕ) (α : Fin b → K) (T : Fin b → K → F) : System (Fin b) K (Fin t → K) :=
  ⟨T, fun k => shareShift t (α k)⟩

omit [Fintype K] in
/-- Vandermonde: at distinct nonzero points, every `t` shares of the random part are
jointly onto. -/
theorem shamir_rank (t : ℕ) (α : Fin b → K) (hα : Function.Injective α)
    (hα0 : ∀ k, α k ≠ 0) (T : Fin b → K → F) : RankPromise (shamir t α T).shift t := by
  intro s hs v
  have hinj : Set.InjOn α s := hα.injOn
  set r : Fin b → K := fun k => if h : k ∈ s then v ⟨k, h⟩ / α k else 0 with hr
  set p := Lagrange.interpolate s α r with hp
  by_cases hs0 : s = ∅
  · subst hs0
    exact ⟨0, funext fun k => absurd k.2 (Finset.notMem_empty k.1)⟩
  have hsne : 0 < s.card := card_pos.2 (nonempty_iff_ne_empty.2 hs0)
  have hdeg : p.natDegree < t := by
    have hlt := Lagrange.degree_interpolate_lt r hinj
    rw [← hp] at hlt
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]; omega
    · have := (natDegree_lt_iff_degree_lt hp0).2 hlt
      omega
  refine ⟨fun i => p.coeff i.1, funext fun k => ?_⟩
  show ∑ i : Fin t, p.coeff i.1 * α k ^ (i.1 + 1) = v k
  have heval := eval_eq_sum_range' hdeg (α k)
  have hnode : p.eval (α k) = v k / α k := by
    rw [hp, Lagrange.eval_interpolate_at_node r hinj k.2, hr]
    simp only [k.2, dite_true]
  calc ∑ i : Fin t, p.coeff i.1 * α k ^ (i.1 + 1)
      = α k * ∑ i ∈ range t, p.coeff i * α k ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * α k ^ (i + 1)), mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ = α k * (v k / α k) := by rw [← heval, hnode]
    _ = v k := mul_div_cancel₀ _ (hα0 k)

omit [Fintype K] in
/-- `t + 1` full shares recover the secret by interpolation. -/
theorem shamir_recover (t : ℕ) (α : Fin b → K) (hα : Function.Injective α)
    (s : Finset (Fin b)) (hs : t + 1 ≤ s.card) :
    ∃ dec : (s → K) → K, ∀ (x : K) (c : Fin t → K),
      dec (fun k => x + shareShift t (α k.1) c) = x := by
  refine ⟨fun y => (Lagrange.interpolate s α
    (fun k => if h : k ∈ s then y ⟨k, h⟩ else 0)).eval 0, fun x c => ?_⟩
  set P : K[X] := C x + ∑ i : Fin t, C (c i) * X ^ (i.1 + 1) with hP
  have hdeg : P.degree < s.card := by
    have hC : (C x).degree ≤ (t : WithBot ℕ) :=
      degree_C_le.trans (by exact_mod_cast Nat.zero_le t)
    have hS : (∑ i : Fin t, C (c i) * X ^ (i.1 + 1)).degree ≤ (t : WithBot ℕ) :=
      (degree_sum_le _ _).trans (Finset.sup_le fun i _ => (degree_C_mul_X_pow_le _ _).trans
        (by exact_mod_cast (show i.1 + 1 ≤ t from i.2)))
    have h1 : P.degree ≤ t := (degree_add_le _ _).trans (max_le hC hS)
    exact h1.trans_lt (by exact_mod_cast (show t < s.card by omega))
  have heval : ∀ k ∈ s, P.eval (α k) =
      (fun k => if h : k ∈ s then x + shareShift t (α k) c else 0) k := fun k hk => by
    simp only [hk, dite_true, hP, Polynomial.eval_add, eval_C, eval_finsetSum, eval_mul,
      eval_pow, eval_X]
    rfl
  have hint := Lagrange.eq_interpolate_of_eval_eq _ hα.injOn hdeg heval
  have h0 : P.eval 0 = x := by
    simp [hP, eval_finsetSum]
  show eval 0 (Lagrange.interpolate s α
    (fun k => if h : k ∈ s then x + shareShift t (α k) c else 0)) = x
  rw [← hint, h0]

variable {τ c : ℝ} {d : ℕ}

/-- **Shamir sharing with leaked share bits.** In the width range of Theorem 1
(`b ≤ 2t + c√t` shares, degree `t = ⌊N^τ⌋`), for every choice of one balanced Boolean
function per share, the output laws of any two messages `a, a'` are within
`TV ≤ K 2^j err` (if `3 ∤ n'`); the message is `a = A((x')^7)` and is uniform. -/
theorem shamir_security (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K₀ : ℝ, ∀ (K E : Type) [Field K] [Fintype K] [Algebra F K] [Field E] [Fintype E]
      [Algebra F E] (π : K →ₗ[F] E) (j b : ℕ) (A : E →ₗ[F] (Fin j → F)) (α : Fin b → K)
      (T : Fin b → K → F),
      Function.Surjective π → Fintype.card K ≤ 2 * Fintype.card E → Function.Surjective A →
      ¬ 3 ∣ Module.finrank F E → Function.Injective α → (∀ k, α k ≠ 0) →
      (∀ k, Balanced (T k)) →
      (b : ℝ) ≤ 2 * width τ (Fintype.card K) + c * Real.sqrt (width τ (Fintype.card K)) →
      (∀ a, prob (fun x (_ : Fin (width τ (Fintype.card K)) → K) => A (π x ^ 7) = a) =
        1 / 2 ^ j) ∧
      ∀ a a', tv ((shamir (width τ (Fintype.card K)) α T).condLaw (fun x => A (π x ^ 7)) a)
          ((shamir (width τ (Fintype.card K)) α T).condLaw (fun x => A (π x ^ 7)) a') ≤
        K₀ * 2 ^ j * err τ d (Fintype.card K) := by
  obtain ⟨K₁, h₁⟩ := fiber_bound htop hbot hfacts hτ
  refine ⟨2 * K₁, ?_⟩
  intro K E _ _ _ _ _ _ π j b A α T hπ hcard hA h3 hα hα0 hbal hb
  set t := width τ (Fintype.card K)
  obtain ⟨hu, htv⟩ := h₁ (Fin b) K (Fin t → K) E (shamir t α T) π j A hπ hcard hA h3 hbal
    (shamir_rank t α hα hα0 T) (by rwa [Fintype.card_fin])
  refine ⟨hu, fun a a' => ?_⟩
  refine (tv_triangle _ ((shamir t α T).law) _).trans ?_
  rw [tv_comm ((shamir t α T).law)]
  have ha : ∀ a, tv ((shamir t α T).condLaw (fun x => A (π x ^ 7)) a) (shamir t α T).law ≤
      K₁ * 2 ^ j * err τ d (Fintype.card K) := fun a => by
    convert htv a using 2
  have := add_le_add (ha a) (ha a')
  linarith

end Shamir

end Leak.Vector
