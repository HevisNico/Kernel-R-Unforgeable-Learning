module

public import QuantSmallBounded
public import QuantSmallChanges
public import QuantSmallCircuit
public import QuantSmallNorm

/-! # Theorem `sampler` and its corollaries (assembly)

Section "A single list for rare zeros" of the note (PR 109, `quantified.tex`). Theorem
`sampler` splits at the threshold `q < 2D/η` of the large-field part: for large fields it is the
large-field theorem (proved on a separate branch as `Quant.Large.sampler_large`, imported here
only through the named interface `LargeFieldSampler`, which mirrors its statement); for bounded
fields it is `Quant.Small.bounded_sampler`. From it follow Corollary `hit` (also in seed form),
Theorem `robust` for the same list with allowance `a + k`, Corollary `general` and the binary
case for `⊕∘AND∘⊕` circuits. Lists are finite statements (a list exists for every `n` and `F`);
running times are not formalized. -/
@[expose] public section
noncomputable section
namespace Quant
open Finset
open scoped BigOperators Classical

universe u

/-- **Interface: the large-field case of Theorem `sampler`** (Sections "moments" to "large" of
the note; proved without hypotheses as `Quant.Large.sampler_large` in `QuantLarge.lean` on the
large-field branch, with `T = threshold C a ε = 2D/η` and the list `largeList C a ε n F`).
For `C ≥ 1`, `a ≥ 0` and `0 < ε < 1` there are a threshold `T` and an exponent `K` such that, for
every `n` and every finite field with `q ≥ T`, some list of length in `[1, (n+1)^K]` satisfies,
simultaneously for all `d` and all `g` of degree at most `(q-1) d + a` with
`#supp g / q^n ≤ C q^{-d}`, `|countP (g ≠ 0) / length - #supp g / q^n| ≤ ε`. -/
def LargeFieldSampler : Prop :=
  ∀ (C : ℝ) (a : ℕ) (ε : ℝ), 1 ≤ C → 0 < ε → ε < 1 →
    ∃ (T : ℝ) (K : ℕ), ∀ (n : ℕ) (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      T ≤ (Fintype.card F : ℝ) →
      ∃ L : List (Fin n → F), 0 < L.length ∧ L.length ≤ (n + 1) ^ K ∧
        ∀ (d : ℕ) (g : (Fin n → F) → F),
          (∃ P : MvPolynomial (Fin n) F,
              P.totalDegree ≤ (Fintype.card F - 1) * d + a ∧ ∀ x, MvPolynomial.eval x P = g x) →
          ((Finset.univ.filter fun x => g x ≠ 0).card : ℝ) / (Fintype.card F : ℝ) ^ n ≤
              C / (Fintype.card F : ℝ) ^ d →
          |(L.countP (fun x => g x ≠ 0) : ℝ) / L.length -
            ((Finset.univ.filter fun x => g x ≠ 0).card : ℝ) / (Fintype.card F : ℝ) ^ n| ≤ ε

namespace Small

/-- The count of a list as a sum over its indices. -/
theorem countP_eq_sum {α : Type*} (L : List α) (p : α → Bool) :
    (L.countP p : ℝ) = ∑ i : Fin L.length, if p (L.get i) then (1 : ℝ) else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    show _ = ∑ i : Fin (L.length + 1), if p ((a :: L).get i) then (1 : ℝ) else 0
    rw [List.countP_cons, Fin.sum_univ_succ, Nat.cast_add, ih, add_comm]
    congr 1
    by_cases h : p a <;> simp [h]

/-- A list as a uniform distribution over its indices: `Pr = countP / length`. -/
theorem prob_get_eq {α : Type*} (L : List α) (E : Set α) :
    prob (fun i : Fin L.length => L.get i) E =
      (L.countP (fun x => decide (x ∈ E)) : ℝ) / L.length := by
  rw [prob, Fintype.expect_eq_sum_div_card, Fintype.card_fin, countP_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_eq_ind]
  unfold ind
  simp only [decide_eq_true_eq]

theorem probU_eq_card {n : ℕ} {F : Type*} [Field F] [Fintype F] (E : Set (Fin n → F)) :
    probU E = ((Finset.univ.filter fun x => x ∈ E).card : ℝ) / (Fintype.card F : ℝ) ^ n := by
  rw [probU, prob_eq_card, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

end Small

open Quant.Small

/-- **Theorem `sampler` (sampling sparse supports).** Fix `C ≥ 1`, `a ≥ 0` and `0 < ε < 1`.
For every finite field `F` and `n ≥ 1` there is a list of length at most `(n+1)^K`
(`K = O_{C,a,ε}(1)`) such that simultaneously for all `d ≥ 0` and all `g` of degree at most
`(q-1) d + a` with `Pr[g(U) ≠ 0] ≤ C q^{-d}`, `|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ε`.
Assumes the large-field case through the interface `LargeFieldSampler`. -/
theorem sampler (hL : LargeFieldSampler.{u}) {C : ℝ} (hC : 1 ≤ C) (a : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧ SamplerProp C a ε S := by
  obtain ⟨T, K₁, hT⟩ := hL C a ε hC hε0 hε1
  obtain ⟨K₂, hB⟩ := bounded_sampler.{u} hC a hε0 hε1 ⌈T⌉₊
  refine ⟨max K₁ K₂, fun F _ _ n hn => ?_⟩
  have hn1 : 1 ≤ n + 1 := by omega
  by_cases hq : T ≤ (Fintype.card F : ℝ)
  · -- large fields
    obtain ⟨L, hL0, hLle, hLS⟩ := hT n F hq
    refine ⟨L.length, fun i => L.get i, hL0,
      hLle.trans (Nat.pow_le_pow_right hn1 (le_max_left _ _)), fun d g hg hprob => ?_⟩
    have hU := probU_eq_card {x : Fin n → F | g x ≠ 0}
    simp only [Set.mem_ofPred_eq] at hU
    rw [prob_get_eq, hU]
    rw [hU] at hprob
    have := hLS d g hg hprob
    convert this using 4
    congr 1
    exact List.countP_congr fun x _ => by simp
  · -- bounded fields
    push Not at hq
    have hq' : Fintype.card F ≤ ⌈T⌉₊ := by
      have : (Fintype.card F : ℝ) ≤ ⌈T⌉₊ := hq.le.trans (Nat.le_ceil T)
      exact_mod_cast this
    obtain ⟨N, S, hN, hNle, hS⟩ := hB F hq' n hn
    exact ⟨N, S, hN, hNle.trans (Nat.pow_le_pow_right hn1 (le_max_right _ _)), hS⟩

/-- **Corollary `hit` (hitting polynomials with rare zeros).** Fix `C ≥ 1`. For every finite
field and `n ≥ 1` there is a list of length at most `(n+1)^K` (`K = O_C(1)`) containing a point
where `f ≠ 0`, for every nonzero `f` of degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}`, for all
`d`. -/
theorem hit (hL : LargeFieldSampler.{u}) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (H : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧ HitsRare C H := by
  obtain ⟨KS, hS⟩ := sampler hL hC 0 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  exact hit_of_lists hS

/-- **Corollary `hit`, seed form**: an explicit hitting generator `{0,1}^ℓ → F^n` with seed length
`ℓ ≤ K ⌈log₂(n+1)⌉ = O_C(log(n+1))`. -/
theorem hit_seed (hL : LargeFieldSampler.{u}) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (ℓ : ℕ) (G : (Fin ℓ → Bool) → Fin n → F), ℓ ≤ K * Nat.clog 2 (n + 1) ∧
        HitsRare C G := by
  obtain ⟨K, hK⟩ := hit hL hC
  exact ⟨K, hit_seed_of_lists hK⟩

/-- **Theorem `robust` for the list of Theorem `sampler`** constructed with allowance `a + k`:
if `g` has support fraction at most `C q^{-d}` and agrees off `B` with a polynomial of degree at
most `(q-1) d + a`, then `|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ρ_k(B) + 4 ε`. The list depends only
on `C, a, k, ε, n, F`, not on `B`, `g` or `d`. -/
theorem robust_list (hL : LargeFieldSampler.{u}) {C : ℝ} (hC : 1 ≤ C) (a k : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (d : ℕ) (g P : (Fin n → F) → F) (B : Set (Fin n → F)),
          probU {x | g x ≠ 0} ≤ C / (Fintype.card F : ℝ) ^ d →
          IsPolyFn ((Fintype.card F - 1) * d + a) P → (∀ x, x ∉ B → g x = P x) →
          |prob S {x | g x ≠ 0} - probU {x | g x ≠ 0}| ≤ rhok k B + 4 * ε := by
  obtain ⟨K, hK⟩ := sampler hL hC (a + k) hε0 hε1
  refine ⟨K, fun F _ _ n hn => ?_⟩
  obtain ⟨N, S, hN, hNle, hS⟩ := hK F n hn
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨N, S, hN, hNle, fun d g P B hg hP hgP => robust hC hS hg hP hgP⟩

/-- **Corollary `general` (recovering a common value).** Fix `c`, `0 < α < 1` and `a ≥ 0`, and
put `h = ⌊n^α⌋ + 1`, `d = n - h`. For all `n ≥ n₀` and every finite field there is a list of
length at most `(n+1)^K` such that: whenever `f` is the sum of a polynomial of degree at most
`(q-1) d + a` and at most `n^c` weighted flat indicators, and `f` differs from a value `b` on at
most `q^{n^α}` inputs, more than half of the list gives `f = b`. -/
theorem general (hL : LargeFieldSampler.{u}) (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (a : ℕ) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F : Type u) [Field F] [Fintype F],
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (f P : (Fin n → F) → F) (b : F) (m : ℕ) (w : Fin m → F)
          (A : Fin m → AffineSubspace F (Fin n → F)),
          IsPolyFn ((Fintype.card F - 1) * (n - (⌊(n : ℝ) ^ α⌋₊ + 1)) + a) P →
          (m : ℝ) ≤ (n : ℝ) ^ c →
          (∀ x, f x = P x + ∑ i, w i * flatInd (A i) x) →
          ((Finset.univ.filter fun x => f x ≠ b).card : ℝ) ≤
            (Fintype.card F : ℝ) ^ ((n : ℝ) ^ α) →
          1 / 2 < prob S {x | f x = b} := by
  obtain ⟨k, n₀, hgen⟩ := general_of_sampler.{u} c hα0 hα1 a
  obtain ⟨K, hK⟩ := sampler hL (le_refl (1 : ℝ)) (a + k) (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num)
  refine ⟨K, max n₀ 1, fun n hn F _ _ => ?_⟩
  obtain ⟨N, S, hN, hNle, hS⟩ := hK F n (le_of_max_le_right hn)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨N, S, hN, hNle, hgen n (le_of_max_le_left hn) F S hS⟩

/-- **The binary case.** Fix `c` and `0 < α < 1`. For all `n ≥ n₀` there is a list of at most
`(n+1)^K` points of `F_2^n` such that every `⊕∘AND∘⊕` circuit with at most `n^c` middle AND
gates that differs from a bit `b` on at most `2^{n^α}` inputs takes the value `b` on more than
half of the list (the list does not inspect the circuit). -/
theorem binary (hL : LargeFieldSampler.{0}) (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → ZMod 2), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
          (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) (b : ZMod 2),
          (m : ℝ) ≤ (n : ℝ) ^ c →
          ((Finset.univ.filter fun x => xorAndXor b₀ ν L x ≠ b).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) ^ α) →
          1 / 2 < prob S {x | xorAndXor b₀ ν L x = b} := by
  obtain ⟨k, n₀, hbin⟩ := binary_of_sampler c hα0 hα1
  obtain ⟨K, hK⟩ := sampler hL (le_refl (1 : ℝ)) k (by norm_num : (0 : ℝ) < 1 / 64)
    (by norm_num)
  refine ⟨K, max n₀ 1, fun n hn => ?_⟩
  obtain ⟨N, S, hN, hNle, hS⟩ := hK (ZMod 2) n (le_of_max_le_right hn)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨N, S, hN, hNle, hbin n (le_of_max_le_left hn) S hS⟩

/-- In the highly accepting case the same queries find a satisfying input. -/
theorem binary_finds_input (hL : LargeFieldSampler.{0}) (c : ℝ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → ZMod 2), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
          (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)),
          (m : ℝ) ≤ (n : ℝ) ^ c →
          ((Finset.univ.filter fun x => xorAndXor b₀ ν L x ≠ 1).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) ^ α) →
          ∃ i, xorAndXor b₀ ν L (S i) = 1 := by
  obtain ⟨K, n₀, h⟩ := binary hL c hα0 hα1
  refine ⟨K, n₀, fun n hn => ?_⟩
  obtain ⟨N, S, hN, hNle, hS⟩ := h n hn
  refine ⟨N, S, hN, hNle, fun m b₀ ν L hm hcount => ?_⟩
  have hhalf := hS m b₀ ν L 1 hm hcount
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hlt : prob S {x | xorAndXor b₀ ν L x = 1}ᶜ < 1 := by
    rw [prob_compl]
    linarith
  obtain ⟨i, hi⟩ := exists_notMem_of_prob_lt_one hlt
  exact ⟨i, by simpa using hi⟩

end Quant
