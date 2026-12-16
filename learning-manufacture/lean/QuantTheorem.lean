import QuantBridgeBall
import QuantBallRemarks
import QuantLimitsNegative
import QuantLimitsEquiv

/-! # Quantified derandomization for polynomials and depth-three circuits: main results

The results of the note *Quantified derandomization for polynomials and depth-three circuits*
(PR 109, `quantified.tex`), stated with every interface between the parts discharged:
the large-field case of Theorem `sampler` (`Quant.largeFieldSampler`, from
`Quant.Large.sampler_large`) and the conclusion of Theorem `robust` used by Corollary `labels`
(`Quant.robustSampling_of_samplerProp`, from `Quant.Small.robust`).

Conventions. `q = |F|`; `U` is uniform on `F^n`; a list `S : Fin N → F^n` is read as the uniform
distribution over its indices (repeated entries count), `Small.prob S E` is the fraction of
indices landing in `E` and `Small.probU E` the density of `E`. `Small.IsPolyFn D g` says that
`g` is the evaluation of a polynomial of total degree at most `D`. Constructions are existential
(a list exists for every `n` and `F`, of the stated length); running times are not formalized.

* Section `rare`: Theorem `sampler` (`sparse_support_sampler`), Corollary `hit`
  (`rare_zeros_hitting_set`) and its seed form (`rare_zeros_hitting_generator`): seed length
  `O_C(log(n+1))`, uniformly in `d` and `q`, which answers Open Problem 6 of Tell's survey;
  the field-norm lower bound `2^ℓ ≥ n - d + 2` (`rare_zeros_seed_lower_bound`).
* Section `circuit`: Theorem `robust` (`sampling_after_changes`), Corollary `general`
  (`common_value_recovery`) and the binary case for `⊕∘AND∘⊕` circuits
  (`xor_and_xor_decision`, `xor_and_xor_finds_input`): the second route to Open Problem 7.
* Section `rank`: Theorem `main` on the Hamming ball (`hamming_ball_main`, finite form
  `hamming_ball_finite`) and its consequence for circuits (`xor_and_xor_ball_decision`): the
  first route to Open Problem 7.
* Section `select`: Corollary `selector` (`three_label_selector`, `three_label_selector_sqrt`).
* Section `lower`: Proposition `blocks` (`blocks_cover_ball`), Proposition `oracle`
  (`oracle_query_lower_bound`, `oracle_query_lower_bound_selector`, `oracle_query_rate`).
* Section `critical`: Corollary `labels` (`critical_degree_labels`) and the explicit separation
  of representations (`explicit_separation`).
* Sections `vote`, `ext`: Theorem `negative` with explicit finite parameters
  (`negative_maps_linear`, `negative_tv`, `negative_votes`, `negative_test_size`,
  `negative_design`).
* Section `walsh`: Proposition `first` (`first_reduction`, and `first_reduction_suffix` with the
  extractor interface discharged by the suffix construction).
* Section `prbpp`: the finite content of Theorem `equiv` (`equiv_gap_answer`,
  `equiv_exists_valid`, `equiv_descent_prefix`, `equiv_restrict_avg`, `equiv_drift`,
  `equiv_drift_decides`, `equiv_enumeration_cost`).

A further section proves that the nontrivial hypotheses of these statements can be met.

Not formalized (by instruction or as recorded in the reports of the parts): running times,
explicitness and field construction; the asymptotic choice of parameters in Theorem `negative`
("for all sufficiently large `n`": at most `2n^{256}` maps, error below `1/12`); and the converse
direction of Theorem `equiv` as one statement about `prP = prBPP` (its finite steps are stated
below). -/

noncomputable section

namespace Quant

open Finset
open scoped Classical

universe u

/-! ## Section `rare`: a single list for rare zeros -/

/-- **Theorem `sampler` (sampling sparse supports), Section `rare`.** Fix `C ≥ 1`, an integer
`a ≥ 0` and `0 < ε < 1`. For every finite field `F` and `n ≥ 1` there is a list `S` of length
at most `(n+1)^K`, with `K` depending only on `C, a, ε`, such that simultaneously for all
`d ≥ 0` and all `g : F^n → F` with `deg g ≤ (q-1)d + a` and `Pr[g(U) ≠ 0] ≤ C q^{-d}`,
`|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ε`. -/
theorem sparse_support_sampler {C : ℝ} (hC : 1 ≤ C) (a : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (d : ℕ) (g : (Fin n → F) → F), Small.IsPolyFn ((Fintype.card F - 1) * d + a) g →
          Small.probU {x | g x ≠ 0} ≤ C / (Fintype.card F : ℝ) ^ d →
          |Small.prob S {x | g x ≠ 0} - Small.probU {x | g x ≠ 0}| ≤ ε :=
  sampler largeFieldSampler hC a hε0 hε1

/-- **Corollary `hit` (hitting polynomials with rare zeros), Section `rare`.** Fix `C ≥ 1`.
For every finite field `F` and `n ≥ 1` there is a list `H` of length at most `(n+1)^K`, with
`K` depending only on `C`, that contains a point where `f ≠ 0`, for every `d` and every nonzero
polynomial function `f` of degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}`. -/
theorem rare_zeros_hitting_set {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (H : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (d : ℕ) (f : (Fin n → F) → F), Small.IsPolyFn d f → (∃ x, f x ≠ 0) →
          Small.probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ i, f (H i) ≠ 0 :=
  hit largeFieldSampler hC

/-- **Corollary `hit`, seed form: Open Problem 6 of Tell's survey (TR21-120).** Fix `C ≥ 1`.
There is `K` (depending only on `C`) such that for every finite field `F` and `n ≥ 1` some map
`G : {0,1}^ℓ → F^n` with seed length `ℓ ≤ K ⌈log₂(n+1)⌉ = O_C(log(n+1))` hits every nonzero
polynomial function `f` of degree at most `d` with `Pr[f(U) = 0] ≤ C q^{-d}`, for all `d`.
The bound is uniform in `d` and `q`. -/
theorem rare_zeros_hitting_generator {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (ℓ : ℕ) (G : (Fin ℓ → Bool) → Fin n → F), ℓ ≤ K * Nat.clog 2 (n + 1) ∧
        ∀ (d : ℕ) (f : (Fin n → F) → F), Small.IsPolyFn d f → (∃ x, f x ≠ 0) →
          Small.probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ s, f (G s) ≠ 0 :=
  hit_seed largeFieldSampler hC

/-- **The lower bound of "The range of the seed claim", Section `rare`.** For `1 ≤ d ≤ n`, any
family of points of `F^n` hitting every nonzero polynomial function of degree at most `d` whose
zero density is at most `C q^{-d}` (`C ≥ 1`) has at least `n - d + 2` points (by the field norm
of `F_{q^d}/F_q`). -/
theorem rare_zeros_hitting_set_lower_bound {F : Type u} [Field F] [Fintype F] {C : ℝ}
    (hC : 1 ≤ C) {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) {ι : Type*} [Fintype ι]
    (H : ι → Fin n → F)
    (hH : ∀ f : (Fin n → F) → F, Small.IsPolyFn d f → (∃ x, f x ≠ 0) →
      Small.probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ i, f (H i) ≠ 0) :
    n - d + 2 ≤ Fintype.card ι :=
  Small.card_ge_of_hits hC hd1 hdn H hH

/-- **The seed-length lower bound, Section `rare`.** A hitting generator `{0,1}^ℓ → F^n` for
the degree-`d` polynomials with zero density at most `C q^{-d}` (`C ≥ 1`, `1 ≤ d ≤ n`) has
`2^ℓ ≥ n - d + 2`; so `Ω(log n)` seed bits are needed when `n - d ≥ n^{Ω(1)}`. -/
theorem rare_zeros_seed_lower_bound {F : Type u} [Field F] [Fintype F] {C : ℝ} (hC : 1 ≤ C)
    {n d ℓ : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (G : (Fin ℓ → Bool) → Fin n → F)
    (hG : ∀ f : (Fin n → F) → F, Small.IsPolyFn d f → (∃ x, f x ≠ 0) →
      Small.probU {x | f x = 0} ≤ C / (Fintype.card F : ℝ) ^ d → ∃ s, f (G s) ≠ 0) :
    n - d + 2 ≤ 2 ^ ℓ := by
  have := Small.card_ge_of_hits hC hd1 hdn G hG
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this

/-! ## Section `circuit`: from sparse supports to circuits -/

/-- **Theorem `robust` (sampling after changes), Section `circuit`.** Fix `C ≥ 1`, `a, k ≥ 0`
and `0 < ε < 1`. For every finite field `F` and `n ≥ 1` there is a list `S` of length at most
`(n+1)^K` (the list of Theorem `sampler` with allowance `a + k`) such that: whenever `g` has
support fraction at most `C q^{-d}` and agrees off a set `B` with a polynomial of degree at most
`(q-1)d + a`, `|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ρ_k(B) + 4ε`. The list does not depend on
`B`, `g` or `d`. -/
theorem sampling_after_changes {C : ℝ} (hC : 1 ≤ C) (a k : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (d : ℕ) (g P : (Fin n → F) → F) (B : Set (Fin n → F)),
          Small.probU {x | g x ≠ 0} ≤ C / (Fintype.card F : ℝ) ^ d →
          Small.IsPolyFn ((Fintype.card F - 1) * d + a) P → (∀ x, x ∉ B → g x = P x) →
          |Small.prob S {x | g x ≠ 0} - Small.probU {x | g x ≠ 0}| ≤
            Small.rhok k B + 4 * ε :=
  robust_list largeFieldSampler hC a k hε0 hε1

/-- **Corollary `general` (recovering a common value), Section `circuit`.** Fix `c`,
`0 < α < 1` and an integer `a ≥ 0`; put `h = ⌊n^α⌋ + 1` and `d = n - h`. For all `n ≥ n₀`
and every finite field `F` there is a list of length at most `(n+1)^K` such that, whenever `f`
is the sum of a polynomial of degree at most `(q-1)d + a` and at most `n^c` weighted flat
indicators and differs from a value `b` on at most `q^{n^α}` inputs, more than half of the list
gives `f = b`. -/
theorem common_value_recovery (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a : ℕ) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F : Type u) [Field F] [Fintype F],
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (f P : (Fin n → F) → F) (b : F) (m : ℕ) (w : Fin m → F)
          (A : Fin m → AffineSubspace F (Fin n → F)),
          Small.IsPolyFn ((Fintype.card F - 1) * (n - (⌊(n : ℝ) ^ α⌋₊ + 1)) + a) P →
          (m : ℝ) ≤ (n : ℝ) ^ c →
          (∀ x, f x = P x + ∑ i, w i * Small.flatInd (A i) x) →
          ((Finset.univ.filter fun x => f x ≠ b).card : ℝ) ≤
            (Fintype.card F : ℝ) ^ ((n : ℝ) ^ α) →
          1 / 2 < Small.prob S {x | f x = b} :=
  general largeFieldSampler c hα0 hα1 a

/-- **The binary case of Section `circuit`: Open Problem 7 of Tell's survey, second route.**
Fix `c` and `0 < α < 1`. For all `n ≥ n₀` there is a list of at most `(n+1)^K` points of
`F_2^n` such that every `⊕∘AND∘⊕` circuit (output constant `b₀`, AND gate `i` complemented iff
`ν i = 1`, testing the affine forms `(v, β) ∈ L i`) with at most `n^c` middle gates that differs
from a bit `b` on at most `2^{n^α}` inputs takes the value `b` on more than half of the list. -/
theorem xor_and_xor_decision (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → ZMod 2), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
          (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) (b : ZMod 2),
          (m : ℝ) ≤ (n : ℝ) ^ c →
          ((Finset.univ.filter fun x => Small.xorAndXor b₀ ν L x ≠ b).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) ^ α) →
          1 / 2 < Small.prob S {x | Small.xorAndXor b₀ ν L x = b} :=
  binary largeFieldSampler.{0} c hα0 hα1

/-- **The binary case, search version.** In the highly accepting case the same queries find a
satisfying input of the circuit. -/
theorem xor_and_xor_finds_input (c : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → ZMod 2), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
          (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)),
          (m : ℝ) ≤ (n : ℝ) ^ c →
          ((Finset.univ.filter fun x => Small.xorAndXor b₀ ν L x ≠ 1).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) ^ α) →
          ∃ i, Small.xorAndXor b₀ ν L (S i) = 1 :=
  binary_finds_input largeFieldSampler.{0} c hα0 hα1

/-! ## Section `rank`: a Hamming ball for the binary case -/

/-- **Theorem `main`, Section `rank`.** Fix `c`, `0 < α < 1` and an integer `k > c/(1-α)`.
For all `n ≥ N`: if `f = a + ∑_{i ≤ m} 1[x ∈ A_i]` over `F_2` with `m ≤ n^c` flats `A_i` and
`E = {f ≠ b}` has at most `2^{n^α}` points, then for every invertible affine map `L`,
`|E ∩ L(H_k)| / |H_k| ≤ cst_k n^{c - k(1-α)}` (`cst_k = (k+1)(k+2)^k 2^k k!`), and the
majority of `f` on `L(H_k)` is `b`. -/
theorem hamming_ball_main {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : c / (1 - α) < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      ∀ (A : Fin m → AffineSubspace (ZMod 2) (Ball.Cube n)) (a b : ZMod 2),
      ((Ball.exc (Ball.flatSum a A) b).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) →
      ∀ L : Ball.Cube n ≃ᵃ[ZMod 2] Ball.Cube n,
        ((Ball.exc (Ball.flatSum a A) b ∩ (Ball.ball n k).image L).card : ℝ) /
            (Ball.ball n k).card ≤ Ball.cst k * (n : ℝ) ^ (c - k * (1 - α)) ∧
        Ball.majority (Ball.flatSum a A) ((Ball.ball n k).image L) = b :=
  Ball.main_asymptotic hα0 hα1 hk

/-- **The finite form of Theorem `main`, Sections `rank` and `select`.** If `h + k ≤ n` and
inequality (`finite`) `2 m D(h+k-1, k) < D(n, k)` holds, then for every constant plus the parity
of `m` flat indicators with fewer than `2^h` exceptions to `b` and every invertible affine map
`L`, fewer than half of the `D(n, k)` queries `L(H_k)` are exceptional, so the majority is `b`. -/
theorem hamming_ball_finite {n m h k : ℕ} (hhk : h + k ≤ n)
    (hfin : 2 * m * Ball.D (h + k - 1) k < Ball.D n k)
    (A : Fin m → AffineSubspace (ZMod 2) (Ball.Cube n)) (a b : ZMod 2)
    (hE : (Ball.exc (Ball.flatSum a A) b).card < 2 ^ h) (L : Ball.Cube n ≃ᵃ[ZMod 2] Ball.Cube n) :
    2 * (Ball.exc (Ball.flatSum a A) b ∩ (Ball.ball n k).image L).card <
        ((Ball.ball n k).image L).card ∧
      Ball.majority (Ball.flatSum a A) ((Ball.ball n k).image L) = b :=
  Ball.majority_eq hhk hfin A a b hE L

namespace Assembly

/-- The circuit `b₀ ⊕ ⊕_i (ν_i ⊕ AND_i)` is a constant plus the parity of the flat indicators
of its AND gates (an inconsistent gate gives the empty flat). -/
theorem xorAndXor_eq_flatSum {n m : ℕ} (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
    (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) :
    Small.xorAndXor b₀ ν L =
      Ball.flatSum (b₀ + ∑ i, ν i) (fun i => Small.gateFlat (L i)) := by
  funext x
  simp only [Small.xorAndXor, Ball.flatSum, Small.andGate_eq_flatInd, Finset.sum_add_distrib,
    add_assoc]
  congr 2

/-- A majority equal to `1` is witnessed by a point of the query set. -/
theorem exists_of_majority_eq_one {n : ℕ} {f : Ball.Cube n → ZMod 2} {I : Finset (Ball.Cube n)}
    (h : Ball.majority f I = 1) : ∃ x ∈ I, f x = 1 := by
  unfold Ball.majority at h
  split_ifs at h with hI
  · have : (I.filter fun x => f x = 1).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := this
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  · exact absurd h (by decide)

end Assembly

open Assembly

/-- **Theorem `main` for `⊕∘AND∘⊕` circuits: Open Problem 7 of Tell's survey, first route.**
Fix `c`, `0 < α < 1` and an integer `k > c/(1-α)`. For all `n ≥ N`, the Hamming ball `H_k`
(at most `(k+1)(n+1)^k` points, independent of the circuit) decides every `⊕∘AND∘⊕` circuit
with at most `n^c` middle AND gates that differs from a bit `b` on at most `2^{n^α}` inputs:
its majority on `H_k` is `b`, and if `b = 1` the ball contains a satisfying input. -/
theorem xor_and_xor_ball_decision {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : c / (1 - α) < k) :
    ∃ N : ℕ, ∀ n ≥ N, (Ball.ball n k).card ≤ (k + 1) * (n + 1) ^ k ∧
      ∀ (m : ℕ) (b₀ : ZMod 2) (ν : Fin m → ZMod 2)
        (L : Fin m → List ((Fin n → ZMod 2) × ZMod 2)) (b : ZMod 2),
        (m : ℝ) ≤ (n : ℝ) ^ c →
        ((Finset.univ.filter fun x => Small.xorAndXor b₀ ν L x ≠ b).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) ^ α) →
        Ball.majority (Small.xorAndXor b₀ ν L) (Ball.ball n k) = b ∧
          (b = 1 → ∃ x ∈ Ball.ball n k, Small.xorAndXor b₀ ν L x = 1) := by
  obtain ⟨N, hN⟩ := Ball.main_asymptotic hα0 hα1 hk
  refine ⟨N, fun n hn => ⟨?_, fun m b₀ ν L b hm hexc => ?_⟩⟩
  · rw [Ball.card_ball]
    exact Ball.D_le_pow n k
  · rw [xorAndXor_eq_flatSum] at hexc ⊢
    have hmaj := (hN n hn m hm (fun i => Small.gateFlat (L i)) (b₀ + ∑ i, ν i) b
      (by unfold Ball.exc; convert hexc) (AffineEquiv.refl (ZMod 2) (Ball.Cube n))).2
    rw [AffineEquiv.coe_refl, Finset.image_id] at hmaj
    exact ⟨hmaj, fun hb => exists_of_majority_eq_one (hb ▸ hmaj)⟩

/-! ## Section `select`: what the Hamming ball certifies -/

/-- **Corollary `selector`, Section `select`.** Let `F : F_2^n → {0,1,2}` and `π` a nonconstant
map `{0,1,2} → F_2` such that `π ∘ F` is a constant plus the parity of at most `m` flat
indicators. Under inequality (`finite`) `2 m D(h+k-1, k) < D(n, k)` with `h + k ≤ n`, the
selector (a most frequent projected bit on `H_k`, then a label mapping to the other bit) reads
`F` only on the `D(n, k)` points of `H_k` and returns a label `i` with `|{F ≠ i}| ≥ 2^h`. -/
theorem three_label_selector {n m h k : ℕ} (hhk : h + k ≤ n)
    (hfin : 2 * m * Ball.D (h + k - 1) k < Ball.D n k) {π : Fin 3 → ZMod 2}
    (hπ : ∃ i j, π i ≠ π j) (F : Ball.Cube n → Fin 3)
    (A : Fin m → AffineSubspace (ZMod 2) (Ball.Cube n)) (a : ZMod 2)
    (hF : ∀ x, π (F x) = Ball.flatSum a A x) :
    (Ball.ball n k).card = Ball.D n k ∧
      (∀ F' : Ball.Cube n → Fin 3, (∀ x ∈ Ball.ball n k, F x = F' x) →
        Ball.selector π n k F' = Ball.selector π n k F) ∧
      2 ^ h ≤ (univ.filter fun x => F x ≠ Ball.selector π n k F).card :=
  ⟨Ball.card_ball n k, fun _ hF' => (Ball.selector_congr π k hF').symm,
    Ball.selector_spec hhk hfin hπ F A a hF⟩

/-- **Corollary `selector` for `h = ⌊√n⌋`, Section `select`.** For `n ≥ 2` the complete selector
(the ball of radius `k` when (`finite`) holds, a least frequent label on the cube otherwise)
always returns a label with at least `2^{⌊√n⌋}` witnesses; for `k > 2c` and `m ≤ n^c` it is
eventually the ball selector. -/
theorem three_label_selector_sqrt {c : ℝ} {k : ℕ} (hk : 2 * c < k) :
    (∀ (n m : ℕ), 2 ≤ n → ∀ {π : Fin 3 → ZMod 2}, (∃ i j, π i ≠ π j) →
      ∀ (F : Ball.Cube n → Fin 3) (A : Fin m → AffineSubspace (ZMod 2) (Ball.Cube n))
        (a : ZMod 2), (∀ x, π (F x) = Ball.flatSum a A x) →
        2 ^ Nat.sqrt n ≤ (univ.filter fun x => F x ≠ Ball.selectorFull π n m k F).card) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      Nat.sqrt n + k ≤ n ∧ 2 * m * Ball.D (Nat.sqrt n + k - 1) k < Ball.D n k ∧
      ∀ (π : Fin 3 → ZMod 2) (F : Ball.Cube n → Fin 3),
        Ball.selectorFull π n m k F = Ball.selector π n k F :=
  ⟨fun _ _ hn _ hπ F A a hF => Ball.selectorFull_spec k hn hπ F A a hF,
    Ball.selectorFull_eventually hk⟩

/-! ## Section `lower`: how many queries are necessary? -/

/-- **Proposition `blocks`, Section `lower`.** Fix `0 < α < 1` and `k ≥ 1`, and put
`h = ⌊n^α⌋`. For all `n ≥ N` some constant plus the parity of at most
`(k+1)(4k+2)^k (n/h)^k = O_k((n/h)^k)` flat indicators is one on all of `H_k` and has fewer than
`2^h` ones in total. -/
theorem blocks_cover_ball {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ,
      (m : ℝ) ≤ (k + 1) * (4 * k + 2) ^ k * ((n : ℝ) / ⌊(n : ℝ) ^ α⌋₊) ^ k ∧
      ∃ f : Ball.Cube n → ZMod 2, Ball.IsFlatParity m f ∧ (∀ x ∈ Ball.ball n k, f x = 1) ∧
        (Ball.exc f 0).card < 2 ^ ⌊(n : ℝ) ^ α⌋₊ :=
  Ball.blocks_asymptotic hα0 hα1 hk

/-- **Proposition `oracle`, Section `lower`.** Let `m ≥ 1` and `a = h - ⌈log₂ m⌉ ≥ 4`. Every
deterministic adaptive query algorithm (a decision tree `t`) that recovers the common bit `b`
of every constant plus at most `m` flat indicators with fewer than `2^h` exceptions makes more
than `m a / 4` evaluations on some such input. -/
theorem oracle_query_lower_bound {n m h : ℕ} (hm : 1 ≤ m) (ha : 4 ≤ h - Nat.clog 2 m)
    (t : Ball.DTree n (ZMod 2) (ZMod 2))
    (hcorrect : ∀ f b, Ball.Promise m h f b → t.run f = b) :
    ∃ f b, Ball.Promise m h f b ∧ m * (h - Nat.clog 2 m) < 4 * t.cost f :=
  Ball.oracle_lower_bound hm ha t hcorrect

/-- **Proposition `oracle`, selector version, Section `lower`.** The same bound for adaptive
algorithms returning a label `i` with at least `2^h` witnesses `F(x) ≠ i`, whenever `π ∘ F` is
a constant plus at most `m` flat indicators. -/
theorem oracle_query_lower_bound_selector {n m h : ℕ} (hm : 1 ≤ m)
    (ha : 4 ≤ h - Nat.clog 2 m) (π : Fin 3 → ZMod 2) (t : Ball.DTree n (Fin 3) (Fin 3))
    (hcorrect : ∀ F : Ball.Cube n → Fin 3, Ball.IsFlatParity m (fun x => π (F x)) →
      2 ^ h ≤ (univ.filter fun x => F x ≠ t.run F).card) :
    ∃ F : Ball.Cube n → Fin 3, Ball.IsFlatParity m (fun x => π (F x)) ∧
      m * (h - Nat.clog 2 m) < 4 * t.cost F :=
  Ball.selector_lower_bound hm ha π t hcorrect

/-- **The rate after Proposition `oracle`, Section `lower`.** For `m = ⌊n^c⌋` (`c ≥ 0`) and
`h = ⌊n^α⌋` (`α > 0`) every correct adaptive algorithm makes more than `n^{c+α}/32`
evaluations on some input, for all `n ≥ N`. -/
theorem oracle_query_rate {c α : ℝ} (hc : 0 ≤ c) (hα0 : 0 < α) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : Ball.DTree n (ZMod 2) (ZMod 2),
      (∀ f b, Ball.Promise ⌊(n : ℝ) ^ c⌋₊ ⌊(n : ℝ) ^ α⌋₊ f b → t.run f = b) →
      ∃ f b, Ball.Promise ⌊(n : ℝ) ^ c⌋₊ ⌊(n : ℝ) ^ α⌋₊ f b ∧
        (n : ℝ) ^ (c + α) < 32 * t.cost f :=
  Ball.oracle_asymptotic hc hα0

/-! ## Section `critical`: selection at the critical degree -/

/-- The label returned by the algorithm of Corollary `labels`: a most frequent projected bit
`b` on the list (with multiplicities), then a label mapping to `1 - b`. -/
def criticalLabel {n N : ℕ} {F : Type*} (π : Fin 3 → ZMod 2) (S : Fin N → Fin n → F)
    (Φ : (Fin n → F) → Fin 3) : Fin 3 :=
  Ball.otherLabel π (Ball.listMostFrequent (List.ofFn S) fun x => π (Φ x))

/-- The algorithm of Corollary `labels` evaluates `Φ` only on the list. -/
theorem criticalLabel_congr {n N : ℕ} {F : Type*} (π : Fin 3 → ZMod 2) (S : Fin N → Fin n → F)
    {Φ Φ' : (Fin n → F) → Fin 3} (h : ∀ i, Φ (S i) = Φ' (S i)) :
    criticalLabel π S Φ = criticalLabel π S Φ' := by
  have hmap : (List.ofFn S).map (fun x => π (Φ x)) = (List.ofFn S).map (fun x => π (Φ' x)) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [h i]
  have hfilt : ∀ b : ZMod 2, ((List.ofFn S).filter fun x => decide (π (Φ x) = b)).length =
      ((List.ofFn S).filter fun x => decide (π (Φ' x) = b)).length := by
    intro b
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_congr fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [h i]
  simp only [criticalLabel, Ball.listMostFrequent, hfilt]

/-- **Corollary `labels`, Section `critical`, with Theorem `robust` discharged.** Fix integers
`a, k ≥ 0`. For every finite field `F` and `n ≥ 1` there is a list `S` of at most `(n+1)^K`
points (the list of Theorem `sampler` with `C = 1`, allowance `a + k`, `ε = 1/64`) such that:
for every `Φ : F^n → {0,1,2}`, every nonconstant `π : {0,1,2} → {0,1} ⊆ F`, and `d = n - h`
with `q^d ≥ 4`, if `π ∘ Φ` agrees outside a set `B` of rank fraction `ρ_k(B) ≤ 1/8` with a
polynomial of degree at most `(q-1)d + a`, then the label returned from the values of `Φ` on
the list has at least `q^h` inputs with `Φ(x) ≠ i`. -/
theorem critical_degree_labels (a k : ℕ) :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ), 1 ≤ n →
      ∃ (N : ℕ) (S : Fin N → Fin n → F), 0 < N ∧ N ≤ (n + 1) ^ K ∧
        ∀ (Φ : (Fin n → F) → Fin 3) (π : Fin 3 → ZMod 2), (∃ i j, π i ≠ π j) →
        ∀ (h : ℕ) (B : Set (Fin n → F)) (P : (Fin n → F) → F), h ≤ n →
          4 ≤ (Fintype.card F : ℝ) ^ (n - h) → Small.rhok k B ≤ 1 / 8 →
          Small.IsPolyFn ((Fintype.card F - 1) * (n - h) + a) P →
          (∀ x, x ∉ B → bitF (π (Φ x)) = P x) →
          (Fintype.card F : ℝ) ^ h ≤
            ((univ.filter fun x => Φ x ≠ criticalLabel π S Φ).card : ℝ) := by
  obtain ⟨K, hK⟩ := sampler largeFieldSampler (le_refl (1 : ℝ)) (a + k)
    (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)
  refine ⟨K, fun F _ _ n hn => ?_⟩
  obtain ⟨N, S, hN, hNle, hS⟩ := hK F n hn
  refine ⟨N, S, hN, hNle, fun Φ π hπ h B P hhn hq hρ hP hPB => ?_⟩
  have hrob := robustSampling_of_samplerProp hN hS (d := n - h) (G := fun x => π (Φ x)) hP hPB
  have hS0 : List.ofFn S ≠ [] := by
    rw [ne_eq, List.ofFn_eq_nil_iff]; omega
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n - h) := by linarith
  have hδ : ((Fintype.card F : ℝ) ^ (n - h))⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hq
  have hmain := Ball.labels Φ hπ (List.ofFn S) hS0 hδ hρ rfl hrob
  have hcard : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcard] at hmain
  have hpow : ((Fintype.card F : ℝ) ^ (n - h))⁻¹ * (Fintype.card F : ℝ) ^ n =
      (Fintype.card F : ℝ) ^ h := by
    rw [← Nat.sub_add_cancel hhn, pow_add, Nat.add_sub_cancel]
    field_simp
  rw [hpow] at hmain
  exact hmain

/-- **The explicit separation of representations, Section `critical`.** For `16 ≤ m' ≤ n`, a
constant plus the parity of `M` flat indicators in `F_2^n` that computes the test "at most
`l = ⌊m'/16⌋` ones among the first `m'` bits" needs `(l+1) M ≥ (16/9)^l` terms. -/
theorem explicit_separation {n m' M : ℕ} (hmn : m' ≤ n) (hm : 16 ≤ m')
    (A : Fin M → AffineSubspace (ZMod 2) (Ball.Cube n)) (a : ZMod 2)
    (hrep : ∀ x, Ball.flatSum a A x = Ball.threshold (m' / 16) (Ball.prefixBits hmn x)) :
    ((16 : ℝ) / 9) ^ (m' / 16) ≤ ((m' / 16 : ℕ) + 1) * M :=
  Ball.separation hmn hm A a hrep

/-! ## Sections `vote` and `ext`: a majority can fail with one shared test

Theorem `negative` with explicit finite parameters. A map is indexed by a prefix seed
`σ = (hash, a, b)` (a Toeplitz hash of the `n` indices into `q = 2^ℓ` bins, and `a, b ∈ K`) and
a suffix seed `y ∈ F_2^{Dseed}`; on `x ∈ F_2^n` it outputs the `s`-bit sketches
`Y_{B,t} = ⟨b, ∑_{i ∈ B} x_i a^{si+t}⟩` of the bins, followed by the `m` code bits
`⟨b', P_x(a')⟩` (`(a', b') ∈ K'²`, `P_x(a) = ∑ x_i a^i`) read from `y` through the design `S`.
The test `T` accepts iff at most `k` bins have a nonzero sketch. Not formalized: the choice of
the parameters as functions of `n` (`H = ⌊√n/2⌋`, `M = ⌊n^{1/10}⌋`, `D = ⌈240 log₂ n⌉`, ...),
the resulting count of at most `2n^{256}` maps, and the limit of the error terms below
(`1/16 + 3/1000 < 1/12` for large `n`). -/

/-- **Theorem `negative`: the maps are linear**, Section `vote`. -/
theorem negative_maps_linear {K : Type*} [Field K] [Algebra Limits.F2 K] {ι : Type*} [Fintype ι]
    (bK : Module.Basis ι Limits.F2 K) {K' : Type*} [Field K'] [Algebra Limits.F2 K']
    {ι' : Type*} [Fintype ι'] (bK' : Module.Basis ι' Limits.F2 K') {ℓ d s n l Dseed m : ℕ}
    (e : (Fin l → Limits.F2) ≃ K' × K') (S : Fin m → Fin l → Fin Dseed)
    (p : (Limits.HSeed ℓ d × K × K) × (Fin Dseed → Limits.F2)) (x x' : Fin n → Limits.F2)
    (c : Limits.F2) :
    Limits.negMap bK (s := s) (Limits.codeE bK' e) S p (x + c • x') =
      Limits.negMap bK (Limits.codeE bK' e) S p x +
        c • Limits.negMap bK (Limits.codeE bK' e) S p x' :=
  Limits.negMap_linear bK bK' e S p x x' c

/-- **Theorem `negative`, part 1 (the index is hidden), with explicit parameters**, Sections
`vote` and `ext`. Let `n ≤ 2^d`, `|K| ≥ 1000 · 2^{qs} n s` (`q = 2^ℓ`), let the design `S`
consist of `m ≥ 1` injective maps any two of which share at most `j` seed positions, and let
`2n/|K'| ≤ ζ²` with `ζ = 1/(16m)`. For every source `μ` with point masses at most `2^{-H}` and
every test `g` with values in `[0,1]`, the law of `L_I X` (`I` a uniform prefix and suffix seed)
is within `2/1000 + D(n, 1000q²)/2^H + 1/32 + 2m(2^{2^j})^m/(ζ² 2^H)` of uniform on `g`. -/
theorem negative_tv {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra Limits.F2 K]
    {ι : Type*} [Fintype ι] (bK : Module.Basis ι Limits.F2 K)
    {K' : Type*} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra Limits.F2 K']
    {ι' : Type*} [Fintype ι'] (bK' : Module.Basis ι' Limits.F2 K')
    {ℓ d s n H l Dseed m j : ℕ} (hn : n ≤ 2 ^ d)
    (hK : 1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K)
    (e : (Fin l → Limits.F2) ≃ K' × K') (S : Fin m → Fin l → Fin Dseed)
    (hS : ∀ r, Function.Injective (S r))
    (hSj : ∀ i r : Fin m, i ≠ r → #(Limits.shared S i r) ≤ j)
    (hρ : 2 * ((n : ℝ) / Fintype.card K') ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m)
    (μ : (Fin n → Limits.F2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hμH : ∀ x, μ x * 2 ^ H ≤ 1)
    (g : ((Fin ℓ → Limits.F2) → Fin s → Limits.F2) × (Fin m → Limits.F2) → ℝ)
    (hg0 : ∀ w, 0 ≤ g w) (hg1 : ∀ w, g w ≤ 1) :
    |∑ x, μ x * Limits.avg (fun p : (Limits.HSeed ℓ d × K × K) × (Fin Dseed → Limits.F2) =>
        g (Limits.negMap bK (Limits.codeE bK' e) S p x)) - Limits.avg g| ≤
      2 / 1000 + Limits.D n (1000 * (2 ^ ℓ * 2 ^ ℓ)) / 2 ^ H +
        (1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H)) :=
  Limits.negative_tv bK hn hK (Limits.codeE bK' e) S hS hSj ((n : ℝ) / Fintype.card K')
    (fun _ _ h => Limits.codeE_corr bK' e h) hρ hm μ hμ0 hμ1 hμH g hg0 hg1

/-- **Theorem `negative`, part 2, with explicit parameters**, Section `vote`. The test `T` (a
`⊕∘AND∘⊕` circuit reading the prefix only) accepts every vote on the Hamming ball of radius
`k`; off the ball, if `n ≤ 2^d`, `q = 2^ℓ ≥ 1000 binom(k+1, 2)`, `2^s ≥ 1000(k+1)` and
`|K| ≥ 1000 · 2^{qs} n s`, at most `3/1000` of the votes accept. -/
theorem negative_votes {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra Limits.F2 K]
    {ι : Type*} [Fintype ι] (bK : Module.Basis ι Limits.F2 K) {ℓ d s k n l Dseed m : ℕ}
    (cb : (Fin n → Limits.F2) → (Fin l → Limits.F2) → Limits.F2)
    (S : Fin m → Fin l → Fin Dseed) (x : Fin n → Limits.F2) :
    (Limits.wt x ≤ k → ∀ p : (Limits.HSeed ℓ d × K × K) × (Fin Dseed → Limits.F2),
      (Limits.binTest (Fin ℓ → Limits.F2) s k).eval (Limits.negMap bK cb S p x).1 = 1) ∧
    (k < Limits.wt x → n ≤ 2 ^ d → 1000 * (k + 1).choose 2 ≤ 2 ^ ℓ → 1000 * (k + 1) ≤ 2 ^ s →
      1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K →
      1000 * #{p : (Limits.HSeed ℓ d × K × K) × (Fin Dseed → Limits.F2) |
        (Limits.binTest (Fin ℓ → Limits.F2) s k).eval (Limits.negMap bK cb S p x).1 = 1} ≤
        3 * Fintype.card ((Limits.HSeed ℓ d × K × K) × (Fin Dseed → Limits.F2))) :=
  Limits.negative_votes bK cb S x

/-- **Theorem `negative`: the test has `O_k(1)` middle gates**, Section `vote`: the bin test on
`q` bins uses at most `D(q, k)` AND gates. -/
theorem negative_test_size (ℓ s k : ℕ) :
    (Limits.binTest (Fin ℓ → Limits.F2) s k).size ≤ Limits.D (Fintype.card (Fin ℓ → Limits.F2)) k :=
  Limits.binTest_size k

/-- **The greedy design of Section `ext`**: if `m · binom(l, j) binom(D-j, l-j) < binom(D, l)`,
there are `m` injective maps `Fin l → Fin D` any two of which share fewer than `j` positions. -/
theorem negative_design {D l j m : ℕ}
    (h : m * (l.choose j * (D - j).choose (l - j)) < D.choose l) :
    ∃ S : Fin m → Fin l → Fin D, (∀ r, Function.Injective (S r)) ∧
      ∀ i r : Fin m, i ≠ r → #(Limits.shared S i r) < j :=
  Limits.design_maps h

/-! ## Section `walsh`: what the first Walsh comparison can encode -/

/-- **Proposition `first`, the reduction**, Section `walsh`. Let `F : F_2^n → {0,1,2}` with
`n ≥ 10` and `λ` injective. Let the energy estimator use `N ≥ 10^5 γ^{-4}` samples per child
(`0 < γ ≤ 1`) and return a label of largest average (`sel0`); let its coins be produced from an
`R`-bit word by an extractor `L` with error `ε < 0.49` for point mass `2^{-H}`, `H ≤ ⌊√R⌋`,
and let `plur` be a plurality of the estimator's answers over all maps of `L`. Then every valid
label of the amplified circuit `plur` (missed on at least `2^{⌊√R⌋}` words) is a valid label of
`F` (missed on at least `2^{⌊√n⌋}` inputs). -/
theorem first_reduction {n R H N : ℕ} (hn : 10 ≤ n) (F : (Fin n → Limits.F2) → Fin 3)
    (lam : Fin 3 → Fin 2 → Limits.F2) (hlam : Function.Injective lam) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hN : 10 ^ 5 * γ⁻¹ ^ 4 ≤ N) {I U : Type*} [Fintype I] [Nonempty I]
    [Fintype U] (e : U ≃ (Fin 3 → Fin N → Limits.Trip n))
    (sel0 : (Fin 3 → Fin N → Limits.Trip n) → Fin 3)
    (hsel0 : ∀ ω k, Limits.estimate F lam ω k ≤ Limits.estimate F lam ω (sel0 ω))
    (L : I → (Fin R → Limits.F2) → U) {ε : ℝ} (hε : ε < 49 / 100)
    (hL : Limits.IsExtractor L H ε) (hHR : H ≤ Nat.sqrt R) (plur : (Fin R → Limits.F2) → Fin 3)
    (hplur : ∀ w k, #{j : I | sel0 (e (L j w)) = k} ≤ #{j : I | sel0 (e (L j w)) = plur w})
    {k : Fin 3} (hk : 2 ^ Nat.sqrt R ≤ #{w | plur w ≠ k}) :
    2 ^ Nat.sqrt n ≤ #{z | F z ≠ k} :=
  Limits.first_reduction hn F lam hlam hγ hγ1 hN e sel0 hsel0 L hε hL hHR plur hplur hk

/-- **Proposition `first` with the suffix extractor**, Sections `walsh` and `ext`: the extractor
interface of `first_reduction` is discharged by the suffix construction of Section `ext` alone
(the code `⟨b', P_w(a')⟩` on `R`-bit words read through a design `S` of `m ≥ 1` injective maps
sharing at most `j` positions, `2R/|K'| ≤ ζ²`, `ζ = 1/(16m)`), when its error
`1/32 + 2m(2^{2^j})^m/(ζ² 2^H)` is below `0.49`, for any identification `e` of its `m` output
bits with the estimator's coins (one exists when `m = 3N(n+6)`,
`first_reduction_coins_exist`). -/
theorem first_reduction_suffix {n R H N : ℕ} (hn : 10 ≤ n) (F : (Fin n → Limits.F2) → Fin 3)
    (lam : Fin 3 → Fin 2 → Limits.F2) (hlam : Function.Injective lam) {γ : ℝ} (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hN : 10 ^ 5 * γ⁻¹ ^ 4 ≤ N)
    {K' : Type*} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra Limits.F2 K']
    {ι' : Type*} [Fintype ι'] (bK' : Module.Basis ι' Limits.F2 K') {l Dseed m j : ℕ}
    (e' : (Fin l → Limits.F2) ≃ K' × K') (S : Fin m → Fin l → Fin Dseed)
    (hS : ∀ r, Function.Injective (S r))
    (hSj : ∀ i r : Fin m, i ≠ r → #(Limits.shared S i r) ≤ j)
    (hρ : 2 * ((R : ℝ) / Fintype.card K') ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m)
    (hsmall : 1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H) <
      49 / 100) (hHR : H ≤ Nat.sqrt R)
    (e : (Fin m → Limits.F2) ≃ (Fin 3 → Fin N → Limits.Trip n))
    (sel0 : (Fin 3 → Fin N → Limits.Trip n) → Fin 3)
    (hsel0 : ∀ ω k, Limits.estimate F lam ω k ≤ Limits.estimate F lam ω (sel0 ω))
    (plur : (Fin R → Limits.F2) → Fin 3)
    (hplur : ∀ w k,
      #{y : Fin Dseed → Limits.F2 | sel0 (e (Limits.ext (Limits.codeE bK' e') S w y)) = k} ≤
        #{y : Fin Dseed → Limits.F2 |
          sel0 (e (Limits.ext (Limits.codeE bK' e') S w y)) = plur w})
    {k : Fin 3} (hk : 2 ^ Nat.sqrt R ≤ #{w | plur w ≠ k}) :
    2 ^ Nat.sqrt n ≤ #{z | F z ≠ k} :=
  Limits.first_reduction hn F lam hlam hγ hγ1 hN e sel0 hsel0
    (fun y w => Limits.ext (Limits.codeE bK' e') S w y) hsmall
    (Limits.suffix_isExtractor (Limits.codeE bK' e') S hS hSj ((R : ℝ) / Fintype.card K')
      (fun _ _ h => Limits.codeE_corr bK' e' h) hρ hm) hHR plur hplur hk

/-! ## Section `prbpp`: the cost of unrestricted selection (finite content of Theorem `equiv`)

The class statement `prP = prBPP` and running times are not formalized; the converse direction
is given by its finite steps (descent along the prefix tree, restriction, drift and the
enumeration cost), not composed into one theorem. -/

/-- **Theorem `equiv`, first direction**, Section `prbpp`: for `F : F_2^r → {0,1,2}`, `r ≥ 2`,
any answer `b` of a procedure for the promise problem "`Pr[F = 0] ≥ 3/4` (answer `true`) versus
`Pr[F = 0] ≤ 1/4` (answer `false`)", arbitrary in the gap, yields a label missed on at least
`2^{⌊√r⌋}` inputs: `1` for `true`, `0` for `false`. -/
theorem equiv_gap_answer {r : ℕ} (F : (Fin r → Limits.F2) → Fin 3) (hr : 2 ≤ r) (b : Bool)
    (hhi : 3 * 2 ^ r ≤ 4 * #{z | F z = 0} → b = true)
    (hlo : 4 * #{z | F z = 0} ≤ 2 ^ r → b = false) :
    2 ^ Nat.sqrt r ≤ #{z | F z ≠ if b then 1 else 0} :=
  Limits.gap_answer F hr b hhi hlo

/-- Every labelling on `r ≥ 2` bits has a label missed on at least `2^{⌊√r⌋}` inputs. -/
theorem equiv_exists_valid {r : ℕ} (F : (Fin r → Limits.F2) → Fin 3) (hr : 2 ≤ r) :
    ∃ k, 2 ^ Nat.sqrt r ≤ #{z | F z ≠ k} :=
  Limits.exists_valid F hr

/-- **Theorem `equiv`, converse direction: the descent**, Section `prbpp`. For an acceptance
function `C : F_2^d → [0,1]`, start from a prefix of length `1` and at step `k` pass to a
two-bit child `c_k`, never choosing a child with more than `3/4` of its parent's energy while
the parent's energy is at least `γ²` (the selector avoids the dominant label). After
`J = ⌈log_{4/3}(1/γ²)⌉ + 1` steps every frequency `a` extending the prefix has `|Ĉ(a)| < γ`. -/
theorem equiv_descent_prefix {d : ℕ} (C : (Fin d → Limits.F2) → ℝ)
    (hC : ∀ x, 0 ≤ C x ∧ C x ≤ 1) {γ : ℝ} (hγ : 0 < γ) (hd : 1 + 2 * Limits.Jsteps γ ≤ d)
    (p : ℕ → Fin d → Limits.F2) (c : ℕ → Fin 2 → Limits.F2)
    (hp : ∀ k, p (k + 1) = Limits.child (p k) (1 + 2 * k) (c k))
    (havoid : ∀ k < Limits.Jsteps γ, γ ^ 2 ≤ Limits.En C (1 + 2 * k) (p k) → ∀ c',
      3 / 4 * Limits.En C (1 + 2 * k) (p k) <
          Limits.En C (1 + 2 * k + 2) (Limits.child (p k) (1 + 2 * k) c') →
        c k ≠ c')
    {a : Fin d → Limits.F2} (ha : Limits.Ext (1 + 2 * Limits.Jsteps γ) (p (Limits.Jsteps γ)) a) :
    |Limits.hatF C a| < γ :=
  Limits.descent_prefix C hC hγ hd p c hp havoid ha

/-- **Theorem `equiv`, converse direction: the restriction**, Section `prbpp`. Substituting
`x₀ = ∑_{j>0} a_j x_j` (with `a₀ = 1`, one fewer coin) changes the acceptance probability by
exactly `Ĉ(a)`. -/
theorem equiv_restrict_avg {d : ℕ} {a : Fin (d + 1) → Limits.F2} (ha : a 0 = 1)
    (C : (Fin (d + 1) → Limits.F2) → ℝ) :
    (Limits.avg fun y => C (Limits.sub a y)) = Limits.avg C + Limits.hatF C a :=
  Limits.restrict_avg ha C

/-- **Theorem `equiv`, converse direction: the drift**, Section `prbpp`. At most `s` rounds,
each moving the acceptance probability by less than `1/(32s)`, move it by at most `1/32`. -/
theorem equiv_drift (P : ℕ → ℝ) {m s : ℕ} (hm : m ≤ s) (hs : 0 < s)
    (hstep : ∀ k < m, |P (k + 1) - P k| < 1 / (32 * s)) : |P m - P 0| ≤ 1 / 32 :=
  Limits.drift P hm hs hstep

/-- **Theorem `equiv`, converse direction: the decision**, Section `prbpp`. A drift of at most
`1/32` separates the promise `2/3` versus `1/3` at threshold `1/2`. -/
theorem equiv_drift_decides {P P' : ℝ} (h : |P' - P| ≤ 1 / 32) :
    (2 / 3 ≤ P → 1 / 2 < P') ∧ (P ≤ 1 / 3 → P' < 1 / 2) :=
  Limits.drift_decides h

/-- **Theorem `equiv`, converse direction: the enumeration cost is polynomial**, Section
`prbpp`: for `γ = 1/(32s)`, `2^{1+2J} ≤ 32 (1024 s²)^5`. -/
theorem equiv_enumeration_cost {s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ) ^ (1 + 2 * Limits.Jsteps (1 / (32 * s))) ≤ 32 * (1024 * (s : ℝ) ^ 2) ^ 5 :=
  Limits.two_pow_J_le hs

/-! ## The hypotheses can be met -/

namespace Assembly

/-- The adaptive tree that queries the points of `xs` in order, records the answers in a
function (starting from `g`) and outputs `k` of it. -/
def queryAll {n : ℕ} {α β : Type} (k : (Ball.Cube n → α) → β) :
    List (Ball.Cube n) → (Ball.Cube n → α) → Ball.DTree n α β
  | [], g => .done (k g)
  | x :: xs, g => .ask x fun v => queryAll k xs (Function.update g x v)

theorem run_queryAll {n : ℕ} {α β : Type} (k : (Ball.Cube n → α) → β) (f : Ball.Cube n → α) :
    ∀ (xs : List (Ball.Cube n)) (g : Ball.Cube n → α),
      (queryAll k xs g).run f = k (fun y => if y ∈ xs then f y else g y)
  | [], g => by simp [queryAll, Ball.DTree.run]
  | x :: xs, g => by
    simp only [queryAll, Ball.DTree.run]
    rw [run_queryAll k f xs]
    congr 1
    funext y
    by_cases hy : y ∈ xs
    · simp [hy]
    · by_cases hyx : y = x
      · subst hyx; simp [hy]
      · simp [hy, hyx]

/-- Querying the whole cube reveals the function. -/
theorem run_queryAll_univ {n : ℕ} {α β : Type} (k : (Ball.Cube n → α) → β)
    (f g : Ball.Cube n → α) : (queryAll k (univ : Finset (Ball.Cube n)).toList g).run f = k f := by
  rw [run_queryAll]
  congr 1
  funext y
  simp

theorem card_cube (n : ℕ) : Fintype.card (Ball.Cube n) = 2 ^ n := by
  simp [Ball.Cube]

end Assembly

/-- **The hypotheses of Proposition `oracle` can be met.** For `h < n` the promises for the two
bits are disjoint and the algorithm that queries the whole cube and outputs the majority is
correct; for instance `m = 1`, `h = 4`, `n = 5` satisfy `m ≥ 1` and `h - ⌈log₂ m⌉ ≥ 4`. -/
theorem oracle_query_lower_bound_satisfiable {n m h : ℕ} (hhn : h < n) :
    ∃ t : Ball.DTree n (ZMod 2) (ZMod 2), ∀ f b, Ball.Promise m h f b → t.run f = b := by
  refine ⟨queryAll (fun g => Ball.majority g univ) (univ : Finset (Ball.Cube n)).toList 0,
    fun f b hf => ?_⟩
  rw [run_queryAll_univ]
  apply Ball.majority_eq_of_lt
  rw [Finset.inter_univ, Finset.card_univ, card_cube]
  have h1 := hf.2
  have h2 : 2 * 2 ^ h ≤ 2 ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hhn
  omega

theorem oracle_query_lower_bound_instance : 1 ≤ 1 ∧ 4 ≤ 4 - Nat.clog 2 1 ∧ 4 < 5 := by
  simp

/-- **The hypotheses of the selector version of Proposition `oracle` can be met** for `h < n`:
query the whole cube and output a least frequent label. -/
theorem oracle_query_lower_bound_selector_satisfiable {n m h : ℕ} (hhn : h < n)
    (π : Fin 3 → ZMod 2) :
    ∃ t : Ball.DTree n (Fin 3) (Fin 3), ∀ F : Ball.Cube n → Fin 3,
      Ball.IsFlatParity m (fun x => π (F x)) →
      2 ^ h ≤ (univ.filter fun x => F x ≠ t.run F).card := by
  refine ⟨queryAll (fun g => Ball.leastFrequent g) (univ : Finset (Ball.Cube n)).toList
    fun _ => 0, fun F _ => ?_⟩
  rw [run_queryAll_univ]
  have h1 := Ball.leastFrequent_spec F
  have h2 : 2 * 2 ^ h ≤ 2 ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hhn
  omega

/-- **The hypothesis of the rate after Proposition `oracle` can be met** for `α < 1` and `n ≥ 2`
(then `⌊n^α⌋ < n`). -/
theorem oracle_query_rate_satisfiable {c α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ t : Ball.DTree n (ZMod 2) (ZMod 2),
      ∀ f b, Ball.Promise ⌊(n : ℝ) ^ c⌋₊ ⌊(n : ℝ) ^ α⌋₊ f b → t.run f = b := by
  apply oracle_query_lower_bound_satisfiable
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) ^ α < n := by
    calc (n : ℝ) ^ α < (n : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1 hα1
      _ = n := Real.rpow_one _
  exact (Nat.floor_lt (by positivity)).mpr hlt

/-- **The finite condition (`finite`) of Corollary `selector` can be met**: the box example
`n = 12`, `h = 3`, `m = 5`, `k = 3` (`2 · 5 · D(5,3) = 260 < 299 = D(12,3)`). -/
theorem three_label_selector_satisfiable :
    3 + 3 ≤ 12 ∧ 2 * 5 * Ball.D (3 + 3 - 1) 3 < Ball.D 12 3 := by
  refine ⟨by norm_num, ?_⟩
  rw [show 3 + 3 - 1 = 5 by rfl, Ball.D_5_3, Ball.D_12_3]
  norm_num

/-- **The hypotheses of Corollary `labels` can be met** for every finite field and `n ≥ 3`
(with `h = 1`): a constant labelling with `B = ∅`, of rank fraction `0`. -/
theorem critical_degree_labels_satisfiable (a k : ℕ) (F : Type u) [Field F] [Fintype F] {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (Φ : (Fin n → F) → Fin 3) (π : Fin 3 → ZMod 2) (B : Set (Fin n → F))
      (P : (Fin n → F) → F), (∃ i j, π i ≠ π j) ∧ 1 ≤ n ∧
      4 ≤ (Fintype.card F : ℝ) ^ (n - 1) ∧ Small.rhok k B ≤ 1 / 8 ∧
      Small.IsPolyFn ((Fintype.card F - 1) * (n - 1) + a) P ∧
      ∀ x, x ∉ B → bitF (π (Φ x)) = P x := by
  refine ⟨fun _ => 0, ![0, 1, 1], ∅, fun _ => 0, ⟨0, 1, by decide⟩, by omega, ?_, ?_,
    Small.IsPolyFn.const _, fun x _ => by simp⟩
  · have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (Fintype.card F : ℝ) ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hq _
  · rw [Small.rhok, Small.Vk, Set.image_empty, Submodule.span_empty, finrank_bot]
    norm_num

/-- **The coins of the estimator can be identified with the suffix output** of
`first_reduction_suffix` when `m = 3N(n+6)`. -/
theorem first_reduction_coins_exist (n N : ℕ) :
    Nonempty ((Fin (3 * N * (n + 6)) → Limits.F2) ≃ (Fin 3 → Fin N → Limits.Trip n)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [show (2 : ℕ) ^ 3 * 2 ^ 3 = 2 ^ 6 by norm_num, ← pow_add, ← pow_mul, ← pow_mul]
  congr 1
  ring

end Quant
