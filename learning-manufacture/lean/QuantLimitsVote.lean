import QuantLimitsSketch

/-! # Limits of voting: one shared test, unanimous on the ball and rare off it

Section "A majority can fail with one shared test" (label `vote`), Theorem `negative`, part 2.

The prefix seed is `σ = ((A, c), a, b)`: a binary `ℓ × d` Toeplitz matrix `A` and a shift
`c ∈ 𝔽₂^ℓ` (index `i` goes to bin `A·bits(i) + c`, `q = 2^ℓ` bins), and two field elements
`a, b ∈ K`. Bit `t < s` of bin `B` is `Y_{B,t} = ⟨b, ∑_{i ∈ B} x_i a^{si+t}⟩`. The shared test `T`
accepts iff at most `k` bins are nonzero; it is a `⊕∘AND∘⊕` circuit with at most `D(q,k)` gates
(`QuantLimitsBins`).

* `pre_linear`: every prefix map is `𝔽₂`-linear in `x`;
* `vote_ball`: on the Hamming ball `wt x ≤ k` every vote is one;
* `vote_off_ball`: if `wt x > k`, `n ≤ 2^d`, `1000·C(k+1,2) ≤ 2^ℓ`, `1000(k+1) ≤ 2^s` and
  `1000·2^{qs}·n·s ≤ |K|`, then at most a `3/1000` fraction of the prefix seeds vote one
  (collision `C(k+1,2)/q`, rank loss `1/1000`, a zero sketch `(k+1)2^{-s}`).
-/

namespace Quant.Limits
open Finset

/-- Hash seeds: Toeplitz diagonals and shift. -/
abbrev HSeed (ℓ d : ℕ) := (Fin (ℓ + d - 1) → F2) × (Fin ℓ → F2)

/-- The bin of index `i` under a hash seed. -/
def bin {ℓ d : ℕ} (p : HSeed ℓ d) (i : ℕ) : Fin ℓ → F2 := hash p.1 p.2 i

section vote
variable {K : Type*} [Field K] [Algebra F2 K]
  {ι : Type*} [Fintype ι] (bK : Module.Basis ι F2 K)

/-- The prefix map for the seed `σ = (p, a, b)`: bit `t` of bin `B` is
`⟨b, ∑_{bin(i) = B} x_i a^{si+t}⟩`. -/
def pre {ℓ d : ℕ} (s : ℕ) (σ : HSeed ℓ d × K × K) {n : ℕ} (x : Fin n → F2) :
    (Fin ℓ → F2) → Fin s → F2 :=
  fun B t => ip bK σ.2.2 (coef (bin σ.1) s x σ.2.1 B t)

/-- The vote of seed `σ` at `x`: the shared bin test applied to the prefix. -/
noncomputable def vote {ℓ d : ℕ} (s k : ℕ) (σ : HSeed ℓ d × K × K) {n : ℕ} (x : Fin n → F2) : F2 :=
  (binTest (Fin ℓ → F2) s k).eval (pre bK s σ x)

/-- Each prefix map is linear in the input. -/
theorem pre_linear {ℓ d : ℕ} (s : ℕ) (σ : HSeed ℓ d × K × K) {n : ℕ} (x y : Fin n → F2)
    (c : F2) : pre bK s σ (x + c • y) = pre bK s σ x + c • pre bK s σ y := by
  funext B t
  simp only [pre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ip_smul_right, ← ip_add_right]
  congr 1
  simp only [coef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  split_ifs <;> simp [add_smul, mul_smul]

/-- A nonzero bin is occupied. -/
theorem occupied_of_pre_ne_zero {ℓ d : ℕ} (s : ℕ) (σ : HSeed ℓ d × K × K) {n : ℕ}
    (x : Fin n → F2) {B : Fin ℓ → F2} (hB : pre bK s σ x B ≠ 0) : Occupied (bin σ.1) x B := by
  by_contra hocc
  apply hB
  funext t
  have : coef (bin σ.1) s x σ.2.1 B t = 0 := by
    apply sum_eq_zero; intro i _
    split_ifs with h
    · have : x i = 0 := by by_contra hx; exact hocc ⟨i, h, hx⟩
      simp [this]
    · rfl
  simp [pre, this, ip]

/-- **Unanimity on the ball**: every vote at an input of weight at most `k` is one. -/
theorem vote_ball {ℓ d : ℕ} (s k : ℕ) (σ : HSeed ℓ d × K × K) {n : ℕ} (x : Fin n → F2)
    (hx : wt x ≤ k) : vote bK s k σ x = 1 := by
  rw [vote, binTest_eval, ite_eq_left]
  calc (nzBins (pre bK s σ x)).card
      ≤ ((univ.filter fun i : Fin n => x i ≠ 0).image fun i : Fin n => bin σ.1 i).card := by
        apply card_le_card
        intro B hB
        simp only [nzBins, mem_filter, mem_univ, true_and] at hB
        obtain ⟨i, hi, hxi⟩ := occupied_of_pre_ne_zero bK s σ x hB
        simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨i, hxi, hi⟩
    _ ≤ wt x := card_image_le
    _ ≤ k := hx

variable [Fintype K] [DecidableEq K]

/-- Extending a dependence by zero: `bad` is monotone in the index set. -/
theorem bad_mono {n s : ℕ} {β : Type*} [DecidableEq β] (h : ℕ → β) (x : Fin n → F2)
    {J J' : Finset (β × Fin s)} (hJ : J' ⊆ J) : bad (K := K) h x J' ⊆ bad h x J := by
  intro a ha
  simp only [bad, mem_filter, mem_univ, true_and] at ha ⊢
  obtain ⟨φ', hφ', h0⟩ := ha
  classical
  let ψ : β × Fin s → F2 := fun j => if hj : j ∈ J' then φ' ⟨j, hj⟩ else 0
  refine ⟨fun j => ψ j.1, ?_, ?_⟩
  · intro h1
    apply hφ'
    funext j
    have := congrFun h1 ⟨j.1, hJ j.2⟩
    simpa [ψ, j.2] using this
  · rw [← h0]
    rw [sum_coe_sort J (fun j => ψ j • coef h s x a j.1 j.2),
      ← sum_subset hJ (fun j _ hj => by simp [ψ, hj])]
    rw [← sum_coe_sort J' (fun j => ψ j • coef h s x a j.1 j.2)]
    apply sum_congr rfl
    intro j _
    simp [ψ, j.2]

/-- A collision among the chosen ones. -/
def Coll {ℓ d n : ℕ} (S : Finset (Fin n)) (p : HSeed ℓ d) : Prop :=
  ∃ i ∈ S, ∃ i' ∈ S, i ≠ i' ∧ bin p i = bin p i'

open Classical in
theorem card_coll_le {ℓ d n : ℕ} (hn : n ≤ 2 ^ d) (S : Finset (Fin n)) :
    #{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ ≤ (#S).choose 2 * (2 ^ (ℓ + d - 1) * 2 ^ ℓ) := by
  classical
  have hsub : (univ.filter fun p : HSeed ℓ d => Coll S p) ⊆ (S.powersetCard 2).biUnion
      fun t => univ.filter fun p : HSeed ℓ d => ∀ i ∈ t, ∀ i' ∈ t, bin p i = bin p i' := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨i, hi, i', hi', hne, he⟩ := hp.2
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨{i, i'}, ⟨?_, card_pair hne⟩, ?_⟩
    · intro j hj; simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> assumption
    · intro j hj j' hj'
      simp only [mem_insert, mem_singleton] at hj hj'
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [he]
  have hterm : ∀ t ∈ S.powersetCard 2,
      #(univ.filter fun p : HSeed ℓ d => ∀ i ∈ t, ∀ i' ∈ t, bin p i = bin p i') * 2 ^ ℓ =
        2 ^ (ℓ + d - 1) * 2 ^ ℓ := by
    intro t ht
    obtain ⟨i, i', hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    have hi : (i : ℕ) < 2 ^ d := lt_of_lt_of_le i.2 hn
    have hi' : (i' : ℕ) < 2 ^ d := lt_of_lt_of_le i'.2 hn
    rw [← hash_collide hi hi' (fun h => hne (Fin.ext h))]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, bin]
    constructor
    · intro h; exact h i (Or.inl rfl) i' (Or.inr rfl)
    · intro h j hj j' hj'
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp [h]
  calc #{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ
      ≤ (∑ t ∈ S.powersetCard 2,
          #(univ.filter fun p : HSeed ℓ d => ∀ i ∈ t, ∀ i' ∈ t, bin p i = bin p i')) * 2 ^ ℓ := by
        apply Nat.mul_le_mul_right
        convert (card_le_card hsub).trans card_biUnion_le
    _ = ∑ t ∈ S.powersetCard 2, 2 ^ (ℓ + d - 1) * 2 ^ ℓ := by
        rw [sum_mul]; exact sum_congr rfl hterm
    _ = (#S).choose 2 * (2 ^ (ℓ + d - 1) * 2 ^ ℓ) := by
        rw [sum_const, card_powersetCard, smul_eq_mul]

/-- The (bin, bit) pairs of the bins of the chosen ones. -/
def chosenPairs {ℓ d n : ℕ} (s : ℕ) (S : Finset (Fin n)) (p : HSeed ℓ d) :
    Finset ((Fin ℓ → F2) × Fin s) :=
  (S.image fun i : Fin n => bin p i) ×ˢ univ

/-- For a fixed hash seed and `a` outside `bad`, few `b` give a zero bin among the chosen. -/
theorem card_zero_bin_le {ℓ d n : ℕ} (s : ℕ) (S : Finset (Fin n)) (p : HSeed ℓ d) (x : Fin n → F2)
    (a : K) (ha : a ∉ bad (bin p) x (chosenPairs s S p)) :
    #{b : K | ∃ i ∈ S, pre bK s (p, a, b) x (bin p i) = 0} * 2 ^ s ≤ #S * Fintype.card K := by
  classical
  have hsub : (univ.filter fun b : K => ∃ i ∈ S, pre bK s (p, a, b) x (bin p i) = 0) ⊆
      S.biUnion fun i => univ.filter fun b : K => pre bK s (p, a, b) x (bin p i) = 0 := by
    intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]; exact hb
  have hone : ∀ i ∈ S, #(univ.filter fun b : K => pre bK s (p, a, b) x (bin p i) = 0) * 2 ^ s =
      Fintype.card K := by
    intro i hi
    let J' : Finset ((Fin ℓ → F2) × Fin s) := {bin p i} ×ˢ univ
    have hJ' : J' ⊆ chosenPairs s S p := by
      intro j hj
      simp only [J', mem_product, mem_singleton, mem_univ, and_true] at hj
      simp only [chosenPairs, mem_product, mem_image, mem_univ, and_true]
      exact ⟨i, hi, hj.symm⟩
    have hcard : #J' = s := by simp [J']
    have := sketch_uniform bK (bin p) x J' (fun h => ha (bad_mono (bin p) x hJ' h)) 0
    rw [hcard] at this
    rw [← this]
    congr 2
    ext b
    simp only [mem_filter, mem_univ, true_and, Pi.zero_apply]
    constructor
    · intro h j
      have hj := j.2
      simp only [J', mem_product, mem_singleton, mem_univ, and_true] at hj
      have := congrFun h j.1.2
      simp only [pre, Pi.zero_apply] at this
      rw [hj]; exact this
    · intro h
      funext t
      exact h ⟨(bin p i, t), by simp [J']⟩
  calc #{b : K | ∃ i ∈ S, pre bK s (p, a, b) x (bin p i) = 0} * 2 ^ s
      ≤ (∑ i ∈ S, #(univ.filter fun b : K => pre bK s (p, a, b) x (bin p i) = 0)) * 2 ^ s := by
        apply Nat.mul_le_mul_right
        convert (card_le_card hsub).trans card_biUnion_le
    _ = #S * Fintype.card K := by
        rw [sum_mul, sum_congr rfl hone, sum_const, smul_eq_mul]

/-- **The vote margin off the ball** (Theorem `negative`, part 2, prefix part): if `x` has more
than `k` ones, at most a `3/1000` fraction of the prefix seeds vote one. -/
theorem vote_off_ball {ℓ d s k n : ℕ} (x : Fin n → F2) (hx : k < wt x) (hn : n ≤ 2 ^ d)
    (hℓ : 1000 * (k + 1).choose 2 ≤ 2 ^ ℓ) (hs : 1000 * (k + 1) ≤ 2 ^ s)
    (hK : 1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K) :
    1000 * #{σ : HSeed ℓ d × K × K | vote bK s k σ x = 1} ≤
      3 * Fintype.card (HSeed ℓ d × K × K) := by
  classical
  -- choose `k+1` ones
  obtain ⟨S, hSx, hS⟩ := exists_subset_card_eq (s := univ.filter fun i : Fin n => x i ≠ 0)
    (n := k + 1) (by unfold wt at hx; omega)
  have hSone : ∀ i ∈ S, x i ≠ 0 := fun i hi => by simpa using hSx hi
  set P := Fintype.card (HSeed ℓ d)
  set Q := Fintype.card K
  have hq : k + 1 ≤ 2 ^ ℓ := by
    have : k + 1 ≤ 1000 * (k + 1) := by omega
    have h2 : (k + 1).choose 2 * 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact Nat.one_le_two_pow
    · nlinarith
  -- the per-seed bound
  have hJcard : ∀ p : HSeed ℓ d, #(chosenPairs s S p) ≤ 2 ^ ℓ * s := by
    intro p
    simp only [chosenPairs, card_product, card_univ, Fintype.card_fin]
    apply Nat.mul_le_mul_right
    exact card_image_le.trans (hS ▸ hq)
  have hocc : ∀ p : HSeed ℓ d, ∀ j ∈ chosenPairs s S p, Occupied (bin p) x j.1 := by
    intro p j hj
    simp only [chosenPairs, mem_product, mem_image, mem_univ, and_true] at hj
    obtain ⟨i, hi, he⟩ := hj
    exact ⟨i, he, hSone i hi⟩
  have hbad : ∀ p : HSeed ℓ d, 1000 * #(bad (K := K) (bin p) x (chosenPairs s S p)) ≤ Q := by
    intro p
    calc 1000 * #(bad (K := K) (bin p) x (chosenPairs s S p))
        ≤ 1000 * (2 ^ #(chosenPairs s S p) * (s * n)) :=
          Nat.mul_le_mul_left _ (card_bad_le _ _ _ (hocc p))
      _ ≤ 1000 * (2 ^ (2 ^ ℓ * s) * (s * n)) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_right two_pos (hJcard p)
      _ ≤ Q := le_trans (le_of_eq (by ring)) hK
  -- per (p, a) bound on the number of `b`
  have hpa : ∀ p : HSeed ℓ d, ∀ a : K,
      #{b : K | vote bK s k (p, a, b) x = 1} * 2 ^ s ≤
        (if Coll S p then Q * 2 ^ s else 0) +
        (if a ∈ bad (bin p) x (chosenPairs s S p) then Q * 2 ^ s else 0) + (k + 1) * Q := by
    intro p a
    by_cases hc : Coll S p
    · rw [ite_eq_left hc]
      have : #{b : K | vote bK s k (p, a, b) x = 1} ≤ Q := card_le_univ _
      exact (Nat.mul_le_mul_right _ this).trans
        (by apply Nat.le_add_right_of_le; apply Nat.le_add_right)
    by_cases hb : a ∈ bad (bin p) x (chosenPairs s S p)
    · rw [ite_eq_left hb]
      have : #{b : K | vote bK s k (p, a, b) x = 1} ≤ Q := card_le_univ _
      exact (Nat.mul_le_mul_right _ this).trans
        (by apply Nat.le_add_right_of_le; apply Nat.le_add_left)
    rw [ite_eq_right hc, ite_eq_right hb, zero_add, zero_add]
    calc #{b : K | vote bK s k (p, a, b) x = 1} * 2 ^ s
        ≤ #{b : K | ∃ i ∈ S, pre bK s (p, a, b) x (bin p i) = 0} * 2 ^ s := by
          apply Nat.mul_le_mul_right
          apply card_le_card
          intro b hvote
          simp only [mem_filter, mem_univ, true_and] at hvote ⊢
          by_contra hall
          push Not at hall
          rw [vote, binTest_eval] at hvote
          split_ifs at hvote with hle
          · apply absurd hle
            push Not
            calc k < #(S.image fun i : Fin n => bin p i) := by
                  rw [card_image_of_injOn]; · omega
                  intro i hi i' hi' he
                  by_contra hne; exact hc ⟨i, hi, i', hi', hne, he⟩
              _ ≤ (nzBins (pre bK s (p, a, b) x)).card := by
                  apply card_le_card
                  intro B hB
                  simp only [mem_image] at hB
                  obtain ⟨i, hi, rfl⟩ := hB
                  simp only [nzBins, mem_filter, mem_univ, true_and]
                  exact hall i hi
          · exact absurd hvote (by decide)
      _ ≤ #S * Q := card_zero_bin_le bK s S p x a hb
      _ = (k + 1) * Q := by rw [hS]
  -- sum over seeds
  have hsplit : #{σ : HSeed ℓ d × K × K | vote bK s k σ x = 1} =
      ∑ p : HSeed ℓ d, ∑ a : K, #{b : K | vote bK s k (p, a, b) x = 1} := by
    rw [card_prod_filter]
    apply sum_congr rfl; intro p _
    rw [card_prod_filter]
  have hcoll := card_coll_le (ℓ := ℓ) hn S
  rw [hS] at hcoll
  have hP : P = 2 ^ (ℓ + d - 1) * 2 ^ ℓ := by
    simp [P, Fintype.card_prod, ZMod.card]
  have hsum : (∑ p : HSeed ℓ d, ∑ a : K, #{b : K | vote bK s k (p, a, b) x = 1}) * 2 ^ s ≤
      #{p : HSeed ℓ d | Coll S p} * (Q * (Q * 2 ^ s)) +
      (∑ p : HSeed ℓ d, #(bad (K := K) (bin p) x (chosenPairs s S p))) * (Q * 2 ^ s) +
      P * (Q * ((k + 1) * Q)) := by
    rw [sum_mul]
    calc ∑ p : HSeed ℓ d, (∑ a : K, #{b : K | vote bK s k (p, a, b) x = 1}) * 2 ^ s
        ≤ ∑ p : HSeed ℓ d, ∑ a : K, ((if Coll S p then Q * 2 ^ s else 0) +
          (if a ∈ bad (bin p) x (chosenPairs s S p) then Q * 2 ^ s else 0) + (k + 1) * Q) := by
          apply sum_le_sum; intro p _; rw [sum_mul]; exact sum_le_sum fun a _ => hpa p a
      _ = #{p : HSeed ℓ d | Coll S p} * (Q * (Q * 2 ^ s)) +
          (∑ p : HSeed ℓ d, #(bad (K := K) (bin p) x (chosenPairs s S p))) * (Q * 2 ^ s) +
          P * (Q * ((k + 1) * Q)) := by
          simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
          rw [card_filter, sum_mul]
          congr 1
          · congr 1
            · apply sum_congr rfl; intro p _
              split_ifs <;> simp [Q]
            · rw [sum_mul]; apply sum_congr rfl; intro p _
              rw [← sum_filter, sum_const, smul_eq_mul]
              congr 1
              congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
  have hbadsum : 1000 * (∑ p : HSeed ℓ d, #(bad (K := K) (bin p) x (chosenPairs s S p))) ≤ P * Q := by
    rw [mul_sum]
    calc ∑ p : HSeed ℓ d, 1000 * #(bad (K := K) (bin p) x (chosenPairs s S p))
        ≤ ∑ _p : HSeed ℓ d, Q := sum_le_sum fun p _ => hbad p
      _ = P * Q := by simp [P]
  have hcard : Fintype.card (HSeed ℓ d × K × K) = P * (Q * Q) := by
    simp [P, Q, Fintype.card_prod]
  rw [hsplit, hcard]
  -- final arithmetic
  have hpos : 0 < 2 ^ ℓ * 2 ^ s := by positivity
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ ℓ * 2 ^ s) _ hpos
  have e1 : 1000 * #{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ ≤ 2 ^ ℓ * P := by
    calc 1000 * #{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ = 1000 * (#{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ) := by ring
      _ ≤ 1000 * ((k + 1).choose 2 * P) := Nat.mul_le_mul_left _ (hP ▸ hcoll)
      _ = 1000 * (k + 1).choose 2 * P := by ring
      _ ≤ 2 ^ ℓ * P := Nat.mul_le_mul_right _ hℓ
  have e3 : 1000 * (k + 1) * (P * Q * Q) ≤ 2 ^ s * (P * Q * Q) := Nat.mul_le_mul_right _ hs
  calc 1000 * (∑ p : HSeed ℓ d, ∑ a : K, #{b : K | vote bK s k (p, a, b) x = 1}) * (2 ^ ℓ * 2 ^ s)
      = 1000 * 2 ^ ℓ * ((∑ p : HSeed ℓ d, ∑ a : K, #{b : K | vote bK s k (p, a, b) x = 1}) * 2 ^ s) := by
        ring
    _ ≤ 1000 * 2 ^ ℓ * (#{p : HSeed ℓ d | Coll S p} * (Q * (Q * 2 ^ s)) +
        (∑ p : HSeed ℓ d, #(bad (K := K) (bin p) x (chosenPairs s S p))) * (Q * 2 ^ s) +
        P * (Q * ((k + 1) * Q))) := Nat.mul_le_mul_left _ hsum
    _ = (1000 * #{p : HSeed ℓ d | Coll S p} * 2 ^ ℓ) * (Q * Q * 2 ^ s) +
        (1000 * (∑ p : HSeed ℓ d, #(bad (K := K) (bin p) x (chosenPairs s S p)))) * (2 ^ ℓ * Q * 2 ^ s) +
        (1000 * (k + 1) * (P * Q * Q)) * 2 ^ ℓ := by ring
    _ ≤ (2 ^ ℓ * P) * (Q * Q * 2 ^ s) + (P * Q) * (2 ^ ℓ * Q * 2 ^ s) +
        (2 ^ s * (P * Q * Q)) * 2 ^ ℓ := by
        gcongr
    _ = 3 * (P * (Q * Q)) * (2 ^ ℓ * 2 ^ s) := by ring

end vote

end Quant.Limits
