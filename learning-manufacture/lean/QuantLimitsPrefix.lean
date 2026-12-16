import QuantLimitsVote

/-! # Completing the linear extractor: uniformity of the prefix

Section "Uniformity of the prefix" (label `ext`) of the note.

* `card_empty_bin_le`: for `x` of weight `w` and any bin `β`, Chebyshev with the pairwise
  independence of Toeplitz labels gives `#{p : β empty}·w ≤ (q-1)·#p`; a union bound over the
  `q` bins gives `#{p : some bin empty}·w ≤ q(q-1)·#p` (the note: probability at most `q²/w`);
* `prefix_close`: if moreover `w ≥ 1000 q²` and `1000·2^{qs}·n·s ≤ |K|`, then for every test
  `g` with values in `[0,1]` on the prefix space,
  `|E_σ g(Y_σ(x)) - E_U g(U)| ≤ 2/1000` (empty bin `1/1000`, rank loss `1/1000`);
* `card_ball_le`: at most `D(n,r)` inputs have weight at most `r`;
* `prefix_joint`: jointly with an arbitrary source and an arbitrary independently seeded suffix,
  replacing the prefix by uniform bits changes the expectation of any `[0,1]` test by at most
  `2/1000` plus the source mass of the inputs of weight below `1000 q²`.
-/

namespace Quant.Limits
open Finset

section cheb
variable {ℓ d n : ℕ}

instance {β : Type*} [DecidableEq β] {n : ℕ} (h : ℕ → β) (x : Fin n → F2) :
    DecidablePred (Occupied h x) := fun B => by unfold Occupied; infer_instance

/-- The number of ones of `x` hashed into bin `β`. -/
def load (p : HSeed ℓ d) (x : Fin n → F2) (β : Fin ℓ → F2) : ℕ :=
  #{i : Fin n | x i ≠ 0 ∧ bin p i = β}

theorem occupied_iff_load (p : HSeed ℓ d) (x : Fin n → F2) (β : Fin ℓ → F2) :
    Occupied (bin p) x β ↔ load p x β ≠ 0 := by
  simp only [Occupied, load, ne_eq, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff,
    not_forall, not_not]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, by tauto⟩
  · rintro ⟨i, h⟩; exact ⟨i, by tauto⟩

theorem sum_load (x : Fin n → F2) (β : Fin ℓ → F2) :
    ∑ p : HSeed ℓ d, load p x β = wt x * 2 ^ (ℓ + d - 1) := by
  simp only [load]
  rw [show (∑ p : HSeed ℓ d, #{i : Fin n | x i ≠ 0 ∧ bin p i = β}) =
      ∑ i ∈ univ.filter (fun i : Fin n => x i ≠ 0), #{p : HSeed ℓ d | bin p i = β} by
    simp only [card_filter]
    rw [sum_comm]
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    split_ifs with h <;> simp [h]]
  have hs : ∀ i : Fin n, #{p : HSeed ℓ d | bin p i = β} = 2 ^ (ℓ + d - 1) :=
    fun i => hash_single (d := d) i β
  rw [sum_congr rfl (fun i _ => hs i)]
  simp [wt]

theorem sum_load_sq (hn : n ≤ 2 ^ d) (x : Fin n → F2) (β : Fin ℓ → F2) :
    (∑ p : HSeed ℓ d, load p x β ^ 2) * 2 ^ ℓ =
      wt x * 2 ^ (ℓ + d - 1) * (2 ^ ℓ + wt x - 1) := by
  set S := univ.filter (fun i : Fin n => x i ≠ 0)
  have hwt : wt x = #S := rfl
  have h1 : ∀ p : HSeed ℓ d, load p x β ^ 2 =
      ∑ i ∈ S, ∑ i' ∈ S, if bin p i = β ∧ bin p i' = β then 1 else 0 := by
    intro p
    have : load p x β = ∑ i ∈ S, if bin p i = β then 1 else 0 := by
      simp only [load, S, sum_filter, card_filter]
      apply sum_congr rfl; intro i _; by_cases h : x i ≠ 0 <;> simp [h]
    rw [this, sq, sum_mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro i' _
    by_cases a : bin p i = β <;> by_cases b : bin p i' = β <;> simp [a, b]
  simp only [h1]
  rw [sum_comm, sum_mul]
  have h2 : ∀ i ∈ S, (∑ p : HSeed ℓ d, ∑ i' ∈ S,
      (if bin p i = β ∧ bin p i' = β then 1 else 0 : ℕ)) * 2 ^ ℓ =
      2 ^ (ℓ + d - 1) * (2 ^ ℓ + wt x - 1) := by
    intro i hi
    rw [sum_comm, sum_mul, ← add_sum_erase S _ hi]
    have hdiag : (∑ p : HSeed ℓ d, (if bin p i = β ∧ bin p i = β then 1 else 0 : ℕ)) =
        2 ^ (ℓ + d - 1) := by
      simp only [and_self, ← card_filter]; exact hash_single (d := d) i β
    have hoff : ∀ i' ∈ S.erase i, (∑ p : HSeed ℓ d,
        (if bin p i = β ∧ bin p i' = β then 1 else 0 : ℕ)) * 2 ^ ℓ = 2 ^ (ℓ + d - 1) := by
      intro i' hi'
      rw [← card_filter]
      exact hash_pair (lt_of_lt_of_le i.2 hn) (lt_of_lt_of_le i'.2 hn)
        (fun h => (ne_of_mem_erase hi') (Fin.ext h).symm) β β
    rw [hdiag, sum_congr rfl hoff, sum_const, card_erase_of_mem hi, smul_eq_mul, ← hwt]
    obtain ⟨w', hw'⟩ : ∃ w', wt x = w' + 1 :=
      ⟨wt x - 1, by have := card_pos.mpr ⟨i, hi⟩; rw [hwt]; omega⟩
    rw [hw', show 2 ^ ℓ + (w' + 1) - 1 = 2 ^ ℓ + w' by rw [← add_assoc, Nat.add_sub_cancel],
      Nat.add_sub_cancel]
    ring
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, ← hwt]
  ring

/-- **Chebyshev for one bin**: `#{p : β empty}·w ≤ (q-1)·#p`, `q = 2^ℓ`. -/
theorem card_empty_bin (hn : n ≤ 2 ^ d) (x : Fin n → F2) (β : Fin ℓ → F2) :
    #{p : HSeed ℓ d | load p x β = 0} * wt x ≤ (2 ^ ℓ - 1) * Fintype.card (HSeed ℓ d) := by
  set w := wt x
  set R := 2 ^ (ℓ + d - 1)
  set q := 2 ^ ℓ
  have hP : Fintype.card (HSeed ℓ d) = R * q := by simp [R, q, Fintype.card_prod, ZMod.card]
  have hq : 1 ≤ q := Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos w with hw | hw
  · rw [hw]; simp
  -- the centered second moment in `ℤ`
  have hmom : (∑ p : HSeed ℓ d, ((q : ℤ) * load p x β - w) ^ 2) = (w : ℤ) * R * q * (q - 1) := by
    have e1 := sum_load (d := d) x β
    have e2 := sum_load_sq hn x β
    have e1' : (∑ p : HSeed ℓ d, (load p x β : ℤ)) = w * R := by exact_mod_cast e1
    have e2' : (∑ p : HSeed ℓ d, (load p x β : ℤ) ^ 2) * q = w * R * (q + w - 1) := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) e2
      have hc : ((2 ^ ℓ + w - 1 : ℕ) : ℤ) = (q : ℤ) + w - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast [q]; ring
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h
      rw [hc] at h
      simpa [q, R, w] using h
    have : ∀ p : HSeed ℓ d, ((q : ℤ) * load p x β - w) ^ 2 =
        (q : ℤ) ^ 2 * (load p x β : ℤ) ^ 2 - 2 * q * w * load p x β + w ^ 2 := by intro p; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, hP,
      nsmul_eq_mul]
    rw [e1']
    have : (q : ℤ) ^ 2 * ∑ p : HSeed ℓ d, (load p x β : ℤ) ^ 2 =
        q * ((∑ p : HSeed ℓ d, (load p x β : ℤ) ^ 2) * q) := by ring
    rw [this, e2']
    push_cast
    ring
  have hlow : (#{p : HSeed ℓ d | load p x β = 0} : ℤ) * w ^ 2 ≤
      ∑ p : HSeed ℓ d, ((q : ℤ) * load p x β - w) ^ 2 := by
    calc (#{p : HSeed ℓ d | load p x β = 0} : ℤ) * w ^ 2
        = ∑ p ∈ univ.filter (fun p : HSeed ℓ d => load p x β = 0),
            ((q : ℤ) * load p x β - w) ^ 2 := by
          rw [sum_congr rfl (fun p hp => by
            rw [(mem_filter.mp hp).2]; simp : ∀ p ∈ univ.filter (fun p : HSeed ℓ d =>
              load p x β = 0), ((q : ℤ) * load p x β - w) ^ 2 = (w : ℤ) ^ 2)]
          simp
      _ ≤ ∑ p : HSeed ℓ d, ((q : ℤ) * load p x β - w) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [hmom] at hlow
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  have : (#{p : HSeed ℓ d | load p x β = 0} : ℤ) * w ≤ R * q * (q - 1) := by
    have h := hlow
    have : (#{p : HSeed ℓ d | load p x β = 0} : ℤ) * w * w ≤ R * q * (q - 1) * w := by
      nlinarith
    exact le_of_mul_le_mul_right this hw'
  rw [hP]
  have h3 : ((#{p : HSeed ℓ d | load p x β = 0} * w : ℕ) : ℤ) ≤ (((q - 1) * (R * q) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hq]
    linarith [this, show ((q : ℤ) - 1) * (R * q) = R * q * (q - 1) by ring]
  exact_mod_cast h3

/-- **Some bin is empty with probability at most `q²/w`.** -/
theorem card_some_empty (hn : n ≤ 2 ^ d) (x : Fin n → F2) :
    #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * wt x ≤
      2 ^ ℓ * 2 ^ ℓ * Fintype.card (HSeed ℓ d) := by
  classical
  have hsub : (univ.filter fun p : HSeed ℓ d => ∃ β, ¬ Occupied (bin p) x β) ⊆
      (univ : Finset (Fin ℓ → F2)).biUnion fun β => univ.filter fun p => load p x β = 0 := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, occupied_iff_load, not_not] at hp
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact hp
  calc #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * wt x
      ≤ (∑ β : Fin ℓ → F2, #{p : HSeed ℓ d | load p x β = 0}) * wt x := by
        apply Nat.mul_le_mul_right
        exact (card_le_card hsub).trans card_biUnion_le
    _ = ∑ β : Fin ℓ → F2, #{p : HSeed ℓ d | load p x β = 0} * wt x := sum_mul _ _ _
    _ ≤ ∑ _β : Fin ℓ → F2, (2 ^ ℓ - 1) * Fintype.card (HSeed ℓ d) :=
        sum_le_sum fun β _ => card_empty_bin hn x β
    _ ≤ 2 ^ ℓ * 2 ^ ℓ * Fintype.card (HSeed ℓ d) := by
        simp only [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          smul_eq_mul]
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end cheb

section close
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K]
  {ι : Type*} [Fintype ι] (bK : Module.Basis ι F2 K)

/-- All (bin, bit) pairs. -/
def allPairs (ℓ s : ℕ) : Finset ((Fin ℓ → F2) × Fin s) := univ

/-- **The prefix is exactly uniform for a good `(p,a)`**: if all bins are occupied and the
coefficients have full rank, every prefix value is attained by `|K|/2^{qs}` values of `b`. -/
theorem prefix_uniform_good {ℓ d s n : ℕ} (p : HSeed ℓ d) (a : K) (x : Fin n → F2)
    (ha : a ∉ bad (bin p) x (allPairs ℓ s)) (y : (Fin ℓ → F2) → Fin s → F2) :
    #{b : K | pre bK s (p, a, b) x = y} * 2 ^ (2 ^ ℓ * s) = Fintype.card K := by
  have := sketch_uniform bK (bin p) x (allPairs ℓ s) ha (fun j => y j.1.1 j.1.2)
  have hc : #(allPairs ℓ s) = 2 ^ ℓ * s := by
    simp [allPairs, ZMod.card]
  rw [hc] at this
  rw [← this]
  congr 2
  ext b
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h j; rw [← h]; rfl
  · intro h; funext B t; exact h ⟨(B, t), by simp [allPairs]⟩

/-- **Prefix uniformity** (Section `ext`): for an input of weight `w ≥ 1000 q²`, the prefix law is
within `2/1000` of uniform, tested against any `[0,1]`-valued function. In cleared form:
`|2^{qs} ∑_σ g(Y_σ x) - #σ · ∑_y g(y)| ≤ (2/1000)·#σ·2^{qs}`. -/
theorem prefix_close {ℓ d s n : ℕ} (x : Fin n → F2) (hn : n ≤ 2 ^ d)
    (hw : 1000 * (2 ^ ℓ * 2 ^ ℓ) ≤ wt x) (hK : 1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K)
    (g : ((Fin ℓ → F2) → Fin s → F2) → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    |(2 : ℝ) ^ (2 ^ ℓ * s) * ∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) -
        Fintype.card (HSeed ℓ d × K × K) * ∑ y, g y| ≤
      2 / 1000 * Fintype.card (HSeed ℓ d × K × K) * 2 ^ (2 ^ ℓ * s) := by
  classical
  set N := 2 ^ (2 ^ ℓ * s)
  set Q := Fintype.card K
  set P := Fintype.card (HSeed ℓ d)
  have hY : Fintype.card ((Fin ℓ → F2) → Fin s → F2) = N := by
    simp [N, ZMod.card, ← pow_mul, mul_comm]
  set G := ∑ y : (Fin ℓ → F2) → Fin s → F2, g y
  have hG0 : 0 ≤ G := sum_nonneg fun y _ => hg0 y
  have hG1 : G ≤ N := by
    calc G ≤ ∑ _y : (Fin ℓ → F2) → Fin s → F2, (1 : ℝ) := sum_le_sum fun y _ => hg1 y
      _ = N := by simp [hY]
  -- good pairs `(p,a)`
  let good : HSeed ℓ d × K → Prop := fun pa =>
    (∀ β, Occupied (bin pa.1) x β) ∧ pa.2 ∉ bad (bin pa.1) x (allPairs ℓ s)
  have hgood : ∀ pa : HSeed ℓ d × K, good pa →
      (N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) = Q * G := by
    intro pa hpa
    have hfib : ∀ y : (Fin ℓ → F2) → Fin s → F2, (#{b : K | pre bK s (pa.1, pa.2, b) x = y} : ℝ) * N = Q := by
      intro y; exact_mod_cast prefix_uniform_good bK pa.1 pa.2 x hpa.2 y
    rw [← sum_fiberwise_of_maps_to (g := fun b => pre bK s (pa.1, pa.2, b) x) (t := univ)
      (fun _ _ => mem_univ _)]
    rw [mul_sum]
    simp only [G, mul_sum]
    apply sum_congr rfl; intro y _
    rw [sum_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2])]
    rw [sum_const, nsmul_eq_mul]
    rw [← hfib y]; ring
  have hany : ∀ pa : HSeed ℓ d × K,
      |(N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) - Q * G| ≤ N * Q := by
    intro pa
    have h0 : 0 ≤ ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) := sum_nonneg fun b _ => hg0 _
    have h1 : ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) ≤ Q := by
      calc ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) ≤ ∑ _b : K, (1 : ℝ) :=
            sum_le_sum fun b _ => hg1 _
        _ = Q := by simp [Q]
    rw [abs_le]
    have hN : (0 : ℝ) ≤ N := by positivity
    have hQ : (0 : ℝ) ≤ Q := by positivity
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hN, mul_nonneg hN h0,
      mul_le_mul_of_nonneg_left hG1 hQ, mul_nonneg hQ hG0]
  -- count bad pairs
  have hc : #(allPairs ℓ s) = 2 ^ ℓ * s := by simp [allPairs, ZMod.card]
  have hbadcount : 1000 * #{pa : HSeed ℓ d × K | ¬ good pa} ≤ 2 * (P * Q) := by
    have hsub : (univ.filter fun pa : HSeed ℓ d × K => ¬ good pa) ⊆
        ((univ.filter fun p : HSeed ℓ d => ∃ β, ¬ Occupied (bin p) x β) ×ˢ univ) ∪
        (univ.filter fun pa : HSeed ℓ d × K =>
          (∀ β, Occupied (bin pa.1) x β) ∧ pa.2 ∈ bad (bin pa.1) x (allPairs ℓ s)) := by
      intro pa hpa
      simp only [mem_filter, mem_univ, true_and, good] at hpa
      simp only [mem_union, mem_product, mem_filter, mem_univ, true_and, and_true]
      by_cases h : ∀ β, Occupied (bin pa.1) x β
      · right; exact ⟨h, by tauto⟩
      · left; push Not at h; exact h
    have h1 : 1000 * #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} ≤ P := by
      have hce := card_some_empty (ℓ := ℓ) hn x
      have hq : 0 < 2 ^ ℓ * 2 ^ ℓ := by positivity
      apply Nat.le_of_mul_le_mul_right _ hq
      calc 1000 * #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * (2 ^ ℓ * 2 ^ ℓ)
          = #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * (1000 * (2 ^ ℓ * 2 ^ ℓ)) := by ring
        _ ≤ #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * wt x := Nat.mul_le_mul_left _ hw
        _ ≤ 2 ^ ℓ * 2 ^ ℓ * P := hce
        _ = P * (2 ^ ℓ * 2 ^ ℓ) := by ring
    have h2 : 1000 * #{pa : HSeed ℓ d × K |
        (∀ β, Occupied (bin pa.1) x β) ∧ pa.2 ∈ bad (bin pa.1) x (allPairs ℓ s)} ≤ P * Q := by
      rw [card_prod_filter, mul_sum]
      calc ∑ p : HSeed ℓ d, 1000 * #{a : K | (∀ β, Occupied (bin (p, a).1) x β) ∧
            (p, a).2 ∈ bad (bin (p, a).1) x (allPairs ℓ s)}
          ≤ ∑ _p : HSeed ℓ d, Q := by
            apply sum_le_sum; intro p _
            by_cases hp : ∀ β, Occupied (bin p) x β
            · have hocc : ∀ j ∈ allPairs ℓ s, Occupied (bin p) x j.1 := fun j _ => hp j.1
              calc 1000 * #{a : K | (∀ β, Occupied (bin (p, a).1) x β) ∧
                    (p, a).2 ∈ bad (bin (p, a).1) x (allPairs ℓ s)}
                  ≤ 1000 * #(bad (K := K) (bin p) x (allPairs ℓ s)) := by
                    apply Nat.mul_le_mul_left; apply card_le_card
                    intro a ha; simp only [mem_filter, mem_univ, true_and] at ha; exact ha.2
                _ ≤ 1000 * (2 ^ #(allPairs ℓ s) * (s * n)) :=
                    Nat.mul_le_mul_left _ (card_bad_le _ _ _ hocc)
                _ ≤ Q := by rw [hc]; exact le_trans (le_of_eq (by ring)) hK
            · have : (univ.filter fun a : K => (∀ β, Occupied (bin (p, a).1) x β) ∧
                  (p, a).2 ∈ bad (bin (p, a).1) x (allPairs ℓ s)) = ∅ := by
                apply filter_eq_empty_iff.mpr; intro a _ ha; exact hp ha.1
              rw [this]; simp
        _ = P * Q := by simp [P]
    calc 1000 * #{pa : HSeed ℓ d × K | ¬ good pa}
        ≤ 1000 * (#((univ.filter fun p : HSeed ℓ d => ∃ β, ¬ Occupied (bin p) x β) ×ˢ
            (univ : Finset K)) + #{pa : HSeed ℓ d × K |
            (∀ β, Occupied (bin pa.1) x β) ∧ pa.2 ∈ bad (bin pa.1) x (allPairs ℓ s)}) :=
          Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))
      _ = 1000 * #{p : HSeed ℓ d | ∃ β, ¬ Occupied (bin p) x β} * Q +
          1000 * #{pa : HSeed ℓ d × K |
            (∀ β, Occupied (bin pa.1) x β) ∧ pa.2 ∈ bad (bin pa.1) x (allPairs ℓ s)} := by
          rw [card_product, card_univ]; ring
      _ ≤ P * Q + P * Q := add_le_add (Nat.mul_le_mul_right _ h1) h2
      _ = 2 * (P * Q) := by ring
  -- assemble
  have hsplit : (N : ℝ) * ∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) -
      Fintype.card (HSeed ℓ d × K × K) * G =
      ∑ pa : HSeed ℓ d × K, ((N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) - Q * G) := by
    rw [sum_sub_distrib, ← mul_sum]
    congr 1
    · congr 1
      rw [← Fintype.sum_prod_type' (f := fun (pa : HSeed ℓ d × K) (b : K) =>
        g (pre bK s (pa.1, pa.2, b) x))]
      exact Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ (fun _ => rfl)
    · simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Q]; push_cast; ring
  have hNpos : (0 : ℝ) ≤ N := by positivity
  rw [show ((2 : ℝ) ^ (2 ^ ℓ * s)) = (N : ℝ) by simp [N], hsplit]
  calc |∑ pa : HSeed ℓ d × K, ((N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) - Q * G)|
      ≤ ∑ pa : HSeed ℓ d × K, |(N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) - Q * G| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ pa : HSeed ℓ d × K, if ¬ good pa then
          |(N : ℝ) * ∑ b : K, g (pre bK s (pa.1, pa.2, b) x) - Q * G| else 0 := by
        apply sum_congr rfl; intro pa _
        by_cases h : good pa
        · rw [hgood pa h]; simp [h]
        · simp [h]
    _ ≤ ∑ pa : HSeed ℓ d × K, if ¬ good pa then (N : ℝ) * Q else 0 := by
        apply sum_le_sum; intro pa _
        by_cases h : good pa
        · simp [h]
        · simp only [h, not_false_eq_true, ite_true]; exact hany pa
    _ = (#{pa : HSeed ℓ d × K | ¬ good pa} : ℝ) * (N * Q) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 / 1000 * Fintype.card (HSeed ℓ d × K × K) * N := by
        have hb : (1000 : ℝ) * #{pa : HSeed ℓ d × K | ¬ good pa} ≤ 2 * (P * Q) := by
          exact_mod_cast hbadcount
        have hcardσ : (Fintype.card (HSeed ℓ d × K × K) : ℝ) = P * Q * Q := by
          simp [Fintype.card_prod, P, Q]; ring
        rw [hcardσ]
        have hQ : (0 : ℝ) ≤ Q := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hb (mul_nonneg hNpos hQ)]

/-- The number of sets of size at most `k`. -/
theorem card_small_sets {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    #{S : Finset α | S.card ≤ k} = D (Fintype.card α) k := by
  calc #{S : Finset α | S.card ≤ k}
      = ∑ j ∈ range (k + 1), #(powersetCard j (univ : Finset α)) := by
        rw [← card_biUnion]
        · congr 1; ext S
          simp [mem_powersetCard]
        · intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun S h1 h2 => hij <|
            (mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2
    _ = D (Fintype.card α) k := by
        unfold D; simp [card_powersetCard]

/-- At most `D(n,r)` inputs have weight at most `r`. -/
theorem card_ball_le (n r : ℕ) : #{x : Fin n → F2 | wt x ≤ r} ≤ D n r := by
  have hinj : Set.InjOn (fun x : Fin n → F2 => univ.filter fun i => x i ≠ 0)
      ↑(univ.filter fun x : Fin n → F2 => wt x ≤ r) := by
    intro x _ y _ hxy
    funext i
    have := congrArg (fun S : Finset (Fin n) => i ∈ S) hxy
    simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
    rcases f2_cases (x i) with hx | hx <;> rcases f2_cases (y i) with hy | hy <;> simp_all
  calc #{x : Fin n → F2 | wt x ≤ r}
      ≤ #{S : Finset (Fin n) | S.card ≤ r} := by
        apply card_le_card_of_injOn _ _ hinj
        intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        exact hx
    _ = D n r := by rw [card_small_sets, Fintype.card_fin]

/-- **The prefix may be replaced by uniform bits** (Section `ext`): jointly with an arbitrary
source `μ` of maximum point mass at most `2^{-H}` and an arbitrary independently seeded suffix
`S`, any `[0,1]` test changes by at most `2/1000 + D(n,1000q²)·2^{-H}`. -/
theorem prefix_joint {ℓ d s n H : ℕ} (hn : n ≤ 2 ^ d)
    (hK : 1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K)
    (μ : (Fin n → F2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hμH : ∀ x, μ x * 2 ^ H ≤ 1)
    {T Z : Type*} [Fintype T] [Nonempty T] (S : T → (Fin n → F2) → Z)
    (g : ((Fin ℓ → F2) → Fin s → F2) → Z → ℝ) (hg0 : ∀ y z, 0 ≤ g y z) (hg1 : ∀ y z, g y z ≤ 1) :
    |∑ x, μ x * ((∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x)) /
        (Fintype.card (HSeed ℓ d × K × K) * Fintype.card T)) -
      ∑ x, μ x * ((∑ y, ∑ τ, g y (S τ x)) / (2 ^ (2 ^ ℓ * s) * Fintype.card T))| ≤
      2 / 1000 + D n (1000 * (2 ^ ℓ * 2 ^ ℓ)) / 2 ^ H := by
  classical
  set W := 1000 * (2 ^ ℓ * 2 ^ ℓ)
  set C := (Fintype.card (HSeed ℓ d × K × K) : ℝ)
  set N := ((2 : ℝ) ^ (2 ^ ℓ * s))
  set t := (Fintype.card T : ℝ)
  have hC : 0 < C := by
    simp only [C]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by positivity
  have ht : 0 < t := by simp only [t]; exact_mod_cast Fintype.card_pos
  set A : (Fin n → F2) → ℝ := fun x =>
    (∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x)) / (C * t) -
      (∑ y, ∑ τ, g y (S τ x)) / (N * t)
  have hA : ∀ x, |A x| ≤ if W ≤ wt x then 2 / 1000 else 1 := by
    intro x
    have hAx : A x = (∑ τ, ((∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) (S τ x)) / C -
        (∑ y, g y (S τ x)) / N)) / t := by
      simp only [A]
      rw [sum_sub_distrib, sub_div, ← sum_div, ← sum_div, sum_comm (s := univ (α := HSeed ℓ d × K × K)),
        sum_comm (s := univ (α := (Fin ℓ → F2) → Fin s → F2))]
      field_simp
    split_ifs with hw
    · rw [hAx, abs_div, abs_of_pos ht, div_le_iff₀ ht]
      calc |∑ τ, ((∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) (S τ x)) / C -
            (∑ y, g y (S τ x)) / N)|
          ≤ ∑ τ, |(∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) (S τ x)) / C -
            (∑ y, g y (S τ x)) / N| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _τ : T, (2 / 1000 : ℝ) := by
          apply sum_le_sum; intro τ _
          have h := prefix_close bK x hn hw hK (fun y => g y (S τ x)) (fun y => hg0 _ _)
            (fun y => hg1 _ _)
          have : (∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) (S τ x)) / C -
              (∑ y, g y (S τ x)) / N =
              (N * ∑ σ : HSeed ℓ d × K × K, g (pre bK s σ x) (S τ x) -
                C * ∑ y, g y (S τ x)) / (C * N) := by
            field_simp
          rw [this, abs_div, abs_of_pos (mul_pos hC hN), div_le_iff₀ (mul_pos hC hN)]
          linarith
        _ = 2 / 1000 * t := by simp [t]; ring
    · have h1 : 0 ≤ (∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x)) / (C * t) :=
        div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg0 _ _) (by positivity)
      have h2 : (∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x)) / (C * t) ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc (∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x))
            ≤ ∑ _σ : HSeed ℓ d × K × K, ∑ _τ : T, (1 : ℝ) :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => hg1 _ _
          _ = C * t := by simp [C, t]
      have h3 : 0 ≤ (∑ y, ∑ τ, g y (S τ x)) / (N * t) :=
        div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hg0 _ _) (by positivity)
      have h4 : (∑ y, ∑ τ, g y (S τ x)) / (N * t) ≤ 1 := by
        rw [div_le_one (by positivity)]
        calc (∑ y, ∑ τ, g y (S τ x))
            ≤ ∑ _y : (Fin ℓ → F2) → Fin s → F2, ∑ _τ : T, (1 : ℝ) :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => hg1 _ _
          _ = N * t := by simp [N, t, ZMod.card, ← pow_mul, mul_comm]
      simp only [A]
      rw [abs_le]; constructor <;> linarith
  have hlhs : (∑ x, μ x * ((∑ σ : HSeed ℓ d × K × K, ∑ τ, g (pre bK s σ x) (S τ x)) / (C * t)) -
      ∑ x, μ x * ((∑ y, ∑ τ, g y (S τ x)) / (N * t))) = ∑ x, μ x * A x := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _; simp only [A]; ring
  have hCdef : (Fintype.card (HSeed ℓ d × K × K) : ℝ) * Fintype.card T = C * t := rfl
  rw [hCdef, show ((2 : ℝ) ^ (2 ^ ℓ * s) * Fintype.card T) = N * t from rfl, hlhs]
  calc |∑ x, μ x * A x| ≤ ∑ x, |μ x * A x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, μ x * (if W ≤ wt x then 2 / 1000 else 1) := by
        apply sum_le_sum; intro x _
        rw [abs_mul, abs_of_nonneg (hμ0 x)]
        exact mul_le_mul_of_nonneg_left (hA x) (hμ0 x)
    _ ≤ ∑ x, (μ x * (2 / 1000) + (if wt x ≤ W then 1 / 2 ^ H else 0)) := by
        apply sum_le_sum; intro x _
        have hx := hμH x
        have hH : (0 : ℝ) < 2 ^ H := by positivity
        by_cases h1 : W ≤ wt x <;> by_cases h2 : wt x ≤ W <;> simp only [h1, h2, ↓reduceIte]
        · have : 0 ≤ 1 / (2 : ℝ) ^ H := by positivity
          nlinarith [hμ0 x]
        · nlinarith [hμ0 x]
        · have hμ' : μ x ≤ 1 / 2 ^ H := by rw [le_div_iff₀ hH]; exact hx
          nlinarith [hμ0 x]
        · omega
    _ = 2 / 1000 + #{x : Fin n → F2 | wt x ≤ W} / 2 ^ H := by
        rw [sum_add_distrib, ← sum_mul, hμ1, sum_ite, sum_const_zero, add_zero, sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ 2 / 1000 + D n W / 2 ^ H := by
        gcongr
        exact_mod_cast card_ball_le n W

end close

end Quant.Limits
