module

public import QuantBallMain

/-!
# A Hamming ball for parities of affine indicators: the asymptotic form

Theorem `main` of the note *Quantified derandomization for polynomials and depth-three
circuits* (section "A Hamming ball for the binary case"): fix `c > 0`, `0 < α < 1` and an
integer `k > c/(1-α)`. If `f` is a constant plus the parity of at most `n^c` flat indicators and
`|{x : f(x) ≠ b}| ≤ 2^{n^α}`, then on every invertible affine image of the Hamming ball `H_k`
the fraction of exceptions is `O_k(n^{c-k(1-α)})`, and for all large `n` the majority of `f` on
`L(H_k)` is `b`.

* `frac_bound`: the fraction bound with the explicit constant `cst k = (k+1)(k+2)^k 2^k k!`
  (valid for every `k`, every `c`, and all `n ≥ N(α, k)`).
* `finite_condition_eventually`: inequality (`finite`) `2 m D(h+k-1,k) < D(n,k)` holds for all
  large `n`, all `m ≤ n^c` and all `h ≤ ⌊n^α⌋ + 1`.
* `main_asymptotic`: Theorem `main` (fraction bound and correctness of the majority).
* `frac_le_inv_pow`: for `k > (c+s)/(1-α)` the fraction is at most `n^{-s}` eventually.
-/

@[expose] public section

namespace Quant.Ball

open Finset Real Filter

/-! ## Estimates for binomial sums -/

lemma D_le_pow (u k : ℕ) : D u k ≤ (k + 1) * (u + 1) ^ k := by
  calc D u k = ∑ j ∈ range (k + 1), u.choose j := rfl
    _ ≤ ∑ _j ∈ range (k + 1), (u + 1) ^ k := Finset.sum_le_sum fun j hj => by
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc u.choose j ≤ u ^ j := Nat.choose_le_pow u j
          _ ≤ (u + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ u) j
          _ ≤ (u + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos u) hj'
    _ = (k + 1) * (u + 1) ^ k := by simp

lemma D_ge (n k : ℕ) (h : 2 * k ≤ n) :
    (n : ℝ) ^ k / (2 ^ k * k.factorial) ≤ D n k := by
  have h1 : ((n + 1 - k : ℕ) : ℝ) ^ k / k.factorial ≤ n.choose k := Nat.pow_le_choose k n
  have h2 : (n.choose k : ℝ) ≤ D n k := by
    have := Finset.single_le_sum (f := fun j => n.choose j) (fun j _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact_mod_cast this
  have h3 : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 * k : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h4 : ((n : ℝ) / 2) ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h3 k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc (n : ℝ) ^ k / (2 ^ k * k.factorial) = ((n : ℝ) / 2) ^ k / k.factorial := by
        rw [div_pow, div_div]
    _ ≤ ((n + 1 - k : ℕ) : ℝ) ^ k / k.factorial := by gcongr
    _ ≤ _ := h1.trans h2

lemma D_pos (n k : ℕ) : 0 < D n k :=
  Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

lemma eventually_rpow_lt {e : ℝ} (he : e < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((n : ℕ) : ℝ) ^ e < ε := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -e)).comp tendsto_natCast_atTop_atTop
  simp only [neg_neg] at h
  exact Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hε))

/-- The constant of `O_k`: `(k+1)(k+2)^k 2^k k!`. -/
noncomputable def cst (k : ℕ) : ℝ := (k + 1) * (k + 2) ^ k * 2 ^ k * k.factorial

lemma cst_pos (k : ℕ) : 0 < cst k := by
  unfold cst
  have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  positivity

/-- The key estimate: `m D(h+k-1, k) ≤ cst k · n^{c-k(1-α)} · D(n, k)` for `m ≤ n^c` and
`h ≤ ⌊n^α⌋ + 1`. -/
lemma ratio_le {c α : ℝ} (hα0 : 0 < α) {k n m h : ℕ} (hn1 : 1 ≤ n) (hn2 : 2 * k ≤ n)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ c) (hh : h ≤ ⌊(n : ℝ) ^ α⌋₊ + 1) :
    (m : ℝ) * D (h + k - 1) k ≤ cst k * (n : ℝ) ^ (c - k * (1 - α)) * D n k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set y := (n : ℝ) ^ α with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hn1) hα0.le
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hD : (D (h + k - 1) k : ℝ) ≤ (k + 1) * (k + 2) ^ k * y ^ k := by
    have h1 : D (h + k - 1) k ≤ D (⌊y⌋₊ + k) k := D_mono k (by omega)
    have h2 := D_le_pow (⌊y⌋₊ + k) k
    have h3 : ((⌊y⌋₊ + k + 1 : ℕ) : ℝ) ≤ (k + 2) * y := by
      push_cast
      have : (k + 1 : ℝ) ≤ (k + 1) * y := by nlinarith
      nlinarith
    calc (D (h + k - 1) k : ℝ) ≤ ((k + 1) * (⌊y⌋₊ + k + 1) ^ k : ℕ) := by
          exact_mod_cast h1.trans h2
      _ = (k + 1) * ((⌊y⌋₊ + k + 1 : ℕ) : ℝ) ^ k := by push_cast; ring
      _ ≤ (k + 1) * ((k + 2) * y) ^ k := by gcongr
      _ = (k + 1) * (k + 2) ^ k * y ^ k := by rw [mul_pow]; ring
  have hDn := D_ge n k hn2
  have hpow : (n : ℝ) ^ (c - k * (1 - α)) * (n : ℝ) ^ k = (n : ℝ) ^ c * y ^ k := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0]
    congr 1; ring
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  calc (m : ℝ) * D (h + k - 1) k ≤ (n : ℝ) ^ c * ((k + 1) * (k + 2) ^ k * y ^ k) := by
        apply mul_le_mul hm hD (by positivity) (by positivity)
    _ = cst k * ((n : ℝ) ^ (c - k * (1 - α)) * (n : ℝ) ^ k / (2 ^ k * k.factorial)) := by
        rw [hpow, cst]; field_simp
    _ = cst k * (n : ℝ) ^ (c - k * (1 - α)) * ((n : ℝ) ^ k / (2 ^ k * k.factorial)) := by ring
    _ ≤ cst k * (n : ℝ) ^ (c - k * (1 - α)) * D n k := by
        gcongr
        exact (mul_pos (cst_pos k) (Real.rpow_pos_of_pos hn0 _)).le

/-- For large `n`, `⌊n^α⌋ + 1 + k ≤ n`. -/
lemma eventually_floor_add_le {α : ℝ} (hα1 : α < 1) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ⌊(n : ℝ) ^ α⌋₊ + 1 + k ≤ n := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_lt (by linarith : α - 1 < 0) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max N1 (2 * k + 2), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_of_max_le_left hn
  have hn2 : 2 * k + 2 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := hN1 n hn1
  rw [Real.rpow_sub_one hn0.ne'] at h1
  have h2 : (n : ℝ) ^ α < n / 2 := by
    rw [div_lt_iff₀ hn0] at h1; linarith
  have h3 : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have h4 : (2 * k + 2 : ℝ) ≤ n := by exact_mod_cast hn2
  have : ((⌊(n : ℝ) ^ α⌋₊ + 1 + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
  exact_mod_cast this

/-- **Inequality (`finite`) holds eventually.** For `0 < α < 1` and an integer `k > c/(1-α)`,
for all large `n`, every `m ≤ n^c` and every `h ≤ ⌊n^α⌋ + 1` satisfy `h + k ≤ n` and
`2 m D(h+k-1, k) < D(n, k)`. -/
theorem finite_condition_eventually {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : c / (1 - α) < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c → ∀ h : ℕ, h ≤ ⌊(n : ℝ) ^ α⌋₊ + 1 →
      h + k ≤ n ∧ 2 * m * D (h + k - 1) k < D n k := by
  have he : c - k * (1 - α) < 0 := by
    rw [div_lt_iff₀ (by linarith)] at hk; linarith
  obtain ⟨N1, hN1⟩ := eventually_rpow_lt he (by have := cst_pos k; positivity :
    (0 : ℝ) < 1 / (2 * cst k))
  obtain ⟨N2, hN2⟩ := eventually_floor_add_le hα1 k
  refine ⟨max (max N1 N2) (2 * k + 1), fun n hn m hm h hh => ⟨?_, ?_⟩⟩
  · have := hN2 n (le_of_max_le_right (le_of_max_le_left hn)); omega
  · have hn1 : N1 ≤ n := le_of_max_le_left (le_of_max_le_left hn)
    have hn3 : 2 * k + 1 ≤ n := le_of_max_le_right hn
    have key := ratio_le hα0 (k := k) (n := n) (m := m) (h := h) (by omega) (by omega) hm hh
    have hlt := hN1 n hn1
    have hcst := cst_pos k
    have hDpos : (0 : ℝ) < D n k := by exact_mod_cast D_pos n k
    have : (m : ℝ) * D (h + k - 1) k < D n k / 2 := by
      calc (m : ℝ) * D (h + k - 1) k ≤ cst k * (n : ℝ) ^ (c - k * (1 - α)) * D n k := key
        _ < cst k * (1 / (2 * cst k)) * D n k := by gcongr
        _ = D n k / 2 := by field_simp
    have : ((2 * m * D (h + k - 1) k : ℕ) : ℝ) < D n k := by push_cast; linarith
    exact_mod_cast this

/-- `|E| ≤ 2^{n^α}` gives `|E| < 2^h` for `h = ⌊n^α⌋ + 1`, even at integral `n^α`. -/
lemma lt_two_pow_floor {α : ℝ} {n e : ℕ} (he : (e : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α)) :
    e < 2 ^ (⌊(n : ℝ) ^ α⌋₊ + 1) := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) ^ α) < (2 : ℝ) ^ (((⌊(n : ℝ) ^ α⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_lt_rpow_left_iff (by norm_num)]
    push_cast
    exact Nat.lt_floor_add_one _
  rw [Real.rpow_natCast] at h1
  exact_mod_cast he.trans_lt h1

/-- **Theorem `main`, fraction bound.** For `0 < α < 1` and every `k`, there is `N` such that for
`n ≥ N`, every constant plus the parity of `m ≤ n^c` flat indicators with at most `2^{n^α}`
exceptions satisfies `|E ∩ L(H_k)| / |H_k| ≤ cst k · n^{c - k(1-α)}` for every invertible affine
map `L`. -/
theorem frac_bound {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      ∀ (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2),
      ((exc (flatSum a A) b).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) →
      ∀ L : Cube n ≃ᵃ[ZMod 2] Cube n,
        ((exc (flatSum a A) b ∩ (ball n k).image L).card : ℝ) / (ball n k).card ≤
          cst k * (n : ℝ) ^ (c - k * (1 - α)) := by
  obtain ⟨N, hN⟩ := eventually_floor_add_le hα1 k
  refine ⟨max N (2 * k + 1), fun n hn m hm A a b hE L => ?_⟩
  have hn1 := hN n (le_of_max_le_left hn)
  have hn2 : 2 * k + 1 ≤ n := le_of_max_le_right hn
  set h := ⌊(n : ℝ) ^ α⌋₊ + 1
  have hcard := card_exc_inter_le (h := h) (k := k) (by omega) A a b (lt_two_pow_floor hE) L
  have key := ratio_le hα0 (k := k) (n := n) (h := h) (m := m) (by omega) (by omega) hm le_rfl
  have hDpos : (0 : ℝ) < D n k := by exact_mod_cast D_pos n k
  rw [card_ball, div_le_iff₀ hDpos]
  calc ((exc (flatSum a A) b ∩ (ball n k).image L).card : ℝ) ≤ ((m * D (h + k - 1) k : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = (m : ℝ) * D (h + k - 1) k := by push_cast; ring
    _ ≤ _ := key

/-- **Theorem `main`.** Fix `c`, `0 < α < 1` and an integer `k > c/(1-α)`. For all sufficiently
large `n`: if `f = a + ∑_{i<m} 1[x ∈ A_i]` with `m ≤ n^c` flats and `f` differs from `b` on at
most `2^{n^α}` points, then for every invertible affine map `L` the fraction of exceptions on
`L(H_k)` is at most `cst k · n^{c-k(1-α)}` (which tends to `0`) and the strict majority of `f` on
the `D(n, k)` queries `L(H_k)` is `b`. -/
theorem main_asymptotic {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : c / (1 - α) < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      ∀ (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2),
      ((exc (flatSum a A) b).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) →
      ∀ L : Cube n ≃ᵃ[ZMod 2] Cube n,
        ((exc (flatSum a A) b ∩ (ball n k).image L).card : ℝ) / (ball n k).card ≤
          cst k * (n : ℝ) ^ (c - k * (1 - α)) ∧
        majority (flatSum a A) ((ball n k).image L) = b := by
  obtain ⟨N1, hN1⟩ := frac_bound (c := c) hα0 hα1 k
  obtain ⟨N2, hN2⟩ := finite_condition_eventually hα0 hα1 hk
  refine ⟨max N1 N2, fun n hn m hm A a b hE L => ⟨hN1 n (le_of_max_le_left hn) m hm A a b hE L, ?_⟩⟩
  obtain ⟨hhk, hfin⟩ := hN2 n (le_of_max_le_right hn) m hm _ le_rfl
  exact (majority_eq hhk hfin A a b (lt_two_pow_floor hE) L).2

/-- The exponent of Theorem `main` is negative exactly when `k > c/(1-α)`, so the fraction tends
to zero. -/
lemma exponent_neg {c α : ℝ} (hα1 : α < 1) {k : ℕ} (hk : c / (1 - α) < k) :
    c - k * (1 - α) < 0 := by
  rw [div_lt_iff₀ (by linarith)] at hk; linarith

/-- For fixed `s > 0`, the choice `k > (c+s)/(1-α)` bounds the fraction of errors on `L(H_k)` by
`n^{-s}` for all sufficiently large `n`. -/
theorem frac_le_inv_pow {c α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    (hk : (c + s) / (1 - α) < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      ∀ (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2),
      ((exc (flatSum a A) b).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ α) →
      ∀ L : Cube n ≃ᵃ[ZMod 2] Cube n,
        ((exc (flatSum a A) b ∩ (ball n k).image L).card : ℝ) / (ball n k).card ≤
          (n : ℝ) ^ (-s) := by
  have he : c + s - k * (1 - α) < 0 := exponent_neg hα1 hk
  obtain ⟨N1, hN1⟩ := frac_bound (c := c) hα0 hα1 k
  obtain ⟨N2, hN2⟩ := eventually_rpow_lt he (inv_pos.mpr (cst_pos k))
  refine ⟨max (max N1 N2) 1, fun n hn m hm A a b hE L => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by have := le_of_max_le_right hn; omega)
  refine (hN1 n (le_of_max_le_left (le_of_max_le_left hn)) m hm A a b hE L).trans ?_
  have h2 := hN2 n (le_of_max_le_right (le_of_max_le_left hn))
  have hsplit : (n : ℝ) ^ (c - k * (1 - α)) = (n : ℝ) ^ (c + s - k * (1 - α)) * (n : ℝ) ^ (-s) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos hn0 _
  have : cst k * (n : ℝ) ^ (c + s - k * (1 - α)) ≤ 1 := by
    have := mul_lt_mul_of_pos_left h2 (cst_pos k)
    rw [mul_inv_cancel₀ (cst_pos k).ne'] at this
    exact this.le
  nlinarith

end Quant.Ball
