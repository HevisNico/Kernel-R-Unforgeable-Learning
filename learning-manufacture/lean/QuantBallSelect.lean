module

public import QuantBallAsymp

/-!
# What the Hamming ball certifies

Section "What the Hamming ball certifies" (label `select`) of the note *Quantified
derandomization for polynomials and depth-three circuits*.

* `most_frequent_many`: under inequality (`finite`) `2 m D(h+k-1,k) < D(n,k)`, a most frequent
  bit of `f` on `L(H_k)` (ties broken arbitrarily) is attained at least `2^h` times globally.
* `selector`, `selector_congr`, `selector_spec`: Corollary `selector` (three labels without a
  bias promise): reading `F` only on the `D(n,k)` points of `H_k`, the selector returns a label
  `i` with `|{x : F(x) ≠ i}| ≥ 2^h`.
* `leastFrequent_spec`, `two_pow_sqrt_le`: at the remaining lengths a least frequent label on the
  cube has at least `2 · 2^n / 3 ≥ 2^{⌊√n⌋}` witnesses for `n ≥ 2`.
* `selectorFull_spec`, `selectorFull_eventually`: the complete selector for `h = ⌊√n⌋` and
  `m ≤ n^c`; for a fixed `k > 2c` it eventually uses only the ball.
* `every_parity`, `card_certified_ge`: points that work for every outer parity, and their number.
* `example_box`: the example `n = 12, h = 3, m = 5, k = 3`.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## A most frequent bit is attained often -/

lemma exc_add_one (f : Cube n → ZMod 2) (b : ZMod 2) :
    exc f (b + 1) = univ.filter fun x => f x = b := by
  ext x
  simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases (f x) with h | h <;> rw [h] <;> decide

/-- Under (`finite`), every bit attained on at least half of `L(H_k)` is attained at least `2^h`
times on the whole cube (proof of Corollary `selector`: apply (`bound`) to `1 + f + b`). -/
theorem most_frequent_many {m h k : ℕ} (hhk : h + k ≤ n) (hfin : 2 * m * D (h + k - 1) k < D n k)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2) (L : Cube n ≃ᵃ[ZMod 2] Cube n)
    (hb : D n k ≤ 2 * (((ball n k).image L).filter fun x => flatSum a A x = b).card) :
    2 ^ h ≤ (univ.filter fun x => flatSum a A x = b).card := by
  by_contra hlt
  push Not at hlt
  rw [← exc_add_one] at hlt
  have key := card_exc_inter_le hhk A a (b + 1) hlt L
  have : (exc (flatSum a A) (b + 1) ∩ (ball n k).image L) =
      ((ball n k).image L).filter fun x => flatSum a A x = b := by
    rw [exc_add_one, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    simp
  rw [this] at key
  have : 2 * (m * D (h + k - 1) k) = 2 * m * D (h + k - 1) k := by ring
  omega

/-! ## Three labels without a bias promise -/

/-- A most frequent bit of `f` on `I` (ties give `1`). -/
def mostFrequentBit (f : Cube n → ZMod 2) (I : Finset (Cube n)) : ZMod 2 :=
  if I.card ≤ 2 * (I.filter fun x => f x = 1).card then 1 else 0

lemma mostFrequentBit_spec (f : Cube n → ZMod 2) (I : Finset (Cube n)) :
    I.card ≤ 2 * (I.filter fun x => f x = mostFrequentBit f I).card := by
  unfold mostFrequentBit
  split_ifs with h
  · exact h
  · have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun x => f x = 1)
    have : (I.filter fun x => ¬ f x = 1) = I.filter fun x => f x = 0 := by
      refine Finset.filter_congr fun x _ => ?_
      rcases zmod2_cases (f x) with hx | hx <;> simp [hx]
    rw [this] at hsplit
    omega

/-- A label whose projection differs from `b` (it exists when `π` is nonconstant). -/
def otherLabel (π : Fin 3 → ZMod 2) (b : ZMod 2) : Fin 3 :=
  if π 0 ≠ b then 0 else if π 1 ≠ b then 1 else 2

lemma otherLabel_spec {π : Fin 3 → ZMod 2} (hπ : ∃ i j, π i ≠ π j) (b : ZMod 2) :
    π (otherLabel π b) ≠ b := by
  unfold otherLabel
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    push Not at h0 h1
    obtain ⟨i, j, hij⟩ := hπ
    apply hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- **The selector of Corollary `selector`**: take a most frequent projected bit `b` on `H_k`
and return a label mapping to the other bit. It reads `F` only on the `D(n, k)` points of the
ball. -/
def selector (π : Fin 3 → ZMod 2) (n k : ℕ) (F : Cube n → Fin 3) : Fin 3 :=
  otherLabel π (mostFrequentBit (fun x => π (F x)) (ball n k))

/-- The selector only depends on the values of `F` on `H_k` (`D(n, k)` evaluations). -/
lemma selector_congr (π : Fin 3 → ZMod 2) (k : ℕ) {F F' : Cube n → Fin 3}
    (h : ∀ x ∈ ball n k, F x = F' x) : selector π n k F = selector π n k F' := by
  simp only [selector, mostFrequentBit]
  have : ((ball n k).filter fun x => π (F x) = 1) = (ball n k).filter fun x => π (F' x) = 1 :=
    Finset.filter_congr fun x hx => by rw [h x hx]
  rw [this]

/-- **Corollary `selector`.** Let `F : 𝔽₂ⁿ → {0,1,2}` and let `π` be a nonconstant map
`{0,1,2} → 𝔽₂` such that `π ∘ F` is a constant plus the parity of `m` flat indicators. If
`h + k ≤ n` and `2 m D(h+k-1, k) < D(n, k)`, the selector returns a label `i` with
`|{x : F(x) ≠ i}| ≥ 2^h`. -/
theorem selector_spec {m h k : ℕ} (hhk : h + k ≤ n) (hfin : 2 * m * D (h + k - 1) k < D n k)
    {π : Fin 3 → ZMod 2} (hπ : ∃ i j, π i ≠ π j) (F : Cube n → Fin 3)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a : ZMod 2)
    (hF : ∀ x, π (F x) = flatSum a A x) :
    2 ^ h ≤ (univ.filter fun x => F x ≠ selector π n k F).card := by
  set b := mostFrequentBit (fun x => π (F x)) (ball n k)
  have hb := mostFrequentBit_spec (fun x => π (F x)) (ball n k)
  have himg : (ball n k).image (AffineEquiv.refl (ZMod 2) (Cube n)) = ball n k := by simp
  have hb' : D n k ≤ 2 * (((ball n k).image (AffineEquiv.refl (ZMod 2) (Cube n))).filter
      fun x => flatSum a A x = b).card := by
    rw [himg, ← card_ball]
    have : ((ball n k).filter fun x => flatSum a A x = b) =
        (ball n k).filter fun x => π (F x) = b :=
      Finset.filter_congr fun x _ => by rw [hF]
    rw [this]
    exact hb
  have hmany := most_frequent_many hhk hfin A a b _ hb'
  refine hmany.trans (Finset.card_le_card fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro hFx
  apply otherLabel_spec hπ b
  rw [selector] at hFx
  rw [← hFx, hF, hx]

/-! ## The remaining lengths -/

/-- A least frequent label of `F` on the whole cube. -/
def leastFrequent (F : Cube n → Fin 3) : Fin 3 :=
  if 3 * (univ.filter fun x => F x = 0).card ≤ 2 ^ n then 0
  else if 3 * (univ.filter fun x => F x = 1).card ≤ 2 ^ n then 1 else 2

lemma leastFrequent_spec (F : Cube n → Fin 3) :
    2 * 2 ^ n ≤ 3 * (univ.filter fun x => F x ≠ leastFrequent F).card := by
  have htot : (univ.filter fun x => F x = 0).card + (univ.filter fun x => F x = 1).card +
      (univ.filter fun x => F x = 2).card = 2 ^ n := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Cube n))) (t := univ)
      (f := F) (fun x _ => Finset.mem_univ _)
    rw [Fin.sum_univ_three, Finset.card_univ] at this
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    rw [this]
  have hsplit : ∀ i : Fin 3, (univ.filter fun x => F x = i).card +
      (univ.filter fun x => F x ≠ i).card = 2 ^ n := by
    intro i
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp
  have h0 := hsplit 0; have h1 := hsplit 1; have h2 := hsplit 2
  unfold leastFrequent
  split_ifs with ha hb <;> omega

/-- For `n ≥ 2`, `2 · 2^n / 3 ≥ 2^{⌊√n⌋}`. -/
lemma two_pow_sqrt_le {n c : ℕ} (hn : 2 ≤ n) (hc : 2 * 2 ^ n ≤ 3 * c) : 2 ^ Nat.sqrt n ≤ c := by
  have hs : Nat.sqrt n + 1 ≤ n := Nat.sqrt_lt_self (by omega)
  have : 2 * 2 ^ Nat.sqrt n ≤ 2 ^ n := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hs
  omega

/-- The complete selector for `h = ⌊√n⌋`: use the ball of radius `k` when the finite condition
(`finite`) holds, otherwise take a least frequent label on the cube. -/
def selectorFull (π : Fin 3 → ZMod 2) (n m k : ℕ) (F : Cube n → Fin 3) : Fin 3 :=
  if Nat.sqrt n + k ≤ n ∧ 2 * m * D (Nat.sqrt n + k - 1) k < D n k then selector π n k F
  else leastFrequent F

/-- The complete selector is always correct for `n ≥ 2`: it returns a label `i` with at least
`2^{⌊√n⌋}` inputs satisfying `F(x) ≠ i`. -/
theorem selectorFull_spec {m : ℕ} (k : ℕ) (hn : 2 ≤ n) {π : Fin 3 → ZMod 2}
    (hπ : ∃ i j, π i ≠ π j) (F : Cube n → Fin 3)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a : ZMod 2)
    (hF : ∀ x, π (F x) = flatSum a A x) :
    2 ^ Nat.sqrt n ≤ (univ.filter fun x => F x ≠ selectorFull π n m k F).card := by
  unfold selectorFull
  split_ifs with hcond
  · exact selector_spec hcond.1 hcond.2 hπ F A a hF
  · exact two_pow_sqrt_le hn (leastFrequent_spec F)

/-- For `h = ⌊√n⌋` and `m ≤ n^c`, any fixed `k > 2c` satisfies (`finite`) for all large `n`,
so the complete selector eventually reads only the `D(n, k)` points of the ball. -/
theorem selectorFull_eventually {c : ℝ} {k : ℕ} (hk : 2 * c < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      Nat.sqrt n + k ≤ n ∧ 2 * m * D (Nat.sqrt n + k - 1) k < D n k ∧
      ∀ (π : Fin 3 → ZMod 2) (F : Cube n → Fin 3), selectorFull π n m k F = selector π n k F := by
  have hk' : c / (1 - 1 / 2) < k := by
    have : c / (1 - 1 / 2 : ℝ) = 2 * c := by ring
    rw [this]; exact hk
  obtain ⟨N, hN⟩ := finite_condition_eventually (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hk'
  refine ⟨N, fun n hn m hm => ?_⟩
  have hsq : Nat.sqrt n ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1 := by
    have : Nat.sqrt n ≤ ⌊(n : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [← Real.sqrt_eq_rpow]
      exact Real.nat_sqrt_le_real_sqrt
    omega
  obtain ⟨h1, h2⟩ := hN n hn m hm _ hsq
  exact ⟨h1, h2, fun π F => by unfold selectorFull; rw [ite_eq_left ⟨h1, h2⟩]⟩

/-! ## Points that work for every outer parity -/

/-- `F_λ(z) = a + ∑_i λ_i 1[z ∈ A_i]`. -/
noncomputable def flatParity {m : ℕ} (a : ZMod 2) (lam : Fin m → ZMod 2)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (x : Cube n) : ZMod 2 :=
  a + ∑ i, lam i * flatInd (A i) x

/-- The flats actually used by `F_λ` (the others replaced by the empty flat). -/
def usedFlats {m : ℕ} (lam : Fin m → ZMod 2) (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) :
    Fin m → AffineSubspace (ZMod 2) (Cube n) :=
  fun i => if lam i = 1 then A i else ⊥

lemma flatParity_eq {m : ℕ} (a : ZMod 2) (lam : Fin m → ZMod 2)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) :
    flatParity a lam A = flatSum a (usedFlats lam A) := by
  funext x
  simp only [flatParity, flatSum, usedFlats]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (lam i) with h | h
  · rw [h, zero_mul, ite_eq_right (by decide)]
    exact (flatInd_of_notMem (AffineSubspace.notMem_bot _ _ _)).symm
  · rw [h, one_mul, ite_eq_left rfl]

lemma smallUnion_usedFlats_subset {m : ℕ} (lam : Fin m → ZMod 2)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (s : ℕ) :
    smallUnion (usedFlats lam A) s ⊆ smallUnion A s := by
  intro x hx
  simp only [smallUnion, Set.mem_iUnion, small, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  by_cases hl : lam i = 1
  · have he : usedFlats lam A i = A i := by simp [usedFlats, hl]
    rw [he] at hi hxi
    exact ⟨i, hi, hxi⟩
  · simp only [usedFlats, hl, ite_false] at hxi
    exact absurd hxi (AffineSubspace.notMem_bot _ _ _)

/-- **Points that work for every outer parity.** Let `B` be the union of the flats of dimension
`< h + k`, with `h + k ≤ n`. Every point `x` outside `cl_k(B)` works simultaneously for every
choice of `a` and `λ`: the value `F_λ(x)` is attained at least `2^h` times. -/
theorem every_parity {m h k : ℕ} (hhk : h + k ≤ n) (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    {x : Cube n} (hx : x ∉ cl k (smallUnion A (h + k))) (a : ZMod 2) (lam : Fin m → ZMod 2) :
    2 ^ h ≤ (univ.filter fun y => flatParity a lam A y = flatParity a lam A x).card := by
  by_contra hlt
  push Not at hlt
  set v := flatParity a lam A x with hv
  rw [← exc_add_one, flatParity_eq] at hlt
  have hsub := exc_subset_cl hhk (usedFlats lam A) a _ hlt
  apply hx
  have hxE : x ∈ (exc (flatSum a (usedFlats lam A)) (v + 1) : Set (Cube n)) := by
    rw [Finset.mem_coe, exc_add_one, ← flatParity_eq]; simp [hv]
  have := hsub hxE
  exact V_mono k (smallUnion_usedFlats_subset lam A _) this

/-- At least `D(n, k) - dim V_k(B)` points of `L(H_k)` lie outside `cl_k(B)`, and
`dim V_k(B) ≤ m D(h+k-1, k)`. -/
theorem card_certified_ge {m h k : ℕ} (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    (L : Cube n ≃ᵃ[ZMod 2] Cube n) [DecidablePred fun x => x ∈ cl k (smallUnion A (h + k))] :
    D n k ≤ (((ball n k).image L).filter fun x => x ∉ cl k (smallUnion A (h + k))).card +
      finrank (ZMod 2) (V k (smallUnion A (h + k))) ∧
    finrank (ZMod 2) (V k (smallUnion A (h + k))) ≤ m * D (h + k - 1) k := by
  have hin : (((ball n k).image L).filter fun x => x ∈ cl k (smallUnion A (h + k))).card ≤
      finrank (ZMod 2) (V k (smallUnion A (h + k))) := by
    have := card_le_finrank_of_rowIndep (rowIndep_affine_ball k L) (cl k (smallUnion A (h + k)))
    rw [V_cl] at this
    calc (((ball n k).image L).filter fun x => x ∈ cl k (smallUnion A (h + k))).card
        = ((ball n k).filter fun x => L x ∈ cl k (smallUnion A (h + k))).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ L.injective]
      _ = (univ.filter fun x : ball n k => L x ∈ cl k (smallUnion A (h + k))).card := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort (ball n k)]
      _ ≤ _ := this
  have htot := Finset.card_filter_add_card_filter_not (s := (ball n k).image L)
    (fun x => x ∈ cl k (smallUnion A (h + k)))
  rw [card_image_ball] at htot
  refine ⟨by omega, ?_⟩
  calc finrank (ZMod 2) (V k (smallUnion A (h + k)))
      ≤ ∑ i ∈ small A (h + k), D (finrank (ZMod 2) (A i).direction) k :=
        (finrank_V_biUnion_le k _ _).trans (Finset.sum_le_sum fun i _ => finrank_V_flat_le k (A i))
    _ ≤ ∑ _i ∈ small A (h + k), D (h + k - 1) k := by
        refine Finset.sum_le_sum fun i hi => D_mono k ?_
        have : finrank (ZMod 2) (A i).direction < h + k := by simpa [small] using hi
        omega
    _ = (small A (h + k)).card * D (h + k - 1) k := by simp
    _ ≤ m * D (h + k - 1) k :=
        Nat.mul_le_mul_right _ ((Finset.card_le_univ (small A (h + k))).trans (by simp))

/-- For a single certified point it suffices that `m D(h+k-1, k) < D(n, k)`: some query in
`L(H_k)` gives a value attained at least `2^h` times for every outer parity. -/
theorem exists_certified {m h k : ℕ} (hhk : h + k ≤ n) (hfin : m * D (h + k - 1) k < D n k)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (L : Cube n ≃ᵃ[ZMod 2] Cube n) :
    ∃ x ∈ (ball n k).image L, ∀ (a : ZMod 2) (lam : Fin m → ZMod 2),
      2 ^ h ≤ (univ.filter fun y => flatParity a lam A y = flatParity a lam A x).card := by
  classical
  obtain ⟨h1, h2⟩ := card_certified_ge (h := h) (k := k) A L
  have hpos : 0 < (((ball n k).image L).filter fun x => x ∉ cl k (smallUnion A (h + k))).card := by
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, fun a lam => every_parity hhk A hx.2 a lam⟩

lemma D_12_3 : D 12 3 = 299 := by decide

lemma D_5_3 : D 5 3 = 26 := by decide

/-- **The example of the note**: for `n = 12`, `h = 3`, `m = 5` and `k = 3` there are `299`
queries, the rank cost is at most `5 D(5, 3) = 130`, and at least `169` queries give a value
attained at least eight times for each outer parity. -/
theorem example_box (A : Fin 5 → AffineSubspace (ZMod 2) (Cube 12)) :
    (ball 12 3).card = 299 ∧ 5 * D 5 3 = 130 ∧
    ∃ X ⊆ ball 12 3, 169 ≤ X.card ∧ ∀ x ∈ X, ∀ (a : ZMod 2) (lam : Fin 5 → ZMod 2),
      8 ≤ (univ.filter fun y => flatParity a lam A y = flatParity a lam A x).card := by
  classical
  refine ⟨by rw [card_ball, D_12_3], by rw [D_5_3], ?_⟩
  obtain ⟨h1, h2⟩ := card_certified_ge (h := 3) (k := 3) A (AffineEquiv.refl (ZMod 2) (Cube 12))
  have himg : (ball 12 3).image (AffineEquiv.refl (ZMod 2) (Cube 12)) = ball 12 3 := by simp
  rw [himg] at h1
  refine ⟨(ball 12 3).filter fun x => x ∉ cl 3 (smallUnion A (3 + 3)), Finset.filter_subset _ _,
    ?_, fun x hx a lam => ?_⟩
  · rw [D_12_3] at h1
    have : (3 + 3 - 1) = 5 := rfl
    rw [this, D_5_3] at h2
    omega
  · rw [Finset.mem_filter] at hx
    have := every_parity (h := 3) (k := 3) (by norm_num) A hx.2 a lam
    simpa using this

end Quant.Ball
