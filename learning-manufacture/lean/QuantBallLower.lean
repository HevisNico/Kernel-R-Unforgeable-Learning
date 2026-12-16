module

public import QuantBallSelect

/-!
# How many queries are necessary?

Section "How many queries are necessary?" (label `lower`) of the note *Quantified
derandomization for polynomials and depth-three circuits*.

* `cover_cost`: covering the ball `H_k` (or half of it) by the support of a parity of `m` flat
  indicators with fewer than `2^h` ones requires `D(n,k) ≤ m D(h+k-1,k)`.
* `exists_balanced_bit`: a set of `s ≥ 5` points is split by some affine bit with more than `s/4`
  points on each side (second moment over a uniform affine bit).
* `exists_cover`: any set of at most `m a / 4` points lies in a disjoint union of at most `m`
  flats of dimension at most `a - 1`.
* `oracle_lower_bound`: Proposition `oracle`, for deterministic adaptive algorithms (decision
  trees), and `selector_lower_bound`, its version for three-label selectors.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## The cost of covering a fixed ball -/

/-- **Covering cost.** If a constant plus the parity of `m` flat indicators has fewer than `2^h`
ones and equals one on all of `H_k` (with `h + k ≤ n`), then `D(n, k) ≤ m D(h+k-1, k)`. -/
theorem cover_cost {m h k : ℕ} (hhk : h + k ≤ n) (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    (a : ZMod 2) (hE : (exc (flatSum a A) 0).card < 2 ^ h)
    (hcov : ∀ x ∈ ball n k, flatSum a A x = 1) : D n k ≤ m * D (h + k - 1) k := by
  have key := card_exc_inter_ball_le hhk A a 0 hE
  have : exc (flatSum a A) 0 ∩ ball n k = ball n k := by
    refine Finset.inter_eq_right.mpr fun x hx => ?_
    simp [exc, hcov x hx]
  rw [this, card_ball] at key
  exact key

/-- **Covering half the ball** costs at least half as many gates: if the support meets at least
half of `H_k`, then `D(n, k) ≤ 2 m D(h+k-1, k)`. -/
theorem cover_half_cost {m h k : ℕ} (hhk : h + k ≤ n)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a : ZMod 2)
    (hE : (exc (flatSum a A) 0).card < 2 ^ h)
    (hcov : D n k ≤ 2 * ((ball n k).filter fun x => flatSum a A x = 1).card) :
    D n k ≤ 2 * (m * D (h + k - 1) k) := by
  have key := card_exc_inter_ball_le hhk A a 0 hE
  have : exc (flatSum a A) 0 ∩ ball n k = (ball n k).filter fun x => flatSum a A x = 1 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    refine Finset.filter_congr fun x _ => ?_
    simp [exc, zmod2_ne_zero_iff]
  rw [this] at key
  omega

/-! ## Balanced affine bits -/

/-- The sign `(-1)^a` of `a ∈ 𝔽₂`, as an integer. -/
def sgn (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

lemma sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma zmod2_add_self' (x : Cube n) : x + x = 0 := by
  funext i; exact zmod2_add_self (x i)

/-- Orthogonality of characters: `∑_w (-1)^{⟨w, z⟩} = 2^n [z = 0]`. -/
lemma sum_sgn_dot (z : Cube n) :
    ∑ w : Cube n, sgn (w ⬝ᵥ z) = if z = 0 then 2 ^ n else 0 := by
  split_ifs with hz
  · subst hz
    simp [sgn, ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hzi : z i = 1 := (zmod2_ne_zero_iff _).mp hi
    have hflip : ∑ w : Cube n, sgn (w ⬝ᵥ z) = ∑ w : Cube n, sgn ((w + Pi.single i 1) ⬝ᵥ z) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) _).symm
    have hneg : ∀ w : Cube n, sgn ((w + Pi.single i 1) ⬝ᵥ z) = -sgn (w ⬝ᵥ z) := by
      intro w
      rw [add_dotProduct, single_dotProduct, hzi, one_mul, sgn_add]
      simp [sgn]
    simp only [hneg, Finset.sum_neg_distrib] at hflip
    linarith

/-- The affine bit `x ↦ ⟨w, x⟩ + c`. -/
def affBit (w : Cube n) (c : ZMod 2) : Cube n →ᵃ[ZMod 2] ZMod 2 :=
  (LinearMap.mk ⟨fun x => w ⬝ᵥ x, fun x y => dotProduct_add w x y⟩
    fun r x => by simp [dotProduct_smul]).toAffineMap + AffineMap.const (ZMod 2) (Cube n) c

lemma affBit_apply (w : Cube n) (c : ZMod 2) (x : Cube n) : affBit w c x = w ⬝ᵥ x + c := rfl

/-- Second moment: `∑_{w,c} (∑_{x∈S} (-1)^{⟨w,x⟩+c})² = 2^{n+1} |S|`. -/
lemma second_moment (S : Finset (Cube n)) :
    ∑ w : Cube n, ∑ c : ZMod 2, (∑ x ∈ S, sgn (w ⬝ᵥ x + c)) ^ 2 = 2 ^ (n + 1) * S.card := by
  have hpair : ∀ (w : Cube n) (c : ZMod 2) (x y : Cube n),
      sgn (w ⬝ᵥ x + c) * sgn (w ⬝ᵥ y + c) = sgn (w ⬝ᵥ (x + y)) := by
    intro w c x y
    rw [dotProduct_add, ← sgn_add]
    congr 1
    have := zmod2_add_self c
    calc w ⬝ᵥ x + c + (w ⬝ᵥ y + c) = w ⬝ᵥ x + w ⬝ᵥ y + (c + c) := by ring
      _ = w ⬝ᵥ x + w ⬝ᵥ y := by rw [this, add_zero]
  calc ∑ w : Cube n, ∑ c : ZMod 2, (∑ x ∈ S, sgn (w ⬝ᵥ x + c)) ^ 2
      = ∑ w : Cube n, ∑ c : ZMod 2, ∑ x ∈ S, ∑ y ∈ S, sgn (w ⬝ᵥ (x + y)) := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpair w c x y
    _ = ∑ x ∈ S, ∑ y ∈ S, 2 * ∑ w : Cube n, sgn (w ⬝ᵥ (x + y)) := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.mul_sum,
          Nat.cast_ofNat]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x ∈ S, 2 * 2 ^ n := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · rw [sum_sgn_dot, ite_eq_left (by rw [zmod2_add_self' x])]
        · intro y _ hyx
          rw [sum_sgn_dot, ite_eq_right]
          · ring
          · intro h
            apply hyx
            have := congrArg (· + y) h
            simp only [zero_add] at this
            rw [← this, add_assoc, zmod2_add_self' y, add_zero]
        · intro h; exact absurd hx h
    _ = 2 ^ (n + 1) * S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring

lemma sum_sgn_eq (S : Finset (Cube n)) (ψ : Cube n → ZMod 2) :
    ∑ x ∈ S, sgn (ψ x) =
      ((S.filter fun x => ψ x = 0).card : ℤ) - (S.filter fun x => ψ x = 1).card := by
  have h1 : (S.filter fun x => ψ x = 1) = S.filter fun x => ¬ ψ x = 0 :=
    Finset.filter_congr fun x _ => by rw [← ne_eq, zmod2_ne_zero_iff]
  rw [h1]
  simp only [sgn]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const]
  ring

lemma balanced_arith (N0 N1 s : ℕ) (htot : N0 + N1 = s) (hc : s < 4 * N0 → 4 * N1 ≤ s) :
    (s : ℤ) ^ 2 ≤ 4 * ((N0 : ℤ) - N1) ^ 2 := by
  have htot' : (N0 : ℤ) + N1 = s := by exact_mod_cast htot
  rcases lt_or_ge s (4 * N0) with h | h
  · have h' := hc h
    have : (4 * N1 : ℤ) ≤ s := by exact_mod_cast h'
    have : (s : ℤ) ≤ 2 * ((N0 : ℤ) - N1) := by linarith
    have : (0 : ℤ) ≤ s := by positivity
    nlinarith
  · have : (4 * N0 : ℤ) ≤ s := by exact_mod_cast h
    have : (s : ℤ) ≤ 2 * ((N1 : ℤ) - N0) := by linarith
    have : (0 : ℤ) ≤ s := by positivity
    nlinarith

/-- **A balanced affine bit.** A set of `s ≥ 5` points is split by some affine bit
`x ↦ ⟨w, x⟩ + c` with more than `s/4` points on each side. (A uniform affine bit gives a count
of mean `s/2` and variance `s/4`; Chebyshev bounds the failure probability by `4/s < 1`.) -/
theorem exists_balanced_bit (S : Finset (Cube n)) (hS : 5 ≤ S.card) :
    ∃ (w : Cube n) (c : ZMod 2), S.card < 4 * (S.filter fun x => affBit w c x = 0).card ∧
      S.card < 4 * (S.filter fun x => affBit w c x = 1).card := by
  by_contra hcon
  push Not at hcon
  have hbig : ∀ (w : Cube n) (c : ZMod 2),
      ((S.card : ℤ)) ^ 2 ≤ 4 * (∑ x ∈ S, sgn (w ⬝ᵥ x + c)) ^ 2 := by
    intro w c
    have hY := sum_sgn_eq S (fun x => affBit w c x)
    simp only [affBit_apply] at hY
    rw [hY]
    have htot := Finset.card_filter_add_card_filter_not (s := S) (fun x => affBit w c x = 0)
    have h1 : (S.filter fun x => ¬ affBit w c x = 0) = S.filter fun x => affBit w c x = 1 :=
      Finset.filter_congr fun x _ => by rw [← ne_eq, zmod2_ne_zero_iff]
    rw [h1] at htot
    have hc := hcon w c
    simp only [affBit_apply] at htot hc ⊢
    exact balanced_arith _ _ _ htot hc
  have hsum := second_moment S
  have hle : ∑ _w : Cube n, ∑ _c : ZMod 2, ((S.card : ℤ)) ^ 2 ≤
      ∑ w : Cube n, ∑ c : ZMod 2, 4 * (∑ x ∈ S, sgn (w ⬝ᵥ x + c)) ^ 2 :=
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun c _ => hbig w c
  simp only [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  have hP : (0 : ℤ) < 2 ^ n := by positivity
  have h5 : (5 : ℤ) ≤ S.card := by exact_mod_cast hS
  have h2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [h2] at hle
  have key : (2 : ℤ) ^ n * S.card * (S.card - 4) ≤ 0 := by nlinarith
  have : 0 < (2 : ℤ) ^ n * S.card * (S.card - 4) :=
    mul_pos (mul_pos hP (by linarith)) (by linarith)
  linarith

/-! ## Covering a set of queries by few disjoint small flats -/

/-- The cell `{x : ψ(x) = j}` of an affine bit. -/
def cell (ψ : Cube n →ᵃ[ZMod 2] ZMod 2) (j : ZMod 2) : AffineSubspace (ZMod 2) (Cube n) :=
  (affineSpan (ZMod 2) ({j} : Set (ZMod 2))).comap ψ

lemma mem_cell {ψ : Cube n →ᵃ[ZMod 2] ZMod 2} {j : ZMod 2} {x : Cube n} :
    x ∈ cell ψ j ↔ ψ x = j := by
  rw [cell, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]

/-- `L` is a family of pairwise disjoint flats inside `C`, of dimension at most `a - 1`,
covering `S`. -/
def IsCover (a : ℕ) (C : AffineSubspace (ZMod 2) (Cube n)) (S : Finset (Cube n))
    (L : Finset (AffineSubspace (ZMod 2) (Cube n))) : Prop :=
  (∀ F ∈ L, F ≤ C) ∧ (L : Set (AffineSubspace (ZMod 2) (Cube n))).PairwiseDisjoint
    (fun F => (F : Set (Cube n))) ∧ (∀ x ∈ S, ∃ F ∈ L, x ∈ F) ∧
    (∀ F ∈ L, finrank (ZMod 2) F.direction + 1 ≤ a)

lemma exists_cover_aux (a : ℕ) (ha : 4 ≤ a) : ∀ (s : ℕ) (S : Finset (Cube n)), S.card = s →
    S.Nonempty → ∀ C : AffineSubspace (ZMod 2) (Cube n), (∀ x ∈ S, x ∈ C) →
    ∃ L, IsCover a C S L ∧ (L.card = 1 ∨ L.card * a < 4 * s) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro S hs hne C hSC
  by_cases hsa : s ≤ a
  · refine ⟨{affineSpan (ZMod 2) (S : Set (Cube n))}, ⟨?_, ?_, ?_, ?_⟩, Or.inl rfl⟩
    · intro F hF
      rw [Finset.mem_singleton] at hF
      rw [hF, affineSpan_le]
      exact fun x hx => hSC x hx
    · simp
    · intro x hx
      exact ⟨_, Finset.mem_singleton_self _, subset_affineSpan (ZMod 2) _ hx⟩
    · intro F hF
      rw [Finset.mem_singleton] at hF
      rw [hF, direction_affineSpan]
      have hpos : 0 < s := hs ▸ Finset.card_pos.mpr hne
      have := finrank_vectorSpan_image_finset_le (ZMod 2) (id : Cube n → Cube n) S
        (n := s - 1) (by omega)
      rw [Finset.image_id] at this
      omega
  · push Not at hsa
    obtain ⟨w, c, h0, h1⟩ := exists_balanced_bit S (by omega)
    set ψ := affBit w c
    set S0 := S.filter fun x => ψ x = 0
    set S1 := S.filter fun x => ψ x = 1
    have htot : S0.card + S1.card = s := by
      rw [← hs, ← Finset.card_filter_add_card_filter_not (s := S) (fun x => ψ x = 0)]
      congr 1
      exact congrArg Finset.card (Finset.filter_congr fun x _ => by
        rw [← ne_eq, zmod2_ne_zero_iff])
    have hne0 : S0.Nonempty := Finset.card_pos.mp (by omega)
    have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨L0, hL0, hc0⟩ := ih S0.card (by omega) S0 rfl hne0 (C ⊓ cell ψ 0) fun x hx => by
      rw [Finset.mem_filter] at hx
      exact (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hSC x hx.1, mem_cell.mpr hx.2⟩
    obtain ⟨L1, hL1, hc1⟩ := ih S1.card (by omega) S1 rfl hne1 (C ⊓ cell ψ 1) fun x hx => by
      rw [Finset.mem_filter] at hx
      exact (AffineSubspace.mem_inf_iff _ _ _).mpr ⟨hSC x hx.1, mem_cell.mpr hx.2⟩
    have hsub0 : ∀ F ∈ L0, F ≤ cell ψ 0 := fun F hF => (hL0.1 F hF).trans inf_le_right
    have hsub1 : ∀ F ∈ L1, F ≤ cell ψ 1 := fun F hF => (hL1.1 F hF).trans inf_le_right
    refine ⟨L0 ∪ L1, ⟨?_, ?_, ?_, ?_⟩, Or.inr ?_⟩
    · intro F hF
      rcases Finset.mem_union.mp hF with hF | hF
      · exact (hL0.1 F hF).trans inf_le_left
      · exact (hL1.1 F hF).trans inf_le_left
    · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
      refine ⟨hL0.2.1, hL1.2.1, fun F hF G hG _ => ?_⟩
      rw [Set.disjoint_left]
      intro x hxF hxG
      have e0 := mem_cell.mp (hsub0 F hF hxF)
      have e1 := mem_cell.mp (hsub1 G hG hxG)
      rw [e0] at e1
      exact zero_ne_one e1
    · intro x hx
      rcases zmod2_cases (ψ x) with hψ | hψ
      · obtain ⟨F, hF, hxF⟩ := hL0.2.2.1 x (Finset.mem_filter.mpr ⟨hx, hψ⟩)
        exact ⟨F, Finset.mem_union_left _ hF, hxF⟩
      · obtain ⟨F, hF, hxF⟩ := hL1.2.2.1 x (Finset.mem_filter.mpr ⟨hx, hψ⟩)
        exact ⟨F, Finset.mem_union_right _ hF, hxF⟩
    · intro F hF
      rcases Finset.mem_union.mp hF with hF | hF
      · exact hL0.2.2.2 F hF
      · exact hL1.2.2.2 F hF
    · have hu := Finset.card_union_le L0 L1
      have hc0' : L0.card * a < 4 * S0.card := by
        rcases hc0 with h | h
        · rw [h]; omega
        · exact h
      have hc1' : L1.card * a < 4 * S1.card := by
        rcases hc1 with h | h
        · rw [h]; omega
        · exact h
      calc (L0 ∪ L1).card * a ≤ (L0.card + L1.card) * a := Nat.mul_le_mul_right _ hu
        _ = L0.card * a + L1.card * a := by ring
        _ < 4 * S0.card + 4 * S1.card := by omega
        _ = 4 * s := by omega

/-- **Covering the queries.** If `m ≥ 1`, `a ≥ 4` and `4 |S| ≤ m a`, then `S` lies in a
disjoint union of at most `m` flats of dimension at most `a - 1`. -/
theorem exists_cover {m a : ℕ} (hm : 1 ≤ m) (ha : 4 ≤ a) (S : Finset (Cube n))
    (hS : 4 * S.card ≤ m * a) :
    ∃ L, IsCover a ⊤ S L ∧ L.card ≤ m := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · refine ⟨∅, ⟨by simp, by simp, by simp [hS0], by simp⟩, by simp⟩
  · obtain ⟨L, hL, hc⟩ := exists_cover_aux a ha S.card S rfl hne ⊤ fun x _ => trivial
    refine ⟨L, hL, ?_⟩
    rcases hc with h | h
    · omega
    · by_contra hlt
      push Not at hlt
      have : m * a < L.card * a := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega

/-- A flat of dimension `u` has at most `2^u` points. -/
lemma card_flat_le (A : AffineSubspace (ZMod 2) (Cube n)) [DecidablePred (· ∈ A)] :
    (univ.filter (· ∈ A)).card ≤ 2 ^ finrank (ZMod 2) A.direction := by
  classical
  rcases (A : Set (Cube n)).eq_empty_or_nonempty with hA | ⟨p, hp⟩
  · have : (univ.filter (· ∈ A)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hx; have : x ∈ (A : Set (Cube n)) := hx; rw [hA] at this; exact this
    rw [this]; simp
  · have hinj : Set.InjOn (fun x : Cube n => x - p) (univ.filter (· ∈ A) : Finset (Cube n)) :=
      fun x _ y _ h => by simpa using h
    have hmaps : ∀ x ∈ univ.filter (· ∈ A), (fun x : Cube n => x - p) x ∈
        univ.filter (· ∈ A.direction) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, AffineSubspace.vsub_mem_direction hx.2 hp⟩
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    have h2 : (univ.filter (· ∈ A.direction)).card = 2 ^ finrank (ZMod 2) A.direction := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    omega

/-- The union of a cover has fewer than `2^h` points when it has at most `m` flats of dimension
at most `a - 1` and `a = h - ⌈log₂ m⌉ ≥ 4`. -/
lemma card_union_lt {m h : ℕ} (ha : 4 ≤ h - Nat.clog 2 m)
    {Q : Finset (Cube n)} {L : Finset (AffineSubspace (ZMod 2) (Cube n))}
    (hL : IsCover (h - Nat.clog 2 m) ⊤ Q L) (hLm : L.card ≤ m) [DecidablePred fun x : Cube n => ∃ F ∈ L, x ∈ F] :
    (univ.filter fun x : Cube n => ∃ F ∈ L, x ∈ F).card < 2 ^ h := by
  classical
  set a := h - Nat.clog 2 m
  have hsub : (univ.filter fun x : Cube n => ∃ F ∈ L, x ∈ F) ⊆
      L.biUnion fun F => univ.filter (· ∈ F) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨F, hF, hxF⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨F, hF, by simpa using hxF⟩
  have hcardF : ∀ F ∈ L, (univ.filter (· ∈ F)).card ≤ 2 ^ (a - 1) := by
    intro F hF
    refine (card_flat_le F).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := hL.2.2.2 F hF; omega
  have hclog : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have hpow : 2 ^ Nat.clog 2 m * 2 ^ (a - 1) = 2 ^ (h - 1) := by
    rw [← pow_add]; congr 1; omega
  have hlt : 2 ^ (h - 1) < 2 ^ h := Nat.pow_lt_pow_right (by norm_num) (by omega)
  calc (univ.filter fun x : Cube n => ∃ F ∈ L, x ∈ F).card
      ≤ (L.biUnion fun F => univ.filter (· ∈ F)).card := Finset.card_le_card hsub
    _ ≤ ∑ F ∈ L, (univ.filter (· ∈ F)).card := Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ L, 2 ^ (a - 1) := Finset.sum_le_sum hcardF
    _ = L.card * 2 ^ (a - 1) := by simp
    _ ≤ 2 ^ Nat.clog 2 m * 2 ^ (a - 1) := Nat.mul_le_mul_right _ (hLm.trans hclog)
    _ = 2 ^ (h - 1) := hpow
    _ < 2 ^ h := hlt

/-- For a disjoint family, `∑_{F ∈ L} 1[x ∈ F] = 1[x ∈ ⋃ L]`. -/
lemma sum_flatInd_disjoint {L : Finset (AffineSubspace (ZMod 2) (Cube n))}
    (hL : (L : Set (AffineSubspace (ZMod 2) (Cube n))).PairwiseDisjoint
      (fun F => (F : Set (Cube n)))) (x : Cube n) [Decidable (∃ F ∈ L, x ∈ F)] :
    ∑ F ∈ L, flatInd F x = if ∃ F ∈ L, x ∈ F then 1 else 0 := by
  split_ifs with h
  · obtain ⟨F, hF, hxF⟩ := h
    rw [Finset.sum_eq_single F]
    · exact flatInd_of_mem hxF
    · intro G hG hGF
      refine flatInd_of_notMem fun hxG => ?_
      exact Set.disjoint_left.mp (hL hG hF hGF) hxG hxF
    · intro hF'; exact absurd hF hF'
  · push Not at h
    exact Finset.sum_eq_zero fun F hF => flatInd_of_notMem (h F hF)

/-- The parity `a + ∑_{F ∈ L} 1[x ∈ F]` of a finite family of flats, as a flat sum. -/
noncomputable def finsetSum (a : ZMod 2) (L : Finset (AffineSubspace (ZMod 2) (Cube n))) :
    Cube n → ZMod 2 :=
  flatSum a fun j : Fin L.card => (L.equivFin.symm j).1

lemma finsetSum_apply (a : ZMod 2) (L : Finset (AffineSubspace (ZMod 2) (Cube n))) (x : Cube n) :
    finsetSum a L x = a + ∑ F ∈ L, flatInd F x := by
  rw [finsetSum, flatSum, ← Finset.sum_coe_sort L]
  congr 1
  exact Equiv.sum_comp L.equivFin.symm (fun F => flatInd F.1 x)

/-! ## Deterministic adaptive algorithms -/

/-- A deterministic adaptive evaluation algorithm: a decision tree that queries points of the
cube, receives answers in `α` and outputs an element of `β`. -/
inductive DTree (n : ℕ) (α β : Type) where
  | done (b : β) : DTree n α β
  | ask (x : Cube n) (next : α → DTree n α β) : DTree n α β

namespace DTree

variable {α β : Type}

/-- The output of the algorithm on the function `f`. -/
def run : DTree n α β → (Cube n → α) → β
  | done b, _ => b
  | ask x next, f => run (next (f x)) f

/-- The number of evaluations made on the function `f`. -/
def cost : DTree n α β → (Cube n → α) → ℕ
  | done _, _ => 0
  | ask x next, f => cost (next (f x)) f + 1

/-- The queries made when every answer is `a₀`. -/
def path (a₀ : α) : DTree n α β → List (Cube n)
  | done _ => []
  | ask x next => x :: path a₀ (next a₀)

/-- If `f` answers `a₀` on every query of the `a₀`-transcript, the run is unchanged. -/
lemma run_of_agree (a₀ : α) : ∀ (t : DTree n α β) (f : Cube n → α),
    (∀ x ∈ t.path a₀, f x = a₀) → t.run f = t.run (fun _ => a₀) ∧ t.cost f = (t.path a₀).length
  | done _, _, _ => ⟨rfl, rfl⟩
  | ask x next, f, hf => by
    have hx : f x = a₀ := hf x List.mem_cons_self
    have ih := run_of_agree a₀ (next a₀) f fun y hy => hf y (List.mem_cons_of_mem _ hy)
    simp only [run, cost, path, hx, List.length_cons]
    exact ⟨ih.1, by rw [ih.2]⟩

end DTree

/-- `f` is a constant plus the parity of at most `m` flat indicators. -/
def IsFlatParity (m : ℕ) (f : Cube n → ZMod 2) : Prop :=
  ∃ r ≤ m, ∃ (a : ZMod 2) (A : Fin r → AffineSubspace (ZMod 2) (Cube n)), f = flatSum a A

/-- The promise of the decision problem: `f` is a constant plus at most `m` flat indicators and
differs from `b` on fewer than `2^h` points. -/
def Promise (m h : ℕ) (f : Cube n → ZMod 2) (b : ZMod 2) : Prop :=
  IsFlatParity m f ∧ (exc f b).card < 2 ^ h

lemma isFlatParity_const (m : ℕ) (c : ZMod 2) : IsFlatParity m (fun _ : Cube n => c) :=
  ⟨0, Nat.zero_le _, c, Fin.elim0, by funext x; simp [flatSum]⟩

/-- **Proposition `oracle`.** Let `m ≥ 1` and `a = h - ⌈log₂ m⌉ ≥ 4`. Every deterministic
adaptive algorithm that recovers the common bit `b` of every constant plus at most `m` flat
indicators with fewer than `2^h` exceptions makes more than `m a / 4` evaluations on some such
input. -/
theorem oracle_lower_bound {m h : ℕ} (hm : 1 ≤ m) (ha : 4 ≤ h - Nat.clog 2 m)
    (t : DTree n (ZMod 2) (ZMod 2)) (hcorrect : ∀ f b, Promise m h f b → t.run f = b) :
    ∃ f b, Promise m h f b ∧ m * (h - Nat.clog 2 m) < 4 * t.cost f := by
  classical
  by_contra hcon
  push Not at hcon
  have hP0 : Promise m h (fun _ : Cube n => (0 : ZMod 2)) 0 :=
    ⟨isFlatParity_const m 0, by simp [exc]⟩
  have hcost0 := hcon _ _ hP0
  have hrun0 := hcorrect _ _ hP0
  have hQ : 4 * (t.path 0).toFinset.card ≤ m * (h - Nat.clog 2 m) := by
    have h1 : (t.path 0).toFinset.card ≤ (t.path 0).length := List.toFinset_card_le _
    have h2 := (DTree.run_of_agree 0 t (fun _ : Cube n => (0 : ZMod 2)) fun _ _ => rfl).2
    omega
  obtain ⟨L, hL, hLm⟩ := exists_cover hm ha _ hQ
  have hf1 : ∀ x, finsetSum 1 L x = 1 + if ∃ F ∈ L, x ∈ F then 1 else 0 := fun x => by
    rw [finsetSum_apply, sum_flatInd_disjoint hL.2.1]
  have hexc : exc (finsetSum 1 L) 1 = univ.filter fun x => ∃ F ∈ L, x ∈ F := by
    ext x
    simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and, hf1]
    split_ifs with h <;> simp [h]
  have hP1 : Promise m h (finsetSum 1 L) 1 :=
    ⟨⟨L.card, hLm, 1, _, rfl⟩, by rw [hexc]; exact card_union_lt ha hL hLm⟩
  have hagree : ∀ x ∈ t.path 0, finsetSum 1 L x = 0 := by
    intro x hx
    rw [hf1, ite_eq_left (hL.2.2.1 x (List.mem_toFinset.mpr hx))]
    decide
  have := (DTree.run_of_agree 0 t _ hagree).1
  rw [hcorrect _ _ hP1, hrun0] at this
  exact one_ne_zero this

/-- **The selector lower bound.** Let `m ≥ 1` and `a = h - ⌈log₂ m⌉ ≥ 4`, and let `π` be any
projection. Every deterministic adaptive three-label selector that returns a label with at least
`2^h` witnesses whenever `π ∘ F` is a constant plus at most `m` flat indicators makes more than
`m a / 4` evaluations on some such input. -/
theorem selector_lower_bound {m h : ℕ} (hm : 1 ≤ m) (ha : 4 ≤ h - Nat.clog 2 m)
    (π : Fin 3 → ZMod 2) (t : DTree n (Fin 3) (Fin 3))
    (hcorrect : ∀ F : Cube n → Fin 3, IsFlatParity m (fun x => π (F x)) →
      2 ^ h ≤ (univ.filter fun x => F x ≠ t.run F).card) :
    ∃ F : Cube n → Fin 3, IsFlatParity m (fun x => π (F x)) ∧
      m * (h - Nat.clog 2 m) < 4 * t.cost F := by
  classical
  by_contra hcon
  push Not at hcon
  have hcost0 := hcon (fun _ : Cube n => (0 : Fin 3)) (isFlatParity_const m (π 0))
  have hQ : 4 * (t.path 0).toFinset.card ≤ m * (h - Nat.clog 2 m) := by
    have h1 : (t.path 0).toFinset.card ≤ (t.path 0).length := List.toFinset_card_le _
    have h2 := (DTree.run_of_agree 0 t (fun _ : Cube n => (0 : Fin 3)) fun _ _ => rfl).2
    omega
  obtain ⟨L, hL, hLm⟩ := exists_cover hm ha _ hQ
  set i₀ := t.run fun _ : Cube n => (0 : Fin 3)
  set F₁ : Cube n → Fin 3 := fun x => if ∃ G ∈ L, x ∈ G then 0 else i₀
  have hagree : ∀ x ∈ t.path 0, F₁ x = 0 := fun x hx => by
    simp only [F₁]; rw [ite_eq_left (hL.2.2.1 x (List.mem_toFinset.mpr hx))]
  have hrun : t.run F₁ = i₀ := (DTree.run_of_agree 0 t _ hagree).1
  have hpar : IsFlatParity m (fun x => π (F₁ x)) := by
    by_cases hπ : π 0 = π i₀
    · have : (fun x => π (F₁ x)) = fun _ => π i₀ := by
        funext x; simp only [F₁]; split_ifs <;> simp [hπ]
      rw [this]; exact isFlatParity_const m _
    · refine ⟨L.card, hLm, π i₀, fun j => (L.equivFin.symm j).1, ?_⟩
      funext x
      rw [← finsetSum, finsetSum_apply, sum_flatInd_disjoint hL.2.1]
      simp only [F₁]
      split_ifs with h
      · show π 0 = π i₀ + 1
        rcases zmod2_cases (π 0) with h0 | h0 <;> rcases zmod2_cases (π i₀) with h1 | h1 <;>
          first | exact absurd (h0.trans h1.symm) hπ | (rw [h0, h1]; decide)
      · simp
  have hwit := hcorrect F₁ hpar
  rw [hrun] at hwit
  have hsub : (univ.filter fun x => F₁ x ≠ i₀) ⊆ univ.filter fun x => ∃ F ∈ L, x ∈ F := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F₁] at hx ⊢
    by_contra h
    exact hx (by rw [ite_eq_right h])
  have := card_union_lt ha hL hLm
  have := Finset.card_le_card hsub
  omega

end Quant.Ball
