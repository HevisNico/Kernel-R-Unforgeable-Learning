module

public import QuantLargeHankel

/-!
# Detecting the origin: the probability estimates over the random parametrization

This file formalizes the probabilistic part of the subsection "Detecting the origin" of the
note "Quantified derandomization for polynomials and depth-three circuits".

Fix a point `x`. For a uniform matrix `A : Matrix (Fin n) (Fin d) F` and a uniform projection
`b : Fin d → F`, consider the support `B_x = {t : g(x + A t) ≠ 0}` and the projected nodes
`z_t = b · t`.

* `card_filter_add_surj`: a surjective additive map has equal fibres, so for `t ≠ 0` the point
  `x + A t` is uniform.
* `markov_support`: `Pr_A[|B_x| > L] ≤ (1 + C) / L` when `Pr[g(U) ≠ 0] ≤ C q^{-d}`.
* `card_not_injOn_le`: `Pr_b[z not injective on a set of size m] ≤ m² / q`.
* `card_bad_le`: the rank-comparison bit `rk K_1(x) < rk K_0(x)` equals `[g(x) ≠ 0]` except with
  probability at most `(1 + C)/L + (L+1)²/q` over `(A, b)`.
-/

@[expose] public section

namespace Quant.Large

open Matrix Finset

section Uniform

/-- A surjective additive map between finite groups has fibres of equal size: the number of `v`
with `c + φ v` in a set is proportional to the size of the set. -/
theorem card_filter_add_surj {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [Fintype W] (φ : V →+ W) (hφ : Function.Surjective φ) (c : W) (p : W → Prop)
    [DecidablePred p] :
    #{v | p (c + φ v)} * Fintype.card W = Fintype.card V * #{w | p w} := by
  classical
  have key : ∀ y : W, #{v | p (c + φ v)} = #{v | p (c + φ v + y)} := by
    intro y
    obtain ⟨u, hu⟩ := hφ y
    rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (Equiv.addRight u)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [map_add, hu, add_assoc]
  calc #{v | p (c + φ v)} * Fintype.card W = ∑ y : W, #{v | p (c + φ v + y)} := by
        rw [Finset.sum_congr rfl fun y _ => (key y).symm]
        simp [mul_comm]
    _ = ∑ v : V, ∑ y : W, if p (c + φ v + y) then 1 else 0 := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
    _ = ∑ v : V, ∑ y : W, if p y then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Equiv.sum_comp (Equiv.addLeft (c + φ v)) (fun y => if p y then 1 else 0)
    _ = Fintype.card V * #{w | p w} := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.card_filter]

variable {F : Type*} [Field F] [Fintype F]

/-- `A ↦ A t` as an additive map. -/
def mulVecHom {n d : ℕ} (t : Fin d → F) : Matrix (Fin n) (Fin d) F →+ (Fin n → F) where
  toFun A := A *ᵥ t
  map_zero' := zero_mulVec t
  map_add' A B := add_mulVec A B t

omit [Fintype F] in
theorem mulVecHom_surjective {n d : ℕ} {t : Fin d → F} (ht : t ≠ 0) :
    Function.Surjective (mulVecHom (n := n) t) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  intro y
  refine ⟨Matrix.of fun i l => if l = k then y i / t k else 0, ?_⟩
  funext i
  simp [mulVecHom, Matrix.mulVec, dotProduct, hk]

/-- `b ↦ b · s` as an additive map. -/
def dotHom {d : ℕ} (s : Fin d → F) : (Fin d → F) →+ F where
  toFun b := b ⬝ᵥ s
  map_zero' := zero_dotProduct s
  map_add' b c := add_dotProduct b c s

omit [Fintype F] in
theorem dotHom_surjective {d : ℕ} {s : Fin d → F} (hs : s ≠ 0) :
    Function.Surjective (dotHom s) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (funext h)
  intro c
  refine ⟨Pi.single k (c / s k), ?_⟩
  simp [dotHom, hk]

end Uniform

section Markov

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The support `B_x = {t : g(x + A t) ≠ 0}` of the parametrization through `x`. -/
def paramSupport {n d : ℕ} (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (x : Fin n → F) : Finset (Fin d → F) :=
  {t | g (x + A *ᵥ t) ≠ 0}

/-- For `t ≠ 0`, the point `x + A t` is uniform over `A`. -/
theorem card_shift_nonzero {n d : ℕ} (g : (Fin n → F) → F) (x : Fin n → F) {t : Fin d → F}
    (ht : t ≠ 0) :
    (#{A : Matrix (Fin n) (Fin d) F | g (x + A *ᵥ t) ≠ 0} : ℝ) =
      Fintype.card (Matrix (Fin n) (Fin d) F) * (#{y | g y ≠ 0} : ℝ) /
        (Fintype.card F : ℝ) ^ n := by
  have h := card_filter_add_surj (mulVecHom (n := n) t) (mulVecHom_surjective ht) x
    (fun y => g y ≠ 0)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  rw [eq_div_iff hq.ne']
  exact_mod_cast h

/-- The expected size of `B_x` is at most `1 + (q^d - 1) Pr[g(U) ≠ 0]`. -/
theorem sum_card_paramSupport_le {n d : ℕ} (g : (Fin n → F) → F) (x : Fin n → F) (C : ℝ)
    (hg : (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n ≤ C / (Fintype.card F : ℝ) ^ d) :
    (∑ A : Matrix (Fin n) (Fin d) F, (#(paramSupport g A x) : ℝ)) ≤
      Fintype.card (Matrix (Fin n) (Fin d) F) * (1 + C) := by
  classical
  set NM : ℝ := (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ)
  set μ : ℝ := (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n
  have hq : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hqd : (0 : ℝ) < (Fintype.card F : ℝ) ^ d := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  -- exchange the sums
  have hswap : (∑ A : Matrix (Fin n) (Fin d) F, (#(paramSupport g A x) : ℝ)) =
      ∑ t : Fin d → F, (#{A : Matrix (Fin n) (Fin d) F | g (x + A *ᵥ t) ≠ 0} : ℝ) := by
    simp only [paramSupport, Finset.natCast_card_filter]
    exact Finset.sum_comm
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → F))]
  have h0 : (#{A : Matrix (Fin n) (Fin d) F | g (x + A *ᵥ (0 : Fin d → F)) ≠ 0} : ℝ) ≤ NM := by
    have := Finset.card_filter_le (Finset.univ : Finset (Matrix (Fin n) (Fin d) F))
      (fun A => g (x + A *ᵥ (0 : Fin d → F)) ≠ 0)
    rw [Finset.card_univ] at this
    simp only [NM]
    exact_mod_cast this
  have hrest : ∑ t ∈ Finset.univ.erase (0 : Fin d → F),
      (#{A : Matrix (Fin n) (Fin d) F | g (x + A *ᵥ t) ≠ 0} : ℝ) =
      ((Fintype.card F : ℝ) ^ d - 1) * (NM * μ) := by
    rw [Finset.sum_congr rfl fun t ht => by
      rw [card_shift_nonzero g x (Finset.ne_of_mem_erase ht), mul_div_assoc]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]
  rw [hrest]
  have hμ : ((Fintype.card F : ℝ) ^ d - 1) * μ ≤ C := by
    have : μ ≤ C / (Fintype.card F : ℝ) ^ d := hg
    calc ((Fintype.card F : ℝ) ^ d - 1) * μ ≤ (Fintype.card F : ℝ) ^ d * μ := by
          nlinarith
      _ ≤ (Fintype.card F : ℝ) ^ d * (C / (Fintype.card F : ℝ) ^ d) := by gcongr
      _ = C := by field_simp
  have hNM : 0 ≤ NM := by positivity
  nlinarith

/-- **Markov's inequality** for the support size: `Pr_A[|B_x| > L] ≤ (1 + C)/L`. -/
theorem markov_support {n d : ℕ} (g : (Fin n → F) → F) (x : Fin n → F) (C : ℝ)
    (hg : (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n ≤ C / (Fintype.card F : ℝ) ^ d)
    (L : ℕ) :
    (#{A : Matrix (Fin n) (Fin d) F | L < #(paramSupport g A x)} : ℝ) * L ≤
      Fintype.card (Matrix (Fin n) (Fin d) F) * (1 + C) := by
  classical
  refine le_trans ?_ (sum_card_paramSupport_le g x C hg)
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ => ?_
  split_ifs with h
  · rw [one_mul]
    exact_mod_cast h.le
  · rw [zero_mul]
    positivity

end Markov

section Collision

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- For `s ≠ 0`, `Pr_b[b · s = 0] = 1/q`. -/
theorem card_dot_eq_zero {d : ℕ} {s : Fin d → F} (hs : s ≠ 0) :
    #{b : Fin d → F | b ⬝ᵥ s = 0} * Fintype.card F = Fintype.card F ^ d := by
  have h := card_filter_add_surj (dotHom s) (dotHom_surjective hs) 0 (fun y => y = 0)
  simp only [zero_add, Fintype.card_fun, Fintype.card_fin] at h
  rw [show #{b : Fin d → F | b ⬝ᵥ s = 0} = #{v | dotHom s v = 0} from rfl, h]
  simp [Finset.filter_eq']

/-- **Collisions of the projection.** For a set `B` of `m` parameters, the projections `b · t`,
`t ∈ B`, fail to be distinct for at most a `m² / q` fraction of `b`. -/
theorem card_not_injOn_le {d : ℕ} (B : Finset (Fin d → F)) :
    (#{b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} : ℝ) *
        Fintype.card F ≤ (#B : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ d := by
  classical
  set P := B.offDiag
  have hsub : ({b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} :
      Finset (Fin d → F)) ⊆ P.biUnion fun pr => {b : Fin d → F | b ⬝ᵥ (pr.1 - pr.2) = 0} := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.InjOn, not_forall] at hb
    obtain ⟨t, ht, t', ht', heq, hne⟩ := hb
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(t, t'), ?_, ?_⟩
    · simp only [P, Finset.mem_offDiag]
      exact ⟨ht, ht', hne⟩
    · simp only [dotProduct_sub]
      exact sub_eq_zero.mpr heq
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpair : ∀ pr ∈ P, (#{b : Fin d → F | b ⬝ᵥ (pr.1 - pr.2) = 0} : ℝ) * Fintype.card F =
      (Fintype.card F : ℝ) ^ d := by
    intro pr hpr
    simp only [P, Finset.mem_offDiag] at hpr
    have := card_dot_eq_zero (F := F) (sub_ne_zero.mpr hpr.2.2)
    exact_mod_cast this
  calc (#{b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} : ℝ) *
        Fintype.card F
      ≤ (∑ pr ∈ P, (#{b : Fin d → F | b ⬝ᵥ (pr.1 - pr.2) = 0} : ℝ)) * Fintype.card F := by
        gcongr
        exact_mod_cast hcard
    _ = ∑ pr ∈ P, (Fintype.card F : ℝ) ^ d := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hpair
    _ = (#P : ℝ) * (Fintype.card F : ℝ) ^ d := by simp
    _ ≤ (#B : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ d := by
        gcongr
        have : #P ≤ #B ^ 2 := by
          rw [Finset.offDiag_card, sq]
          exact Nat.sub_le _ _
        exact_mod_cast this

end Collision

section Detect

variable {F : Type*} [Field F] [Fintype F]

/-- The moment matrix `K_e(x) = (M_{i+j+e}(x))_{i,j<L}` with
`M_j(x) = ∑_{t ∈ F^d} (b · t)^j g(x + A t)`. -/
def momentMat {n d : ℕ} (L e : ℕ) (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (x : Fin n → F) : Matrix (Fin L) (Fin L) F :=
  momentMatrix L e (fun t => b ⬝ᵥ t) (fun t => g (x + A *ᵥ t))

theorem momentMat_apply {n d : ℕ} (L e : ℕ) (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (x : Fin n → F) (i j : Fin L) :
    momentMat L e g A b x i j = ∑ t : Fin d → F, (b ⬝ᵥ t) ^ ((i : ℕ) + j + e) * g (x + A *ᵥ t) :=
  rfl

/-- The rank-comparison bit `rk K_1(x) < rk K_0(x)`. -/
def rankBit {n d : ℕ} (L : ℕ) (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (x : Fin n → F) : Prop :=
  (momentMat L 1 g A b x).rank < (momentMat L 0 g A b x).rank

noncomputable instance {n d : ℕ} (L : ℕ) (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (x : Fin n → F) : Decidable (rankBit L g A b x) := by
  unfold rankBit; infer_instance

/-- **Detecting the origin (equation (rankdrop)).** If `|B_x| ≤ L` and the projections of
`B_x ∪ {0}` are distinct, the rank comparison recovers `[g(x) ≠ 0]`. -/
theorem rankBit_iff [DecidableEq F] {n d : ℕ} (L : ℕ) (g : (Fin n → F) → F) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (x : Fin n → F) (hB : #(paramSupport g A x) ≤ L)
    (hinj : Set.InjOn (fun t => b ⬝ᵥ t) ((paramSupport g A x : Set (Fin d → F)) ∪ {0})) :
    rankBit L g A b x ↔ g x ≠ 0 := by
  have hz : Set.InjOn (fun t => b ⬝ᵥ t)
      ({t | (fun t => g (x + A *ᵥ t)) t ≠ 0} ∪ {0}) := by
    convert hinj using 2
    ext t
    simp [paramSupport]
  have h := rank_drop L (fun t => b ⬝ᵥ t) (fun t => g (x + A *ᵥ t)) 0 (dotProduct_zero b)
    hB hz
  simp only [mulVec_zero, add_zero] at h
  unfold rankBit momentMat
  rw [h]
  split_ifs with hg <;> simp [hg]

/-- **Pointwise recovery.** For each fixed `x`, the rank-comparison bit differs from
`[g(x) ≠ 0]` for at most a `(1 + C)/L + (L + 1)²/q` fraction of the pairs `(A, b)`. -/
theorem card_bad_le [DecidableEq F] {n d : ℕ} (g : (Fin n → F) → F) (x : Fin n → F) (C : ℝ)
    (hg : (#{y | g y ≠ 0} : ℝ) / (Fintype.card F : ℝ) ^ n ≤ C / (Fintype.card F : ℝ) ^ d)
    (L : ℕ) (hL : 0 < L) :
    (#{p : Matrix (Fin n) (Fin d) F × (Fin d → F) |
        ¬ (rankBit L g p.1 p.2 x ↔ g x ≠ 0)} : ℝ) ≤
      ((1 + C) / L + ((L : ℝ) + 1) ^ 2 / Fintype.card F) *
        (Fintype.card (Matrix (Fin n) (Fin d) F) * (Fintype.card F : ℝ) ^ d) := by
  set NM : ℝ := (Fintype.card (Matrix (Fin n) (Fin d) F) : ℝ)
  set Q : ℝ := (Fintype.card F : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have hQd : (Fintype.card (Fin d → F) : ℝ) = Q ^ d := by simp [Q]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  -- bound for each fixed `A`
  have hA : ∀ A : Matrix (Fin n) (Fin d) F,
      (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ) ≤
        (if L < #(paramSupport g A x) then Q ^ d else 0) + ((L : ℝ) + 1) ^ 2 * Q ^ d / Q := by
    intro A
    split_ifs with hbig
    · have : (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ) ≤ Q ^ d := by
        rw [← hQd]
        exact_mod_cast Finset.card_filter_le _ _
      have : 0 ≤ ((L : ℝ) + 1) ^ 2 * Q ^ d / Q := by positivity
      linarith
    · push Not at hbig
      set B := paramSupport g A x ∪ {0}
      have hsub : ({b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : Finset _) ⊆
          ({b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} :
            Finset (Fin d → F)) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro hinj
        apply hb
        apply rankBit_iff L g A b x hbig
        simpa [B] using hinj
      have hBcard : (#B : ℝ) ≤ L + 1 := by
        have : #B ≤ #(paramSupport g A x) + 1 := by
          simpa [B] using Finset.card_union_le (paramSupport g A x) {0}
        have : #B ≤ L + 1 := by omega
        exact_mod_cast this
      have hcol := card_not_injOn_le (F := F) B
      have h1 : (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ) ≤
          (#{b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      rw [zero_add, le_div_iff₀ hQ]
      calc (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ) * Q
          ≤ (#{b : Fin d → F | ¬ Set.InjOn (fun t => b ⬝ᵥ t) (B : Set (Fin d → F))} : ℝ) * Q := by
            gcongr
        _ ≤ (#B : ℝ) ^ 2 * Q ^ d := hcol
        _ ≤ ((L : ℝ) + 1) ^ 2 * Q ^ d := by
            gcongr
  -- sum over `A`
  have hprod : (#{p : Matrix (Fin n) (Fin d) F × (Fin d → F) |
        ¬ (rankBit L g p.1 p.2 x ↔ g x ≠ 0)} : ℝ) =
      ∑ A : Matrix (Fin n) (Fin d) F,
        (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Fintype.sum_prod_type _
  have hmark := markov_support g x C hg L
  have hbig : (∑ A : Matrix (Fin n) (Fin d) F,
      (if L < #(paramSupport g A x) then Q ^ d else 0)) =
      (#{A : Matrix (Fin n) (Fin d) F | L < #(paramSupport g A x)} : ℝ) * Q ^ d := by
    rw [Finset.natCast_card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  rw [hprod]
  calc (∑ A : Matrix (Fin n) (Fin d) F,
        (#{b : Fin d → F | ¬ (rankBit L g A b x ↔ g x ≠ 0)} : ℝ))
      ≤ ∑ A : Matrix (Fin n) (Fin d) F,
        ((if L < #(paramSupport g A x) then Q ^ d else 0) + ((L : ℝ) + 1) ^ 2 * Q ^ d / Q) :=
        Finset.sum_le_sum fun A _ => hA A
    _ = (#{A : Matrix (Fin n) (Fin d) F | L < #(paramSupport g A x)} : ℝ) * Q ^ d +
          NM * (((L : ℝ) + 1) ^ 2 * Q ^ d / Q) := by
        rw [Finset.sum_add_distrib, hbig, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (NM * (1 + C) / L) * Q ^ d + NM * (((L : ℝ) + 1) ^ 2 * Q ^ d / Q) := by
        gcongr
        rw [le_div_iff₀ hLr]
        exact hmark
    _ = ((1 + C) / L + ((L : ℝ) + 1) ^ 2 / Q) * (NM * Q ^ d) := by
        field_simp

end Detect

end Quant.Large
