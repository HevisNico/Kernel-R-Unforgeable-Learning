module

public import LeakInversion

/-! Theorem 1 (Cubic projections) for balanced tables, assembled from the interfaces
(eq:top) (`TopBound`), (eq:bottom) (`BottomBound τ c d`) and the field facts
(`TraceFacts`). The index sign is `Tr(λ (x')^7)` where `x' = π x` for a surjective binary
linear map `π` onto a field `E` with `|X| ≤ 2|E|` (first `n'` bits, `n' ∈ {n, n-1}`, in any
basis). The paper's conditions `0 < τ < 2/3`, `τ(d + 1/2) < 1`, `0 < c < √(2d)` are those
under which (eq:bottom) is proved; the assembly itself only uses `τ > 0`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

/-- `err = N^{-1/4} + N^{-1/2} t^{d/2+1/4}` with `t = ⌊N^τ⌋`. -/
def err (τ : ℝ) (d N : ℕ) : ℝ :=
  (N:ℝ) ^ (-(1/4:ℝ)) + (N:ℝ) ^ (-(1/2:ℝ)) * (width τ N : ℝ) ^ ((d:ℝ)/2 + 1/4)

theorem err_nonneg (τ : ℝ) (d N : ℕ) : 0 ≤ err τ d N := by
  unfold err; positivity

/-! ### Real estimates -/

theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- `(34/N)^{1/4} ≤ 3 N^{-1/4}`. -/
theorem qrt_le {N : ℝ} (hN : 0 < N) :
    Real.sqrt (Real.sqrt (34 / N)) ≤ 3 * N ^ (-(1/4:ℝ)) := by
  have h4 : (N ^ (-(1/4:ℝ))) ^ (4:ℕ) = N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
    exact Real.rpow_neg_one N
  have hl : (Real.sqrt (Real.sqrt (34 / N))) ^ (4:ℕ) = 34 / N := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hr : (3 * N ^ (-(1/4:ℝ))) ^ (4:ℕ) = 81 / N := by
    rw [mul_pow, h4]; ring
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity)
    (by norm_num : (4:ℕ) ≠ 0)).1 ?_
  rw [hl, hr]
  exact div_le_div_of_nonneg_right (by norm_num) hN.le

/-- `√(K t^{d+1/2}/N) = √K · N^{-1/2} t^{d/2+1/4}`. -/
theorem sqrt_bottom {N t K : ℝ} (hN : 0 < N) (ht : 0 ≤ t) (hK : 0 ≤ K) (d : ℕ) :
    Real.sqrt (K * t ^ ((d:ℝ) + 1/2) / N) =
      Real.sqrt K * (N ^ (-(1/2:ℝ)) * t ^ ((d:ℝ)/2 + 1/4)) := by
  have h1 : Real.sqrt (t ^ ((d:ℝ) + 1/2)) = t ^ ((d:ℝ)/2 + 1/4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; congr 1; ring
  have h2 : N ^ (-(1/2:ℝ)) = (Real.sqrt N)⁻¹ := by
    rw [Real.rpow_neg hN.le, Real.sqrt_eq_rpow]
  rw [h2, ← h1, Real.sqrt_div (mul_nonneg hK (by positivity)), Real.sqrt_mul hK]
  field_simp

/-- For `N ≤ N₁`: `1 ≤ N₁^{1/4} err`. -/
theorem one_le_err (τ : ℝ) (d : ℕ) {N N₁ : ℕ} (hN : 1 ≤ N) (h : N ≤ N₁) :
    1 ≤ (N₁:ℝ) ^ (1/4:ℝ) * err τ d N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (0:ℝ) < N₁ := by exact_mod_cast (lt_of_lt_of_le hN h)
  have hle : (N₁:ℝ) ^ (-(1/4:ℝ)) ≤ (N:ℝ) ^ (-(1/4:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hN0 (by exact_mod_cast h) (by norm_num)
  have hone : (N₁:ℝ) ^ (1/4:ℝ) * (N₁:ℝ) ^ (-(1/4:ℝ)) = 1 := by
    rw [Real.rpow_neg hN1.le, mul_inv_cancel₀ (by positivity)]
  have herr : (N:ℝ) ^ (-(1/4:ℝ)) ≤ err τ d N := by
    unfold err
    have : 0 ≤ (N:ℝ) ^ (-(1/2:ℝ)) * (width τ N : ℝ) ^ ((d:ℝ)/2 + 1/4) := by positivity
    linarith
  calc (1:ℝ) = (N₁:ℝ) ^ (1/4:ℝ) * (N₁:ℝ) ^ (-(1/4:ℝ)) := hone.symm
    _ ≤ (N₁:ℝ) ^ (1/4:ℝ) * err τ d N :=
      mul_le_mul_of_nonneg_left (hle.trans herr) (by positivity)

/-! ### Elementary facts about the reads -/

theorem nonconstant_of_balanced {X : Type} [AddCommGroup X] [Fintype X] {T : X → F}
    (hT : Balanced T) : ∃ y y', T y ≠ T y' := by
  by_contra h
  push Not at h
  have hc : ∀ y, T y = T 0 := fun y => h y 0
  unfold Balanced at hT
  simp_rw [hc] at hT
  rw [Fintype.expect_const] at hT
  rcases cases_bit (T 0) with h0 | h0 <;> simp [h0, sign] at hT

theorem abs_expect_sign_le {X U : Type} [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    (G : X → U → F) : |𝔼 x, 𝔼 u, sign (G x u)| ≤ 1 := by
  calc |𝔼 x, 𝔼 u, sign (G x u)| ≤ 𝔼 x, |𝔼 u, sign (G x u)| := abs_expect_le _ _
    _ ≤ 𝔼 x, 𝔼 u, |sign (G x u)| := expect_le_expect fun x _ => abs_expect_le _ _
    _ = 1 := by simp [abs_sign]

section Laws
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U)

theorem sum_jointLaw_fiber {j : ℕ} (D : X → (Fin j → F)) (a : Fin j → F) :
    ∑ z, S.jointLaw D (a, z) = prob (fun x (_ : U) => D x = a) := by
  simp only [System.jointLaw, prob_eq, ind_and]
  simp_rw [← expect_sum_comm, ← mul_sum]
  have h : ∀ x u, ∑ z, ind (S.read x u = z) = 1 := fun x u => by
    simpa using sum_ind_mul (S.read x u) (fun _ => 1)
  simp_rw [h, mul_one]

theorem tv_multi_le_one {j : ℕ} (D : X → (Fin j → F)) :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) ≤ 1 := by
  refine tv_le_one (fun p => prob_nonneg _) (fun p => div_nonneg (law_nonneg S _)
    (by positivity)) (sum_jointLaw S D) ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_div, sum_law, sum_const, card_univ]
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp

theorem tv_fiber_le_one {j : ℕ} (D : X → (Fin j → F)) (a : Fin j → F)
    (hD : prob (fun x (_ : U) => D x = a) = 1 / 2 ^ j) :
    tv (S.condLaw D a) S.law ≤ 1 := by
  refine tv_le_one (fun z => ?_) (law_nonneg S) ?_ (sum_law S)
  · unfold System.condLaw; rw [hD]; exact div_nonneg (prob_nonneg _) (by positivity)
  · unfold System.condLaw
    rw [← sum_div, sum_jointLaw_fiber, hD]
    field_simp

end Laws

/-! ### The cubic trace signs -/

section Trace
variable {τ c : ℝ} {d : ℕ}

/-- (eq:top), (eq:bottom) and the field facts bound the parity coefficients of every cubic
trace sign: `(Σ_w W(w)²)^{1/2} ≤ K err` once `N ≥ N₁`. -/
theorem trace_mass (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X]
      [Module F X] [Fintype X] [AddCommGroup U] [Module F U] [Fintype U] [Field E]
      [Fintype E] [Algebra F E] (S : System ι X U) (π : X →ₗ[F] E) (lam : E),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      (∀ i, Balanced (S.table i)) → N₁ ≤ Fintype.card X →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      Real.sqrt (∑ w, corr S (fun x => cubicTrace E lam (π x)) w ^ 2) ≤
        K * err τ d (Fintype.card X) := by
  obtain ⟨heta, hfour, -, -⟩ := hfacts
  obtain ⟨Kb, N₀, hb⟩ := hbot
  set C := max c 0 with hCdef
  set Kp := max Kb 0 with hKp
  refine ⟨3 + Real.sqrt (72 * Kp), by positivity,
    max (max N₀ 1) ⌈(4 * C ^ 2 + 1) ^ (1/τ)⌉₊, le_max_of_le_left (le_max_right _ _), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π lam hπ hcard hlam hbal hN hS hι
  set N := Fintype.card X with hNdef
  set t := width τ N with htdef
  set m := t / 2048 with hmdef
  set g : X → F := fun x => cubicTrace E lam (π x) with hg
  have hNpos : (0:ℝ) < N := by
    have : 0 < N := Fintype.card_pos
    exact_mod_cast this
  have hC0 : 0 ≤ C := le_max_right _ _
  have ht : 4 * C ^ 2 ≤ (t:ℝ) := by
    have h1 : ((4 * C ^ 2 + 1) ^ (1/τ) : ℝ) ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
    have h2 : 4 * C ^ 2 + 1 ≤ (N:ℝ) ^ τ := by
      calc 4 * C ^ 2 + 1 = ((4 * C ^ 2 + 1) ^ (1/τ)) ^ τ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one]
        _ ≤ (N:ℝ) ^ τ := Real.rpow_le_rpow (by positivity) h1 hτ.le
    have h3 : (N:ℝ) ^ τ < t + 1 := Nat.lt_floor_add_one _
    linarith
  have hm : 4 * m ≤ t := by omega
  have hb3 : Fintype.card ι + 8 * m ≤ 3 * t := by
    have hsq : 2 * C ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
    have hC : c * Real.sqrt t ≤ t / 2 := by
      have h1 : c * Real.sqrt t ≤ C * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      have h2 : C * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t / 2 := by
        nlinarith [Real.sqrt_nonneg (t:ℝ)]
      rw [Real.mul_self_sqrt (by positivity)] at h2
      linarith
    have h8 : (8 * m : ℝ) ≤ t / 2 := by
      have h0 : 2048 * m ≤ t := Nat.mul_div_le t 2048
      have : (2048 * m : ℝ) ≤ t := by exact_mod_cast h0
      linarith
    have : (Fintype.card ι : ℝ) + 8 * m ≤ 3 * t := by linarith
    exact_mod_cast this
  have hmass := total_mass S htop hbal g hS hm hb3
  have hE : (N:ℝ) ≤ 2 * Fintype.card E := by exact_mod_cast hcard
  have hEpos : (0:ℝ) < Fintype.card E := by
    have : 0 < Fintype.card E := Fintype.card_pos
    exact_mod_cast this
  have heta' : eta g ≤ 34 / N := by
    rw [hg, eta_comp π hπ]
    refine (heta E lam hlam).trans ?_
    rw [div_le_div_iff₀ hEpos hNpos]
    linarith
  have hnc : S.Nonconstant := fun i => nonconstant_of_balanced (hbal i)
  have hbot' := hb ι X U S g (6 / Real.sqrt (Fintype.card E)) (le_of_max_le_left
    (le_of_max_le_left hN)) hnc hS hι (fourier_comp π hπ (hfour E lam hlam))
  have hB2 : (6 / Real.sqrt (Fintype.card E)) ^ 2 ≤ 72 / N := by
    rw [div_pow, Real.sq_sqrt hEpos.le, div_le_div_iff₀ hEpos hNpos]
    linarith
  have htp : 0 ≤ (t:ℝ) ^ ((d:ℝ) + 1/2) := by positivity
  have hbm : S.bottomMass g m ≤ 72 * Kp * t ^ ((d:ℝ) + 1/2) / N := by
    refine hbot'.trans ?_
    calc Kb * (t:ℝ) ^ ((d:ℝ) + 1/2) * (6 / Real.sqrt (Fintype.card E)) ^ 2
        ≤ Kp * (t:ℝ) ^ ((d:ℝ) + 1/2) * (6 / Real.sqrt (Fintype.card E)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) htp)
            (sq_nonneg _)
      _ ≤ Kp * (t:ℝ) ^ ((d:ℝ) + 1/2) * (72 / N) :=
          mul_le_mul_of_nonneg_left hB2 (mul_nonneg (le_max_right _ _) htp)
      _ = 72 * Kp * t ^ ((d:ℝ) + 1/2) / N := by ring
  have hsum : ∑ w, corr S g w ^ 2 ≤
      Real.sqrt (34 / N) + 72 * Kp * t ^ ((d:ℝ) + 1/2) / N :=
    hmass.trans (add_le_add (Real.sqrt_le_sqrt heta') hbm)
  have hKp : 0 ≤ Kp := le_max_right _ _
  calc Real.sqrt (∑ w, corr S g w ^ 2)
      ≤ Real.sqrt (Real.sqrt (34 / N) + 72 * Kp * t ^ ((d:ℝ) + 1/2) / N) :=
        Real.sqrt_le_sqrt hsum
    _ ≤ Real.sqrt (Real.sqrt (34 / N)) + Real.sqrt (72 * Kp * t ^ ((d:ℝ) + 1/2) / N) :=
        sqrt_add_le' (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 3 * (N:ℝ) ^ (-(1/4:ℝ)) +
          Real.sqrt (72 * Kp) * ((N:ℝ) ^ (-(1/2:ℝ)) * (t:ℝ) ^ ((d:ℝ)/2 + 1/4)) :=
        add_le_add (qrt_le hNpos)
          (le_of_eq (sqrt_bottom hNpos (Nat.cast_nonneg _) (by positivity) d))
    _ ≤ (3 + Real.sqrt (72 * Kp)) * err τ d N := by
        unfold err
        have ha : 0 ≤ (N:ℝ) ^ (-(1/4:ℝ)) := by positivity
        have hb' : 0 ≤ (N:ℝ) ^ (-(1/2:ℝ)) * (t:ℝ) ^ ((d:ℝ)/2 + 1/4) := by positivity
        have hs : 0 ≤ Real.sqrt (72 * Kp) := Real.sqrt_nonneg _
        nlinarith [mul_nonneg hs ha, mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hb']

/-- (eq:trace): `sup_f |E (-1)^{Tr(λ (x')^7)} f(Z)| = O(err)`, for every nonzero `λ`,
uniformly in the balanced tables, the shifts and the seed length. -/
theorem trace_bound (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (lam : E) (f : (ι → F) → F),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      (∀ i, Balanced (S.table i)) → RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      |𝔼 x, 𝔼 u, sign (cubicTrace E lam (π x) + f (S.read x u))| ≤
        K * err τ d (Fintype.card X) := by
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_mass htop hbot hfacts hτ
  refine ⟨K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π lam f hπ hcard hlam hbal hS hι
  have he := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  by_cases hN : N₁ ≤ Fintype.card X
  · refine (sign_corr_bound S _ f).trans ?_
    refine (hmain ι X U E S π lam hπ hcard hlam hbal hN hS hι).trans ?_
    nlinarith
  · refine (abs_expect_sign_le _).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    nlinarith

/-- (eq:multi) for balanced tables: `TV((D,Z),(U_j,Z)) = O(2^{j/2} err)` for
`D = A((x')^7)` and every surjective binary linear `A : F_{2^{n'}} → F^j`. -/
theorem multi_bound (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F)),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → Function.Surjective A →
      (∀ i, Balanced (S.table i)) → RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      tv (S.jointLaw fun x => A (π x ^ 7)) (fun p => S.law p.2 / 2 ^ j) ≤
        K * Real.sqrt (2 ^ j) * err τ d (Fintype.card X) := by
  have hdual := hfacts.2.2.1
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_mass htop hbot hfacts hτ
  refine ⟨K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π j A hπ hcard hA hbal hS hι
  set e := err τ d (Fintype.card X)
  have he : 0 ≤ e := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  have hj : 1 ≤ Real.sqrt (2 ^ j) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; simp [one_le_pow₀]
  by_cases hN : N₁ ≤ Fintype.card X
  · refine (multi_tv S _).trans ?_
    have hs : ∀ s ∈ (univ.filter fun s : Finset (Fin j) => s ≠ ∅),
        ∑ w, corr S (charSign (fun x => A (π x ^ 7)) s) w ^ 2 ≤ (K * e) ^ 2 := by
      intro s hs
      have hne : s.Nonempty := nonempty_iff_ne_empty.2 (mem_filter.1 hs).2
      obtain ⟨lam, hlam, hlam'⟩ := character_trace hdual E A hA hne
      have hcs : charSign (fun x => A (π x ^ 7)) s = fun x => cubicTrace E lam (π x) := by
        funext x; exact hlam' _
      rw [hcs]
      have := hmain ι X U E S π lam hπ hcard hlam hbal hN hS hι
      rwa [Real.sqrt_le_left (by positivity)] at this
    have hsum := sum_le_card_nsmul _ _ _ hs
    rw [nsmul_eq_mul] at hsum
    have hcard' : ((univ.filter fun s : Finset (Fin j) => s ≠ ∅).card : ℝ) ≤ 2 ^ j := by
      have : (univ.filter fun s : Finset (Fin j) => s ≠ ∅).card ≤ 2 ^ j := by
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
      exact_mod_cast this
    have hle : ∑ s with s ≠ ∅, ∑ w, corr S (charSign (fun x => A (π x ^ 7)) s) w ^ 2 ≤
        2 ^ j * (K * e) ^ 2 :=
      hsum.trans (mul_le_mul_of_nonneg_right hcard' (sq_nonneg _))
    have hroot : Real.sqrt (2 ^ j * (K * e) ^ 2) = Real.sqrt (2 ^ j) * (K * e) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    calc Real.sqrt (∑ s with s ≠ ∅, ∑ w, corr S (charSign (fun x => A (π x ^ 7)) s) w ^ 2) / 2
        ≤ Real.sqrt (2 ^ j) * (K * e) / 2 := by
          rw [← hroot]; gcongr
      _ ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * Real.sqrt (2 ^ j) * e := by
          have : 0 ≤ Real.sqrt (2 ^ j) * (K * e) := by positivity
          nlinarith [mul_nonneg hq (mul_nonneg (Real.sqrt_nonneg (2 ^ j)) he)]
  · refine (tv_multi_le_one S _).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    have h1 : (N₁:ℝ) ^ (1/4:ℝ) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by nlinarith
    have h2 : (K + (N₁:ℝ) ^ (1/4:ℝ)) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * Real.sqrt (2 ^ j) * e := by
      have : 0 ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by positivity
      nlinarith
    linarith

/-- `D = A((x')^7)` is uniform when `3 ∤ n'`. -/
theorem uniform_of_seventh (hseven : SeventhPower) {X U E : Type} [AddCommGroup X]
    [Module F X] [Fintype X] [AddCommGroup U] [Fintype U] [Field E] [Fintype E]
    [Algebra F E] (π : X →ₗ[F] E) (hπ : Function.Surjective π) {j : ℕ}
    (A : E →ₗ[F] (Fin j → F)) (hA : Function.Surjective A)
    (h3 : ¬ 3 ∣ Module.finrank F E) (a : Fin j → F) :
    prob (fun x (_ : U) => A (π x ^ 7) = a) = 1 / 2 ^ j := by
  rw [prob_eq]
  simp only [Fintype.expect_const]
  rw [expect_comp_onto π hπ (fun e => ind (A (e ^ 7) = a))]
  rw [Fintype.expect_bijective (fun e : E => e ^ 7) (hseven E h3)
    (fun e => ind (A (e ^ 7) = a)) (fun e => ind (A e = a)) (fun _ => rfl)]
  rw [expect_comp_onto A hA (fun w => ind (w = a)), Fintype.expect_eq_sum_div_card]
  have h1 : ∑ w : Fin j → F, ind (w = a) = 1 := by
    simpa [eq_comm] using sum_ind_mul a (fun _ => (1:ℝ))
  rw [h1, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast; ring

/-- (eq:fiber) for balanced tables: if `3 ∤ n'` then `D = A((x')^7)` is uniform and
`TV(L(Z | D = a), L(Z)) = O(2^j err)` for every `a`. -/
theorem fiber_bound (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F)),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → Function.Surjective A →
      ¬ 3 ∣ Module.finrank F E →
      (∀ i, Balanced (S.table i)) → RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      (∀ a, prob (fun x (_ : U) => A (π x ^ 7) = a) = 1 / 2 ^ j) ∧
      ∀ a, tv (S.condLaw (fun x => A (π x ^ 7)) a) S.law ≤
        K * 2 ^ j * err τ d (Fintype.card X) := by
  have hdual := hfacts.2.2.1
  have hseven := hfacts.2.2.2
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_mass htop hbot hfacts hτ
  refine ⟨K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π j A hπ hcard hA h3 hbal hS hι
  have hunif := uniform_of_seventh (U := U) hseven π hπ A hA h3
  refine ⟨hunif, fun a => ?_⟩
  set e := err τ d (Fintype.card X)
  have he : 0 ≤ e := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  have hj : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  by_cases hN : N₁ ≤ Fintype.card X
  · refine (fiber_tv S _ a (hunif a)).trans ?_
    have hs : ∀ s ∈ (univ.filter fun s : Finset (Fin j) => s ≠ ∅),
        Real.sqrt (∑ w, corr S (charSign (fun x => A (π x ^ 7)) s) w ^ 2) ≤ K * e := by
      intro s hs
      have hne : s.Nonempty := nonempty_iff_ne_empty.2 (mem_filter.1 hs).2
      obtain ⟨lam, hlam, hlam'⟩ := character_trace hdual E A hA hne
      have hcs : charSign (fun x => A (π x ^ 7)) s = fun x => cubicTrace E lam (π x) := by
        funext x; exact hlam' _
      rw [hcs]
      exact hmain ι X U E S π lam hπ hcard hlam hbal hN hS hι
    have hsum := sum_le_card_nsmul _ _ _ hs
    rw [nsmul_eq_mul] at hsum
    have hcard' : ((univ.filter fun s : Finset (Fin j) => s ≠ ∅).card : ℝ) ≤ 2 ^ j := by
      have : (univ.filter fun s : Finset (Fin j) => s ≠ ∅).card ≤ 2 ^ j := by
        refine (card_filter_le _ _).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
      exact_mod_cast this
    have hle := hsum.trans (mul_le_mul_of_nonneg_right hcard' (by positivity : 0 ≤ K * e))
    have : 0 ≤ 2 ^ j * (K * e) := by positivity
    have h2 : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) * 2 ^ j * e := by positivity
    calc (∑ s with s ≠ ∅, Real.sqrt (∑ w, corr S (charSign (fun x => A (π x ^ 7)) s) w ^ 2))
          / 2 ≤ 2 ^ j * (K * e) / 2 := by gcongr
      _ ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * 2 ^ j * e := by nlinarith
  · refine (tv_fiber_le_one S _ a (hunif a)).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    have h1 : (N₁:ℝ) ^ (1/4:ℝ) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by nlinarith
    have h2 : (K + (N₁:ℝ) ^ (1/4:ℝ)) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * 2 ^ j * e := by
      have : 0 ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by positivity
      nlinarith
    linarith

/-- The first `n'` bits of `x ∈ F^n`. -/
def firstBits {n' n : ℕ} (h : n' ≤ n) : (Fin n → F) →ₗ[F] (Fin n' → F) :=
  LinearMap.funLeft F F (Fin.castLE h)

theorem firstBits_surjective {n' n : ℕ} (h : n' ≤ n) : Function.Surjective (firstBits h) :=
  LinearMap.funLeft_surjective_of_injective _ _ _
    (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))

theorem card_index (n : ℕ) : Fintype.card (Fin n → F) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Theorem 1 (Cubic projections)**, for balanced tables, in the form of the paper:
`N = 2^n`, `x'` the first `n' ∈ {n, n-1}` bits of `x` viewed in `F_{2^{n'}}` through any
binary basis `e`, `D = A((x')^7)` for a surjective binary linear `A : F_{2^{n'}} → F^j`.
Then (eq:multi) `TV((D,Z),(U_j,Z)) ≤ K 2^{j/2} err`, and if `3 ∤ n'`, `D` is uniform and
(eq:fiber) `TV(L(Z | D = a), L(Z)) ≤ K 2^j err`. The constant `K` depends only on the
interfaces, i.e. on `τ, c, d`. -/
theorem cubic_projections (htop : TopBound) (hbot : BottomBound τ c d)
    (hfacts : TraceFacts) (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n n' : ℕ) (h : n' ≤ n), n ≤ n' + 1 →
      ∀ (e : (Fin n' → F) ≃ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F))
      (S : System ι (Fin n → F) U),
      Function.Surjective A → (∀ i, Balanced (S.table i)) →
      RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      tv (S.jointLaw fun x => A (e (firstBits h x) ^ 7)) (fun p => S.law p.2 / 2 ^ j) ≤
        K * Real.sqrt (2 ^ j) * err τ d (2 ^ n) ∧
      (¬ 3 ∣ n' →
        (∀ a, prob (fun x (_ : U) => A (e (firstBits h x) ^ 7) = a) = 1 / 2 ^ j) ∧
        ∀ a, tv (S.condLaw (fun x => A (e (firstBits h x) ^ 7)) a) S.law ≤
          K * 2 ^ j * err τ d (2 ^ n)) := by
  obtain ⟨K₁, h₁⟩ := multi_bound htop hbot hfacts hτ
  obtain ⟨K₂, h₂⟩ := fiber_bound htop hbot hfacts hτ
  refine ⟨max K₁ K₂, ?_⟩
  intro ι U E _ _ _ _ _ _ _ n n' h hn e j A S hA hbal hS hι
  set π : (Fin n → F) →ₗ[F] E := e.toLinearMap ∘ₗ firstBits h with hπdef
  have hπ : Function.Surjective π := e.surjective.comp (firstBits_surjective h)
  have hcardE : Fintype.card E = 2 ^ n' := by
    rw [← Fintype.card_congr e.toEquiv, card_index]
  have hcard : Fintype.card (Fin n → F) ≤ 2 * Fintype.card E := by
    rw [card_index, hcardE, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hn
  have hX := card_index n
  have he := err_nonneg τ d (2 ^ n)
  have hS' : RankPromise S.shift (width τ (Fintype.card (Fin n → F))) := by rwa [hX]
  have hι' : (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card (Fin n → F)) +
      c * Real.sqrt (width τ (Fintype.card (Fin n → F))) := by rwa [hX]
  constructor
  · have := h₁ ι (Fin n → F) U E S π j A hπ hcard hA hbal hS' hι'
    rw [hX] at this
    refine this.trans ?_
    have : 0 ≤ Real.sqrt (2 ^ j) * err τ d (2 ^ n) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  · intro h3
    have h3' : ¬ 3 ∣ Module.finrank F E := by
      rwa [← e.finrank_eq, Module.finrank_fin_fun]
    obtain ⟨hu, htv⟩ := h₂ ι (Fin n → F) U E S π j A hπ hcard hA h3' hbal hS' hι'
    refine ⟨hu, fun a => ?_⟩
    have := htv a
    rw [hX] at this
    refine this.trans ?_
    have : 0 ≤ (2:ℝ) ^ j * err τ d (2 ^ n) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) this

/-- (eq:trace) in the form of the paper: for the original `n`-bit index viewed in
`F_{2^n}` through any binary basis `e`, `sup_f |E (-1)^{Tr(x^7)} f(Z)| ≤ K err`. -/
theorem trace_projection (htop : TopBound) (hbot : BottomBound τ c d)
    (hfacts : TraceFacts) (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n : ℕ) (e : (Fin n → F) ≃ₗ[F] E)
      (S : System ι (Fin n → F) U) (f : (ι → F) → F),
      (∀ i, Balanced (S.table i)) → RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      |𝔼 x, 𝔼 u, sign (Algebra.trace F E (e x ^ 7) + f (S.read x u))| ≤
        K * err τ d (2 ^ n) := by
  obtain ⟨K, hK⟩ := trace_bound htop hbot hfacts hτ
  refine ⟨K, ?_⟩
  intro ι U E _ _ _ _ _ _ _ n e S f hbal hS hι
  have hX := card_index n
  have hcardE : Fintype.card E = 2 ^ n := by
    rw [← Fintype.card_congr e.toEquiv, card_index]
  have := hK ι (Fin n → F) U E S e.toLinearMap 1 f e.surjective
    (by rw [hX, hcardE]; omega) one_ne_zero hbal (by rwa [hX]) (by rwa [hX])
  rw [hX] at this
  simpa [cubicTrace] using this

end Trace

end Leak.Vector
