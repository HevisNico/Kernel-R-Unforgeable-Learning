import IrrevBridgeAchCodeOne

/-! # Superposition coding for several readout times

Section "Coding for several readout times" of the bridge paper. The list `L` of pairs
`(|M_i|, Δ_i)` is read from the shortest deadline (head) to the longest one (last). Level `i`
(absolute index `k = i - 1`) carries an i.i.d. codebook `D_i : Fin |M_i| → Word` with coordinates
of rate `γ k`, and the center of a tuple is `C_1(a) = D_1 a_1 ⊕ ⋯ ⊕ D_L a_L` (`center`): the
center at level `i` is `C_i = D_i a_i ⊕ C_{i+1}`, `C_{L+1} = 0`. The paper draws the increments
`D'_i` along a tree, independently for every parent; here every level has one codebook shared by
all parents. For a fixed tuple the codeword of a false sibling is still independent of the true
path, the flips and the masks, which is all the union bound uses (see the report).

* `fdec`: the decoder at one deadline (flip rate `q`) decodes the levels from the top, each with
  the tests `Accepts` at targets `q * β k`, `q * β (k + 1)` below the decoded parent, and fails on
  absence or ambiguity;
* `fail_le` (true child and false siblings at every level, by induction from the shortest level):
  the probability over the codebooks, the merged flips `n` (lower levels and channel) and a fixed
  displacement `w₀ ⊕ s` that the decoder does not return the full suffix tuple is at most
  `|L| (4 exp(-2(δ/2)² N) + σ)`, given the sibling bounds `SibOK` at every level;
* `errs_le` (all deadlines, by induction along `effErrs`): the expected sum of the effective errors
  of the deadline decoders `decs`, for uniform preparations on the translates `C_1(a) + 𝒜` mixed
  over the lower levels (`psi`, `nuRho`), is at most `|L|² (4 exp(-2(δ/2)² N) + σ)`.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper

/-! ## Codebooks, centers and decoders -/

instance instDecidableEqMsg : ∀ L, DecidableEq (Msg L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | x :: L =>
    letI := instDecidableEqMsg L
    inferInstanceAs (DecidableEq (Fin x.1 × Msg L))

/-- One i.i.d. codebook per level. -/
def Code (ι : Type) : List (ℕ × ℕ) → Type
  | [] => Unit
  | x :: L => (Fin x.1 → Word ι) × Code ι L

section Defs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance instFintypeCode : ∀ L, Fintype (Code ι L)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: L =>
    letI := instFintypeCode L
    inferInstanceAs (Fintype ((Fin x.1 → Word ι) × Code ι L))

/-- The leaf center `C_1(a)` of a tuple: the sum of its codewords. -/
def center : (L : List (ℕ × ℕ)) → Code ι L → Msg L → Word ι
  | [], _, _ => 0
  | _ :: L, c, b => c.1 b.1 + center L c.2 b.2

/-- The law of the codebooks from level `k` on: i.i.d. coordinates of rate `γ k` at level `k`. -/
def law (γ : ℕ → ℝ) : (L : List (ℕ × ℕ)) → ℕ → Code ι L → ℝ
  | [], _, _ => 1
  | _ :: L, k, c => (∏ a, bern (γ k) (c.1 a)) * law γ L (k + 1) c.2

/-- **The sequential decoder at one deadline** (flip rate `q`): decode the levels above, then
accept the unique child passing both tests below the decoded parent. -/
def fdec (W : Submodule (ZMod 2) (Word ι)) (δ q : ℝ) (β : ℕ → ℝ) :
    (L : List (ℕ × ℕ)) → ℕ → Code ι L → Word ι → Option (Msg L)
  | [], _, _, _ => some ()
  | _ :: L, k, c, y => (fdec W δ q β L (k + 1) c.2 y).bind fun b =>
      (pick fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1))) y (center L c.2 b)
        (c.1 a + center L c.2 b)).map fun a => (a, b)

/-- **The decoders at the deadlines** `T_i = t + Δ_1 + ⋯ + Δ_i`: the `i`-th one runs `fdec` at
flip rate `p_{T_i}` on the levels `i, …, L` and returns the decoded word at level `i`. -/
def decs (W : Submodule (ZMod 2) (Word ι)) (δ p : ℝ) (β : ℕ → ℝ) :
    (L : List (ℕ × ℕ)) → (∀ x ∈ L, 0 < x.1) → ℕ → ℕ → Code ι L → WDecs ι L
  | [], _, _, _, _ => .nil
  | x :: L, h, k, t, c =>
    .cons (fun y => ((fdec W δ (ptime p (t + x.2)) β (x :: L) k c y).map Prod.fst).getD
        ⟨0, h x List.mem_cons_self⟩)
      (decs W δ p β L (fun y hy => h y (List.mem_cons_of_mem _ hy)) (k + 1) (t + x.2) c.2)

theorem sum_code_cons (x : ℕ × ℕ) (L : List (ℕ × ℕ)) (f : Code ι (x :: L) → ℝ) :
    ∑ c, f c = ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, f (D, c') :=
  Fintype.sum_prod_type f

theorem isLaw_law {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ), IsLaw (law (ι := ι) γ L k)
  | [], _ => ⟨fun _ => zero_le_one, by simp [law]; rfl⟩
  | x :: L, k => by
    have h1 := isLaw_pi (α := Fin x.1) (isLaw_bern (ι := ι) (hγ k).1 (hγ k).2)
    have h2 := isLaw_law hγ L (k + 1)
    refine ⟨fun c => mul_nonneg (h1.1 _) (h2.1 _), ?_⟩
    rw [sum_code_cons]
    simp only [law]
    simp_rw [← mul_sum, h2.2, mul_one]
    exact h1.2

end Defs

/-! ## One deadline: all the levels -/

section Fail

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sibling bounds at the levels of `L` from `k` on, for the decoder at flip rate `q`. -/
def SibOK (W : Submodule (ZMod 2) (Word ι)) (δ q σ : ℝ) (β γ : ℕ → ℝ) :
    List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | x :: L, k =>
    (∀ Z : Word ι, |(wt Z : ℝ) - Fintype.card ι * bconv q (β (k + 1))| ≤ δ * Fintype.card ι →
      ((x.1 : ℝ) - 1) * Nat.card W * ∑ x', bern (γ k) x' *
        (if |(wt (Z - x') : ℝ) - Fintype.card ι * bconv q (β k)| ≤ δ * Fintype.card ι then 1
          else 0) ≤ σ) ∧
      SibOK W δ q σ β γ L (k + 1)

theorem mean_bconv_sub (N l : ℕ) (q X γ r : ℝ) :
    mean N l (bconv γ r) - N * bconv q (bconv X γ) =
      (1 - 2 * γ) * (mean N l r - N * bconv q X) := by
  unfold mean bconv; ring

theorem mean_bconv_sub' (N l : ℕ) (q X ρ : ℝ) :
    mean N l (bconv ρ q) - N * bconv q X = (1 - 2 * q) * (mean N l ρ - N * X) := by
  unfold mean bconv; ring

theorem mean_bconv_sub'' (N l : ℕ) (X γ ρ : ℝ) :
    mean N l (bconv γ ρ) - N * bconv X γ = (1 - 2 * γ) * (mean N l ρ - N * X) := by
  unfold mean bconv; ring

theorem abs_mul_le_of_le {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : |b| ≤ c) :
    |(1 - 2 * a) * b| ≤ c := by
  rw [abs_mul]
  have := abs_one_sub_two_mul_le ha0 ha1
  have h0 : 0 ≤ |b| := abs_nonneg _
  nlinarith

omit [DecidableEq ι] in
/-- One step of the decoder: it fails only if a level above fails or the decision at the head
level, below the true parent, fails. -/
theorem ind_fdec_cons_le (W : Submodule (ZMod 2) (Word ι)) (δ q : ℝ) (β : ℕ → ℝ)
    (x : ℕ × ℕ) (L : List (ℕ × ℕ)) (k : ℕ) (c : Code ι (x :: L)) (b : Msg (x :: L))
    (y : Word ι) :
    (if fdec W δ q β (x :: L) k c y = some b then 0 else 1 : ℝ) ≤
      (if fdec W δ q β L (k + 1) c.2 y = some b.2 then 0 else 1) +
        (if pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
            (y - center L c.2 b.2) 0 (c.1 a)) = some b.1 then 0 else 1) := by
  by_cases h1 : fdec W δ q β L (k + 1) c.2 y = some b.2
  · by_cases h2 : pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
        (y - center L c.2 b.2) 0 (c.1 a)) = some b.1
    · have : fdec W δ q β (x :: L) k c y = some b := by
        simp only [fdec, h1, Option.bind_some]
        have e : (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1))) y
            (center L c.2 b.2) (c.1 a + center L c.2 b.2)) = fun a => Accepts W δ
            (bconv q (β k)) (bconv q (β (k + 1))) (y - center L c.2 b.2) 0 (c.1 a) :=
          funext fun a => propext (accepts_translate _ _ _ _ _ _ _)
        rw [e, h2]
        rfl
      rw [ite_eq_left this, ite_eq_left h1, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2, ite_eq_left h1]
      split_ifs <;> norm_num
  · rw [ite_eq_right h1]
    have : (0 : ℝ) ≤ if pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
        (y - center L c.2 b.2) 0 (c.1 a)) = some b.1 then 0 else 1 := by
      split_ifs <;> norm_num
    have : (if fdec W δ q β (x :: L) k c y = some b then 0 else 1 : ℝ) ≤ 1 := by
      split_ifs <;> norm_num
    linarith

/-- **All the levels of one deadline decoder.** -/
theorem fail_le (hH : HoeffdingWt) (W : Submodule (ZMod 2) (Word ι)) {δ q σ : ℝ}
    {β γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) (hβγ : ∀ k, β (k + 1) = bconv (β k) (γ k))
    (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) {w₀ s : Word ι} (hw₀ : w₀ ∈ W) :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ), SibOK W δ q σ β γ L k → ∀ (b : Msg L) (r : ℝ), 0 ≤ r →
      r ≤ 1 →
      |mean (Fintype.card ι) (wt s) r - Fintype.card ι * bconv q (β k)| ≤
        δ * Fintype.card ι / 2 →
      ∑ c, law γ L k c * ∑ n, bern r n *
          (if fdec W δ q β L k c (center L c b + (w₀ + s) + n) = some b then 0 else 1) ≤
        L.length * (4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) + σ)
  | [], k, _, b, r, _, _, _ => by
    have hb : (some () : Option (Msg [])) = some b := rfl
    simp [fdec, hb]
  | x :: L, k, hS, b, r, hr0, hr1, hmean => by
    classical
    obtain ⟨hS1, hSL⟩ := hS
    set B : ℝ := 4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) + σ
    have hB0 : 0 ≤ B := by positivity
    have hlawD := isLaw_pi (α := Fin x.1) (isLaw_bern (ι := ι) (hγ k).1 (hγ k).2)
    have hlawL := isLaw_law (ι := ι) hγ L (k + 1)
    have hbern := isLaw_bern (ι := ι) hr0 hr1
    -- the parent condition
    have hmean' : |mean (Fintype.card ι) (wt s) (bconv (γ k) r) -
        Fintype.card ι * bconv q (β (k + 1))| ≤ δ * Fintype.card ι / 2 := by
      rw [hβγ k, mean_bconv_sub]
      exact abs_mul_le_of_le (hγ k).1 (hγ k).2 hmean
    have hc := bconv_mem ⟨(hγ k).1, (hγ k).2⟩ ⟨hr0, hr1⟩
    -- the levels above, with the head codeword merged into the flips
    set F : Code ι L → Word ι → ℝ := fun c' n' =>
      if fdec W δ q β L (k + 1) c' (center L c' b.2 + (w₀ + s) + n') = some b.2 then 0 else 1
    -- the head decision
    set G : (Fin x.1 → Word ι) → ℝ := fun D => ∑ n, bern r n *
      (if pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
        (D b.1 + (w₀ + s) + n) 0 (D a)) = some b.1 then 0 else 1)
    have hpt : ∀ (D : Fin x.1 → Word ι) (c' : Code ι L) (n : Word ι),
        (if fdec W δ q β (x :: L) k (D, c') (center (x :: L) (D, c') b + (w₀ + s) + n) = some b
          then 0 else 1 : ℝ) ≤ F c' (D b.1 + n) +
          (if pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
            (D b.1 + (w₀ + s) + n) 0 (D a)) = some b.1 then 0 else 1) := by
      intro D c' n
      have h := ind_fdec_cons_le W δ q β x L k (D, c') b
        (center (x :: L) (D, c') b + (w₀ + s) + n)
      have e1 : center (x :: L) (D, c') b + (w₀ + s) + n =
          center L c' b.2 + (w₀ + s) + (D b.1 + n) := by
        simp only [center]; abel
      have e2 : center (x :: L) (D, c') b + (w₀ + s) + n - center L c' b.2 =
          D b.1 + (w₀ + s) + n := by
        simp only [center]; abel
      simp only [F]
      rw [e2] at h
      rw [← e1]
      exact h
    have hT1 : ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
        law γ L (k + 1) c' * ∑ n, bern r n * F c' (D b.1 + n) ≤ L.length * B := by
      have e : ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
          law γ L (k + 1) c' * ∑ n, bern r n * F c' (D b.1 + n) =
          ∑ c' : Code ι L, law γ L (k + 1) c' * ∑ n, bern (bconv (γ k) r) n * F c' n := by
        rw [sum_comm]
        refine sum_congr rfl fun c' _ => ?_
        rw [← sum_bern_sum_bern (γ k) r (F c'),
          ← sum_pi_prod_mul_one (isLaw_bern (ι := ι) (hγ k).1 (hγ k).2).2 b.1
            (fun x' => ∑ n, bern r n * F c' (x' + n)), mul_sum]
        refine sum_congr rfl fun D _ => by ring
      rw [e]
      exact fail_le hH W hγ hβγ hδ hσ hw₀ L (k + 1) hSL b.2 _ hc.1 hc.2 hmean'
    have hT2 : ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
        law γ L (k + 1) c' * G D ≤ B := by
      have e : ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
          law γ L (k + 1) c' * G D = ∑ D : Fin x.1 → Word ι, (∏ a, bern (γ k) (D a)) * G D := by
        refine sum_congr rfl fun D _ => ?_
        rw [show ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) * law γ L (k + 1) c' * G D =
          (∏ a, bern (γ k) (D a)) * G D * ∑ c', law γ L (k + 1) c' by
            rw [mul_sum]; refine sum_congr rfl fun c' _ => by ring, hlawL.2, mul_one]
      rw [e]
      refine level_bound' hH W b.1 hr0 hr1 (hγ k).1 (hγ k).2 hδ hσ hw₀ hmean hmean' ?_
      intro Z hZ
      rw [Fintype.card_fin]
      exact hS1 Z hZ
    rw [sum_code_cons]
    calc ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, law γ (x :: L) k (D, c') * ∑ n, bern r n *
          (if fdec W δ q β (x :: L) k (D, c') (center (x :: L) (D, c') b + (w₀ + s) + n) =
            some b then 0 else 1)
        ≤ ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
            law γ L (k + 1) c' * ∑ n, bern r n * (F c' (D b.1 + n) +
              (if pick (fun a => Accepts W δ (bconv q (β k)) (bconv q (β (k + 1)))
                (D b.1 + (w₀ + s) + n) 0 (D a)) = some b.1 then 0 else 1)) := by
          refine sum_le_sum fun D _ => sum_le_sum fun c' _ => ?_
          exact mul_le_mul_of_nonneg_left
            (sum_mul_le_sum_mul hbern.1 fun n => hpt D c' n)
            (mul_nonneg (hlawD.1 D) (hlawL.1 c'))
      _ = ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
            law γ L (k + 1) c' * ∑ n, bern r n * F c' (D b.1 + n) +
          ∑ D : Fin x.1 → Word ι, ∑ c' : Code ι L, (∏ a, bern (γ k) (D a)) *
            law γ L (k + 1) c' * G D := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun D _ => ?_
          rw [← sum_add_distrib]
          refine sum_congr rfl fun c' _ => ?_
          simp only [G]
          rw [← mul_add, ← sum_add_distrib]
          simp_rw [mul_add]
      _ ≤ L.length * B + B := add_le_add hT1 hT2
      _ = (x :: L).length * B := by simp only [List.length_cons]; push_cast; ring

end Fail

/-! ## All the deadlines -/

section Errs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The law of the initial word relative to the center of its tuple: a uniform word of `𝒜`
shifted by flips of rate `ρ` (the codewords of the levels below the current deadline, averaged
over their codebooks). -/
def nuRho (A : Finset (Word ι)) (ρ : ℝ) (z : Word ι) : ℝ := ∑ v, bern ρ v * unifSet A (z - v)

/-- The joint law of a uniform tuple `b` and the initial word, with law `ν` around the center
`center L c b`. -/
def psi (L : List (ℕ × ℕ)) (c : Code ι L) (ν : Word ι → ℝ) (b : Msg L) (x₀ : Word ι) : ℝ :=
  (Fintype.card (Msg L) : ℝ)⁻¹ * ν (x₀ - center L c b)

/-- The sibling bounds for all the deadline decoders: the `i`-th one (flip rate `p_{T_i}`) on
the levels `i, …, L`. -/
def AllSibOK (W : Submodule (ZMod 2) (Word ι)) (δ p σ : ℝ) (β γ : ℕ → ℝ) :
    List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], _, _ => True
  | x :: L, k, t =>
    SibOK W δ (ptime p (t + x.2)) σ β γ (x :: L) k ∧ AllSibOK W δ p σ β γ L (k + 1) (t + x.2)

theorem sum_sum_mul_comm {β κ : Type*} [Fintype β] [Fintype κ] (w : κ → ℝ) (f : κ → β → ℝ)
    (g : β → ℝ) : ∑ a, (∑ j, w j * f j a) * g a = ∑ j, w j * ∑ a, f j a * g a := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => by ring

/-- The sum of the effective errors is linear in the joint law. -/
theorem effErrs_sum_linear (W : Submodule (ZMod 2) (Word ι)) (p : ℝ) {κ : Type} [Fintype κ]
    (w : κ → ℝ) : ∀ (L : List (ℕ × ℕ)) (t : ℕ) (ψ : κ → Msg L → Word ι → ℝ) (ds : WDecs ι L),
      (effErrs W p L t (fun b x₀ => ∑ j, w j * ψ j b x₀) ds).sum =
        ∑ j, w j * (effErrs W p L t (ψ j) ds).sum
  | [], _, _, .nil => by simp [effErrs]
  | x :: L, t, ψ, .cons d ds => by
    simp only [effErrs, List.sum_cons]
    have e : (fun b x₀ => ∑ a₁ : Fin x.1, ∑ j, w j * ψ j (a₁, b) x₀) =
        fun b x₀ => ∑ j, w j * ∑ a₁ : Fin x.1, ψ j (a₁, b) x₀ := by
      funext b x₀; rw [sum_comm]; simp_rw [mul_sum]
    rw [e, effErrs_sum_linear W p w L (t + x.2) (fun j b x₀ => ∑ a₁ : Fin x.1, ψ j (a₁, b) x₀) ds]
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    have h1 : ∀ a : Fin x.1 × Msg L, ∑ x₀, (∑ j, w j * ψ j a x₀) *
        ∑ y, chan W (ptime p (t + x.2)) x₀ y * (if d y = a.1 then 0 else 1) =
        ∑ j, w j * ∑ x₀, ψ j a x₀ *
          ∑ y, chan W (ptime p (t + x.2)) x₀ y * (if d y = a.1 then 0 else 1) :=
      fun a => sum_sum_mul_comm w (fun j x₀ => ψ j a x₀) _
    rw [sum_congr rfl fun a _ => h1 a, sum_comm]
    simp_rw [mul_sum]

theorem effErrs_nonneg (W : Submodule (ZMod 2) (Word ι)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (L : List (ℕ × ℕ)) (t : ℕ) (ψ : Msg L → Word ι → ℝ) (ds : WDecs ι L),
      (∀ a x₀, 0 ≤ ψ a x₀) → ∀ e ∈ effErrs W p L t ψ ds, 0 ≤ e
  | [], _, _, .nil, _ => by simp [effErrs]
  | x :: L, t, ψ, .cons d ds, hψ => by
    have hq := ptime_mem hp0 hp1 (t + x.2)
    intro e he
    simp only [effErrs, List.mem_cons] at he
    rcases he with rfl | he
    · exact sum_nonneg fun a _ => sum_nonneg fun x₀ _ => mul_nonneg (hψ a x₀)
        (sum_nonneg fun y _ => mul_nonneg (chan_nonneg W hq.1 hq.2 x₀ y)
          (by split_ifs <;> norm_num))
    · exact effErrs_nonneg W hp0 hp1 L (t + x.2) _ ds
        (fun b x₀ => sum_nonneg fun a₁ _ => hψ (a₁, b) x₀) e he

theorem ind_map_getD_le {α γ : Type*} [DecidableEq α] [DecidableEq γ] (f : γ → α)
    (o : Option γ) (d : α) (a : γ) :
    (if (o.map f).getD d = f a then 0 else 1 : ℝ) ≤ if o = some a then 0 else 1 := by
  by_cases h : o = some a
  · rw [h, ite_eq_left rfl, Option.map_some, Option.getD_some, ite_eq_left rfl]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- The channel from the initial law `nuRho` around a center: the displacement `u ∈ 𝒜`, the mask
and the lower codewords merged with the flips (rate `ρ * q`). -/
theorem sum_nuRho_chan (A : Finset (Word ι)) (C : Word ι) (W : Submodule (ZMod 2) (Word ι))
    (ρ q : ℝ) (F : Word ι → ℝ) :
    ∑ x₀, nuRho A ρ (x₀ - C) * ∑ y, chan W q x₀ y * F y =
      ∑ u, unifSet A u * ∑ w, unifSub W w * ∑ n, bern (bconv ρ q) n * F (C + (u + w) + n) := by
  unfold nuRho
  simp_rw [sum_mul, sum_chan_mul]
  rw [sum_comm]
  have e1 : ∀ v : Word ι, ∑ x₀, bern ρ v * unifSet A (x₀ - C - v) *
      ∑ w, unifSub W w * ∑ e, bern q e * F (x₀ + w + e) =
      bern ρ v * ∑ u, unifSet A u * ∑ w, unifSub W w * ∑ e, bern q e * F (C + v + u + w + e) := by
    intro v
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight (C + v)) _ _ fun x₀ => ?_
    rw [Equiv.subRight_apply, show C + v + (x₀ - (C + v)) = x₀ by abel,
      show x₀ - C - v = x₀ - (C + v) by abel, mul_assoc]
  simp_rw [e1]
  rw [sum_mul_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  rw [sum_mul_sum_comm]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  rw [← sum_bern_sum_bern ρ q (fun n => F (C + (u + w) + n))]
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [show C + v + u + w + e = C + (u + w) + (v + e) by abel]

/-- The random coding average of the first deadline error, from the initial law `nuRho`. -/
theorem avg_head_le {β κ : Type*} [Fintype β] [Fintype κ] {k : ℝ} (hk : 0 ≤ k)
    {A : Finset (Word ι)} (hA : A.Nonempty) (W : Submodule (ZMod 2) (Word ι)) (ρ q : ℝ)
    (P : κ → ℝ) (C : κ → β → Word ι) (F : κ → β → Word ι → ℝ) {B : ℝ}
    (hB : ∀ a u w, u ∈ A → w ∈ W →
      ∑ c, P c * ∑ n, bern (bconv ρ q) n * F c a (C c a + (u + w) + n) ≤ B) :
    ∑ c, P c * ∑ a, ∑ x₀, (k * nuRho A ρ (x₀ - C c a)) * ∑ y, chan W q x₀ y * F c a y ≤
      k * Fintype.card β * B := by
  have e1 : ∀ c, ∑ a, ∑ x₀, (k * nuRho A ρ (x₀ - C c a)) * ∑ y, chan W q x₀ y * F c a y =
      k * ∑ a, ∑ u, unifSet A u * ∑ w, unifSub W w * ∑ n, bern (bconv ρ q) n *
        F c a (C c a + (u + w) + n) := fun c => by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_assoc]
    rw [← mul_sum, sum_nuRho_chan]
  simp_rw [e1]
  have e2 : ∀ c, P c * (k * ∑ a, ∑ u, unifSet A u * ∑ w, unifSub W w *
      ∑ n, bern (bconv ρ q) n * F c a (C c a + (u + w) + n)) =
      k * ∑ a, P c * ∑ u, unifSet A u * ∑ w, unifSub W w *
        ∑ n, bern (bconv ρ q) n * F c a (C c a + (u + w) + n) := fun c => by
    rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a _ => by ring
  simp_rw [e2]
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk
  refine le_trans (sum_le_sum fun a _ => ?_) (le_of_eq (by
    rw [sum_const, card_univ, nsmul_eq_mul] : ∑ _a : β, B = Fintype.card β * B))
  rw [sum_mul_sum_comm]
  refine (isLaw_unifSet hA).sum_mul_le fun u hu => ?_
  have hu' : u ∈ A := by by_contra h; exact hu (by simp [unifSet, h])
  rw [sum_mul_sum_comm]
  refine (isLaw_unifSub W).sum_mul_le fun w hw => ?_
  have hw' : w ∈ W := by by_contra h; exact hw (by simp [unifSub, h])
  exact hB a u w hu' hw'

omit [Fintype ι] [DecidableEq ι] in
/-- Summing out the head word: the lower codeword joins the initial law. -/
theorem marg_psi (x : ℕ × ℕ) (L : List (ℕ × ℕ)) (D : Fin x.1 → Word ι) (c' : Code ι L)
    (ν : Word ι → ℝ) :
    (fun b x₀ => ∑ a₁ : Fin x.1, psi (x :: L) (D, c') ν (a₁, b) x₀) =
      psi L c' fun z => (x.1 : ℝ)⁻¹ * ∑ a, ν (z - D a) := by
  funext b x₀
  simp only [psi, center, card_msg_cons]
  push_cast
  rw [mul_inv, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sub_add_eq_sub_sub_swap]
  ring

/-- Averaging the head codebook in the lower law: the flips of rate `γ` join those of rate `ρ`. -/
theorem sum_law_nuRho {M : ℕ} (hM : 0 < M) {γ : ℝ} (A : Finset (Word ι)) (ρ : ℝ)
    (z : Word ι) :
    ∑ D : Fin M → Word ι, (∏ a, bern γ (D a)) * ((M : ℝ)⁻¹ * ∑ a, nuRho A ρ (z - D a)) =
      nuRho A (bconv γ ρ) z := by
  have h1 : ∑ x, bern (ι := ι) γ x = 1 := sum_prodLaw _
  have e : ∀ a : Fin M, ∑ D : Fin M → Word ι, (∏ b, bern γ (D b)) * nuRho A ρ (z - D a) =
      ∑ x, bern γ x * nuRho A ρ (z - x) := fun a =>
    sum_pi_prod_mul_one h1 a (fun x => nuRho A ρ (z - x))
  calc ∑ D : Fin M → Word ι, (∏ a, bern γ (D a)) * ((M : ℝ)⁻¹ * ∑ a, nuRho A ρ (z - D a))
      = (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ D : Fin M → Word ι, (∏ b, bern γ (D b)) *
          nuRho A ρ (z - D a) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun D _ => by ring
    _ = ∑ x, bern γ x * nuRho A ρ (z - x) := by
        simp_rw [e]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_mul]
    _ = nuRho A (bconv γ ρ) z := by
        unfold nuRho
        rw [← sum_bern_sum_bern γ ρ (fun v => unifSet A (z - v))]
        refine sum_congr rfl fun x _ => ?_
        congr 1
        refine sum_congr rfl fun v _ => ?_
        rw [show z - x - v = z - (x + v) by abel]

/-- **All the deadlines.** The expected sum of the effective errors of the deadline decoders,
for the initial law `nuRho 𝒜 ρ` around the centers, where `𝒜 ⊆ W + S_{l₀}` and the mean weight of
the flips of rate `ρ` on a word of weight `l₀` is near `N β_k`. -/
theorem errs_le (hH : HoeffdingWt) (W : Submodule (ZMod 2) (Word ι)) {δ p σ : ℝ}
    {β γ : ℕ → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (hβγ : ∀ k, β (k + 1) = bconv (β k) (γ k)) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ)
    {A : Finset (Word ι)} (hA : A.Nonempty) {l₀ : ℕ}
    (hAW : ∀ u ∈ A, ∃ w₀ ∈ W, ∃ s : Word ι, wt s = l₀ ∧ u = w₀ + s) :
    ∀ (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, 0 < x.1) (k t : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
      |mean (Fintype.card ι) l₀ ρ - Fintype.card ι * β k| ≤ δ * Fintype.card ι / 2 →
      AllSibOK W δ p σ β γ L k t →
      ∑ c, law γ L k c *
          (effErrs W p L t (psi L c (nuRho A ρ)) (decs W δ p β L hL k t c)).sum ≤
        L.length * (L.length * (4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) + σ))
  | [], _, k, t, ρ, _, _, _, _ => by simp [effErrs, decs]
  | x :: L, hL, k, t, ρ, hρ0, hρ1, hmean, hS => by
    obtain ⟨hS1, hSL⟩ := hS
    set B : ℝ := 4 * exp (-2 * (δ / 2) ^ 2 * Fintype.card ι) + σ
    have hB0 : 0 ≤ B := by positivity
    set q := ptime p (t + x.2)
    have hq := ptime_mem hp0 hp1 (t + x.2)
    have hx : 0 < x.1 := hL x List.mem_cons_self
    have hL' : ∀ y ∈ L, 0 < y.1 := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    have hlaw := isLaw_law (ι := ι) hγ (x :: L) k
    -- the first deadline
    set F : Code ι (x :: L) → Msg (x :: L) → Word ι → ℝ := fun c a y =>
      if ((fdec W δ q β (x :: L) k c y).map fun b : Msg (x :: L) => b.1).getD ⟨0, hx⟩ = a.1
        then 0 else 1
    have hhead : ∑ c, law γ (x :: L) k c * ∑ a : Msg (x :: L), ∑ x₀,
        ((Fintype.card (Msg (x :: L)) : ℝ)⁻¹ * nuRho A ρ (x₀ - center (x :: L) c a)) *
          ∑ y, chan W q x₀ y * F c a y ≤ (x :: L).length * B := by
      have hcard : (0 : ℝ) < Fintype.card (Msg (x :: L)) := by
        exact_mod_cast Fintype.card_pos_iff.2 (msg_nonempty _ hL)
      refine le_trans (avg_head_le (inv_nonneg.2 hcard.le) hA W ρ q _ _ F
        (B := (x :: L).length * B) ?_) (le_of_eq ?_)
      · intro a u w hu hw
        obtain ⟨w₀, hw₀, s, hs, rfl⟩ := hAW u hu
        have hr := bconv_mem ⟨hρ0, hρ1⟩ hq
        have hm : |mean (Fintype.card ι) (wt s) (bconv ρ q) -
            Fintype.card ι * bconv q (β k)| ≤ δ * Fintype.card ι / 2 := by
          rw [mean_bconv_sub', hs]; exact abs_mul_le_of_le hq.1 hq.2 hmean
        refine le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
            (ind_map_getD_le (fun b : Msg (x :: L) => b.1) _ _ a)
            (bern_nonneg hr.1 hr.2 n)) (hlaw.1 c)) ?_
        have e : ∀ (c : Code ι (x :: L)) (n : Word ι), center (x :: L) c a + (w₀ + s + w) + n =
            center (x :: L) c a + ((w₀ + w) + s) + n := fun _ _ => by abel
        simp_rw [e]
        exact fail_le hH W hγ hβγ hδ hσ (W.add_mem hw₀ hw) (x :: L) k hS1 a _ hr.1 hr.2 hm
      · rw [inv_mul_cancel₀ hcard.ne', one_mul]
    -- the later deadlines
    have htail : ∑ c, law γ (x :: L) k c * (effErrs W p L (t + x.2)
        (fun b x₀ => ∑ a₁ : Fin x.1, psi (x :: L) c (nuRho A ρ) (a₁, b) x₀)
        (decs W δ p β L hL' (k + 1) (t + x.2) c.2)).sum ≤ L.length * (L.length * B) := by
      have hr := bconv_mem ⟨(hγ k).1, (hγ k).2⟩ ⟨hρ0, hρ1⟩
      have hm : |mean (Fintype.card ι) l₀ (bconv (γ k) ρ) - Fintype.card ι * β (k + 1)| ≤
          δ * Fintype.card ι / 2 := by
        rw [hβγ k, mean_bconv_sub'']; exact abs_mul_le_of_le (hγ k).1 (hγ k).2 hmean
      refine le_of_eq_of_le ?_
        (errs_le hH W hp0 hp1 hγ hβγ hδ hσ hA hAW L hL' (k + 1) (t + x.2) _ hr.1 hr.2 hm hSL)
      rw [sum_code_cons, sum_comm]
      refine sum_congr rfl fun c' _ => ?_
      have hfun : (fun b x₀ => ∑ D : Fin x.1 → Word ι, (∏ a, bern (γ k) (D a)) *
          psi L c' (fun z => (x.1 : ℝ)⁻¹ * ∑ a, nuRho A ρ (z - D a)) b x₀) =
          psi L c' (nuRho A (bconv (γ k) ρ)) := by
        funext b x₀
        simp only [psi]
        rw [← sum_law_nuRho hx A ρ (x₀ - center L c' b), mul_sum]
        exact sum_congr rfl fun D _ => by ring
      have hlin := effErrs_sum_linear W p (fun D : Fin x.1 → Word ι => ∏ a, bern (γ k) (D a)) L
        (t + x.2) (fun D => psi L c' fun z => (x.1 : ℝ)⁻¹ * ∑ a, nuRho A ρ (z - D a))
        (decs W δ p β L hL' (k + 1) (t + x.2) c')
      beta_reduce at hlin
      rw [hfun] at hlin
      rw [hlin, mul_sum]
      refine sum_congr rfl fun D _ => ?_
      rw [marg_psi x L D c']
      simp only [law]
      ring
    have hsplit : ∀ c, (effErrs W p (x :: L) t (psi (x :: L) c (nuRho A ρ))
        (decs W δ p β (x :: L) hL k t c)).sum =
        (∑ a : Msg (x :: L), ∑ x₀,
          ((Fintype.card (Msg (x :: L)) : ℝ)⁻¹ * nuRho A ρ (x₀ - center (x :: L) c a)) *
            ∑ y, chan W q x₀ y * F c a y) +
        (effErrs W p L (t + x.2)
          (fun b x₀ => ∑ a₁ : Fin x.1, psi (x :: L) c (nuRho A ρ) (a₁, b) x₀)
          (decs W δ p β L hL' (k + 1) (t + x.2) c.2)).sum := fun c => rfl
    simp_rw [hsplit, mul_add, sum_add_distrib]
    refine le_trans (add_le_add hhead htail) ?_
    simp only [List.length_cons]
    push_cast
    have : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
    nlinarith [mul_nonneg this hB0]

end Errs

end Irrev.Bridge.Ach
