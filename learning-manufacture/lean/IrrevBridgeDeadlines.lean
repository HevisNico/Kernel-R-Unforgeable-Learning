import IrrevBridgeTheorem

/-! # Several deadlines: the converse of Theorem 2

Theorem 2 ("Several messages with different lifetimes") and "Converse for all deadlines" of
`bridge.tex`, in the weak (Fano) form: words `M_1, …, M_L`, independent and uniform, with deadlines
`0 < T_1 < ⋯ < T_L` (gaps `Δ_i = T_i - T_{i-1} ≥ 1`, `T_0 = 0`), prepared jointly in `X₀`, the
decoder of `M_i` reading `X_{T_i}`.

## The recursion
`RecurOK p s c₀ [(r_1, Δ_1), …, (r_L, Δ_L)]` is eq. (recur) at parameter `s`: from `c₀`, every
`c_i = F_{s,Δ_i}(c_{i-1}) - r_i` is nonnegative. It is monotone in `s` and `c₀`, antitone in the
rates (`RecurOK.mono`), homogeneous (`RecurOK.smul`) and closed (`RecurOK.of_tendsto`). The paper
starts from `c₀ = min{θ, b}`; since `F_{θ,Δ}(z)` only depends on `min{θ, z}` (`curveF_min_left`),
this is the same condition as starting from `c₀ = b` (`recurOK_min`).

## One graph
`recur_chain`: Lemma 3 with the tuple `(M_i, M_{>i})` as side information (`recur_link_curveF`),
chained along the deadlines: with `N` the size left after peeling, `D_0 ≤ B`, the gains
`g_i = m_i(1 - ε_i) - 1` satisfy the recursion `RecurOK p N B`. Here `ε_i` is the average failure
probability of the `i`-th decoder alone (`stageErrs`), at most the joint failure probability of
the paper. `DeadlineScheme.converse`: per site, at parameter `s_{a,k}(G) + 2 v_R a` and budget
`B/n`, for both budgets.

## The family
`DeadlinesAchievable G p c b ε rs`: the order of limits of Section "Order of limits" for the rate
vector `rs` (pairs (rate, gap)): `liminf m_i/n ≥ r_i`, `limsup B/n ≤ b`, every decoder's
`limsup Pr(failure) ≤ ε` (in particular whenever the joint failure has `limsup ≤ ε`).

* `DeadlinesAchievable.recurOK`: at fixed error `ε < 1`, the rates `r_i (1 - ε)` satisfy the
  recursion at `θ` from `b`.
* `theorem2_converse`: **at vanishing error every achievable rate vector satisfies (recur) with
  `θ` from `c₀ = min{θ, b}`**, for the average and the pointwise budget.
* `deadlines_pathGraph`, `deadlines_pathGraph_iff`: on paths (`θ = 0`) every achievable rate is
  `≤ 0`, and the zero vector is achievable (one-word schemes `onesScheme`).

Not formalized: the attainability half of Theorem 2, the strong converse (Lemma 4) and the
waiting budget.
-/

noncomputable section

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap

/-! ## The recursion (recur) -/

section Recursion

variable {p : ℝ}

/-- Eq. (recur) at parameter `s` for a list of pairs `(r_i, Δ_i)` (rate, gap): starting from `c₀`,
every `c_i = F_{s,Δ_i}(c_{i-1}) - r_i` is nonnegative. -/
def RecurOK (p s : ℝ) : ℝ → List (ℝ × ℕ) → Prop
  | _, [] => True
  | c, y :: L => 0 ≤ curveF p s y.2 c - y.1 ∧ RecurOK p s (curveF p s y.2 c - y.1) L

theorem recurOK_cons {s c : ℝ} {y : ℝ × ℕ} {L : List (ℝ × ℕ)} :
    RecurOK p s c (y :: L) ↔
      0 ≤ curveF p s y.2 c - y.1 ∧ RecurOK p s (curveF p s y.2 c - y.1) L := Iff.rfl

/-- `F_{s,t}(z)` only depends on `min{s, z}`. -/
theorem curveF_min_left (s : ℝ) (t : ℕ) (z : ℝ) : curveF p s t (min s z) = curveF p s t z := by
  rcases le_or_gt s 0 with hs | hs
  · rw [curveF_of_nonpos hs, curveF_of_nonpos hs]
  rw [curveF_of_pos hs, curveF_of_pos hs]
  rcases le_total z s with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h, div_self hs.ne', min_self, min_eq_right ((one_le_div hs).2 h)]

/-- Starting the recursion from `min{s, c₀}` (the paper's `c₀ = min{θ, b}`) or from `c₀` is the
same condition. -/
theorem recurOK_min {s c : ℝ} {L : List (ℝ × ℕ)} : RecurOK p s (min s c) L ↔ RecurOK p s c L := by
  cases L with
  | nil => exact Iff.rfl
  | cons y L => rw [recurOK_cons, recurOK_cons, curveF_min_left]

/-- `L'` has the gaps of `L` and at most its rates. -/
def RatesLE (L L' : List (ℝ × ℕ)) : Prop :=
  List.Forall₂ (fun x y : ℝ × ℕ => y.1 ≤ x.1 ∧ x.2 = y.2) L L'

theorem ratesLE_refl (L : List (ℝ × ℕ)) : RatesLE L L :=
  List.forall₂_same.2 fun _ _ => ⟨le_rfl, rfl⟩

/-- The recursion is monotone in `s` and `c₀` and antitone in the rates. -/
theorem RecurOK.mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s s' : ℝ} (hs : s ≤ s')
    {L L' : List (ℝ × ℕ)} (hL : RatesLE L L') :
    ∀ {c c' : ℝ}, c ≤ c' → RecurOK p s c L → RecurOK p s' c' L' := by
  induction hL with
  | nil => intro _ _ _ _; trivial
  | @cons x y L L' hxy _ ih =>
    intro c c' hc h
    rw [recurOK_cons] at h ⊢
    have hF : curveF p s x.2 c ≤ curveF p s' y.2 c' := by
      rw [← hxy.2]
      exact (curveF_mono_left hp0 hp1 x.2 c hs).trans (curveF_mono_right hp0 hp1 s' x.2 hc)
    exact ⟨by linarith [hxy.1, h.1], ih (by linarith [hxy.1]) h.2⟩

/-- Homogeneity of the recursion: scaling `s`, `c₀` and the rates by `t ≥ 0`. -/
theorem RecurOK.smul {t : ℝ} (ht : 0 ≤ t) {s : ℝ} :
    ∀ {c : ℝ} {L : List (ℝ × ℕ)},
      RecurOK p s c L → RecurOK p (t * s) (t * c) (L.map fun y => (t * y.1, y.2))
  | _, [], _ => trivial
  | c, y :: L, h => by
    rw [recurOK_cons] at h
    simp only [List.map_cons, recurOK_cons, curveF_mul ht]
    refine ⟨by rw [← mul_sub]; exact mul_nonneg ht h.1, ?_⟩
    have := RecurOK.smul ht h.2
    rwa [mul_sub] at this

/-- The recursion is a closed condition: it passes to limits of `s`, `c₀` and the rates. -/
theorem RecurOK.of_tendsto (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : Type*} {l : Filter X} [l.NeBot]
    {s : X → ℝ} {s₀ : ℝ} (hs : Tendsto s l (𝓝 s₀)) {q : X → ℝ → ℝ} {q₀ : ℝ → ℝ}
    (hq : ∀ r, Tendsto (fun x => q x r) l (𝓝 (q₀ r))) :
    ∀ (L : List (ℝ × ℕ)) {c : X → ℝ} {c₀ : ℝ}, Tendsto c l (𝓝 c₀) →
      (∀ᶠ x in l, RecurOK p (s x) (c x) (L.map fun y => (q x y.1, y.2))) →
      RecurOK p s₀ c₀ (L.map fun y => (q₀ y.1, y.2))
  | [], _, _, _, _ => trivial
  | y :: L, c, c₀, hc, h => by
    simp only [List.map_cons, recurOK_cons] at h ⊢
    have hF : Tendsto (fun x => curveF p (s x) y.2 (c x) - q x y.1) l
        (𝓝 (curveF p s₀ y.2 c₀ - q₀ y.1)) :=
      (((curveF_continuous hp0 hp1 y.2).tendsto (s₀, c₀)).comp (hs.prodMk_nhds hc)).sub (hq y.1)
    exact ⟨ge_of_tendsto hF (h.mono fun x hx => hx.1),
      RecurOK.of_tendsto hp0 hp1 hs hq L hF (h.mono fun x hx => hx.2)⟩

/-- At `s = 0` the recursion forces every rate to be `≤ 0`. -/
theorem RecurOK.rate_nonpos : ∀ {c : ℝ} {L : List (ℝ × ℕ)}, RecurOK p 0 c L → ∀ y ∈ L, y.1 ≤ 0
  | _, [], _ => by simp
  | c, x :: L, h => by
    rw [recurOK_cons, curveF_zero_left] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · linarith [h.1]
    · exact RecurOK.rate_nonpos h.2 y hy

end Recursion

/-! ## Messages, decoders and the chain on one graph -/

section Finite

/-- The message tuple `(M_1, …, M_L)` for a list of pairs `(|M_i|, Δ_i)`. -/
def Msg : List (ℕ × ℕ) → Type
  | [] => Unit
  | x :: L => Fin x.1 × Msg L

instance instFintypeMsg : ∀ L, Fintype (Msg L)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: L => letI := instFintypeMsg L; inferInstanceAs (Fintype (Fin x.1 × Msg L))

theorem card_msg_cons (x : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    Fintype.card (Msg (x :: L)) = x.1 * Fintype.card (Msg L) :=
  (Fintype.card_prod (Fin x.1) (Msg L)).trans (by rw [Fintype.card_fin])

theorem msg_nonempty : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, 0 < x.1) → Nonempty (Msg L)
  | [], _ => ⟨()⟩
  | x :: L, h =>
    have := msg_nonempty L fun y hy => h y (List.mem_cons_of_mem _ hy)
    ⟨(⟨0, h x (by simp)⟩, Classical.choice this)⟩

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Randomized decoders, one per deadline: `d y a = Pr[answer a | X_{T_i} = y]`. -/
inductive Decs (V : Type) : List (ℕ × ℕ) → Type
  | nil : Decs V []
  | cons {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (d : Config V → Fin x.1 → ℝ) (nonneg : ∀ y a, 0 ≤ d y a)
      (sum_eq_one : ∀ y, ∑ a, d y a = 1) (tail : Decs V L) : Decs V (x :: L)

/-- The average failure probabilities of the decoders at `T_i = T_{i-1} + Δ_i`, from the law `ψ`
of `(M, X_{T_0})`: the law of `(M_i, M_{>i}, X_{T_i})` is `P^{Δ_i}` applied to that of
`(M_i, M_{>i}, X_{T_{i-1}})`, then `M_i` is decoded and summed out. -/
def stageErrs (P : Config V → Config V → ℝ) :
    (L : List (ℕ × ℕ)) → (Msg L → Config V → ℝ) → Decs V L → List ℝ
  | [], _, _ => []
  | x :: L, ψ, .cons d _ _ ds =>
    randErr d (Local.marg₁ (β₁ := Fin x.1) (β₂ := Msg L) ((Local.pushKernel P)^[x.2] ψ)) ::
      stageErrs P L (Local.marg₂ (β₁ := Fin x.1) (β₂ := Msg L) ((Local.pushKernel P)^[x.2] ψ)) ds

/-- The gains `g_i = m_i (1 - ε_i) - 1` (bits) with the gaps. -/
def gains (L : List (ℕ × ℕ)) (es : List ℝ) : List (ℝ × ℕ) :=
  List.zipWith (fun x e => (logb 2 x.1 * (1 - e) - 1, x.2)) L es

theorem stageErrs_length (P : Config V → Config V → ℝ) :
    ∀ (L : List (ℕ × ℕ)) (ψ : Msg L → Config V → ℝ) (d : Decs V L),
      (stageErrs P L ψ d).length = L.length
  | [], _, .nil => rfl
  | x :: L, ψ, .cons d _ _ ds => by
    simp only [stageErrs, List.length_cons, stageErrs_length P L _ ds]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {R k : ℕ}

/-- **Converse for all deadlines, on one graph** ("Converse for all deadlines", weak form): for a
law `ψ` of `(M, X_{T_0})` with `M` uniform and `𝖣(X_{T_0} | M) ≤ C`, the gains
`m_i (1 - ε_i) - 1` satisfy the recursion (recur) at the size `N` left after peeling, from `C`. -/
theorem recur_chain {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) {a : ℝ}
    {c : V → V} {S : Finset V} (hrem : Upper.IsRemoval G a k c S) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, 0 < x.1 ∧ 1 ≤ x.2) →
      ∀ (ψ : Msg L → Config V → ℝ), Local.IsJointLaw ψ →
      (∀ b, ∑ y, ψ b y = (Fintype.card (Msg L) : ℝ)⁻¹) →
      ∀ (d : Decs V L) {C : ℝ}, Local.deficit ψ ≤ C →
      RecurOK p #(Upper.missing G R c S) C (gains L (stageErrs P L ψ d))
  | [], _, _, _, _, .nil, _, _ => trivial
  | x :: L, hL, ψ, hψ, hu, .cons d hd0 hd1 ds, C, hC => by
    obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
    obtain ⟨hP, hP1, -⟩ := Local.flipSystem_stoch hsys
    have hx := hL x (by simp)
    have : Nonempty (Fin x.1) := ⟨⟨0, hx.1⟩⟩
    have hm0 : (x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx.1.ne'
    let ψ' : Fin x.1 × Msg L → Config V → ℝ := ψ
    have hψ' : Local.IsJointLaw ψ' := hψ
    have hu' : ∀ b₁ b₂, ∑ y, ψ' (b₁, b₂) y = (Fintype.card (Msg (x :: L)) : ℝ)⁻¹ :=
      fun b₁ b₂ => hu (b₁, b₂)
    have hunif : ∀ b₁ b₂, ∑ y, ψ' (b₁, b₂) y =
        (Fintype.card (Fin x.1) : ℝ)⁻¹ * ∑ b₁', ∑ y, ψ' (b₁', b₂) y := by
      intro b₁ b₂
      simp only [hu', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
    set φ := (Local.pushKernel P)^[x.2] ψ' with hφ
    obtain ⟨dec, hdec⟩ := exists_dec_le d hd0 hd1 (Local.marg₁ φ)
    have h1 := recur_link_curveF hp hsys hpriv hrem hψ' hunif dec hx.2
    rw [Fintype.card_fin] at h1
    have hφlaw : Local.IsJointLaw φ := Local.isJointLaw_iterate hP hP1 hψ' x.2
    have hnext : Local.IsJointLaw (Local.marg₂ φ) := Local.isJointLaw_marg₂ hφlaw
    have hunext : ∀ b, ∑ y, Local.marg₂ φ b y = (Fintype.card (Msg L) : ℝ)⁻¹ := by
      intro b
      unfold Local.marg₂
      rw [sum_comm]
      simp only [hφ, Local.sum_iterate_pushKernel hP1, hu', sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, card_msg_cons, Nat.cast_mul]
      field_simp
    have hD := Local.deficit_nonneg hnext
    have hmono := curveF_mono_right hp0 hp1 (#(Upper.missing G R c S) : ℝ) x.2 hC
    have hlog : 0 ≤ logb 2 (x.1 : ℝ) :=
      logb_nonneg one_lt_two (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx.1.ne')
    have hg : logb 2 (x.1 : ℝ) * (1 - randErr d (Local.marg₁ φ)) - 1 ≤
        logb 2 (x.1 : ℝ) * (1 - Local.errProb dec (Local.marg₁ φ)) - 1 := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 - randErr d (Local.marg₁ φ) ≤
        1 - Local.errProb dec (Local.marg₁ φ)) hlog
      linarith
    have h1' : logb 2 (x.1 : ℝ) * (1 - Local.errProb dec (Local.marg₁ φ)) - 1 +
        Local.deficit (Local.marg₂ φ) ≤
          curveF p #(Upper.missing G R c S) x.2 (Local.deficit ψ) := h1
    have IH := recur_chain hp hsys hpriv hrem L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      (Local.marg₂ φ) hnext hunext ds
      (C := curveF p #(Upper.missing G R c S) x.2 C -
        (logb 2 (x.1 : ℝ) * (1 - randErr d (Local.marg₁ φ)) - 1)) (by linarith)
    show 0 ≤ curveF p #(Upper.missing G R c S) x.2 C -
        (logb 2 (x.1 : ℝ) * (1 - randErr d (Local.marg₁ φ)) - 1) ∧
      RecurOK p #(Upper.missing G R c S) (curveF p #(Upper.missing G R c S) x.2 C -
        (logb 2 (x.1 : ℝ) * (1 - randErr d (Local.marg₁ φ)) - 1))
        (gains L (stageErrs P L (Local.marg₂ φ) ds))
    exact ⟨by linarith, IH⟩

end Finite

/-! ## Schemes with several deadlines on one graph -/

section Scheme

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Several deadlines on one graph** (Section "Write once, read at specified times"): a system
of model (dyn) at radius `R` with `uP = u` and (privacy) at width `k`; words `M_i` uniform on
`Fin |M_i|`, independent, with gaps `Δ_i ≥ 1` (the list `L` of pairs `(|M_i|, Δ_i)`); prepared
laws `ν_a` of `X₀` for the tuple `a`; one randomized decoder per deadline. -/
structure DeadlineScheme (G : SimpleGraph V) (p : ℝ) (R k : ℕ) (L : List (ℕ × ℕ)) where
  /-- the transition kernel `P` of (dyn) -/
  P : Config V → Config V → ℝ
  sys : Upper.IsFlipSystem G R p P uniformLaw
  priv : Local.Private k P
  words_pos : ∀ x ∈ L, 0 < x.1
  gaps_pos : ∀ x ∈ L, 1 ≤ x.2
  /-- the prepared law `ν_a` of `X₀` given the tuple `M = a` -/
  ν : Msg L → Config V → ℝ
  prep : Local.IsPrep ν
  /-- the decoders, the `i`-th reading `X_{T_i}` -/
  dec : Decs V L

namespace DeadlineScheme

variable {G : SimpleGraph V} {p : ℝ} {R k : ℕ} {L : List (ℕ × ℕ)} (s : DeadlineScheme G p R k L)

/-- The failure probabilities of the decoders (each averaged over the tuple). -/
def errs : List ℝ := stageErrs s.P L (Local.prepLaw s.ν) s.dec

/-- The preparation cost: `B_avg` of eq. (average) or `B_∞` of eq. (peak). -/
def cost : PrepCost → ℝ
  | .average => Local.avgBudget s.ν
  | .peak => Local.peakBudget s.ν

theorem avgBudget_le_cost (c : PrepCost) : Local.avgBudget s.ν ≤ s.cost c := by
  have := msg_nonempty L s.words_pos
  cases c
  · exact le_rfl
  · exact Local.avgBudget_le_peakBudget s.prep

/-- **Converse for all deadlines, one scheme, per site**: for every threshold `a ≥ 0` and both
budgets, the gains `(m_i(1 - ε_i) - 1)/n` satisfy (recur) at `s_{a,k}(G) + 2 v_R a` from `B/n`. -/
theorem converse [Nonempty V] [DecidableRel G.Adj] (hp : p ≠ 1 / 2) (hk : 1 ≤ k) {D : ℕ}
    (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) (c : PrepCost) :
    RecurOK p (sAK G a k + 2 * (D + 1) ^ R * a) (s.cost c / Fintype.card V)
      ((gains L s.errs).map fun y => ((Fintype.card V : ℝ)⁻¹ * y.1, y.2)) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem s.sys
  have := msg_nonempty L s.words_pos
  obtain ⟨cc, S, hrem, hN⟩ := exists_partition (R := R) hD ha hk
  have hC : Local.deficit (Local.prepLaw s.ν) ≤ s.cost c := by
    rw [← Local.avgBudget_eq s.prep]
    exact s.avgBudget_le_cost c
  have h := recur_chain hp s.sys s.priv hrem L (fun x hx => ⟨s.words_pos x hx, s.gaps_pos x hx⟩)
    (Local.prepLaw s.ν) (Local.isJointLaw_prepLaw s.prep) (Local.sum_prepLaw s.prep) s.dec hC
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h' := h.smul (inv_nonneg.2 hn.le)
  refine h'.mono hp0 hp1 ?_ (ratesLE_refl _) (le_of_eq (by rw [div_eq_inv_mul]))
  rw [inv_mul_le_iff₀ hn]
  linarith

end DeadlineScheme

/-! ### One-word schemes -/

/-- Constant decoders for one-word messages (`|M_i| = 1`). -/
def onesDecs : (L : List (ℕ × ℕ)) → (∀ x ∈ L, x.1 = 1) → Decs V L
  | [], _ => .nil
  | x :: L, h => .cons (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp [h x (by simp)])
      (onesDecs L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem stageErrs_ones (P : Config V → Config V → ℝ) :
    ∀ (L : List (ℕ × ℕ)) (h : ∀ x ∈ L, x.1 = 1) (ψ : Msg L → Config V → ℝ),
      ∀ e ∈ stageErrs P L ψ (onesDecs L h), e = 0
  | [], _, _ => by simp [stageErrs, onesDecs]
  | x :: L, h, ψ => by
    intro e he
    simp only [onesDecs, stageErrs, List.mem_cons] at he
    rcases he with rfl | he
    · simp [randErr]
    · exact stageErrs_ones P L _ _ e he

/-- The one-word scheme: fair coins, one-word messages, the uniform preparation and constant
decoders. -/
def onesScheme (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R k : ℕ)
    (L : List (ℕ × ℕ)) (h1 : ∀ x ∈ L, x.1 = 1) (hΔ : ∀ x ∈ L, 1 ≤ x.2) :
    DeadlineScheme G p R k L where
  P := Upper.coinKernel
  sys := Upper.isFlipSystem_coin G R hp0 hp1
  priv := Local.private_coin k
  words_pos x hx := by rw [h1 x hx]; exact one_pos
  gaps_pos := hΔ
  ν := fun _ => uniformLaw
  prep := Local.isPrep_uniform _
  dec := onesDecs L h1

section Ones

variable (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R k : ℕ) (L : List (ℕ × ℕ))
  (h1 : ∀ x ∈ L, x.1 = 1) (hΔ : ∀ x ∈ L, 1 ≤ x.2)

theorem onesScheme_errs : ∀ e ∈ (onesScheme G hp0 hp1 R k L h1 hΔ).errs, e = 0 :=
  stageErrs_ones _ L h1 _

theorem onesScheme_cost (c : PrepCost) : (onesScheme G hp0 hp1 R k L h1 hΔ).cost c = 0 := by
  have hu : ∀ x : Config V, uniformLaw x = ((2 : ℝ) ^ Fintype.card V)⁻¹ := fun _ => rfl
  have : Nonempty (Msg L) := msg_nonempty L fun x hx => by rw [h1 x hx]; exact one_pos
  cases c
  · simp [DeadlineScheme.cost, onesScheme, Local.avgBudget, klDiv, hu]
  · simp [DeadlineScheme.cost, onesScheme, Local.peakBudget, hu]

end Ones

end Scheme

/-! ## Achievable rate vectors along the family -/

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ)

/-- **Achievable rate vector** (Section "Order of limits", several deadlines): `rs` lists the
pairs `(r_i, Δ_i)`. Along graphs `G (g j)` with `n → ∞`, widths `k j → ∞` and a common finite
radius `R`, there are schemes with the gaps `Δ_i`, `liminf m_i/n ≥ r_i`, `limsup B/n ≤ b`
(cost `c`) and `limsup Pr(failure at T_i) ≤ ε` for every `i`, in elementary form. -/
def DeadlinesAchievable (c : PrepCost) (b ε : ℝ) (rs : List (ℝ × ℕ)) : Prop :=
  ∃ (R : ℕ) (g : ℕ → ι) (k : ℕ → ℕ) (Ls : ℕ → List (ℕ × ℕ))
    (s : ∀ j, DeadlineScheme (G (g j)) p R (k j) (Ls j)),
    Tendsto (fun j => Fintype.card (V (g j))) atTop atTop ∧ Tendsto k atTop atTop ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) =>
          x.2 = y.2 ∧ y.1 - δ ≤ logb 2 x.1 / Fintype.card (V (g j))) (Ls j) rs ∧
        (s j).cost c / Fintype.card (V (g j)) ≤ b + δ ∧ ∀ e ∈ (s j).errs, e ≤ ε + δ

/-- One scheme of an achieving sequence, compared with the target rates. -/
theorem ratesLE_gains {n δ ε : ℝ} (hn : 0 < n) (h1n : 1 / n ≤ δ) (hδε : δ < 1 - ε)
    {Ls : List (ℕ × ℕ)} {rs : List (ℝ × ℕ)}
    (h : List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) => x.2 = y.2 ∧ y.1 - δ ≤ logb 2 x.1 / n)
      Ls rs) :
    ∀ {es : List ℝ}, es.length = Ls.length → (∀ e ∈ es, e ≤ ε + δ) →
      RatesLE ((gains Ls es).map fun y => (n⁻¹ * y.1, y.2))
        (rs.map fun y => ((y.1 - δ) * (1 - ε - δ) - δ, y.2)) := by
  induction h with
  | nil => intro es _ _; simp [gains, RatesLE]
  | @cons x y Ls rs hxy _ ih =>
    intro es hl he
    cases es with
    | nil => simp at hl
    | cons e es =>
      simp only [gains, List.zipWith_cons_cons, List.map_cons, RatesLE] at ih ⊢
      refine List.Forall₂.cons ⟨?_, hxy.1⟩
        (ih (by simpa using hl) fun e' he' => he e' (List.mem_cons_of_mem _ he'))
      have he' := he e (by simp)
      have hlog : 0 ≤ logb 2 (x.1 : ℝ) := by
        rcases Nat.eq_zero_or_pos x.1 with h0 | h0
        · simp [h0]
        · exact logb_nonneg one_lt_two (by exact_mod_cast h0)
      have hβ : 0 ≤ logb 2 (x.1 : ℝ) / n := div_nonneg hlog hn.le
      have e1 : n⁻¹ * (logb 2 (x.1 : ℝ) * (1 - e) - 1) =
          logb 2 (x.1 : ℝ) / n * (1 - e) - 1 / n := by ring
      rw [e1]
      have : (y.1 - δ) * (1 - ε - δ) ≤ logb 2 (x.1 : ℝ) / n * (1 - e) :=
        calc (y.1 - δ) * (1 - ε - δ) ≤ logb 2 (x.1 : ℝ) / n * (1 - ε - δ) :=
              mul_le_mul_of_nonneg_right hxy.2 (by linarith)
          _ ≤ logb 2 (x.1 : ℝ) / n * (1 - e) := mul_le_mul_of_nonneg_left (by linarith) hβ
      linarith

variable {G p} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **Converse of Theorem 2 at fixed error, weak form**: for every achievable rate vector at
budget `b` and error `ε < 1` (each decoder), the rates `r_i (1 - ε)` satisfy the recursion
(recur) with `θ`, starting from `b`, for the average and the pointwise budget. -/
theorem DeadlinesAchievable.recurOK (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) {c : PrepCost} {b ε : ℝ} (hε : ε < 1) {rs : List (ℝ × ℕ)}
    (h : DeadlinesAchievable G p c b ε rs) :
    RecurOK p (theta G) b (rs.map fun y => (y.1 * (1 - ε), y.2)) := by
  have hp1 : p ≤ 1 := by linarith
  have hpne : p ≠ 1 / 2 := by linarith
  obtain ⟨R, g, k, Ls, s, hn, hk, hev⟩ := h
  set v : ℝ := 2 * ((D : ℝ) + 1) ^ R with hv
  -- one scheme of the sequence, for the slack `δ` and a cutoff `K`
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 - ε → ∀ K : ℕ,
      RecurOK p (supSAK G δ K + v * δ) (b + δ)
        (rs.map fun y => ((y.1 - δ) * (1 - ε - δ) - δ, y.2)) := by
    intro δ hδ hδε K
    have hn' : Tendsto (fun j => (Fintype.card (V (g j)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    obtain ⟨j, ⟨hrs, hb, he⟩, hnj, hkj⟩ :=
      ((hev δ hδ).and ((hn'.eventually_ge_atTop (1 / δ)).and
        (hk.eventually_ge_atTop (max 1 K)))).exists
    have hn0 : (0 : ℝ) < Fintype.card (V (g j)) := lt_of_lt_of_le (by positivity) hnj
    have : Nonempty (V (g j)) := Fintype.card_pos_iff.1 (by exact_mod_cast hn0)
    have hconv := (s j).converse hpne ((le_max_left _ _).trans hkj) (hD (g j)) hδ.le c
    have h1n : 1 / (Fintype.card (V (g j)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hδ] at hnj
      linarith
    have hl : (s j).errs.length = (Ls j).length := stageErrs_length _ _ _ _
    have hs1 : sAK (G (g j)) δ (k j) ≤ supSAK G δ K :=
      (le_supSAK δ (k j) (g j)).trans (supSAK_anti_K δ ((le_max_right _ _).trans hkj))
    refine hconv.mono hp0.le hp1 (by rw [hv]; linarith)
      (ratesLE_gains hn0 h1n hδε hrs hl he) hb
  -- the cutoff `K → ∞`
  have key2 : ∀ δ : ℝ, 0 < δ → δ < 1 - ε →
      RecurOK p (theta G + v * δ) (b + δ)
        (rs.map fun y => ((y.1 - δ) * (1 - ε - δ) - δ, y.2)) := by
    intro δ hδ hδε
    have h := RecurOK.of_tendsto hp0.le hp1 ((tendsto_supSAK (G := G) δ).add_const (v * δ))
      (q := fun _ r => (r - δ) * (1 - ε - δ) - δ) (fun _ => tendsto_const_nhds) rs
      tendsto_const_nhds (Eventually.of_forall (key δ hδ hδε))
    exact h.mono hp0.le hp1 (by linarith [thetaInner_le_theta (G := G) hδ]) (ratesLE_refl _)
      le_rfl
  -- the slack `δ → 0`
  have hs : Tendsto (fun δ : ℝ => theta G + v * δ) (𝓝[>] 0) (𝓝 (theta G)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => theta G + v * δ := by fun_prop
    simpa using this.tendsto 0
  have hc : Tendsto (fun δ : ℝ => b + δ) (𝓝[>] 0) (𝓝 b) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => b + δ := by fun_prop
    simpa using this.tendsto 0
  have hq : ∀ r : ℝ, Tendsto (fun δ : ℝ => (r - δ) * (1 - ε - δ) - δ) (𝓝[>] 0)
      (𝓝 (r * (1 - ε))) := by
    intro r
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => (r - δ) * (1 - ε - δ) - δ := by fun_prop
    simpa using this.tendsto 0
  refine RecurOK.of_tendsto hp0.le hp1 hs (q := fun δ r => (r - δ) * (1 - ε - δ) - δ) hq rs hc ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 - ε)] with δ hδ
  exact key2 δ hδ.1 hδ.2

/-- **Converse of Theorem 2** (vanishing error): every achievable rate vector `(r_i, Δ_i)` at
budget `b` satisfies the recursion (recur) with `θ`: `c₀ = min{θ, b}`,
`c_i = F_{θ,Δ_i}(c_{i-1}) - r_i ≥ 0` for every deadline, for the average and the pointwise
budget. -/
theorem theorem2_converse (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {c : PrepCost} {b : ℝ} {rs : List (ℝ × ℕ)} (h : DeadlinesAchievable G p c b 0 rs) :
    RecurOK p (theta G) (min (theta G) b) rs := by
  have := h.recurOK hD hp0 hp zero_lt_one
  rw [recurOK_min]
  simpa using this

end Family

/-! ## Non-vacuity: the family of paths -/

/-- On the family of paths (`θ = 0`), every rate of an achievable rate vector at vanishing error is
`≤ 0`, whatever the deadlines and the budget. -/
theorem deadlines_pathGraph {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {c : PrepCost} {b : ℝ}
    {rs : List (ℝ × ℕ)}
    (h : DeadlinesAchievable (fun m : ℕ => SimpleGraph.pathGraph (m + 1)) p c b 0 rs) :
    ∀ y ∈ rs, y.1 ≤ 0 := by
  have hD : ∀ m, MaxDegreeLE (SimpleGraph.pathGraph (m + 1)) 2 :=
    fun m v => pathGraph_degree_le (m + 1) v
  have h2 := recurOK_min.1 (theorem2_converse hD hp0 hp h)
  rw [theta_pathGraph_succ] at h2
  exact h2.rate_nonpos

/-- **The hypotheses are satisfiable.** On the family of paths, for `0 < p < 1/2`, any budget
`b ≥ 0`, both costs and any gaps `Δ_i ≥ 1`, a rate vector with nonnegative rates is achievable at
vanishing error if and only if all its rates vanish: (recur) with `θ = 0` is attained. -/
theorem deadlines_pathGraph_iff {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (c : PrepCost) {b : ℝ}
    (hb : 0 ≤ b) {rs : List (ℝ × ℕ)} (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hr : ∀ y ∈ rs, 0 ≤ y.1) :
    DeadlinesAchievable (fun m : ℕ => SimpleGraph.pathGraph (m + 1)) p c b 0 rs ↔
      ∀ y ∈ rs, y.1 = 0 := by
  refine ⟨fun h y hy => le_antisymm (deadlines_pathGraph hp0 hp h y hy) (hr y hy), fun h0 => ?_⟩
  have hp1 : p ≤ 1 := by linarith
  set L := rs.map fun y => (1, y.2) with hL
  have h1 : ∀ x ∈ L, x.1 = 1 := by
    intro x hx
    rw [hL, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rfl
  have hΔ' : ∀ x ∈ L, 1 ≤ x.2 := by
    simp only [hL, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact hΔ y hy
  refine ⟨0, id, id, fun _ => L, fun j => onesScheme _ hp0.le hp1 0 j L h1 hΔ', ?_, tendsto_id,
    fun δ hδ => Eventually.of_forall fun j => ⟨?_, ?_, ?_⟩⟩
  · simp only [id, Fintype.card_fin]
    exact tendsto_add_atTop_nat 1
  · rw [hL, List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun y hy => ⟨rfl, ?_⟩
    simp [h0 y hy, hδ.le]
  · simp only [id, onesScheme_cost, zero_div]
    linarith
  · intro e he
    rw [onesScheme_errs _ hp0.le hp1 0 j L h1 hΔ' e he]
    linarith

end Irrev.Bridge
