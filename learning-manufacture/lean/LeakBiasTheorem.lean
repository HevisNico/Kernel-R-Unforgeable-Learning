module

public import LeakBiasSplit
public import LeakShamir

/-! Theorem 1 (Cubic projections) of consensus.tex for arbitrary tables, not necessarily
balanced, assembled from (eq:spliterr) (`spliterr`), the inversion step for nonconstant
tables (`Leak.Vector.inversion_of_split`) and the interfaces (eq:top) (`TopBound`),
(eq:bottom) (`BottomBound τ c d`) and the field facts (`TraceFacts`).

* Constant reads are dropped (`liveSys`): the read vector is an injective image of the
  vector of nonconstant reads (`embed`), so every total variation distance is unchanged, and
  the rank promise and the width bound pass to the subsystem.
* For nonconstant tables, (eq:spliterr) gives `V = F + R` with `‖F‖_{2,ρ} ≤ K err` and
  `‖R‖_{1,ρ} ≤ (3 + ε) 2^{-⌊⌊⌊N^τ⌋/2048⌋/6⌋}`; the latter is absorbed as
  `√N ‖R‖_{1,ρ} ≤ K err` (`rate_bound`, `trace_split`), which pays for the factor `2^j ≤ N`
  of the inversion step. -/
@[expose] public section
noncomputable section
namespace Leak.Bias
open Finset Exposure Leak.Vector
open scoped BigOperators Classical

/-! ### The exponentially small rate -/

/-- `r(N) = 2^{-⌊⌊⌊N^τ⌋/2048⌋/6⌋}`, the `L¹` rate of (eq:spliterr) at `t = ⌊N^τ⌋`. -/
def rate (τ : ℝ) (N : ℕ) : ℝ := (1 / 2 : ℝ) ^ (width τ N / 2048 / 6)

/-- `(q + 1)^k ≤ 2^k k! 2^{q+1}`. -/
theorem pow_le_two_pow (q k : ℕ) :
    ((q:ℝ) + 1) ^ k ≤ 2 ^ k * (k.factorial : ℝ) * 2 ^ (q + 1) := by
  have h1 := Real.pow_div_factorial_le_exp (((q:ℝ) + 1) / 2) (by positivity) k
  have h2 : Real.exp (((q:ℝ) + 1) / 2) ≤ 2 ^ (q + 1) := by
    have e : ((q:ℝ) + 1) / 2 = ((q + 1 : ℕ) : ℝ) * (1 / 2) := by push_cast; ring
    rw [e, Real.exp_nat_mul]
    have : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le this _
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  calc ((q:ℝ) + 1) ^ k ≤ Real.exp (((q:ℝ) + 1) / 2) * (2 ^ k * (k.factorial : ℝ)) := h1
    _ ≤ 2 ^ (q + 1) * (2 ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 ^ k * (k.factorial : ℝ) * 2 ^ (q + 1) := by ring

/-- `N r(N)` is bounded for every fixed `τ > 0`: `N ≤ C 2^{⌊⌊⌊N^τ⌋/2048⌋/6⌋}`. -/
theorem rate_bound {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (N:ℝ) * rate τ N ≤ C := by
  set k := ⌈1 / τ⌉₊ with hk
  refine ⟨2 * (2 * 12288) ^ k * (k.factorial : ℝ), by positivity, fun N hN => ?_⟩
  set t := width τ N with ht
  set q := t / 2048 / 6 with hq
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNτ : (N:ℝ) ^ τ ≤ 12288 * ((q:ℝ) + 1) := by
    have h1 : (N:ℝ) ^ τ < t + 1 := Nat.lt_floor_add_one _
    have h2 : t + 1 ≤ 12288 * (q + 1) := by omega
    have h2' : (t:ℝ) + 1 ≤ 12288 * ((q:ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hN' : (N:ℝ) ≤ ((N:ℝ) ^ τ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc (N:ℝ) = (N:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ) ^ (τ * k) := Real.rpow_le_rpow_of_exponent_le hN1 (by
          have : 1 / τ ≤ (k:ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hτ] at this
          linarith)
  have hpow : ((N:ℝ) ^ τ) ^ k ≤ (12288 * ((q:ℝ) + 1)) ^ k :=
    pow_le_pow_left₀ (by positivity) hNτ k
  have hqk := pow_le_two_pow q k
  have h2q : (2:ℝ) ^ (q + 1) * (1 / 2) ^ q = 2 := by
    rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  have hr : rate τ N = (1 / 2 : ℝ) ^ q := rfl
  rw [hr]
  calc (N:ℝ) * (1 / 2) ^ q ≤ (12288 * ((q:ℝ) + 1)) ^ k * (1 / 2) ^ q :=
        mul_le_mul_of_nonneg_right (hN'.trans hpow) (by positivity)
    _ = 12288 ^ k * ((q:ℝ) + 1) ^ k * (1 / 2) ^ q := by rw [mul_pow]
    _ ≤ 12288 ^ k * (2 ^ k * (k.factorial : ℝ) * 2 ^ (q + 1)) * (1 / 2) ^ q := by gcongr
    _ = 2 * (2 * 12288) ^ k * (k.factorial : ℝ) := by
        rw [mul_pow]
        linear_combination ((12288:ℝ) ^ k * 2 ^ k * (k.factorial : ℝ)) * h2q

/-! ### Dropping constant reads -/

section Live
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [AddCommGroup U]
  [Module F U] (S : System ι X U)

/-- Read `i` is nonconstant: its table takes both values. -/
def IsLive (i : ι) : Prop := ∃ y y', S.table i y ≠ S.table i y'

/-- The system of the nonconstant reads. -/
def liveSys : System {i // IsLive S i} X U := ⟨fun i => S.table i.1, fun i => S.shift i.1⟩

omit [Fintype ι] in
theorem live_nonconstant : (liveSys S).Nonconstant := fun i => i.2

omit [Fintype ι] in
/-- The rank promise passes to the nonconstant reads. -/
theorem live_rank {t : ℕ} (h : RankPromise S.shift t) : RankPromise (liveSys S).shift t := by
  intro s hs w
  have hmem : ∀ i ∈ s.map (Function.Embedding.subtype (IsLive S)),
      ∃ hi : IsLive S i, (⟨i, hi⟩ : {i // IsLive S i}) ∈ s := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    exact ⟨a.2, ha⟩
  obtain ⟨u, hu⟩ := h (s.map (Function.Embedding.subtype _)) (by rw [card_map]; exact hs)
    (fun i => w ⟨⟨i.1, (hmem i.1 i.2).1⟩, (hmem i.1 i.2).2⟩)
  refine ⟨u, funext fun i => ?_⟩
  exact congrFun hu ⟨i.1.1, mem_map_of_mem _ i.2⟩

theorem live_card : Fintype.card {i // IsLive S i} ≤ Fintype.card ι :=
  Fintype.card_subtype_le _

/-- Reattach the constant reads: the value of a live read, or the constant value of `T_i`. -/
def embed (w : {i // IsLive S i} → F) (i : ι) : F :=
  if h : IsLive S i then w ⟨i, h⟩ else S.table i 0

omit [Fintype ι] in
theorem read_eq (x : X) (u : U) : S.read x u = embed S ((liveSys S).read x u) := by
  funext i
  unfold embed
  split_ifs with h
  · rfl
  · simp only [IsLive, not_exists, not_not] at h
    exact h (x + S.shift i u) 0

omit [Fintype ι] in
theorem embed_injective : Function.Injective (embed S) := fun w w' h => funext fun i => by
  have := congrFun h i.1
  simpa [embed, i.2] using this

omit [Fintype ι] in
theorem read_embed_iff (x : X) (u : U) (w : {i // IsLive S i} → F) :
    S.read x u = embed S w ↔ (liveSys S).read x u = w := by
  rw [read_eq]; exact (embed_injective S).eq_iff

omit [Fintype ι] in
theorem read_ne {z : ι → F} (hz : z ∉ Set.range (embed S)) (x : X) (u : U) :
    S.read x u ≠ z := fun h => hz ⟨_, (read_eq S x u).symm.trans h⟩

theorem sum_embed (G : (ι → F) → ℝ) (hG : ∀ z, z ∉ Set.range (embed S) → G z = 0) :
    ∑ z, G z = ∑ w, G (embed S w) :=
  (Fintype.sum_of_injective (embed S) (embed_injective S) (fun w => G (embed S w)) G hG
    (fun _ => rfl)).symm

variable [Fintype X] [Fintype U]

omit [Fintype ι] in
theorem law_embed (w : {i // IsLive S i} → F) : S.law (embed S w) = (liveSys S).law w := by
  unfold System.law prob
  simp only [read_embed_iff]

omit [Fintype ι] in
theorem law_off {z : ι → F} (hz : z ∉ Set.range (embed S)) : S.law z = 0 := by
  unfold System.law prob
  simp [read_ne S hz]

omit [Fintype ι] in
theorem joint_embed {Y : Type} (D : X → Y) (a : Y) (w : {i // IsLive S i} → F) :
    S.jointLaw D (a, embed S w) = (liveSys S).jointLaw D (a, w) := by
  unfold System.jointLaw prob
  refine expect_congr rfl fun x _ => expect_congr rfl fun u _ => ?_
  by_cases h : S.read x u = embed S w
  · have h' := (read_embed_iff S x u w).1 h
    simp [h, h']
  · have h' : ¬ (liveSys S).read x u = w := fun h' => h ((read_embed_iff S x u w).2 h')
    simp [h, h']

omit [Fintype ι] in
theorem joint_off {Y : Type} (D : X → Y) (a : Y) {z : ι → F}
    (hz : z ∉ Set.range (embed S)) : S.jointLaw D (a, z) = 0 := by
  unfold System.jointLaw prob
  simp [read_ne S hz]

/-- Reattaching the constant reads preserves (eq:multi). -/
theorem tv_joint_live {j : ℕ} (D : X → (Fin j → F)) :
    tv (S.jointLaw D) (fun p => S.law p.2 / 2 ^ j) =
      tv ((liveSys S).jointLaw D) (fun p => (liveSys S).law p.2 / 2 ^ j) := by
  unfold tv
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [sum_embed S _ (fun z hz => ?_)]
  · exact sum_congr rfl fun w _ => by rw [joint_embed, law_embed]
  · rw [joint_off S D a hz, law_off S hz]; simp

/-- Reattaching the constant reads preserves (eq:fiber). -/
theorem tv_cond_live {Y : Type} (D : X → Y) (a : Y) :
    tv (S.condLaw D a) S.law = tv ((liveSys S).condLaw D a) (liveSys S).law := by
  unfold tv System.condLaw
  congr 1
  rw [sum_embed S _ (fun z hz => ?_)]
  · exact sum_congr rfl fun w _ => by rw [joint_embed, law_embed]
  · rw [joint_off S D a hz, law_off S hz]; simp

end Live

/-- `TV` does not depend on the `Fintype` instance (used to match the instance of the
subsystem of live reads with the one of the inversion step). -/
theorem tv_inst {α : Type} (i₁ i₂ : Fintype α) (P Q : α → ℝ) :
    @tv α i₁ P Q = @tv α i₂ P Q := by
  rw [Subsingleton.elim i₁ i₂]

/-! ### Signs against a split density -/

section Sign
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] (S : System ι X U)

/-- (eq:density) with a split `V = F + R`: `|E (-1)^{g(x) + f(Z)}| ≤ ‖F‖_{2,ρ} + ‖R‖_{1,ρ}`. -/
theorem sign_bound (hS : S.Nonconstant) (g : X → F) (f : (ι → F) → F)
    (Fs Rs : (ι → F) → ℝ) (hsplit : ∀ z, S.density g z = Fs z + Rs z) :
    |𝔼 x, 𝔼 u, sign (g x + f (S.read x u))| ≤ S.norm2 Fs + S.norm1 Rs := by
  have h1 : 𝔼 x, 𝔼 u, sign (g x + f (S.read x u)) =
      ip S Fs (fun z => sign (f z)) + ∑ z, S.prodLaw z * Rs z * sign (f z) := by
    simp_rw [Exposure.sign_add]
    rw [density_eq S hS g (fun z => sign (f z))]
    unfold ip
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [hsplit]; ring
  have hsf : ip S (fun z => sign (f z)) (fun z => sign (f z)) = 1 := by
    unfold ip
    simp_rw [mul_assoc, Leak.Vector.sign_mul_self, mul_one]
    exact sum_prodLaw S hS
  have h2 : |ip S Fs (fun z => sign (f z))| ≤ S.norm2 Fs := by
    have := abs_ip_le S hS Fs (fun z => sign (f z))
    rwa [hsf, Real.sqrt_one, mul_one, ← norm2_eq] at this
  have h3 : |∑ z, S.prodLaw z * Rs z * sign (f z)| ≤ S.norm1 Rs := by
    unfold System.norm1
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    rw [abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg (prodLaw_nonneg S hS z)]
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add h2 h3)

omit [Fintype U] in
theorem norm1_nonneg (hS : S.Nonconstant) (R : (ι → F) → ℝ) : 0 ≤ S.norm1 R :=
  sum_nonneg fun z _ => mul_nonneg (prodLaw_nonneg S hS z) (abs_nonneg _)

end Sign

/-! ### The cubic trace signs -/

section Trace
variable {τ c : ℝ} {d : ℕ}

/-- (eq:spliterr) for the cubic trace signs, with (eq:top), (eq:bottom) and the field facts:
for nonconstant tables and `N ≥ N₁`, the signed density of `x ↦ Tr(λ (x')^7)` splits as
`F + R` with `‖F‖_{2,ρ} ≤ K err` and `√N ‖R‖_{1,ρ} ≤ K err`. -/
theorem trace_split (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X]
      [Module F X] [Fintype X] [AddCommGroup U] [Module F U] [Fintype U] [Field E]
      [Fintype E] [Algebra F E] (S : System ι X U) (π : X →ₗ[F] E) (lam : E),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      S.Nonconstant → N₁ ≤ Fintype.card X →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      ∃ Fs Rs : (ι → F) → ℝ,
        (∀ z, S.density (fun x => cubicTrace E lam (π x)) z = Fs z + Rs z) ∧
        S.norm2 Fs ≤ K * err τ d (Fintype.card X) ∧
        Real.sqrt (Fintype.card X) * S.norm1 Rs ≤ K * err τ d (Fintype.card X) := by
  obtain ⟨heta, hfour, -, -⟩ := hfacts
  obtain ⟨Kb, N₀, hb⟩ := hbot
  obtain ⟨Cr, hCr0, hCr⟩ := rate_bound hτ
  set C := max c 0 with hCdef
  set Kp := max Kb 0 with hKp
  set A := Real.sqrt (72 * Kp) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  refine ⟨(6 + 2 * A) + Cr * (3 + A), by positivity,
    max (max N₀ 1) ⌈(25 * C ^ 2 + 1) ^ (1/τ)⌉₊, le_max_of_le_left (le_max_right _ _), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π lam hπ hcard hlam hnc hN hS hι
  have hb3 : Fintype.card ι + 8 * (width τ (Fintype.card X) / 10) ≤
      3 * width τ (Fintype.card X) := by
    set t := width τ (Fintype.card X) with htdef
    have hC0 : 0 ≤ C := le_max_right _ _
    have ht : 25 * C ^ 2 ≤ (t:ℝ) := by
      have h1 : ((25 * C ^ 2 + 1) ^ (1/τ) : ℝ) ≤ Fintype.card X :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
      have h2 : 25 * C ^ 2 + 1 ≤ (Fintype.card X : ℝ) ^ τ := by
        calc 25 * C ^ 2 + 1 = ((25 * C ^ 2 + 1) ^ (1/τ)) ^ τ := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one]
          _ ≤ (Fintype.card X : ℝ) ^ τ := Real.rpow_le_rpow (by positivity) h1 hτ.le
      have h3 : (Fintype.card X : ℝ) ^ τ < t + 1 := Nat.lt_floor_add_one _
      linarith
    have hsq : 5 * C ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
    have hC : c * Real.sqrt t ≤ t / 5 := by
      have h1 : c * Real.sqrt t ≤ C * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      have h2 : C * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t / 5 := by
        nlinarith [Real.sqrt_nonneg (t:ℝ)]
      rw [Real.mul_self_sqrt (by positivity)] at h2
      linarith
    have h8 : 8 * ((t / 10 : ℕ) : ℝ) ≤ 4 * t / 5 := by
      have h0 : 10 * (t / 10) ≤ t := Nat.mul_div_le t 10
      have : 10 * ((t / 10 : ℕ) : ℝ) ≤ t := by exact_mod_cast h0
      linarith
    have : (Fintype.card ι : ℝ) + 8 * ((t / 10 : ℕ) : ℝ) ≤ 3 * t := by linarith
    exact_mod_cast this
  set g : X → F := fun x => cubicTrace E lam (π x) with hg
  obtain ⟨Fs, Rs, hsplit, hF, hR⟩ := spliterr S g htop hnc hS hb3
  have hNpos : (0:ℝ) < Fintype.card X := by
    have : 0 < Fintype.card X := Fintype.card_pos
    exact_mod_cast this
  have hE : (Fintype.card X : ℝ) ≤ 2 * Fintype.card E := by exact_mod_cast hcard
  have hEpos : (0:ℝ) < Fintype.card E := by
    have : 0 < Fintype.card E := Fintype.card_pos
    exact_mod_cast this
  have heta' : eta g ≤ 34 / Fintype.card X := by
    rw [hg, eta_comp π hπ]
    refine (heta E lam hlam).trans ?_
    rw [div_le_div_iff₀ hEpos hNpos]
    linarith
  have hbot' := hb ι X U S g (6 / Real.sqrt (Fintype.card E)) (le_of_max_le_left
    (le_of_max_le_left hN)) hnc hS hι (fourier_comp π hπ (hfour E lam hlam))
  have hB2 : (6 / Real.sqrt (Fintype.card E)) ^ 2 ≤ 72 / Fintype.card X := by
    rw [div_pow, Real.sq_sqrt hEpos.le, div_le_div_iff₀ hEpos hNpos]
    linarith
  have hCrN := hCr (Fintype.card X) Fintype.card_pos
  have hN1' : (1:ℝ) ≤ Fintype.card X := by
    have : 1 ≤ Fintype.card X := Fintype.card_pos
    exact_mod_cast this
  refine ⟨Fs, Rs, hsplit, ?_, ?_⟩
  all_goals
    set N := Fintype.card X with hNdef
    set t := width τ N with htdef
    set ε := Real.sqrt (S.bottomMass g (t / 2048)) with hε
    have htp : 0 ≤ (t:ℝ) ^ ((d:ℝ) + 1/2) := by positivity
    have hbm : S.bottomMass g (t / 2048) ≤ 72 * Kp * t ^ ((d:ℝ) + 1/2) / N := by
      refine hbot'.trans ?_
      calc Kb * (t:ℝ) ^ ((d:ℝ) + 1/2) * (6 / Real.sqrt (Fintype.card E)) ^ 2
          ≤ Kp * (t:ℝ) ^ ((d:ℝ) + 1/2) * (6 / Real.sqrt (Fintype.card E)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) htp)
              (sq_nonneg _)
        _ ≤ Kp * (t:ℝ) ^ ((d:ℝ) + 1/2) * (72 / N) :=
            mul_le_mul_of_nonneg_left hB2 (mul_nonneg hKp0 htp)
        _ = 72 * Kp * t ^ ((d:ℝ) + 1/2) / N := by ring
    set e1 := (N:ℝ) ^ (-(1/4:ℝ)) with he1def
    set e2 := (N:ℝ) ^ (-(1/2:ℝ)) * (t:ℝ) ^ ((d:ℝ)/2 + 1/4) with he2def
    have herr : err τ d N = e1 + e2 := rfl
    have he1 : 0 ≤ e1 := by positivity
    have he2 : 0 ≤ e2 := by positivity
    have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
    have hεb : ε ≤ A * e2 := by
      rw [hε]
      calc Real.sqrt (S.bottomMass g (t / 2048))
          ≤ Real.sqrt (72 * Kp * t ^ ((d:ℝ) + 1/2) / N) := Real.sqrt_le_sqrt hbm
        _ = A * e2 := sqrt_bottom hNpos (Nat.cast_nonneg _) (by positivity) d
    have hη : Real.sqrt (Real.sqrt (eta g)) ≤ 3 * e1 :=
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt heta')).trans (qrt_le hNpos)
    rw [herr]
  · -- the `L²` part
    have hCA : 0 ≤ Cr * (3 + A) := by positivity
    nlinarith [mul_nonneg hA0 he1, mul_nonneg hCA (add_nonneg he1 he2)]
  · -- the `L¹` part
    have h3e : 3 * Real.exp (-2) ≤ 1 / 2 := by
      have h6 : 6 ≤ Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    have hpow : (3 * Real.exp (-2)) ^ (t / 2048) ≤ (1 / 2 : ℝ) ^ (t / 2048 / 6) :=
      calc (3 * Real.exp (-2)) ^ (t / 2048) ≤ (1 / 2 : ℝ) ^ (t / 2048) :=
            pow_le_pow_left₀ (by positivity) h3e _
        _ ≤ (1 / 2 : ℝ) ^ (t / 2048 / 6) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self _ 6)
    have hr : rate τ N = (1 / 2 : ℝ) ^ (t / 2048 / 6) := rfl
    have hr0 : 0 ≤ rate τ N := by rw [hr]; positivity
    have hR1 : S.norm1 Rs ≤ (3 + ε) * rate τ N := by
      rw [hr]
      have := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 1 + ε)
      linarith
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
    have hinv : (N:ℝ) ^ (-(1/2:ℝ)) = (Real.sqrt N)⁻¹ := by
      rw [Real.rpow_neg hNpos.le, Real.sqrt_eq_rpow]
    have hsr : Real.sqrt N * rate τ N ≤ Cr * (N:ℝ) ^ (-(1/2:ℝ)) := by
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hs]
      calc Real.sqrt N * rate τ N * Real.sqrt N = (Real.sqrt N * Real.sqrt N) * rate τ N := by
            ring
        _ = N * rate τ N := by rw [hss]
        _ ≤ Cr := hCrN
    have hh1 : (N:ℝ) ^ (-(1/2:ℝ)) ≤ e1 :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by norm_num)
    have hh2 : (N:ℝ) ^ (-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1' (by norm_num)
    have hh0 : 0 ≤ (N:ℝ) ^ (-(1/2:ℝ)) := by positivity
    have hn1 := norm1_nonneg S hnc Rs
    calc Real.sqrt N * S.norm1 Rs ≤ Real.sqrt N * ((3 + ε) * rate τ N) :=
          mul_le_mul_of_nonneg_left hR1 hs.le
      _ = (Real.sqrt N * rate τ N) * (3 + ε) := by ring
      _ ≤ (Cr * (N:ℝ) ^ (-(1/2:ℝ))) * (3 + ε) :=
          mul_le_mul_of_nonneg_right hsr (by positivity)
      _ = 3 * (Cr * (N:ℝ) ^ (-(1/2:ℝ))) + (N:ℝ) ^ (-(1/2:ℝ)) * (Cr * ε) := by ring
      _ ≤ 3 * (Cr * e1) + 1 * (Cr * (A * e2)) := by
          have a1 := mul_le_mul_of_nonneg_left hh1 hCr0
          have a2 := mul_le_mul_of_nonneg_right hh2 (mul_nonneg hCr0 hε0)
          have a3 := mul_le_mul_of_nonneg_left hεb hCr0
          linarith
      _ ≤ ((6 + 2 * A) + Cr * (3 + A)) * (e1 + e2) := by
          linarith [mul_nonneg hA0 he1, mul_nonneg hA0 he2, mul_nonneg hCr0 he2,
            mul_nonneg (mul_nonneg hCr0 hA0) he1]

/-- (eq:trace) for arbitrary tables: `sup_f |E (-1)^{Tr(λ (x')^7) + f(Z)}| = O(err)` for every
nonzero `λ`, uniformly in the tables (balanced or not), the shifts and the seed length. -/
theorem trace_any (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (lam : E) (f : (ι → F) → F),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      |𝔼 x, 𝔼 u, sign (cubicTrace E lam (π x) + f (S.read x u))| ≤
        K * err τ d (Fintype.card X) := by
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_split htop hbot hfacts hτ
  refine ⟨2 * K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π lam f hπ hcard hlam hS hι
  have he := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  by_cases hN : N₁ ≤ Fintype.card X
  · have hι' : (Fintype.card {i // IsLive S i} : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) :=
      le_trans (by exact_mod_cast live_card S) hι
    obtain ⟨Fs, Rs, hsplit, hF, hR⟩ := hmain _ X U E (liveSys S) π lam hπ hcard hlam
      (live_nonconstant S) hN (live_rank S hS) hι'
    have hb := sign_bound (liveSys S) (live_nonconstant S) (fun x => cubicTrace E lam (π x))
      (fun z => f (embed S z)) Fs Rs hsplit
    have hread : ∀ x u, f (S.read x u) = f (embed S ((liveSys S).read x u)) :=
      fun x u => by rw [read_eq S x u]
    simp_rw [hread]
    have hsN : 1 ≤ Real.sqrt (Fintype.card X) := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
    have hR' : (liveSys S).norm1 Rs ≤ K * err τ d (Fintype.card X) :=
      le_trans (le_mul_of_one_le_left (norm1_nonneg _ (live_nonconstant S) Rs) hsN) hR
    refine hb.trans ?_
    nlinarith [mul_nonneg hq he]
  · refine (abs_expect_sign_le _).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    nlinarith [mul_nonneg hK he]

/-- The signed densities of all nonzero characters of `D = A((x')^7)` split, for the
nonconstant reads. -/
theorem character_split (hdual : TraceDual) {K : ℝ} {N₁ : ℕ}
    (hmain : ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X]
      [Module F X] [Fintype X] [AddCommGroup U] [Module F U] [Fintype U] [Field E]
      [Fintype E] [Algebra F E] (S : System ι X U) (π : X →ₗ[F] E) (lam : E),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      S.Nonconstant → N₁ ≤ Fintype.card X →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      ∃ Fs Rs : (ι → F) → ℝ,
        (∀ z, S.density (fun x => cubicTrace E lam (π x)) z = Fs z + Rs z) ∧
        S.norm2 Fs ≤ K * err τ d (Fintype.card X) ∧
        Real.sqrt (Fintype.card X) * S.norm1 Rs ≤ K * err τ d (Fintype.card X))
    {ι X U E : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
    [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
    (S : System ι X U) (π : X →ₗ[F] E) {j : ℕ} (A : E →ₗ[F] (Fin j → F))
    (hπ : Function.Surjective π) (hcard : Fintype.card X ≤ 2 * Fintype.card E)
    (hA : Function.Surjective A) (hN : N₁ ≤ Fintype.card X)
    (hS : RankPromise S.shift (width τ (Fintype.card X)))
    (hι : (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X))) (s : Finset (Fin j)) :
    ∃ Fs Rs : ({i // IsLive S i} → F) → ℝ, s ≠ ∅ →
      (∀ z, (liveSys S).density (charSign (fun x => A (π x ^ 7)) s) z = Fs z + Rs z) ∧
      (liveSys S).norm2 Fs ≤ K * err τ d (Fintype.card X) ∧
      Real.sqrt (Fintype.card X) * (liveSys S).norm1 Rs ≤ K * err τ d (Fintype.card X) := by
  by_cases hs : s = ∅
  · exact ⟨0, 0, fun h => (h hs).elim⟩
  · obtain ⟨lam, hlam, hlam'⟩ := character_trace hdual E A hA (nonempty_iff_ne_empty.2 hs)
    have hcs : charSign (fun x => A (π x ^ 7)) s = fun x => cubicTrace E lam (π x) := by
      funext x; exact hlam' _
    have hι' : (Fintype.card {i // IsLive S i} : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) :=
      le_trans (by exact_mod_cast live_card S) hι
    obtain ⟨Fs, Rs, h1, h2, h3⟩ := hmain _ X U E (liveSys S) π lam hπ hcard hlam
      (live_nonconstant S) hN (live_rank S hS) hι'
    exact ⟨Fs, Rs, fun _ => ⟨by rw [hcs]; exact h1, h2, h3⟩⟩

/-- (eq:multi) for arbitrary tables: `TV((D,Z),(U_j,Z)) = O(2^{j/2} err)` for
`D = A((x')^7)` and every surjective binary linear `A : F_{2^{n'}} → F^j`. -/
theorem multi_any (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F)),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → Function.Surjective A →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      tv (S.jointLaw fun x => A (π x ^ 7)) (fun p => S.law p.2 / 2 ^ j) ≤
        K * Real.sqrt (2 ^ j) * err τ d (Fintype.card X) := by
  have hdual := hfacts.2.2.1
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_split htop hbot hfacts hτ
  refine ⟨K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π j A hπ hcard hA hS hι
  set e := err τ d (Fintype.card X)
  have he : 0 ≤ e := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  have hj : 1 ≤ Real.sqrt (2 ^ j) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; simp [one_le_pow₀]
  by_cases hN : N₁ ≤ Fintype.card X
  · rw [tv_joint_live S]
    choose Fs Rs hFR using
      character_split hdual hmain S π A hπ hcard hA hN hS hι
    have hNpos : (0:ℝ) < Real.sqrt (Fintype.card X) :=
      Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
    have hinv := (inversion_of_split (liveSys S) (live_nonconstant S) _ Fs Rs
      (fun s hs => (hFR s hs).1) (δ := K * e) (κ := K * e / Real.sqrt (Fintype.card X))
      (mul_nonneg hK he) (by positivity) (fun s hs => (hFR s hs).2.1)
      (fun s hs => by rw [le_div_iff₀ hNpos, mul_comm]; exact (hFR s hs).2.2)).1
    have h2j : (2:ℝ) ^ j ≤ Fintype.card X := by
      have h1 := Fintype.card_le_of_surjective A hA
      have h2 := Fintype.card_le_of_surjective π hπ
      rw [card_index] at h1
      exact_mod_cast h1.trans h2
    have hsj : Real.sqrt (2 ^ j) ≤ Real.sqrt (Fintype.card X) := Real.sqrt_le_sqrt h2j
    have hk : (2:ℝ) ^ j / Real.sqrt (Fintype.card X) ≤ Real.sqrt (2 ^ j) := by
      rw [div_le_iff₀ hNpos]
      calc (2:ℝ) ^ j = Real.sqrt (2 ^ j) * Real.sqrt (2 ^ j) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt (2 ^ j) * Real.sqrt (Fintype.card X) :=
            mul_le_mul_of_nonneg_left hsj (Real.sqrt_nonneg _)
    have hk2 : (2:ℝ) ^ j * (K * e / Real.sqrt (Fintype.card X)) ≤
        Real.sqrt (2 ^ j) * (K * e) := by
      calc (2:ℝ) ^ j * (K * e / Real.sqrt (Fintype.card X)) =
            (2 ^ j / Real.sqrt (Fintype.card X)) * (K * e) := by ring
        _ ≤ Real.sqrt (2 ^ j) * (K * e) := mul_le_mul_of_nonneg_right hk (mul_nonneg hK he)
    refine le_trans (le_of_eq (tv_inst _ _ _ _)) (hinv.trans ?_)
    nlinarith [mul_nonneg hq (mul_nonneg (Real.sqrt_nonneg (2 ^ j)) he)]
  · refine (tv_multi_le_one S _).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    have h1 : (N₁:ℝ) ^ (1/4:ℝ) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by nlinarith
    have h2 : (K + (N₁:ℝ) ^ (1/4:ℝ)) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * Real.sqrt (2 ^ j) * e := by
      have : 0 ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by positivity
      nlinarith
    linarith

/-- (eq:fiber) for arbitrary tables: if `3 ∤ n'` then `D = A((x')^7)` is uniform and
`TV(L(Z | D = a), L(Z)) = O(2^j err)` for every `a`. -/
theorem fiber_any (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
      [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E] [Algebra F E]
      (S : System ι X U) (π : X →ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F)),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → Function.Surjective A →
      ¬ 3 ∣ Module.finrank F E →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      (∀ a, prob (fun x (_ : U) => A (π x ^ 7) = a) = 1 / 2 ^ j) ∧
      ∀ a, tv (S.condLaw (fun x => A (π x ^ 7)) a) S.law ≤
        K * 2 ^ j * err τ d (Fintype.card X) := by
  have hdual := hfacts.2.2.1
  have hseven := hfacts.2.2.2
  obtain ⟨K, hK, N₁, hN₁, hmain⟩ := trace_split htop hbot hfacts hτ
  refine ⟨K + (N₁:ℝ) ^ (1/4:ℝ), ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π j A hπ hcard hA h3 hS hι
  have hunif := uniform_of_seventh (U := U) hseven π hπ A hA h3
  refine ⟨hunif, fun a => ?_⟩
  set e := err τ d (Fintype.card X)
  have he : 0 ≤ e := err_nonneg τ d (Fintype.card X)
  have hq : 0 ≤ (N₁:ℝ) ^ (1/4:ℝ) := by positivity
  have hj : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  by_cases hN : N₁ ≤ Fintype.card X
  · rw [tv_cond_live S]
    choose Fs Rs hFR using
      character_split hdual hmain S π A hπ hcard hA hN hS hι
    have hsN : 1 ≤ Real.sqrt (Fintype.card X) := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
    have hinv := (inversion_of_split (liveSys S) (live_nonconstant S) _ Fs Rs
      (fun s hs => (hFR s hs).1) (δ := K * e) (κ := K * e) (mul_nonneg hK he)
      (mul_nonneg hK he) (fun s hs => (hFR s hs).2.1)
      (fun s hs => le_trans (le_mul_of_one_le_left
        (norm1_nonneg _ (live_nonconstant S) _) hsN) (hFR s hs).2.2)).2 a (hunif a)
    refine le_trans (le_of_eq (tv_inst _ _ _ _)) (hinv.trans ?_)
    nlinarith [mul_nonneg hq (mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ j) he)]
  · refine (tv_fiber_le_one S _ a (hunif a)).trans ?_
    have := one_le_err τ d (N := Fintype.card X) (N₁ := N₁) Fintype.card_pos (by omega)
    have h1 : (N₁:ℝ) ^ (1/4:ℝ) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by nlinarith
    have h2 : (K + (N₁:ℝ) ^ (1/4:ℝ)) * e ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * 2 ^ j * e := by
      have : 0 ≤ (K + (N₁:ℝ) ^ (1/4:ℝ)) * e := by positivity
      nlinarith
    linarith

/-- **Theorem 1 (Cubic projections)** for arbitrary tables, in the form of the paper:
`N = 2^n`, `x'` the first `n' ∈ {n, n-1}` bits of `x` viewed in `F_{2^{n'}}` through any
binary basis `e`, `D = A((x')^7)` for a surjective binary linear `A : F_{2^{n'}} → F^j`.
Then (eq:multi) `TV((D,Z),(U_j,Z)) ≤ K 2^{j/2} err`, and if `3 ∤ n'`, `D` is uniform and
(eq:fiber) `TV(L(Z | D = a), L(Z)) ≤ K 2^j err`. No balance or nonconstancy is assumed of
the tables; `K` depends only on the interfaces, i.e. on `τ, c, d`. -/
theorem cubic_projections_any (htop : TopBound) (hbot : BottomBound τ c d)
    (hfacts : TraceFacts) (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n n' : ℕ) (h : n' ≤ n), n ≤ n' + 1 →
      ∀ (e : (Fin n' → F) ≃ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F))
      (S : System ι (Fin n → F) U),
      Function.Surjective A →
      RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      tv (S.jointLaw fun x => A (e (firstBits h x) ^ 7)) (fun p => S.law p.2 / 2 ^ j) ≤
        K * Real.sqrt (2 ^ j) * err τ d (2 ^ n) ∧
      (¬ 3 ∣ n' →
        (∀ a, prob (fun x (_ : U) => A (e (firstBits h x) ^ 7) = a) = 1 / 2 ^ j) ∧
        ∀ a, tv (S.condLaw (fun x => A (e (firstBits h x) ^ 7)) a) S.law ≤
          K * 2 ^ j * err τ d (2 ^ n)) := by
  obtain ⟨K₁, h₁⟩ := multi_any htop hbot hfacts hτ
  obtain ⟨K₂, h₂⟩ := fiber_any htop hbot hfacts hτ
  refine ⟨max K₁ K₂, ?_⟩
  intro ι U E _ _ _ _ _ _ _ n n' h hn e j A S hA hS hι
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
  · have := h₁ ι (Fin n → F) U E S π j A hπ hcard hA hS' hι'
    rw [hX] at this
    refine this.trans ?_
    have : 0 ≤ Real.sqrt (2 ^ j) * err τ d (2 ^ n) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  · intro h3
    have h3' : ¬ 3 ∣ Module.finrank F E := by
      rwa [← e.finrank_eq, Module.finrank_fin_fun]
    obtain ⟨hu, htv⟩ := h₂ ι (Fin n → F) U E S π j A hπ hcard hA h3' hS' hι'
    refine ⟨hu, fun a => ?_⟩
    have := htv a
    rw [hX] at this
    refine this.trans ?_
    have : 0 ≤ (2:ℝ) ^ j * err τ d (2 ^ n) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) this

/-- (eq:trace) in the form of the paper, for arbitrary tables: for the original `n`-bit index
viewed in `F_{2^n}` through any binary basis `e`, `sup_f |E (-1)^{Tr(x^7)} f(Z)| ≤ K err`. -/
theorem trace_projection_any (htop : TopBound) (hbot : BottomBound τ c d)
    (hfacts : TraceFacts) (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n : ℕ) (e : (Fin n → F) ≃ₗ[F] E)
      (S : System ι (Fin n → F) U) (f : (ι → F) → F),
      RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      |𝔼 x, 𝔼 u, sign (Algebra.trace F E (e x ^ 7) + f (S.read x u))| ≤
        K * err τ d (2 ^ n) := by
  obtain ⟨K, hK⟩ := trace_any htop hbot hfacts hτ
  refine ⟨K, ?_⟩
  intro ι U E _ _ _ _ _ _ _ n e S f hS hι
  have hX := card_index n
  have hcardE : Fintype.card E = 2 ^ n := by
    rw [← Fintype.card_congr e.toEquiv, card_index]
  have := hK ι (Fin n → F) U E S e.toLinearMap 1 f e.surjective
    (by rw [hX, hcardE]; omega) one_ne_zero (by rwa [hX]) (by rwa [hX])
  rw [hX] at this
  simpa [cubicTrace] using this

/-- **Shamir sharing with leaked share bits**, for every choice of one Boolean function per
share (balanced or not): in the width range of Theorem 1 the output laws of any two messages
`a, a'` are within `TV ≤ K 2^j err` (if `3 ∤ n'`); the message `a = A((x')^7)` is uniform. -/
theorem shamir_any (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K₀ : ℝ, ∀ (K E : Type) [Field K] [Fintype K] [Algebra F K] [Field E] [Fintype E]
      [Algebra F E] (π : K →ₗ[F] E) (j b : ℕ) (A : E →ₗ[F] (Fin j → F)) (α : Fin b → K)
      (T : Fin b → K → F),
      Function.Surjective π → Fintype.card K ≤ 2 * Fintype.card E → Function.Surjective A →
      ¬ 3 ∣ Module.finrank F E → Function.Injective α → (∀ k, α k ≠ 0) →
      (b : ℝ) ≤ 2 * width τ (Fintype.card K) + c * Real.sqrt (width τ (Fintype.card K)) →
      (∀ a, prob (fun x (_ : Fin (width τ (Fintype.card K)) → K) => A (π x ^ 7) = a) =
        1 / 2 ^ j) ∧
      ∀ a a', tv ((shamir (width τ (Fintype.card K)) α T).condLaw (fun x => A (π x ^ 7)) a)
          ((shamir (width τ (Fintype.card K)) α T).condLaw (fun x => A (π x ^ 7)) a') ≤
        K₀ * 2 ^ j * err τ d (Fintype.card K) := by
  obtain ⟨K₁, h₁⟩ := fiber_any htop hbot hfacts hτ
  refine ⟨2 * K₁, ?_⟩
  intro K E _ _ _ _ _ _ π j b A α T hπ hcard hA h3 hα hα0 hb
  set t := width τ (Fintype.card K)
  obtain ⟨hu, htv⟩ := h₁ (Fin b) K (Fin t → K) E (shamir t α T) π j A hπ hcard hA h3
    (shamir_rank t α hα hα0 T) (by rwa [Fintype.card_fin])
  refine ⟨hu, fun a a' => ?_⟩
  refine (tv_triangle _ ((shamir t α T).law) _).trans ?_
  rw [tv_comm ((shamir t α T).law)]
  have ha : ∀ a, tv ((shamir t α T).condLaw (fun x => A (π x ^ 7)) a) (shamir t α T).law ≤
      K₁ * 2 ^ j * err τ d (Fintype.card K) := fun a => by
    convert htv a using 2
  have := add_le_add (ha a) (ha a')
  linarith

end Trace

end Leak.Bias
