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

end Trace

end Leak.Bias
