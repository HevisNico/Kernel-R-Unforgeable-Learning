import LeakVotersCode
import LeakRecovery
import LeakReduceCompile

/-! # Independence across groups (voters.tex, §8)

Group `i` reads the column `Z_i ∈ F₂^b` (positions `Pos`). The rows of `H` (height `a`) and
`G` (height `m`) are given by binary linear maps `hrow`, `grow` into words on `Pos`, and
`A = (H; G)` is `Z ↦ (HZ, GZ)` (`Amap`). We realize

  `Z_i = Bx + d_i + J(E_i(v) + z) + W s_i`,

where `J` is a right inverse of `A` on the second factor, `W s_i` is a vector `s_i` of `ker A`,
`B` reads coordinate `coordOf j` of the index at position `j`, `d_i` carries the fixed bits of
group `i`, and `v, z` are shared. Read `(i, j)` is the affine table `y ↦ y_{coordOf j} + d_i(j)`
at the shift whose coordinate `coordOf j` is the signal bit `(J(E_i(v) + z) + s_i)_j` and whose
other `n - 1` coordinates are fresh private bits (fillers).

Main results
* `dot_rows`, `rows_of_annihilates`: a functional vanishing on `ker A` is `vH + wG`.
* `Amap_surjective`, `exists_J`: (short) gives full row rank, hence a right inverse.
* `stack_rank` (**Why the stack has full rank**): if `wt(vH) > t` for `v ≠ 0` (long) and
  `2 wt(vH + wG) > t` for `(v, w) ≠ 0` (short), every stack of at most `t` distinct positions,
  even across groups, is onto `(F₂^n)^t`, for independent private blocks per group.
* `read_eq`, `A_read`: `A Z_i = A(Bx + d_i) + (0, E_i(v) + z)`.
* `paper_rows`, `paper_H_read`, `paper_G_read`, `decode_x`, `decode_c`: for
  `H = [I_a | P | P]`, `G = [0 | Q | Q]` and `a = n + h`,
  `H Z_i = (x, c_i + x_o 1_h)` and `G Z_i = E_i(v) + z`; a common voter recovers `x` and `c_i`
  ("undoes the `x_1` offset").
* `paper_rank`: the rank promise for the paper's tables from the two-distance code.
* `poly_rank` (**Seed cost**): private blocks obtained by truncating the values at distinct group
  labels of one polynomial with `t` uniform coefficients over a binary field keep the rank
  promise (Vandermonde).
-/

namespace Leak.Voters
open Finset Exposure Leak.Vector
open scoped BigOperators

noncomputable section

section Rows
variable {Pos : Type} [Fintype Pos]

/-- The binary inner product `Z ↦ ⟨c, Z⟩`. -/
def dotForm (c : Pos → F) : (Pos → F) →ₗ[F] F where
  toFun Z := ∑ j, c j * Z j
  map_add' Z Z' := by simp [mul_add, sum_add_distrib]
  map_smul' r Z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem dotForm_apply (c Z : Pos → F) : dotForm c Z = ∑ j, c j * Z j := rfl

theorem dotForm_single [DecidableEq Pos] (c : Pos → F) (j : Pos) : dotForm c (Pi.single j 1) = c j := by
  rw [dotForm_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ j) h

theorem dotForm_add_left (c c' Z : Pos → F) : dotForm (c + c') Z = dotForm c Z + dotForm c' Z := by
  simp [dotForm_apply, add_mul, sum_add_distrib]

theorem dotForm_zero_left (Z : Pos → F) : dotForm 0 Z = 0 := by simp [dotForm_apply]

theorem eq_of_dotForm [DecidableEq Pos] {c c' : Pos → F} (h : ∀ Z, dotForm c Z = dotForm c' Z) : c = c' := by
  funext j; rw [← dotForm_single c j, ← dotForm_single c' j, h]

/-- A functional on a product is a sum over the two factors. -/
theorem dual_prod_apply {a m : ℕ} (μ : Module.Dual F ((Fin a → F) × (Fin m → F)))
    (p : (Fin a → F) × (Fin m → F)) :
    μ p = ∑ i, p.1 i * μ (Pi.single i 1, 0) + ∑ k, p.2 k * μ (0, Pi.single k 1) := by
  have hp : p = LinearMap.inl F _ _ p.1 + LinearMap.inr F _ _ p.2 := by simp
  conv_lhs => rw [hp]
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, dual_apply, dual_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  congr!

variable {a m : ℕ} (hrow : (Fin a → F) →ₗ[F] (Pos → F)) (grow : (Fin m → F) →ₗ[F] (Pos → F))

/-- The stack `A`: `Z ↦ (HZ, GZ)` with `(HZ)_i = ⟨row_i(H), Z⟩`, `(GZ)_k = ⟨row_k(G), Z⟩`. -/
def Amap : (Pos → F) →ₗ[F] (Fin a → F) × (Fin m → F) :=
  LinearMap.prod (LinearMap.pi fun i => dotForm (hrow (Pi.single i 1)))
    (LinearMap.pi fun k => dotForm (grow (Pi.single k 1)))

theorem Amap_fst (Z : Pos → F) (i : Fin a) :
    (Amap hrow grow Z).1 i = dotForm (hrow (Pi.single i 1)) Z := rfl

theorem Amap_snd (Z : Pos → F) (k : Fin m) :
    (Amap hrow grow Z).2 k = dotForm (grow (Pi.single k 1)) Z := rfl

/-- `⟨vH + wG, Z⟩ = ⟨v, HZ⟩ + ⟨w, GZ⟩`. -/
theorem dot_rows (v : Fin a → F) (w : Fin m → F) (Z : Pos → F) :
    dotForm (hrow v + grow w) Z =
      ∑ i, v i * (Amap hrow grow Z).1 i + ∑ k, w k * (Amap hrow grow Z).2 k := by
  simp only [Amap_fst, Amap_snd, dotForm_apply, Pi.add_apply, add_mul, sum_add_distrib]
  congr 1
  · simp_rw [enc_apply hrow v, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · simp_rw [enc_apply grow w, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The annihilator of `ker A` is the row space.** A word `l` orthogonal to `ker A` is
`vH + wG`. -/
theorem rows_of_annihilates [DecidableEq Pos] (l : Pos → F)
    (hl : ∀ σ ∈ LinearMap.ker (Amap hrow grow), dotForm l σ = 0) :
    ∃ v w, l = hrow v + grow w := by
  have hmem : dotForm l ∈ (LinearMap.ker (Amap hrow grow)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr hl
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨μ, hμ⟩ := hmem
  refine ⟨fun i => μ (Pi.single i 1, 0), fun k => μ (0, Pi.single k 1), ?_⟩
  refine eq_of_dotForm fun Z => ?_
  rw [← hμ, LinearMap.dualMap_apply, dual_prod_apply, dot_rows]
  congr 1 <;> exact sum_congr rfl fun i _ => mul_comm _ _

variable {hrow grow}

/-- (short) forces `(v, w) = 0` when `vH + wG = 0`. -/
theorem eq_zero_of_rows {t : ℕ}
    (hshort : ∀ v w, (v, w) ≠ 0 → t < 2 * weight (hrow v + grow w))
    {v : Fin a → F} {w : Fin m → F} (h : hrow v + grow w = 0) : v = 0 ∧ w = 0 := by
  by_contra hc
  have hne : (v, w) ≠ 0 := fun h' => hc ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have := hshort v w hne
  rw [h] at this
  simp [Leak.Vector.weight] at this

/-- **Full row rank** of `A` from (short). -/
theorem Amap_surjective [DecidableEq Pos] {t : ℕ}
    (hshort : ∀ v w, (v, w) ≠ 0 → t < 2 * weight (hrow v + grow w)) :
    Function.Surjective (Amap hrow grow) := by
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro μ hμ
  set v : Fin a → F := fun i => μ (Pi.single i 1, 0)
  set w : Fin m → F := fun k => μ (0, Pi.single k 1)
  have hrows : hrow v + grow w = 0 := by
    refine eq_of_dotForm fun Z => ?_
    rw [dotForm_zero_left, dot_rows]
    have := LinearMap.congr_fun hμ Z
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply, dual_prod_apply] at this
    rw [← this]
    congr 1 <;> exact sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨hv, hw⟩ := eq_zero_of_rows hshort hrows
  refine LinearMap.ext fun p => ?_
  rw [dual_prod_apply, LinearMap.zero_apply]
  have h1 : ∀ i, μ (Pi.single i 1, 0) = 0 := fun i => congr_fun hv i
  have h2 : ∀ k, μ (0, Pi.single k 1) = 0 := fun k => congr_fun hw k
  simp [h1, h2]

/-- A right inverse `J` of `A` on the second factor: `A(Jz) = (0, z)`. -/
theorem exists_J [DecidableEq Pos] {t : ℕ} (hshort : ∀ v w, (v, w) ≠ 0 → t < 2 * weight (hrow v + grow w)) :
    ∃ J : (Fin m → F) →ₗ[F] (Pos → F), ∀ z, Amap hrow grow (J z) = (0, z) := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (Amap hrow grow)
    (LinearMap.range_eq_top.mpr (Amap_surjective hshort))
  refine ⟨R ∘ₗ LinearMap.inr F _ _, fun z => ?_⟩
  have := LinearMap.congr_fun hR (0, z)
  simpa using this

end Rows

/-! ### The global system of reads -/

section Stack
variable {Pos : Type} [Fintype Pos] {a m n : ℕ}
  (hrow : (Fin a → F) →ₗ[F] (Pos → F)) (grow : (Fin m → F) →ₗ[F] (Pos → F))
  {Grp V : Type} [AddCommGroup V] [Module F V]

/-- The private block of a group: a vector `s_i ∈ ker A` and one filler word per position. -/
abbrev Blk (n : ℕ) := ↥(LinearMap.ker (Amap hrow grow)) × (Pos → Fin n → F)

/-- Seeds `((v, z), (s_i, fillers_i)_i)`: shared `v, z` and independent private blocks. -/
abbrev Seed (Grp V : Type) [AddCommGroup V] [Module F V] (n : ℕ) :=
  (V × (Fin m → F)) × (Grp → Blk hrow grow n)

variable (E : Grp → V →ₗ[F] (Fin m → F)) (J : (Fin m → F) →ₗ[F] (Pos → F))
  (coordOf : Pos → Fin n)

/-- The signal `J(E_i(v) + z) + W s_i` of group `i`. -/
def signal (i : Grp) (u : Seed hrow grow Grp V n) : Pos → F :=
  J (E i u.1.1 + u.1.2) + ((u.2 i).1 : Pos → F)

/-- The shift of read `(i, j)`: the signal bit at coordinate `coordOf j`, fillers elsewhere. -/
def shiftMap (i : Grp) (j : Pos) : Seed hrow grow Grp V n →ₗ[F] (Fin n → F) where
  toFun u k := if k = coordOf j then signal hrow grow E J i u j else (u.2 i).2 j k
  map_add' u u' := by
    funext k
    simp only [signal, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Submodule.coe_add]
    split_ifs <;> ring
  map_smul' r u := by
    funext k
    simp only [signal, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
      Submodule.coe_smul, RingHom.id_apply, smul_eq_mul, ← smul_add]
    split_ifs <;> simp [mul_add]

theorem shiftMap_apply (i : Grp) (j : Pos) (u : Seed hrow grow Grp V n) (k : Fin n) :
    shiftMap hrow grow E J coordOf i j u k =
      if k = coordOf j then signal hrow grow E J i u j else (u.2 i).2 j k := rfl

/-- All shifts, indexed by (group, position). -/
def shifts : Grp × Pos → Seed hrow grow Grp V n →ₗ[F] (Fin n → F) :=
  fun p => shiftMap hrow grow E J coordOf p.1 p.2

variable {hrow grow}

/-- **Why the stack has full rank.** Under (long) and (short), with `A(Jz) = (0, z)`, every
stack of at most `t` distinct positions `(i, j)`, even across groups, is onto: the rank is
`tn`. -/
theorem stack_rank [Fintype Grp] {t : ℕ} (hlong : ∀ v, v ≠ 0 → t < weight (hrow v))
    (hshort : ∀ v w, (v, w) ≠ 0 → t < 2 * weight (hrow v + grow w))
    (hJ : ∀ z, Amap hrow grow (J z) = (0, z)) :
    RankPromise (shifts hrow grow E J coordOf) t := by
  classical
  intro s hs y
  have honto : Function.Surjective (fun u : Seed hrow grow Grp V n =>
      fun q : s × Fin n => (LinearMap.proj q.2 ∘ₗ shifts hrow grow E J coordOf q.1.1) u) := by
    apply forms_onto
    intro c hc
    -- the coefficients extended by zero outside `s`
    let c' : Grp → Pos → Fin n → F := fun i j k => if h : (i, j) ∈ s then c (⟨(i, j), h⟩, k) else 0
    have key : ∀ u : Seed hrow grow Grp V n,
        ∑ i, ∑ j, ∑ k, c' i j k * shiftMap hrow grow E J coordOf i j u k = 0 := by
      intro u
      have h1 : ∑ i, ∑ j, ∑ k, c' i j k * shiftMap hrow grow E J coordOf i j u k =
          ∑ p : Grp × Pos, ∑ k, c' p.1 p.2 k * shiftMap hrow grow E J coordOf p.1 p.2 u k :=
        (Fintype.sum_prod_type (fun p : Grp × Pos =>
          ∑ k, c' p.1 p.2 k * shiftMap hrow grow E J coordOf p.1 p.2 u k)).symm
      have h2 : ∑ p : Grp × Pos, ∑ k, c' p.1 p.2 k * shiftMap hrow grow E J coordOf p.1 p.2 u k =
          ∑ p ∈ s, ∑ k, c' p.1 p.2 k * shiftMap hrow grow E J coordOf p.1 p.2 u k :=
        (Finset.sum_subset (subset_univ s) (fun p _ hp => sum_eq_zero fun k _ => by
          simp [c', hp])).symm
      have h3 : ∑ p ∈ s, ∑ k, c' p.1 p.2 k * shiftMap hrow grow E J coordOf p.1 p.2 u k =
          ∑ p : s, ∑ k, c (p, k) * shiftMap hrow grow E J coordOf p.1.1 p.1.2 u k := by
        rw [← Finset.sum_coe_sort s]
        refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
        simp [c', p.2]
      rw [h1, h2, h3, ← hc u, Fintype.sum_prod_type]
      rfl
    -- (1) fillers: coefficients off the signal coordinate vanish
    have hfill : ∀ i j k, k ≠ coordOf j → c' i j k = 0 := by
      intro i₀ j₀ k₀ hk₀
      have h := key ((0, 0), Pi.single i₀ (0, Pi.single j₀ (Pi.single k₀ 1)))
      have hsig : ∀ i, signal hrow grow E J i
          (((0, 0), Pi.single i₀ (0, Pi.single j₀ (Pi.single k₀ 1))) :
            Seed hrow grow Grp V n) = 0 := by
        intro i
        funext j
        by_cases hi : i = i₀
        · subst hi; simp [signal]
        · simp [signal, hi]
      simp only [shiftMap_apply, hsig, Pi.zero_apply] at h
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀, Finset.sum_eq_single k₀] at h
      · simpa [hk₀] using h
      · intro k _ hk; simp [hk]
      · intro h'; exact absurd (mem_univ _) h'
      · intro j _ hj; refine sum_eq_zero fun k _ => ?_; simp [hj]
      · intro h'; exact absurd (mem_univ _) h'
      · intro i _ hi; refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
        simp [hi]
      · intro h'; exact absurd (mem_univ _) h'
    -- the coefficient words `l_i(j) = c'(i, j, coordOf j)`
    let l : Grp → Pos → F := fun i j => c' i j (coordOf j)
    have hkey' : ∀ u : Seed hrow grow Grp V n,
        ∑ i, dotForm (l i) (signal hrow grow E J i u) = 0 := by
      intro u
      rw [← key u]
      refine sum_congr rfl fun i _ => ?_
      rw [dotForm_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (coordOf j)]
      · simp [shiftMap_apply, l]
      · intro k _ hk; rw [hfill i j k hk, zero_mul]
      · intro h'; exact absurd (mem_univ _) h'
    -- (2) private masks: `l_i` annihilates `ker A`, so `l_i = v_i H + w_i G`
    have hann : ∀ i, ∀ σ ∈ LinearMap.ker (Amap hrow grow), dotForm (l i) σ = 0 := by
      intro i₀ σ hσ
      have h := hkey' ((0, 0), Pi.single i₀ (⟨σ, hσ⟩, 0))
      rw [Finset.sum_eq_single i₀] at h
      · simpa [signal] using h
      · intro i _ hi
        have : signal hrow grow E J i (((0, 0), Pi.single i₀ (⟨σ, hσ⟩, 0)) :
            Seed hrow grow Grp V n) = 0 := by simp [signal, hi]
        rw [this, map_zero]
      · intro h'; exact absurd (mem_univ _) h'
    choose vv ww hvw using fun i => rows_of_annihilates hrow grow (l i) (hann i)
    -- support and weights
    have hsupp : ∀ i, weight (l i) ≤ (s.filter fun p => p.1 = i).card := by
      intro i
      have : (univ.filter fun j => l i j ≠ 0).card ≤ ((s.filter fun p => p.1 = i).image Prod.snd).card := by
        refine card_le_card fun j hj => ?_
        simp only [mem_filter, mem_univ, true_and] at hj
        refine mem_image.mpr ⟨(i, j), ?_, rfl⟩
        by_contra hn
        apply hj
        have hm : (i, j) ∉ s := fun hm => hn (by simp [hm])
        simp [l, c', hm]
      exact this.trans card_image_le
    have hbig : ∀ i, l i ≠ 0 → t < 2 * (s.filter fun p => p.1 = i).card := by
      intro i hi
      have hne : (vv i, ww i) ≠ 0 := by
        intro h0
        apply hi
        rw [hvw i, show vv i = 0 from congrArg Prod.fst h0, show ww i = 0 from congrArg Prod.snd h0,
          map_zero, map_zero, add_zero]
      have := hshort (vv i) (ww i) hne
      rw [← hvw i] at this
      have := hsupp i
      omega
    -- (3) at most one group is nonempty
    have hone : ∀ i i', l i ≠ 0 → l i' ≠ 0 → i = i' := by
      intro i i' hi hi'
      by_contra hne
      have h1 := hbig i hi
      have h2 := hbig i' hi'
      have hdisj : Disjoint (s.filter fun p => p.1 = i) (s.filter fun p => p.1 = i') := by
        rw [Finset.disjoint_filter]; intro p _ h h'; exact hne (h.symm.trans h')
      have h3 := Finset.card_union_of_disjoint hdisj
      have h4 : ((s.filter fun p => p.1 = i) ∪ (s.filter fun p => p.1 = i')).card ≤ s.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ s)
          (Finset.filter_subset _ s))
      omega
    have hw0 : ∀ i, l i = 0 → ww i = 0 := by
      intro i hi
      have : hrow (vv i) + grow (ww i) = 0 := by rw [← hvw i, hi]
      exact (eq_zero_of_rows hshort this).2
    -- (4) the common offset `z`: its coefficient is `w_i`
    have hz : ∀ z : Fin m → F, ∑ i, ∑ k, ww i k * z k = 0 := by
      intro z
      have h := hkey' ((0, z), 0)
      rw [← h]
      refine sum_congr rfl fun i _ => ?_
      have : signal hrow grow E J i (((0, z), 0) : Seed hrow grow Grp V n) = J z := by
        simp [signal]
      rw [this, hvw i, dot_rows, hJ]
      simp
    have hall : ∀ i, l i = 0 := by
      intro i₀
      by_contra hi₀
      have hwi : ww i₀ = 0 := by
        funext k
        have h := hz (Pi.single k 1)
        rw [Finset.sum_eq_single i₀] at h
        · simpa [Pi.single_apply] using h
        · intro i _ hi
          have : l i = 0 := by
            by_contra hli; exact hi (hone i i₀ hli hi₀)
          rw [hw0 i this]; simp
        · intro h'; exact absurd (mem_univ _) h'
      have hv : vv i₀ ≠ 0 := by
        intro h0; apply hi₀; rw [hvw i₀, h0, hwi, map_zero, map_zero, add_zero]
      have h1 := hlong (vv i₀) hv
      have h2 := hsupp i₀
      rw [hvw i₀, hwi, map_zero, add_zero] at h2
      have h3 : (s.filter fun p => p.1 = i₀).card ≤ s.card := Finset.card_filter_le _ _
      omega
    -- (5) all coefficients vanish
    funext q
    obtain ⟨⟨⟨i, j⟩, hp⟩, k⟩ := q
    have hc' : c' i j k = c (⟨(i, j), hp⟩, k) := by simp [c', hp]
    rw [Pi.zero_apply, ← hc']
    by_cases hk : k = coordOf j
    · subst hk; exact congr_fun (hall i) j
    · exact hfill i j k hk
  obtain ⟨u, hu⟩ := honto (fun q => y q.1 q.2)
  refine ⟨u, funext fun p => funext fun k => ?_⟩
  exact congr_fun hu (p, k)

variable (hrow grow)

/-- A shift reads only the shared part of the seed and the private block of its group. -/
theorem shiftMap_congr (i : Grp) (j : Pos) (u u' : Seed hrow grow Grp V n) (h1 : u.1 = u'.1)
    (h2 : u.2 i = u'.2 i) :
    shiftMap hrow grow E J coordOf i j u = shiftMap hrow grow E J coordOf i j u' := by
  funext k
  simp only [shiftMap_apply, signal, h1, h2]

/-- The tables `y ↦ y_{coordOf j} + d_i(j)` with the shifts above. -/
def readSystem (d : Grp → Pos → F) : System (Grp × Pos) (Fin n → F) (Seed hrow grow Grp V n) where
  table p y := y (coordOf p.2) + d p.1 p.2
  shift := shifts hrow grow E J coordOf

/-- The read bit `(i, j)` is `x_{coordOf j} + d_i(j) + (J(E_i(v) + z) + s_i)_j`. -/
theorem read_eq (d : Grp → Pos → F) (x : Fin n → F) (u : Seed hrow grow Grp V n) (i : Grp)
    (j : Pos) : (readSystem hrow grow E J coordOf d).read x u (i, j) =
      x (coordOf j) + d i j + signal hrow grow E J i u j := by
  simp only [System.read, readSystem, shifts, Pi.add_apply, shiftMap_apply, ↓reduceIte]
  ring

/-- The column `Z_i` of the read bits of group `i`. -/
def column (d : Grp → Pos → F) (i : Grp) (x : Fin n → F) (u : Seed hrow grow Grp V n) :
    Pos → F :=
  fun j => (readSystem hrow grow E J coordOf d).read x u (i, j)

variable {hrow grow E J}

/-- **The desired outputs.** `A Z_i = A(Bx + d_i) + (0, E_i(v) + z)`: the private mask lies in
`ker A`. -/
theorem A_read (hJ : ∀ z, Amap hrow grow (J z) = (0, z)) (d : Grp → Pos → F) (i : Grp)
    (x : Fin n → F) (u : Seed hrow grow Grp V n) :
    Amap hrow grow (column hrow grow E J coordOf d i x u) =
      Amap hrow grow (fun j => x (coordOf j) + d i j) + (0, E i u.1.1 + u.1.2) := by
  have hcol : column hrow grow E J coordOf d i x u =
      (fun j => x (coordOf j) + d i j) + J (E i u.1.1 + u.1.2) + ((u.2 i).1 : Pos → F) := by
    funext j
    simp only [column, read_eq, signal, Pi.add_apply]
    ring
  have hker : Amap hrow grow ((u.2 i).1 : Pos → F) = 0 := (u.2 i).1.2
  rw [hcol, map_add, map_add, hJ, hker, add_zero]

end Stack

/-! ### The paper's tables: `H = [I_a | P | P]`, `G = [0 | Q | Q]`, `a = n + h` -/

section Paper
variable {n h m : ℕ} {I : Type} [Fintype I]
  (P : (Fin (n + h) → F) →ₗ[F] (I → F)) (Q : (Fin m → F) →ₗ[F] (I → F))

/-- Positions: `a = n + h` direct bits, then two copies of the code positions (`b = a + 2s₀`). -/
abbrev PPos (n h : ℕ) (I : Type) := Fin (n + h) ⊕ (I ⊕ I)

/-- The rows of `H = [I_a | P | P]`. -/
def hRow : (Fin (n + h) → F) →ₗ[F] (PPos n h I → F) where
  toFun v := Sum.elim v (Sum.elim (P v) (P v))
  map_add' v v' := by
    funext j; rcases j with j | j | j <;> simp
  map_smul' c v := by
    funext j; rcases j with j | j | j <;> simp

/-- The rows of `G = [0 | Q | Q]`. -/
def gRow : (Fin m → F) →ₗ[F] (PPos n h I → F) where
  toFun w := Sum.elim 0 (Sum.elim (Q w) (Q w))
  map_add' w w' := by
    funext j; rcases j with j | j | j <;> simp
  map_smul' c w := by
    funext j; rcases j with j | j | j <;> simp

theorem weight_sumElim {α β : Type} [Fintype α] [Fintype β] (f : α → F) (g : β → F) :
    weight (Sum.elim f g) = weight f + weight g := by
  classical
  unfold Leak.Vector.weight
  rw [← Finset.card_disjSum]
  congr 1
  ext p
  rcases p with p | p <;> simp

/-- (long) for `H = [I_a | P | P]`. -/
theorem paper_long {t : ℕ} (hP : ∀ v, v ≠ 0 → t < 2 * weight (P v)) :
    ∀ v, v ≠ 0 → t < weight (hRow P v) := by
  intro v hv
  have := hP v hv
  simp only [hRow, LinearMap.coe_mk, AddHom.coe_mk, weight_sumElim]
  omega

/-- (short) for `H = [I_a | P | P]`, `G = [0 | Q | Q]`. -/
theorem paper_short {t : ℕ} (hPQ : ∀ v w, (v, w) ≠ 0 → t < 4 * weight (P v + Q w)) :
    ∀ v w, (v, w) ≠ 0 → t < 2 * weight (hRow P v + gRow Q w) := by
  intro v w hvw
  have := hPQ v w hvw
  have he : hRow P v + gRow Q w = Sum.elim v (Sum.elim (P v + Q w) (P v + Q w)) := by
    funext j; rcases j with j | j | j <;> simp [hRow, gRow]
  rw [he, weight_sumElim, weight_sumElim]
  omega

/-- The index coordinate read at each position: bit `i` at a direct position `i < n`, the bit
`o` everywhere else (the paper's first coordinate form). -/
def pCoord (o : Fin n) : PPos n h I → Fin n
  | Sum.inl i => if hi : (i : ℕ) < n then ⟨i, hi⟩ else o
  | Sum.inr _ => o

/-- The offsets `d_i`: the description bits `c_i` at the direct positions `n, …, n + h - 1`. -/
def pOff (c : Fin h → F) : PPos n h I → F
  | Sum.inl i => if hi : (i : ℕ) < n then 0 else c ⟨i - n, by omega⟩
  | Sum.inr _ => 0

/-- `H(Bx + d_i)`: the repeated blocks cancel. -/
theorem paper_H (o : Fin n) (c : Fin h → F) (x : Fin n → F) (i : Fin (n + h)) :
    (Amap (hRow P) (gRow Q) (fun j => x (pCoord o j) + pOff c j)).1 i =
      if hi : (i : ℕ) < n then x ⟨i, hi⟩ else x o + c ⟨i - n, by omega⟩ := by
  rw [Amap_fst, dotForm_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hRow, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, pCoord, pOff,
    add_zero]
  rw [← sum_add_distrib]
  have h0 : ∑ k : I, (P (Pi.single i 1) k * x o + P (Pi.single i 1) k * x o) = 0 :=
    sum_eq_zero fun k _ => by rw [← two_mul]; exact mul_eq_zero_of_left (by decide) _
  rw [h0, add_zero, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul]
    split_ifs <;> ring
  · intro b _ hb; simp [hb]
  · intro h'; exact absurd (mem_univ _) h'

/-- `G(Bx + d_i) = 0`. -/
theorem paper_G (o : Fin n) (c : Fin h → F) (x : Fin n → F) :
    (Amap (hRow P) (gRow Q) (fun j => x (pCoord o j) + pOff c j)).2 = 0 := by
  funext k
  rw [Amap_snd, dotForm_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gRow, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, pCoord, pOff,
    add_zero, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  rw [← sum_add_distrib]
  exact sum_eq_zero fun k _ => by rw [← two_mul]; exact mul_eq_zero_of_left (by decide) _

/-- The index read off `HZ`. -/
def decodeX (y : Fin (n + h) → F) : Fin n → F := fun l => y (Fin.castAdd h l)

/-- The description read off `HZ`, undoing the offset `x_o`. -/
def decodeC (o : Fin n) (y : Fin (n + h) → F) : Fin h → F :=
  fun l => y (Fin.natAdd n l) + y (Fin.castAdd h o)

variable {P Q}
variable {Grp V : Type} [AddCommGroup V] [Module F V]
  {E : Grp → V →ₗ[F] (Fin m → F)} {J : (Fin m → F) →ₗ[F] (PPos n h I → F)}

/-- **`H Z_i = (x, c_i + x_o 1_h)`**, read through `decodeX`. -/
theorem decode_x (hJ : ∀ z, Amap (hRow P) (gRow Q) (J z) = (0, z)) (o : Fin n)
    (c : Grp → Fin h → F) (i : Grp) (x : Fin n → F)
    (u : Seed (hRow P) (gRow Q) Grp V n) :
    decodeX (Amap (hRow P) (gRow Q)
      (column (hRow P) (gRow Q) E J (pCoord o) (fun i => pOff (c i)) i x u)).1 = x := by
  have hA := A_read (E := E) (coordOf := pCoord o) hJ (fun i => pOff (c i)) i x u
  rw [hA]
  funext l
  simp only [decodeX, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [paper_H]
  simp

/-- **`H Z_i = (x, c_i + x_o 1_h)`**: the common voter recovers the description `c_i`. -/
theorem decode_c (hJ : ∀ z, Amap (hRow P) (gRow Q) (J z) = (0, z)) (o : Fin n)
    (c : Grp → Fin h → F) (i : Grp) (x : Fin n → F)
    (u : Seed (hRow P) (gRow Q) Grp V n) :
    decodeC o (Amap (hRow P) (gRow Q)
      (column (hRow P) (gRow Q) E J (pCoord o) (fun i => pOff (c i)) i x u)).1 = c i := by
  have hA := A_read (E := E) (coordOf := pCoord o) hJ (fun i => pOff (c i)) i x u
  rw [hA]
  funext l
  simp only [decodeC, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [paper_H, paper_H]
  have h1 : ¬ ((Fin.natAdd n l : Fin (n + h)) : ℕ) < n := by simp
  have h2 : ((Fin.castAdd h o : Fin (n + h)) : ℕ) < n := by simp
  simp only [h1, h2, ↓reduceDIte]
  have h3 : (⟨(Fin.natAdd n l : ℕ) - n, by omega⟩ : Fin h) = l := Fin.ext (by simp)
  have h4 : (⟨(Fin.castAdd h o : ℕ), h2⟩ : Fin n) = o := Fin.ext (by simp)
  rw [h3, h4]
  ring_nf
  rw [show x o * 2 = 0 from mul_eq_zero_of_right _ (by decide), zero_add]

/-- **`G Z_i = E_i(v) + z`**. -/
theorem decode_w (hJ : ∀ z, Amap (hRow P) (gRow Q) (J z) = (0, z)) (o : Fin n)
    (c : Grp → Fin h → F) (i : Grp) (x : Fin n → F)
    (u : Seed (hRow P) (gRow Q) Grp V n) :
    (Amap (hRow P) (gRow Q)
      (column (hRow P) (gRow Q) E J (pCoord o) (fun i => pOff (c i)) i x u)).2 =
        E i u.1.1 + u.1.2 := by
  have hA := A_read (E := E) (coordOf := pCoord o) hJ (fun i => pOff (c i)) i x u
  rw [hA, Prod.snd_add, paper_G, zero_add]

/-- **The rank promise for the paper's tables** from the two-distance code. -/
theorem paper_rank [Fintype Grp] {t : ℕ} (hP : ∀ v, v ≠ 0 → t < 2 * weight (P v))
    (hPQ : ∀ v w, (v, w) ≠ 0 → t < 4 * weight (P v + Q w))
    (hJ : ∀ z, Amap (hRow P) (gRow Q) (J z) = (0, z)) (o : Fin n) :
    RankPromise (shifts (hRow P) (gRow Q) E J (pCoord (h := h) (I := I) o)) t :=
  stack_rank E J _ (paper_long P hP) (paper_short P Q hPQ) hJ

end Paper

/-! ### Seed cost: private blocks from one polynomial -/

section Poly
variable {Pos : Type} [Fintype Pos] {a m n : ℕ}
  {hrow : (Fin a → F) →ₗ[F] (Pos → F)} {grow : (Fin m → F) →ₗ[F] (Pos → F)}
  {Grp V : Type} [AddCommGroup V] [Module F V]
  {E : Grp → V →ₗ[F] (Fin m → F)} {J : (Fin m → F) →ₗ[F] (Pos → F)} {coordOf : Pos → Fin n}
  {W : Type} [Field W] [Algebra F W] {t : ℕ}

/-- The private blocks `(trunc(p(λ_i)))_i` of the polynomial `p` with `t` coefficients. -/
def polyBlocks (trunc : W →ₗ[F] Blk hrow grow n) (labels : Grp → W) :
    (Fin t → W) →ₗ[F] (Grp → Blk hrow grow n) where
  toFun coef i := trunc (∑ l : Fin t, coef l * labels i ^ (l : ℕ))
  map_add' c c' := by funext i; simp [add_mul, sum_add_distrib]
  map_smul' r c := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul, smul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by rw [smul_mul_assoc]

/-- Seeds `((v, z), p)` with the polynomial `p` in place of the private blocks. -/
def polyLift (trunc : W →ₗ[F] Blk hrow grow n) (labels : Grp → W) :
    ((V × (Fin m → F)) × (Fin t → W)) →ₗ[F] Seed hrow grow Grp V n :=
  LinearMap.prodMap LinearMap.id (polyBlocks trunc labels)

/-- **Seed cost** (§8). If the private blocks are the truncated values at distinct group labels
of one polynomial with `t` independent uniform coefficients over a binary field, any stack of at
most `t` positions is still onto: the rank promise survives the derandomization of the blocks. -/
theorem poly_rank [DecidableEq Grp] (trunc : W →ₗ[F] Blk hrow grow n)
    (htrunc : Function.Surjective trunc) (labels : Grp → W) (hlab : Function.Injective labels)
    (hrank : RankPromise (shifts hrow grow E J coordOf) t) :
    RankPromise (fun p => shifts hrow grow E J coordOf p ∘ₗ polyLift (t := t) trunc labels) t := by
  intro s hs y
  obtain ⟨u, hu⟩ := hrank s hs y
  set G := s.image Prod.fst with hG
  have hGt : G.card ≤ t := card_image_le.trans hs
  let e := G.equivFin
  let zs : Fin G.card → W := fun k => labels (e.symm k)
  have hzs : Function.Injective zs := fun k k' h => e.symm.injective (Subtype.ext (hlab h))
  choose pre hpre using htrunc
  obtain ⟨coef, hcoef⟩ := Leak.Reduce.evalVec_surjective hGt zs hzs
    (fun k => pre (u.2 (e.symm k)))
  refine ⟨(u.1, coef), funext fun p => ?_⟩
  have hp : p.1.1 ∈ G := mem_image.mpr ⟨p.1, p.2, rfl⟩
  have hblk : polyBlocks (t := t) trunc labels coef p.1.1 = u.2 p.1.1 := by
    have := congr_fun hcoef (e ⟨p.1.1, hp⟩)
    simp only [Leak.Reduce.evalVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zs,
      Equiv.symm_apply_apply] at this
    simp only [polyBlocks, LinearMap.coe_mk, AddHom.coe_mk, this, hpre]
  rw [← hu]
  simp only [LinearMap.coe_comp, Function.comp_apply, shifts]
  exact shiftMap_congr hrow grow E J coordOf _ _ _ _ rfl hblk

end Poly

end

end Leak.Voters
