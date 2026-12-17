import Mathlib

/-!
# Lemma 5 (abstract form): a sparse binary matrix whose small row sets are independent

This file formalizes the probabilistic-method argument of Lemma 5 of the note
"Can every local observer miss the arrow of time?" (section "Many uniform projections from
few local coins"), in an abstract form that does not mention the host graph.

* Rows form a finite type `R` (the `M` centers), columns a finite type `Col` (the sources).
* `allowed i c` says that row `i` may use column `c`.
* A random matrix fills every allowed entry with an independent fair bit and every other
  entry with zero.  We model it by the uniform law on `Entry allowed → ZMod 2`, the bits of
  the allowed entries, mapped to a matrix by `fill`.  Probabilities are ratios of counts.
* An auxiliary graph `G` on the rows joins two rows whenever their allowed column sets may
  meet (`hsep`).  Row sets that are connected in `G` are counted through closed walks of a
  spanning tree: there are at most `M * Δ ^ (2 * (l - 1))` connected sets of size `l` when
  `G` has maximum degree at most `Δ` (`card_connected_le`).

The main results are `card_zeroSum_mul` (a fixed set of rows has zero sum for exactly a
`2 ^ (-#cols S)` fraction of fillings, by column independence),
`exists_rows_independent_of_sum_le` (the deletion argument under the general summability
condition) and `exists_rows_independent` (the condition `u ≥ 2 log₂ Δ + 4` of the paper).
-/

open Finset

namespace Irrev.Matrix

/-! ### Fibers of a surjective additive homomorphism -/

/-- For a surjective additive homomorphism between finite groups, every fiber has
`|G| / |H|` elements. -/
theorem card_fiber_mul_card {G H F : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    [DecidableEq H] [FunLike F G H] [AddMonoidHomClass F G H] (f : F)
    (hf : Function.Surjective f) (h : H) :
    #{g | f g = h} * Fintype.card H = Fintype.card G := by
  have hsum : Fintype.card G = ∑ b : H, #{g | f g = b} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hb : ∀ b : H, #{g | f g = b} = #{g | f g = h} := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf h)
  rw [hsum, Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-! ### Sparse fillings -/

section Fill

variable {R Col : Type*} (allowed : R → Col → Prop) [∀ i c, Decidable (allowed i c)]

/-- The allowed entries of a sparsity pattern. -/
abbrev Entry := {p : R × Col // allowed p.1 p.2}

/-- A matrix (a function `R → Col → ZMod 2`) is supported on the pattern if it vanishes off
the allowed entries. -/
def Supported (A : R → Col → ZMod 2) : Prop :=
  ∀ i c, ¬ allowed i c → A i c = 0

/-- Fill the allowed entries with the given bits and every other entry with zero.
The uniform law on `Entry allowed → ZMod 2` is the paper's random matrix. -/
def fill (X : Entry allowed → ZMod 2) : R → Col → ZMod 2 :=
  fun i c => if h : allowed i c then X ⟨(i, c), h⟩ else 0

theorem fill_supported (X : Entry allowed → ZMod 2) : Supported allowed (fill allowed X) := by
  intro i c h
  simp [fill, h]

/-- Every supported matrix is a filling, so the uniform law on fillings is the uniform law on
supported matrices. -/
theorem exists_fill_eq {A : R → Col → ZMod 2} (hA : Supported allowed A) :
    ∃ X, fill allowed X = A := by
  refine ⟨fun p => A p.1.1 p.1.2, ?_⟩
  funext i c
  by_cases h : allowed i c
  · simp [fill, h]
  · simp [fill, h, hA i c h]

theorem fill_injective : Function.Injective (fill allowed) := by
  intro X Y h
  funext p
  have := congrFun (congrFun h p.1.1) p.1.2
  simpa [fill, p.2] using this

theorem fill_add (X Y : Entry allowed → ZMod 2) :
    fill allowed (X + Y) = fill allowed X + fill allowed Y := by
  funext i c
  by_cases h : allowed i c <;> simp [fill, h]

variable [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col]

/-- Columns allowed for at least one row of `S` (the set `B ∩ B_r(S)` of the paper). -/
def cols (S : Finset R) : Finset Col := {c | ∃ i ∈ S, allowed i c}

/-- Column sums over the rows of `S`, restricted to the columns allowed for `S`. -/
def colSum (S : Finset R) : (Entry allowed → ZMod 2) →+ (cols allowed S → ZMod 2) :=
  AddMonoidHom.mk' (fun X c => ∑ i ∈ S, fill allowed X i c) (by
    intro X Y
    funext c
    simp [fill_add, Finset.sum_add_distrib])

omit [Fintype R] in
theorem colSum_surjective (S : Finset R) : Function.Surjective (colSum allowed S) := by
  intro t
  have hp : ∀ c : cols allowed S, ∃ i ∈ S, allowed i c := fun c => by
    have := c.2
    simpa [cols] using this
  choose p hpS hpa using hp
  refine ⟨fun e => if hc : e.1.2 ∈ cols allowed S then
    (if e.1.1 = p ⟨e.1.2, hc⟩ then t ⟨e.1.2, hc⟩ else 0) else 0, ?_⟩
  funext c
  change ∑ i ∈ S, fill allowed _ i c = t c
  have hc : (c : Col) ∈ cols allowed S := c.2
  have key : ∀ i ∈ S, fill allowed (fun e : Entry allowed => if hc : e.1.2 ∈ cols allowed S then
      (if e.1.1 = p ⟨e.1.2, hc⟩ then t ⟨e.1.2, hc⟩ else 0) else 0) i c =
      if i = p c then t c else 0 := by
    intro i _
    by_cases ha : allowed i c
    · simp [fill, ha, hc]
    · have hne : i ≠ p c := fun h => ha (h ▸ hpa c)
      simp [fill, ha, hne]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' S (p c) (fun _ => t c)]
  simp [hpS c]

omit [Fintype R] [DecidableEq R] in
theorem sum_fill_eq_zero_iff (S : Finset R) (X : Entry allowed → ZMod 2) :
    ∑ i ∈ S, fill allowed X i = 0 ↔ colSum allowed S X = 0 := by
  constructor
  · intro h
    funext c
    have := congrFun h c
    simpa [colSum, Finset.sum_apply] using this
  · intro h
    funext c
    rw [Finset.sum_apply]
    by_cases hc : c ∈ cols allowed S
    · have := congrFun h ⟨c, hc⟩
      simpa [colSum] using this
    · refine Finset.sum_eq_zero (fun i hi => ?_)
      have ha : ¬ allowed i c := by
        intro ha
        apply hc
        simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, hi, ha⟩
      simp [fill, ha]

/-- **Column independence.** A fixed set of rows has zero sum for exactly a
`2 ^ (-#cols S)` fraction of the fillings. -/
theorem card_zeroSum_mul (S : Finset R) :
    #{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} * 2 ^ #(cols allowed S)
      = Fintype.card (Entry allowed → ZMod 2) := by
  have h := card_fiber_mul_card (colSum allowed S) (colSum_surjective allowed S) 0
  rw [Fintype.card_fun, Fintype.card_coe, ZMod.card] at h
  rw [← h]
  congr 2
  ext X
  simp [sum_fill_eq_zero_iff]

end Fill

/-! ### Connected row sets and how many there are -/

section Connected

variable {R : Type*} [DecidableEq R] (G : SimpleGraph R)

/-- A finite set of rows is connected in `G` if it is nonempty and every nonempty proper part
of it has an edge of `G` to the rest of the set.  By `cutConnected_iff` this is connectivity
of the subgraph of `G` induced on the set. -/
def CutConnected (S : Finset R) : Prop :=
  S.Nonempty ∧ ∀ P ∈ S.powerset, P.Nonempty → P ≠ S → ∃ i ∈ P, ∃ j ∈ S, j ∉ P ∧ G.Adj i j

instance [DecidableRel G.Adj] : DecidablePred (CutConnected G) := fun S => by
  unfold CutConnected; infer_instance

/-- `CutConnected` is connectivity of the induced subgraph. -/
theorem cutConnected_iff {S : Finset R} :
    CutConnected G S ↔ (G.induce (S : Set R)).Connected := by
  classical
  constructor
  · rintro ⟨⟨x, hx⟩, hcut⟩
    have : Nonempty (S : Set R) := ⟨⟨x, hx⟩⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨x, hx⟩, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨⟨y, hy⟩, hny⟩ := hno
    let P : Finset R := {z ∈ S | ∃ hz : z ∈ S,
      (G.induce (S : Set R)).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
    have hPS : P ⊆ S := Finset.filter_subset _ _
    have hPne : P.Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, hx, SimpleGraph.Reachable.refl _⟩⟩
    have hPneS : P ≠ S := by
      intro h
      have hyP : y ∈ P := h ▸ hy
      obtain ⟨_, _, hr⟩ := Finset.mem_filter.1 hyP
      exact hny hr
    obtain ⟨i, hiP, j, hjS, hjP, hij⟩ := hcut P (Finset.mem_powerset.2 hPS) hPne hPneS
    obtain ⟨hiS, _, hri⟩ := Finset.mem_filter.1 hiP
    apply hjP
    refine Finset.mem_filter.2 ⟨hjS, hjS, hri.trans (SimpleGraph.Adj.reachable ?_)⟩
    simpa using hij
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty.some
    refine ⟨⟨x, hx⟩, ?_⟩
    intro P hP hPne hPS
    rw [Finset.mem_powerset] at hP
    obtain ⟨a, ha⟩ := hPne
    obtain ⟨b, hbS, hbP⟩ : ∃ b ∈ S, b ∉ P := by
      by_contra hall
      push Not at hall
      exact hPS (Finset.Subset.antisymm hP hall)
    obtain ⟨p⟩ := h.preconnected ⟨a, hP ha⟩ ⟨b, hbS⟩
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {z : (S : Set R) | (z : R) ∈ P} ha hbP
    refine ⟨d.fst, hd1, d.snd, d.snd.2, hd2, ?_⟩
    simpa using d.adj

/-- A connected set of `l` rows is visited exactly by a walk with `2 * (l - 1)` steps
(a closed traversal of a spanning tree, grown one detour at a time). -/
theorem exists_walk {S : Finset R} (hS : CutConnected G S) :
    ∃ w : List R, w.length = 2 * (#S - 1) + 1 ∧ w.IsChain G.Adj ∧ w.toFinset = S := by
  obtain ⟨⟨x, hx⟩, hcut⟩ := hS
  have key : ∀ n : ℕ, ∀ P : Finset R, P ⊆ S → P.Nonempty → #S - #P = n →
      (∃ w : List R, w.length = 2 * (#P - 1) + 1 ∧ w.IsChain G.Adj ∧ w.toFinset = P) →
      ∃ w : List R, w.length = 2 * (#S - 1) + 1 ∧ w.IsChain G.Adj ∧ w.toFinset = S := by
    intro n
    induction n with
    | zero =>
      intro P hPS _ hn hw
      have hPeq : P = S := Finset.eq_of_subset_of_card_le hPS (by omega)
      subst hPeq
      exact hw
    | succ n ih =>
      intro P hPS hPne hn hw
      obtain ⟨w, hlen, hchain, hset⟩ := hw
      have hne : P ≠ S := by
        rintro rfl
        simp at hn
      obtain ⟨i, hiP, j, hjS, hjP, hij⟩ := hcut P (Finset.mem_powerset.2 hPS) hPne hne
      have hiw : i ∈ w := by
        rw [← List.mem_toFinset, hset]
        exact hiP
      obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hiw
      have hcard : #(insert j P) = #P + 1 := Finset.card_insert_of_notMem hjP
      have hPpos : 0 < #P := Finset.card_pos.2 hPne
      refine ih (insert j P) (Finset.insert_subset hjS hPS) (Finset.insert_nonempty _ _)
        (by omega) ⟨w₁ ++ i :: j :: i :: w₂, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      · rw [List.isChain_split] at hchain ⊢
        exact ⟨hchain.1, List.IsChain.cons_cons hij (List.IsChain.cons_cons hij.symm hchain.2)⟩
      · rw [← hset]
        ext y
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
        tauto
  exact key _ {x} (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x) rfl
    ⟨[x], by simp, List.isChain_singleton x, by simp⟩

/-- Follow a list of neighbour codes from a start vertex. -/
def decode {Δ : ℕ} (nb : R → Fin Δ → R) : R → List (Fin Δ) → List R
  | x, [] => [x]
  | x, c :: cs => x :: decode nb (nb x c) cs

omit [DecidableEq R] in
/-- Every walk is decoded from its start and a list of neighbour codes. -/
theorem exists_decode {Δ : ℕ} (nb : R → Fin Δ → R)
    (hnb : ∀ x y, G.Adj x y → ∃ c, nb x c = y) :
    ∀ (w : List R) (x : R), (x :: w).IsChain G.Adj →
      ∃ cs : List (Fin Δ), cs.length = w.length ∧ decode nb x cs = x :: w
  | [], _, _ => ⟨[], rfl, rfl⟩
  | y :: w, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨c, hc⟩ := hnb x y h.1
    obtain ⟨cs, hlen, hdec⟩ := exists_decode nb hnb w y h.2
    exact ⟨c :: cs, by simp [hlen], by simp [decode, hc, hdec]⟩

omit [DecidableEq R] in
/-- The neighbours of every vertex can be enumerated by `Fin Δ` when degrees are at most `Δ`. -/
theorem exists_nb [Fintype R] [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ) :
    ∃ nb : R → Fin Δ → R, ∀ x y, G.Adj x y → ∃ c, nb x c = y := by
  have hx : ∀ x, ∃ f : Fin Δ → R, ∀ y, G.Adj x y → ∃ c, f c = y := by
    intro x
    let N : Finset R := {y | G.Adj x y}
    let e := N.equivFin
    refine ⟨fun c => if h : (c : ℕ) < #N then (e.symm ⟨c, h⟩ : R) else x, ?_⟩
    intro y hy
    have hyN : y ∈ N := by simp [N, hy]
    refine ⟨⟨e ⟨y, hyN⟩, lt_of_lt_of_le (e ⟨y, hyN⟩).2 (hdeg x)⟩, ?_⟩
    simp [(e ⟨y, hyN⟩).2]
  choose nb hnb using hx
  exact ⟨nb, hnb⟩

/-- **Counting connected sets.** With maximum degree at most `Δ` there are at most
`M * Δ ^ (2 * (l - 1))` connected sets of `l` rows: such a set is the vertex set of a walk
with `2 * (l - 1)` steps, determined by its start and its neighbour codes. -/
theorem card_connected_le [Fintype R] [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ) (l : ℕ) :
    #{S : Finset R | CutConnected G S ∧ #S = l} ≤ Fintype.card R * Δ ^ (2 * (l - 1)) := by
  obtain ⟨nb, hnb⟩ := exists_nb G hdeg
  let F : R × List.Vector (Fin Δ) (2 * (l - 1)) → Finset R :=
    fun p => (decode nb p.1 p.2.toList).toFinset
  have hsub : ({S : Finset R | CutConnected G S ∧ #S = l} : Finset (Finset R)) ⊆
      Finset.univ.image F := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hconn, rfl⟩ := hS
    obtain ⟨w, hlen, hchain, hset⟩ := exists_walk G hconn
    cases w with
    | nil => simp at hlen
    | cons x w' =>
      obtain ⟨cs, hcs, hdec⟩ := exists_decode G nb hnb w' x hchain
      have hcs' : cs.length = 2 * (#S - 1) := by
        simp only [List.length_cons] at hlen
        omega
      refine Finset.mem_image.2 ⟨(x, ⟨cs, hcs'⟩), Finset.mem_univ _, ?_⟩
      simp [F, hdec, hset]
  calc _ ≤ #(Finset.univ.image F) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (R × List.Vector (Fin Δ) (2 * (l - 1)))) := Finset.card_image_le
    _ = _ := by simp [Finset.card_univ, Fintype.card_prod, card_vector]

end Connected

/-! ### Linear independence over `ZMod 2` -/

/-- Over `ZMod 2`, a family is linearly independent on `S` as soon as no nonempty part of `S`
sums to zero (the coefficients of a vanishing combination are `0` or `1`). -/
theorem linearIndependent_of_sum_ne_zero {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : ι → V) (S : Finset ι) (h : ∀ P ⊆ S, P.Nonempty → ∑ i ∈ P, v i ≠ 0) :
    LinearIndependent (ZMod 2) (fun i : S => v i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  let P : Finset ι := (Finset.univ.filter (fun j : S => g j ≠ 0)).map
    (Function.Embedding.subtype _)
  have hPS : P ⊆ S := by
    intro x hx
    simp only [P, Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hPne : P.Nonempty := ⟨i, Finset.mem_map.2 ⟨i, by simp [hgi], rfl⟩⟩
  apply h P hPS hPne
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [Finset.sum_map, ← hg, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : g j = 0
  · simp [hj]
  · simp [h01 _ hj]

/-! ### The deletion argument -/

section Main

variable {R Col : Type*} [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col]
  (allowed : R → Col → Prop) [∀ i c, Decidable (allowed i c)] (G : SimpleGraph R)

omit [Fintype R] [Fintype Col] [DecidableEq Col] [∀ i c, Decidable (allowed i c)] in
/-- **Components have disjoint columns.** If two distinct rows sharing an allowed column are
always adjacent, a zero-sum set of rows of a supported matrix contains a connected zero-sum
set (a smallest nonempty zero-sum subset is connected). -/
theorem exists_connected_zeroSum {A : R → Col → ZMod 2} (hA : Supported allowed A)
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    {S : Finset R} (hS : S.Nonempty) (h0 : ∑ i ∈ S, A i = 0) :
    ∃ P ⊆ S, CutConnected G P ∧ ∑ i ∈ P, A i = 0 := by
  classical
  let fam := S.powerset.filter (fun P => P.Nonempty ∧ ∑ i ∈ P, A i = 0)
  have hfam : fam.Nonempty := ⟨S, by simp [fam, hS, h0]⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image fam Finset.card hfam
  simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hP
  obtain ⟨hPS, hPne, hP0⟩ := hP
  refine ⟨P, hPS, ⟨hPne, ?_⟩, hP0⟩
  intro Q hQ hQne hQP
  rw [Finset.mem_powerset] at hQ
  by_contra hno
  push Not at hno
  have hQ0 : ∑ i ∈ Q, A i = 0 := by
    funext c
    rw [Finset.sum_apply]
    by_contra hc
    obtain ⟨i, hiQ, hic⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hai : allowed i c := by
      by_contra h
      exact hic (hA i c h)
    have hrest : ∑ j ∈ P \ Q, A j c = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_sdiff] at hj
      by_contra hjc
      have haj : allowed j c := by
        by_contra h
        exact hjc (hA j c h)
      have hij : i ≠ j := fun h => hj.2 (h ▸ hiQ)
      exact hno i hiQ j hj.1 hj.2 (hsep i j c hij hai haj)
    have hsplit := Finset.sum_sdiff hQ (f := fun j => A j c)
    have hPc : ∑ j ∈ P, A j c = 0 := by
      have := congrFun hP0 c
      rwa [Finset.sum_apply] at this
    rw [hrest, zero_add, hPc] at hsplit
    exact hc hsplit
  have hle := hmin Q (by simp [fam, hQ.trans hPS, hQne, hQ0])
  have hlt : #Q < #P := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hQ, hQP⟩)
  omega

/-- Connected row sets of size at most `k`: the candidate dependencies. -/
def smallConn [DecidableRel G.Adj] (k : ℕ) : Finset (Finset R) :=
  {S | CutConnected G S ∧ #S ≤ k}

/-- **The expected number of connected zero sums.** Summed over all fillings, the number of
connected zero-sum sets of at most `k` rows is at most `N * M * ∑_{l=1}^k Δ^{2(l-1)} 2^{-ul}`
where `N` is the number of fillings. -/
theorem sum_card_zeroSum_le [DecidableRel G.Adj] {Δ k : ℕ} {u : ℝ}
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S)) :
    (∑ S ∈ smallConn G k,
        (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ))
      ≤ Fintype.card (Entry allowed → ZMod 2) * (Fintype.card R *
        ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l) := by
  set N := Fintype.card (Entry allowed → ZMod 2)
  set a : ℝ := ((2 : ℝ) ^ u)⁻¹ with ha
  have hS : ∀ S ∈ smallConn G k,
      (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) ≤ N * a ^ #S := by
    intro S hS
    simp only [smallConn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hc := card_zeroSum_mul allowed S
    have h2 : ((2 : ℝ) ^ u) ^ #S ≤ (2 : ℝ) ^ #(cols allowed S) := by
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hexp S hS.1 hS.2)
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ u) ^ #S := by positivity
    have hcR : (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) *
        2 ^ #(cols allowed S) = N := by exact_mod_cast hc
    rw [ha, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc _ ≤ (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) *
          2 ^ #(cols allowed S) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = N := hcR
  have hmaps : ∀ S ∈ smallConn G k, #S ∈ Icc 1 k := by
    intro S hS
    simp only [smallConn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 hS.1.1, hS.2⟩
  have hfib : ∑ S ∈ smallConn G k, a ^ #S ≤
      Fintype.card R * ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * a ^ l := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum (fun l _ => ?_)
    have hconst : ∑ S ∈ smallConn G k with #S = l, a ^ #S =
        #{S ∈ smallConn G k | #S = l} * a ^ l := by
      rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.1 hS).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcount : #{S ∈ smallConn G k | #S = l} ≤ Fintype.card R * Δ ^ (2 * (l - 1)) := by
      refine le_trans (Finset.card_le_card ?_) (card_connected_le G hdeg l)
      intro S hS
      simp only [smallConn, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨hS.1.1, hS.2⟩
    have hcountR : (#{S ∈ smallConn G k | #S = l} : ℝ) ≤ Fintype.card R * (Δ : ℝ) ^ (2 * (l - 1)) := by
      exact_mod_cast hcount
    calc (#{S ∈ smallConn G k | #S = l} : ℝ) * a ^ l
        ≤ (Fintype.card R * (Δ : ℝ) ^ (2 * (l - 1))) * a ^ l := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ S ∈ smallConn G k, (N : ℝ) * a ^ #S := Finset.sum_le_sum hS
    _ = N * ∑ S ∈ smallConn G k, a ^ #S := by rw [Finset.mul_sum]
    _ ≤ _ := by gcongr

/-- **Lemma 5, deletion step, general form.** Suppose two distinct rows sharing an allowed
column are adjacent in `G` (`hsep`), `G` has maximum degree at most `Δ` (`hdeg`), every
connected set `S` of at most `k` rows has at least `u * #S` allowed columns (`hexp`), and
`∑_{l=1}^k Δ^{2(l-1)} 2^{-ul} ≤ 1/2`.  Then some matrix supported on the pattern has a set `T`
of at least half of the rows in which no nonempty set of at most `k` rows sums to zero, so
every set of at most `k` rows of `T` is linearly independent over `ZMod 2`. -/
theorem exists_rows_independent_of_sum_le [DecidableRel G.Adj] {Δ k : ℕ} {u : ℝ}
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S))
    (hsmall : ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l ≤ 1 / 2) :
    ∃ A : R → Col → ZMod 2, Supported allowed A ∧ ∃ T : Finset R,
      Fintype.card R ≤ 2 * #T ∧ (∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, A i ≠ 0) ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) := by
  set M := Fintype.card R
  set N := Fintype.card (Entry allowed → ZMod 2)
  let bad : (Entry allowed → ZMod 2) → Finset (Finset R) := fun X =>
    {S ∈ smallConn G k | ∑ i ∈ S, fill allowed X i = 0}
  have hdc : ∑ X, #(bad X) = ∑ S ∈ smallConn G k,
      #{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} := by
    simp only [bad, Finset.card_filter]
    exact Finset.sum_comm
  have hbound := sum_card_zeroSum_le allowed G hdeg hexp (k := k)
  have hreal : (∑ X : Entry allowed → ZMod 2, ((2 * #(bad X) : ℕ) : ℝ)) ≤
      ∑ _X : Entry allowed → ZMod 2, (M : ℝ) := by
    have hcast : (∑ X : Entry allowed → ZMod 2, ((2 * #(bad X) : ℕ) : ℝ)) =
        2 * ∑ S ∈ smallConn G k,
          (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast hdc
    rw [hcast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM : (0 : ℝ) ≤ M := by positivity
    have hN : (0 : ℝ) ≤ N := by positivity
    calc _ ≤ 2 * ((N : ℝ) * (M * ∑ l ∈ Icc 1 k,
          (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l)) := by gcongr
      _ ≤ 2 * ((N : ℝ) * (M * (1 / 2))) := by gcongr
      _ = N * M := by ring
  have hnat : ∑ X : Entry allowed → ZMod 2, 2 * #(bad X) ≤ ∑ _X : Entry allowed → ZMod 2, M := by
    exact_mod_cast hreal
  obtain ⟨X, -, hX⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hnat
  have hpick : ∀ S ∈ bad X, S.Nonempty := fun S hS => by
    simp only [bad, smallConn, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact hS.1.1.1
  let D : Finset R := (bad X).attach.image (fun S => (hpick S.1 S.2).choose)
  have hDcard : #D ≤ #(bad X) := Finset.card_image_le.trans (by simp)
  let T : Finset R := Finset.univ \ D
  have hTcard : M ≤ 2 * #T := by
    have h1 : #T = M - #D := by
      simp only [T, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, M]
    have h2 : #D ≤ M := Finset.card_le_univ D
    omega
  have hnozero : ∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, fill allowed X i ≠ 0 := by
    intro S hST hSne hSk h0
    obtain ⟨P, hPS, hPconn, hP0⟩ :=
      exists_connected_zeroSum allowed G (fill_supported allowed X) hsep hSne h0
    have hPbad : P ∈ bad X := by
      simp only [bad, smallConn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hPconn, (Finset.card_le_card hPS).trans hSk⟩, hP0⟩
    have hmem : (hpick P hPbad).choose ∈ P := (hpick P hPbad).choose_spec
    have hD : (hpick P hPbad).choose ∈ D :=
      Finset.mem_image.2 ⟨⟨P, hPbad⟩, Finset.mem_attach _ _, rfl⟩
    have hT := hST (hPS hmem)
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and] at hT
    exact hT hD
  refine ⟨fill allowed X, fill_supported allowed X, T, hTcard, hnozero, ?_⟩
  intro S hST hSk
  exact linearIndependent_of_sum_ne_zero (fill allowed X) S (fun P hPS hPne =>
    hnozero P (hPS.trans hST) hPne ((Finset.card_le_card hPS).trans hSk))

/-- The paper's condition `u ≥ 2 log₂ Δ + 4` makes the series at most `1/15`, in particular
below `1/2`. -/
theorem sum_le_of_logb {Δ k : ℕ} {u : ℝ} (hΔ : 1 ≤ Δ) (hu : 2 * Real.logb 2 Δ + 4 ≤ u) :
    ∑ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * ((2 : ℝ) ^ u)⁻¹ ^ l ≤ 1 / 15 := by
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔpos : (0 : ℝ) < Δ := by linarith
  have h16 : 16 * (Δ : ℝ) ^ 2 ≤ (2 : ℝ) ^ u := by
    have hrw : (2 : ℝ) ^ (2 * Real.logb 2 Δ + 4) = 16 * (Δ : ℝ) ^ 2 := by
      rw [Real.rpow_add (by norm_num), mul_comm 2 (Real.logb 2 Δ),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast
      rw [Real.rpow_logb (by norm_num) (by norm_num) hΔpos]
      ring
    rw [← hrw]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
  set a : ℝ := ((2 : ℝ) ^ u)⁻¹ with ha
  have hpos16 : (0 : ℝ) < 16 * (Δ : ℝ) ^ 2 := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hale : a ≤ (16 * (Δ : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos16 h16
  have hΔa : (Δ : ℝ) ^ 2 * a ≤ 1 / 16 := by
    calc (Δ : ℝ) ^ 2 * a ≤ (Δ : ℝ) ^ 2 * (16 * (Δ : ℝ) ^ 2)⁻¹ := by gcongr
      _ = 1 / 16 := by field_simp
  have ha16 : a ≤ 1 / 16 := by
    calc a ≤ (16 * (Δ : ℝ) ^ 2)⁻¹ := hale
      _ ≤ (16 * 1)⁻¹ := by
        apply inv_anti₀ (by norm_num)
        have : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ hΔR
        linarith
      _ = 1 / 16 := by norm_num
  have hterm : ∀ l ∈ Icc 1 k, (Δ : ℝ) ^ (2 * (l - 1)) * a ^ l ≤ (1 / 16 : ℝ) ^ l := by
    intro l hl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by have := (Finset.mem_Icc.1 hl).1; omega⟩
    have hΔa0 : 0 ≤ (Δ : ℝ) ^ 2 * a := by positivity
    calc (Δ : ℝ) ^ (2 * (n + 1 - 1)) * a ^ (n + 1) = ((Δ : ℝ) ^ 2 * a) ^ n * a := by
          rw [show n + 1 - 1 = n by omega, pow_mul, pow_succ, mul_pow]
          ring
      _ ≤ (1 / 16 : ℝ) ^ n * (1 / 16) := by gcongr
      _ = (1 / 16 : ℝ) ^ (n + 1) := by rw [pow_succ]
  calc _ ≤ ∑ l ∈ Icc 1 k, (1 / 16 : ℝ) ^ l := Finset.sum_le_sum hterm
    _ = ∑ l ∈ Ico 1 (k + 1), (1 / 16 : ℝ) ^ l := by rw [Finset.Ico_add_one_right_eq_Icc]
    _ ≤ (1 / 16 : ℝ) ^ 1 / (1 - 1 / 16) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 15 := by norm_num

/-- **Lemma 5 (abstract form).** Rows `R` (the `M` centers), columns `Col` (the sources), a
pattern `allowed`, and an auxiliary graph `G` on the rows joining any two distinct rows that
share an allowed column (`hsep`), of maximum degree at most `Δ ≥ 1`.  If every connected set
`S` of at most `k` rows has at least `u * #S` allowed columns and `u ≥ 2 log₂ Δ + 4`, then
some binary matrix supported on the pattern has a set `T` of at least `M / 2` rows in which
every set of at most `k` rows is linearly independent over `ZMod 2` (equivalently, no nonempty
set of at most `k` rows of `T` sums to zero). -/
theorem exists_rows_independent [DecidableRel G.Adj] {Δ k : ℕ} {u : ℝ}
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ) (hΔ : 1 ≤ Δ) (hu : 2 * Real.logb 2 Δ + 4 ≤ u)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S)) :
    ∃ A : R → Col → ZMod 2, Supported allowed A ∧ ∃ T : Finset R,
      Fintype.card R ≤ 2 * #T ∧ (∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, A i ≠ 0) ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) :=
  exists_rows_independent_of_sum_le allowed G hsep hdeg hexp
    ((sum_le_of_logb hΔ hu).trans (by norm_num))

/-- The zero-sum probability of a fixed set of rows, as a ratio. -/
theorem prob_zeroSum (S : Finset R) :
    (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) /
      Fintype.card (Entry allowed → ZMod 2) = ((2 : ℝ) ^ #(cols allowed S))⁻¹ := by
  have hc := card_zeroSum_mul allowed S
  have hcR : (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) *
      2 ^ #(cols allowed S) = Fintype.card (Entry allowed → ZMod 2) := by exact_mod_cast hc
  rw [← hcR]
  have : (0 : ℝ) < 2 ^ #(cols allowed S) := by positivity
  have hne : (#{X : Entry allowed → ZMod 2 | ∑ i ∈ S, fill allowed X i = 0} : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcR
    have : (0 : ℝ) < Fintype.card (Entry allowed → ZMod 2) := by
      exact_mod_cast Fintype.card_pos
    linarith
  field_simp

end Main

/-! ### The hypotheses are satisfiable -/

/-- A block pattern: row `i` may use the five columns `(i, t)`. -/
def blockAllowed (n : ℕ) (i : Fin n) (c : Fin n × Fin 5) : Prop := c.1 = i

instance (n : ℕ) : ∀ i c, Decidable (blockAllowed n i c) := fun _ _ => by
  unfold blockAllowed; infer_instance

/-- The hypotheses of `exists_rows_independent` hold for the block pattern with the empty
auxiliary graph, `Δ = 1`, `u = 5` and every `k`. -/
theorem blockAllowed_hypotheses (n k : ℕ) :
    (∀ i j c, i ≠ j → blockAllowed n i c → blockAllowed n j c →
      (⊥ : SimpleGraph (Fin n)).Adj i j) ∧
    (∀ x, #{y | (⊥ : SimpleGraph (Fin n)).Adj x y} ≤ 1) ∧
    (2 * Real.logb 2 ((1 : ℕ) : ℝ) + 4 ≤ (5 : ℝ)) ∧
    (∀ S, CutConnected (⊥ : SimpleGraph (Fin n)) S → #S ≤ k →
      (5 : ℝ) * #S ≤ #(cols (blockAllowed n) S)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j c hij hi hj
    exact hij (hi.symm.trans hj)
  · intro x
    simp
  · norm_num
  · intro S _ _
    have hcols : cols (blockAllowed n) S = S ×ˢ (Finset.univ : Finset (Fin 5)) := by
      ext ⟨a, b⟩
      simp [cols, blockAllowed]
    rw [hcols, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    linarith

example (n k : ℕ) : ∃ A : Fin n → Fin n × Fin 5 → ZMod 2, Supported (blockAllowed n) A ∧
    ∃ T : Finset (Fin n), n ≤ 2 * #T ∧
      ∀ S ⊆ T, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i) := by
  obtain ⟨h1, h2, h3, h4⟩ := blockAllowed_hypotheses n k
  obtain ⟨A, hA, T, hT, -, hli⟩ :=
    exists_rows_independent (blockAllowed n) ⊥ h1 h2 le_rfl h3 h4
  exact ⟨A, hA, T, by simpa using hT, hli⟩

end Irrev.Matrix
