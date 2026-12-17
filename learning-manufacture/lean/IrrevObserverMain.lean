module

public import IrrevObserverTree
public import IrrevObserverProduct

/-! # Theorem 2 item 2, abstract form: no local observer separates the three systems

Last layer of the observer part (`papers/local-arrow-of-time/arrow.tex`, Theorem 2 item 2 and
the section "What any sequence of local tests can see").

* `freshLaw t` : the fresh-noise process (`t + 1` independent uniform frames).
* `movieRandLaw_chain_eq_fresh`, `movieRandLaw_revPath_eq_fresh` : an observer with private
  coins and at most `k` distinct sites per frame along every path has the same output law on
  the stationary chain from the uniform law with a `k`-wise fresh kernel, on that chain played
  backwards when the reversed kernel is `k`-wise fresh, and on fresh noise, for every number of
  frames.
* `theorem2_item2` : for two kernels (the reversible and the cyclic system) which are `k`-wise
  fresh together with their reversals, the five processes "fresh noise, system 2 forward and
  backward, system 3 forward and backward" give the same output law to every such observer.
  `theorem2_item2_transcript` : the same for the full transcript of a deterministic observer.
* `theorem2_item2_additive` : the hypotheses hold for the rules `Y = σ X + Z` with `σ` a
  permutation of sites and `k`-wise uniform noise (with reset sites: `reset_kWiseFresh`).
* `rules9_kWiseFresh`, `theorem2_item2_rules9` : the hypotheses and the conclusion for the
  rules (9) themselves, `Y = X + Z` and `Y = T X + Z` on three groups of sites (`cycleT`), with
  `Z` three independent draws from a `k`-wise uniform noise law `q`: the only remaining input
  is the `k`-wise uniformity of `q`.
* Bridge to the group form `(x₁, x₂, x₃)` of the states: `triEquiv`, `triEquiv_cycleT`,
  `blockLaw_three`, `addKernel_cycleT_three`, `addKernel_id_three` (`P(y | x)` is
  `q(a₁) q(a₂) q(a₃)` with `a = y - T x`, resp. `a = y - x`).
* Non-vacuity: `swapKernel_chain_ne_fresh` (the two-site rule of `example_kWiseFresh` satisfies
  the hypotheses at `k = 1` and its chain is not fresh noise) and `budget_example`.
* Interventions (`respKernel`, `trialAns`, `trialLaw`, `TrialBudget`): `M` trials with
  independent fresh randomness `u j ∼ ν`, the observer supplies adaptively a complete input on
  each trial and reads at most `k` output sites of it. `cylProb_trial` : every admissible
  pattern has the probability of fair bits; `trialLaw_eq` : all `k`-wise fresh rules, in
  particular fresh noise (`freshResp`), give the same transcript laws (`trialLaw_eq_fresh`).
  `respKernel_add` : `Y = σ X + Z` with fresh `Z ∼ q` has kernel `addKernel σ q`.
  Non-vacuity: `swapResp_kWiseFresh`, `trialBudget_example`.
-/

@[expose] public section
noncomputable section

namespace Irrev.Observer

open Finset QTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The fresh-noise process with `t + 1` frames (the first system of Theorem 2). -/
def freshLaw (t : ℕ) : (Fin (t + 1) → Cfg V) → ℝ :=
  chainLaw (uniformLaw V) freshKernel t

theorem uniformRecords_freshLaw (k t : ℕ) : UniformRecords k (freshLaw (V := V) t) :=
  uniformRecords_chainLaw (kWiseUniform_uniformLaw k) (kWiseFresh_freshKernel k) t

omit [DecidableEq V] in
/-- Fresh noise played backwards is fresh noise. -/
theorem revPath_freshLaw (t : ℕ) : revPath (freshLaw (V := V) t) = freshLaw t := by
  rw [freshLaw, revPath_chainLaw, revKernel_freshKernel]

variable {O : Type*} [DecidableEq O] {C : Type*} [Fintype C]

/-- The forward chain from the uniform law with a `k`-wise fresh kernel is indistinguishable
from fresh noise by observers with at most `k` sites per frame. -/
theorem movieRandLaw_chain_eq_fresh {k t : ℕ} {P : Cfg V → Cfg V → ℝ} (hP : KWiseFresh k P)
    (R : RandObserver C (Fin (t + 1) × V) O) (hR : ∀ c, Budget k (R.tree c)) (o : O) :
    R.law movieAns (chainLaw (uniformLaw V) P t) o = R.law movieAns (freshLaw t) o :=
  movieRandLaw_eq_of_uniformRecords
    (uniformRecords_chainLaw (kWiseUniform_uniformLaw k) hP t) (uniformRecords_freshLaw k t) R
    hR o

/-- The same chain played backwards, when the reversed kernel is `k`-wise fresh. -/
theorem movieRandLaw_revPath_eq_fresh {k t : ℕ} {P : Cfg V → Cfg V → ℝ}
    (hR' : KWiseFresh k (revKernel P)) (R : RandObserver C (Fin (t + 1) × V) O)
    (hR : ∀ c, Budget k (R.tree c)) (o : O) :
    R.law movieAns (revPath (chainLaw (uniformLaw V) P t)) o = R.law movieAns (freshLaw t) o :=
  movieRandLaw_eq_of_uniformRecords (uniformRecords_revPath hR' t)
    (uniformRecords_freshLaw k t) R hR o

/-- **Theorem 2 item 2 (abstract form).** Let `P₂`, `P₃` be kernels (the reversible and the
cyclic system) which are `k`-wise fresh, with `k`-wise fresh reversals. Then every observer
with private coins which reads at most `k` distinct sites per frame along every path, with
adaptive choices, in any order and over any number `t + 1` of frames, has the same output law
on fresh noise, on the stationary chains of `P₂` and `P₃` from the uniform law, and on these
chains played backwards. -/
theorem theorem2_item2 {k t : ℕ} {P₂ P₃ : Cfg V → Cfg V → ℝ}
    (h₂ : KWiseFresh k P₂) (h₂' : KWiseFresh k (revKernel P₂))
    (h₃ : KWiseFresh k P₃) (h₃' : KWiseFresh k (revKernel P₃))
    (R : RandObserver C (Fin (t + 1) × V) O) (hR : ∀ c, Budget k (R.tree c)) (o : O) :
    R.law movieAns (chainLaw (uniformLaw V) P₂ t) o = R.law movieAns (freshLaw t) o ∧
      R.law movieAns (revPath (chainLaw (uniformLaw V) P₂ t)) o =
        R.law movieAns (freshLaw t) o ∧
      R.law movieAns (chainLaw (uniformLaw V) P₃ t) o = R.law movieAns (freshLaw t) o ∧
      R.law movieAns (revPath (chainLaw (uniformLaw V) P₃ t)) o =
        R.law movieAns (freshLaw t) o :=
  ⟨movieRandLaw_chain_eq_fresh h₂ R hR o, movieRandLaw_revPath_eq_fresh h₂' R hR o,
    movieRandLaw_chain_eq_fresh h₃ R hR o, movieRandLaw_revPath_eq_fresh h₃' R hR o⟩

/-- Theorem 2 item 2 for the full transcript (queries, answers, output) of a deterministic
observer; repeated queries return the same answer (`QTree.trace_consistent`). -/
theorem theorem2_item2_transcript {k t : ℕ} {P : Cfg V → Cfg V → ℝ}
    (hP : KWiseFresh k P) (hP' : KWiseFresh k (revKernel P))
    (T : QTree (Fin (t + 1) × V) O) (hT : Budget k T)
    (l : List ((Fin (t + 1) × V) × ZMod 2) × O) :
    movieTranscriptLaw (chainLaw (uniformLaw V) P t) T l = movieTranscriptLaw (freshLaw t) T l ∧
      movieTranscriptLaw (revPath (chainLaw (uniformLaw V) P t)) T l =
        movieTranscriptLaw (freshLaw t) T l :=
  ⟨movieTranscriptLaw_eq_of_uniformRecords
      (uniformRecords_chainLaw (kWiseUniform_uniformLaw k) hP t) (uniformRecords_freshLaw k t)
      T hT l,
    movieTranscriptLaw_eq_of_uniformRecords (uniformRecords_revPath hP' t)
      (uniformRecords_freshLaw k t) T hT l⟩

/-- The hypotheses of `theorem2_item2` for the additive rules `Y = σ X + Z` with `σ` a
permutation of the sites (rules (9), reset sites included) and `k`-wise uniform noise. -/
theorem theorem2_item2_additive {k : ℕ} (τ : V ≃ V) {q : Cfg V → ℝ} (hq : KWiseUniform k q) :
    KWiseFresh k (addKernel ⇑(sitePerm τ) q) ∧
      KWiseFresh k (revKernel (addKernel ⇑(sitePerm τ) q)) :=
  ⟨(kWiseFresh_addKernel_iff _ _).2 hq, kWiseFresh_rev_sitePerm τ hq⟩

/-- The cyclic map of rules (9) on three groups of sites `Fin 3 × W`:
`(T x) (i, w) = x (i - 1, w)`, i.e. `T (x₁, x₂, x₃) = (x₃, x₁, x₂)`. -/
def cycleT (W : Type*) : Cfg (Fin 3 × W) ≃+ Cfg (Fin 3 × W) :=
  sitePerm ((Equiv.subRight (1 : Fin 3)).prodCongr (Equiv.refl W))

theorem cycleT_apply {W : Type*} (x : Cfg (Fin 3 × W)) (i : Fin 3) (w : W) :
    cycleT W x (i, w) = x (i - 1, w) :=
  rfl

/-- The three groups `(x₁, x₂, x₃)` of a state on `Fin 3 × W`. -/
def triEquiv (W : Type*) : Cfg (Fin 3 × W) ≃+ Cfg W × Cfg W × Cfg W where
  toFun x := (fun w => x (0, w), fun w => x (1, w), fun w => x (2, w))
  invFun p iw := ![p.1, p.2.1, p.2.2] iw.1 iw.2
  left_inv x := by
    funext iw
    obtain ⟨i, w⟩ := iw
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Under `triEquiv`, `cycleT` is `T (x₁, x₂, x₃) = (x₃, x₁, x₂)`. -/
theorem triEquiv_cycleT {W : Type*} (x : Cfg (Fin 3 × W)) :
    triEquiv W (cycleT W x) = ((triEquiv W x).2.2, (triEquiv W x).1, (triEquiv W x).2.1) :=
  rfl

/-- Under `triEquiv`, three independent blocks of law `q` are `q z₁ * (q z₂ * q z₃)`. -/
theorem blockLaw_three {W : Type*} [Fintype W] [DecidableEq W] (q : Cfg W → ℝ)
    (z : Cfg (Fin 3 × W)) :
    blockLaw (fun _ : Fin 3 => q) z =
      q (triEquiv W z).1 * (q (triEquiv W z).2.1 * q (triEquiv W z).2.2) := by
  simp only [blockLaw, Fin.prod_univ_three, mul_assoc]
  rfl

/-- The cyclic rule in group form: `P(y | x) = q(a₁) q(a₂) q(a₃)` with
`a = (y₁, y₂, y₃) - (x₃, x₁, x₂)`. -/
theorem addKernel_cycleT_three {W : Type*} [Fintype W] [DecidableEq W] (q : Cfg W → ℝ)
    (x y : Cfg (Fin 3 × W)) :
    addKernel ⇑(cycleT W) (blockLaw fun _ => q) x y =
      q ((triEquiv W y).1 - (triEquiv W x).2.2) *
        (q ((triEquiv W y).2.1 - (triEquiv W x).1) *
          q ((triEquiv W y).2.2 - (triEquiv W x).2.1)) := by
  rw [addKernel, blockLaw_three, map_sub, triEquiv_cycleT]
  rfl

/-- The reversible rule in group form: `P(y | x) = q(a₁) q(a₂) q(a₃)` with `a = y - x`. -/
theorem addKernel_id_three {W : Type*} [Fintype W] [DecidableEq W] (q : Cfg W → ℝ)
    (x y : Cfg (Fin 3 × W)) :
    addKernel id (blockLaw fun _ => q) x y =
      q ((triEquiv W y).1 - (triEquiv W x).1) *
        (q ((triEquiv W y).2.1 - (triEquiv W x).2.1) *
          q ((triEquiv W y).2.2 - (triEquiv W x).2.2)) := by
  rw [addKernel, blockLaw_three, id, map_sub]
  rfl

/-- Theorem 2 item 2, first two sentences, for the rules (9): for every input state and every
set of at most `k` sites the next values are independent fair bits under `Y = X + Z` and
`Y = T X + Z`, and the reversed chains have the same property. -/
theorem rules9_kWiseFresh {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ} {q : Cfg W → ℝ}
    (hq : KWiseUniform k q) :
    let Z : Cfg (Fin 3 × W) → ℝ := blockLaw fun _ => q
    KWiseFresh k (addKernel id Z) ∧ KWiseFresh k (revKernel (addKernel id Z)) ∧
      KWiseFresh k (addKernel ⇑(cycleT W) Z) ∧
      KWiseFresh k (revKernel (addKernel ⇑(cycleT W) Z)) := by
  intro Z
  have hZ : KWiseUniform k Z := kWiseUniform_blockLaw fun _ => hq
  have h₂ := theorem2_item2_additive (Equiv.refl (Fin 3 × W)) hZ
  have h₃ := theorem2_item2_additive ((Equiv.subRight (1 : Fin 3)).prodCongr (Equiv.refl W)) hZ
  exact ⟨h₂.1, h₂.2, h₃.1, h₃.2⟩

/-- **Theorem 2 item 2 for the rules (9).** Let `q` be a `k`-wise uniform noise law on the
`m` sites `W` of a group and `Z = blockLaw (fun _ => q)` three independent draws from `q`.
The reversible rule `Y = X + Z` and the cyclic rule `Y = T X + Z` are `k`-wise fresh, so are
their reversals, and every observer with private coins reading at most `k` distinct sites per
frame gets the same output law from fresh noise and from both systems, forwards and
backwards. -/
theorem theorem2_item2_rules9 {W : Type*} [Fintype W] [DecidableEq W] {k t : ℕ}
    {q : Cfg W → ℝ} (hq : KWiseUniform k q)
    (R : RandObserver C (Fin (t + 1) × (Fin 3 × W)) O) (hR : ∀ c, Budget k (R.tree c))
    (o : O) :
    let Z : Cfg (Fin 3 × W) → ℝ := blockLaw fun _ => q
    R.law movieAns (chainLaw (uniformLaw _) (addKernel id Z) t) o =
        R.law movieAns (freshLaw t) o ∧
      R.law movieAns (revPath (chainLaw (uniformLaw _) (addKernel id Z) t)) o =
        R.law movieAns (freshLaw t) o ∧
      R.law movieAns (chainLaw (uniformLaw _) (addKernel ⇑(cycleT W) Z) t) o =
        R.law movieAns (freshLaw t) o ∧
      R.law movieAns (revPath (chainLaw (uniformLaw _) (addKernel ⇑(cycleT W) Z) t)) o =
        R.law movieAns (freshLaw t) o := by
  intro Z
  obtain ⟨h₂, h₂', h₃, h₃'⟩ := rules9_kWiseFresh (W := W) hq
  exact theorem2_item2 h₂ h₂' h₃ h₃' R hR o

/-- Non-vacuity: the two-site rule `swapKernel` satisfies the hypotheses at `k = 1`, and its
stationary chain over two frames is not fresh noise. -/
theorem swapKernel_chain_ne_fresh :
    KWiseFresh 1 swapKernel ∧ KWiseFresh 1 (revKernel swapKernel) ∧
      chainLaw (uniformLaw (Fin 2)) swapKernel 1 ≠ freshLaw 1 := by
  refine ⟨example_kWiseFresh.2.2.1, example_kWiseFresh.2.2.2.1, fun h => ?_⟩
  have := congrFun h 0
  simp [chainLaw, freshLaw, swapKernel, addKernel, pairNoise, freshKernel, uniformLaw] at this
  norm_num at this

/-- An adaptive observer of two frames of two sites with one site per frame: it reads site `0`
of frame `1`, then goes back to frame `0` and reads the site chosen by what it saw, then repeats
its first query, and outputs the sum of its answers. -/
def exampleObserver : QTree (Fin 2 × Fin 2) (ZMod 2) :=
  query (1, 0) fun b =>
    query (0, if b = 1 then 1 else 0) fun b' => query (1, 0) fun b'' => leaf (b + b' + b'')

theorem budget_example : Budget 1 exampleObserver := by
  simp only [Budget, exampleObserver, Within, FrameBudget, frameSites]
  decide

section Interventional

variable {U U₁ U₂ : Type*} [Fintype U] [Fintype U₁] [Fintype U₂] {M : ℕ}

/-- A rule with explicit fresh randomness, as in (1): on the input `x` with fresh randomness
`u ∼ ν`, the output is `resp x u`. Its kernel is `P(y | x) = ν {u | resp x u = y}`. -/
def respKernel (ν : U → ℝ) (resp : Cfg V → U → Cfg V) : Cfg V → Cfg V → ℝ :=
  fun x y => ∑ u with resp x u = y, ν u

/-- The rule `Y = σ X + Z` with fresh noise `Z ∼ q` has kernel `addKernel σ q`. -/
theorem respKernel_add (σ : Cfg V → Cfg V) (q : Cfg V → ℝ) :
    respKernel q (fun x z => σ x + z) = addKernel σ q := by
  funext x y
  have : (univ.filter fun z => σ x + z = y) = {y - σ x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [respKernel, this, sum_singleton, addKernel]

/-- Fresh noise as a rule: the output is the fresh randomness itself. -/
def freshResp : Cfg V → Cfg V → Cfg V := fun _ u => u

theorem respKernel_freshResp : respKernel (uniformLaw V) freshResp = freshKernel := by
  funext x y
  change (∑ u with u = y, uniformLaw V u) = uniformLaw V y
  rw [sum_filter, sum_ite_eq' univ y]
  simp

/-- `M` trials with independent fresh randomness: the query `(j, x, v)` reads site `v` of the
output of trial `j` on the supplied complete input `x`. -/
def trialAns (resp : Cfg V → U → Cfg V) (u : Fin M → U) (p : Fin M × Cfg V × V) : ZMod 2 :=
  resp p.2.1 (u p.1) p.2.2

/-- Independent fresh randomness at every trial. -/
def trialLaw (ν : U → ℝ) (u : Fin M → U) : ℝ :=
  ∏ j, ν (u j)

/-- The output sites read at trial `j`. -/
def trialSites (A : Finset (Fin M × Cfg V × V)) (j : Fin M) : Finset V :=
  univ.filter fun v => ∃ x, (j, x, v) ∈ A

/-- Admissible queries: one supplied input per trial, at most `k` output sites per trial. -/
def TrialBudget (k : ℕ) (A : Finset (Fin M × Cfg V × V)) : Prop :=
  ∀ j, (∀ p ∈ A, ∀ p' ∈ A, p.1 = j → p'.1 = j → p.2.1 = p'.2.1) ∧ (trialSites A j).card ≤ k

omit [Fintype U] in
theorem sum_respKernel_filter (ν : U → ℝ) (resp : Cfg V → U → Cfg V) (x : Cfg V)
    [Fintype U] (S : Finset V) (a : Cfg V) :
    cylMass (respKernel ν resp x) S a = ∑ u with ∀ v ∈ S, resp x u v = a v, ν u := by
  unfold cylMass respKernel
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  simp [mem_cyl]

/-- In each admissible pattern, the trials are independent and each shows fair bits. -/
theorem cylProb_trial {k : ℕ} {ν : U → ℝ} {resp : Cfg V → U → Cfg V}
    (hP : KWiseFresh k (respKernel ν resp)) (A : Finset (Fin M × Cfg V × V))
    (hA : TrialBudget k A) (α : Fin M × Cfg V × V → ZMod 2) :
    cylProb (trialAns resp) (trialLaw ν) A α = ∏ j, (1 / 2 : ℝ) ^ (trialSites A j).card := by
  set E : Fin M → Finset U := fun j =>
    univ.filter fun w => ∀ p ∈ A, p.1 = j → resp p.2.1 w p.2.2 = α p with hE
  have hcyl : cylProb (trialAns resp) (trialLaw ν) A α = ∏ j, ∑ w ∈ E j, ν w := by
    rw [prod_univ_sum]
    unfold cylProb trialLaw
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, hE, mem_filter, trialAns]
    constructor
    · intro h j p hp hj; rw [← hj]; exact h p hp
    · intro h p hp; exact h p.1 p hp rfl
  rw [hcyl]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : ∃ p ∈ A, p.1 = j
  · obtain ⟨p₀, hp₀, hj₀⟩ := hj
    have hsame : ∀ p ∈ A, p.1 = j → p.2.1 = p₀.2.1 := fun p hp h =>
      (hA j).1 p hp p₀ hp₀ h hj₀
    have hEj : E j = univ.filter fun w =>
        ∀ v ∈ trialSites A j, resp p₀.2.1 w v = α (j, p₀.2.1, v) := by
      ext w
      simp only [hE, mem_filter, mem_univ, true_and, trialSites]
      constructor
      · rintro h v ⟨x, hx⟩
        have hx' : x = p₀.2.1 := hsame _ hx rfl
        subst hx'
        exact h _ hx rfl
      · rintro h ⟨j', x, v⟩ hp rfl
        have hx : x = p₀.2.1 := hsame _ hp rfl
        subst hx
        exact h v ⟨_, hp⟩
    rw [hEj, ← sum_respKernel_filter]
    exact hP _ _ (hA j).2 _
  · simp only [not_exists, not_and] at hj
    have hEj : E j = univ := by
      ext w
      simp only [hE, mem_filter, mem_univ, true_and, iff_true]
      intro p hp h
      exact absurd h (hj p hp)
    have hS : trialSites A j = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      rw [trialSites, mem_filter] at hv
      obtain ⟨x, hx⟩ := hv.2
      exact hj _ hx rfl
    have h0 := hP 0 ∅ (Nat.zero_le _) 0
    rw [sum_respKernel_filter] at h0
    rw [hEj, hS, card_empty, pow_zero]
    simpa using h0

/-- Interventions: every observer which supplies, adaptively, a complete input on each trial
and reads at most `k` output sites of it has the same transcript law for all rules whose
kernels are `k`-wise fresh. -/
theorem trialLaw_eq {k : ℕ} {ν₁ : U₁ → ℝ} {resp₁ : Cfg V → U₁ → Cfg V} {ν₂ : U₂ → ℝ}
    {resp₂ : Cfg V → U₂ → Cfg V} (h₁ : KWiseFresh k (respKernel ν₁ resp₁))
    (h₂ : KWiseFresh k (respKernel ν₂ resp₂)) (T : QTree (Fin M × Cfg V × V) O)
    (hT : T.Within (TrialBudget k) ∅) (o : O) :
    outLaw (trialAns resp₁) (trialLaw ν₁) T o = outLaw (trialAns resp₂) (trialLaw ν₂) T o :=
  outLaw_eq_of_cylProb_eq _ _ _ _ _
    (fun A hA α => by rw [cylProb_trial h₁ A hA α, cylProb_trial h₂ A hA α]) T hT o

/-- In particular every `k`-wise fresh rule responds to interventions as fresh noise does. -/
theorem trialLaw_eq_fresh {k : ℕ} {ν : U → ℝ} {resp : Cfg V → U → Cfg V}
    (h : KWiseFresh k (respKernel ν resp)) (T : QTree (Fin M × Cfg V × V) O)
    (hT : T.Within (TrialBudget k) ∅) (o : O) :
    outLaw (trialAns resp) (trialLaw ν) T o =
      outLaw (trialAns freshResp) (trialLaw (uniformLaw V)) T o := by
  refine trialLaw_eq h ?_ T hT o
  rw [respKernel_freshResp]
  exact kWiseFresh_freshKernel k

/-- Non-vacuity of the interventional hypotheses: the two-site rule with explicit fresh noise,
`Y = (X₁ + Z₀, X₀ + Z₁)` with `Z ∼ pairNoise`, is `1`-wise fresh. -/
theorem swapResp_kWiseFresh :
    KWiseFresh 1 (respKernel pairNoise fun x z => sitePerm (Equiv.swap (0 : Fin 2) 1) x + z) := by
  rw [respKernel_add]
  exact example_kWiseFresh.2.2.1

/-- An adaptive intervention on two trials: supply the input `0` on trial `0` and read site
`0`, then supply on trial `1` an input chosen from that answer and read site `1`. -/
def exampleIntervention : QTree (Fin 2 × Cfg (Fin 2) × Fin 2) (ZMod 2) :=
  query (0, 0, 0) fun b => query (1, fun _ => b, 1) fun b' => leaf (b + b')

theorem trialBudget_example : exampleIntervention.Within (TrialBudget 1) ∅ := by
  simp only [exampleIntervention, Within, TrialBudget, trialSites]
  decide

end Interventional

end Irrev.Observer
