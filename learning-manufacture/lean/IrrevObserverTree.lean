module

public import IrrevObserverRecords

/-! # Adaptive observers: finite decision trees with a budget per frame

Third layer of the observer part (`papers/local-arrow-of-time/arrow.tex`, "What any sequence of
local tests can see": "Fix the observer's private coins. A consistent adaptive transcript fixes
one such pattern, regardless of the order in which the frames were inspected. Repeated
observations give the same answer. This proves equality of all transcript laws").

Generic layer. A world `w : W` (finite, with weights `ρ : W → ℝ`) answers every query `q : Q`
by the bit `ev w q`. An adaptive observer is a finite decision tree `QTree Q O`: an internal
node queries one bit and branches on its value, a leaf carries an output in `O`. Queries may be
repeated and asked in any order. `T.run ans` is the output reached against the answers `ans`,
`T.trace ans` the list of the queries and answers met on the way, `T.withTrace` the observer
which outputs its full transcript together with its output (`run_withTrace`).
`T.Within Adm A` : every root-to-leaf path, started with the set `A` of earlier queries,
queries a set satisfying `Adm`.

Main results.
1. `outLaw_eq_of_cylProb_eq` : if two weighted worlds give the same probability to every
   pattern on every admissible set of queries, every observer whose paths are admissible has
   the same output law in both. `RandObserver.law_eq` : the same for observers with private
   coins (a finite mixture of trees). `transcriptLaw_eq` : the same for the law of the full
   transcript. `trace_consistent` : repeated queries return the same answer.
2. Movies. Frames `F`, sites `V`, queries `(i, v) : F × V`, answers `ω i v`. `FrameBudget k A`
   : at most `k` distinct sites per frame; `Budget k T` : every path of `T` respects it.
   `movieLaw_eq_of_uniformRecords` : all processes with uniform records at budget `k` give
   every budget-`k` observer the same output law; `movieRandLaw_eq_of_uniformRecords` and
   `movieTranscriptLaw_eq_of_uniformRecords` for private coins and full transcripts.

Observers are finite trees on a fixed finite set of frames. An unbounded observation is
determined by its finite cylinders, i.e. by finite trees on finitely many frames.
-/

@[expose] public section
noncomputable section

namespace Irrev.Observer

open Finset

/-- A finite adaptive observer: an internal node `query q next` asks the bit `q` and continues
with `next b` on the answer `b`; a leaf `leaf o` outputs `o`. -/
inductive QTree (Q : Type*) (O : Type*) where
  | leaf : O → QTree Q O
  | query : Q → (ZMod 2 → QTree Q O) → QTree Q O

namespace QTree

variable {Q O O' : Type*}

/-- The output reached against the answers `ans`. -/
def run (ans : Q → ZMod 2) : QTree Q O → O
  | leaf o => o
  | query q f => (f (ans q)).run ans

/-- The queries asked against the answers `ans`, with their answers, in order. -/
def trace (ans : Q → ZMod 2) : QTree Q O → List (Q × ZMod 2)
  | leaf _ => []
  | query q f => (q, ans q) :: (f (ans q)).trace ans

/-- Relabel the leaves. -/
def map (g : O → O') : QTree Q O → QTree Q O'
  | leaf o => leaf (g o)
  | query q f => query q fun b => (f b).map g

/-- The observer which outputs its full transcript together with its output. -/
def withTrace : QTree Q O → QTree Q (List (Q × ZMod 2) × O)
  | leaf o => leaf ([], o)
  | query q f => query q fun b => (f b).withTrace.map fun p => ((q, b) :: p.1, p.2)

section Within

variable [DecidableEq Q]

/-- Every root-to-leaf path, started with the set `A` of earlier queries, queries a set
satisfying `Adm`. -/
def Within (Adm : Finset Q → Prop) : QTree Q O → Finset Q → Prop
  | leaf _, A => Adm A
  | query q f, A => ∀ b, (f b).Within Adm (insert q A)

theorem within_map (Adm : Finset Q → Prop) (g : O → O') :
    ∀ (T : QTree Q O) (A : Finset Q), T.Within Adm A → (T.map g).Within Adm A
  | leaf _, _, h => h
  | query _ f, _, h => fun b => within_map Adm g (f b) _ (h b)

theorem within_withTrace (Adm : Finset Q → Prop) :
    ∀ (T : QTree Q O) (A : Finset Q), T.Within Adm A → T.withTrace.Within Adm A
  | leaf _, _, h => h
  | query _ f, _, h => fun b => within_map Adm _ _ _ (within_withTrace Adm (f b) _ (h b))

end Within

theorem run_map (g : O → O') (ans : Q → ZMod 2) :
    ∀ T : QTree Q O, (T.map g).run ans = g (T.run ans)
  | leaf _ => rfl
  | query q f => run_map g ans (f (ans q))

theorem run_withTrace (ans : Q → ZMod 2) :
    ∀ T : QTree Q O, T.withTrace.run ans = (T.trace ans, T.run ans)
  | leaf _ => rfl
  | query q f => by
    simp only [withTrace, run, trace, run_map, run_withTrace ans (f (ans q))]

/-- Every recorded answer is the true answer. -/
theorem trace_answer (ans : Q → ZMod 2) :
    ∀ (T : QTree Q O), ∀ p ∈ T.trace ans, p.2 = ans p.1
  | leaf _, p, hp => by simp [trace] at hp
  | query q f, p, hp => by
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact trace_answer ans (f (ans q)) p hp

/-- Repeated observations give the same answer. -/
theorem trace_consistent (ans : Q → ZMod 2) (T : QTree Q O) {q : Q} {b b' : ZMod 2}
    (h : (q, b) ∈ T.trace ans) (h' : (q, b') ∈ T.trace ans) : b = b' :=
  (trace_answer ans T _ h).trans (trace_answer ans T _ h').symm

end QTree

section Generic

open QTree

variable {W W₁ W₂ Q O : Type*} [Fintype W] [Fintype W₁] [Fintype W₂] [DecidableEq Q]
  [DecidableEq O]

/-- Rewriting the condition of an `if` by an equivalence, whatever the decision procedures. -/
theorem ite_congr_iff {α : Type*} {P R : Prop} {_ : Decidable P} {_ : Decidable R} (h : P ↔ R)
    (a b : α) : (if P then a else b) = if R then a else b := by
  have := propext h
  subst this
  congr

/-- The probability under the weights `ρ` that the answers agree with `α` on the set `A`. -/
def cylProb (ev : W → Q → ZMod 2) (ρ : W → ℝ) (A : Finset Q) (α : Q → ZMod 2) : ℝ :=
  ∑ w with ∀ q ∈ A, ev w q = α q, ρ w

/-- The law of the output of the observer `T`. -/
def outLaw (ev : W → Q → ZMod 2) (ρ : W → ℝ) (T : QTree Q O) (o : O) : ℝ :=
  ∑ w with T.run (ev w) = o, ρ w

/-- The probability that the answers agree with `α` on `A` and `T` outputs `o`. -/
def jointLaw (ev : W → Q → ZMod 2) (ρ : W → ℝ) (A : Finset Q) (α : Q → ZMod 2)
    (T : QTree Q O) (o : O) : ℝ :=
  ∑ w with (∀ q ∈ A, ev w q = α q) ∧ T.run (ev w) = o, ρ w

omit [Fintype W] [DecidableEq O] in
theorem agree_insert_update {ans α : Q → ZMod 2} {A : Finset Q} {q : Q} (hq : q ∉ A)
    (b : ZMod 2) :
    (∀ q' ∈ insert q A, ans q' = Function.update α q b q') ↔
      ans q = b ∧ ∀ q' ∈ A, ans q' = α q' := by
  rw [forall_mem_insert, Function.update_self]
  refine and_congr Iff.rfl (forall₂_congr fun q' hq' => ?_)
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hq' hq)]

/-- One query: a repeated query is answered by the pattern, a new one splits the pattern. -/
theorem jointLaw_query (ev : W → Q → ZMod 2) (ρ : W → ℝ) (A : Finset Q) (α : Q → ZMod 2)
    (q : Q) (f : ZMod 2 → QTree Q O) (o : O) :
    jointLaw ev ρ A α (query q f) o =
      if q ∈ A then jointLaw ev ρ A α (f (α q)) o
      else ∑ b, jointLaw ev ρ (insert q A) (Function.update α q b) (f b) o := by
  unfold jointLaw
  simp only [sum_filter]
  split_ifs with hq
  · refine sum_congr rfl fun w _ => ite_congr_iff ?_ _ _
    simp only [run]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1 q hq] at h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h1 q hq]⟩
  · rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single (ev w q)]
    · refine ite_congr_iff ?_ _ _
      simp only [agree_insert_update hq, run, true_and]
    · intro b _ hb
      rw [ite_eq_right_iff]
      rintro ⟨h1, _⟩
      exact absurd ((agree_insert_update hq b).1 h1).1.symm hb
    · intro h; exact absurd (mem_univ _) h

/-- The induction behind `outLaw_eq_of_cylProb_eq`. -/
theorem jointLaw_eq (ev₁ : W₁ → Q → ZMod 2) (ρ₁ : W₁ → ℝ) (ev₂ : W₂ → Q → ZMod 2)
    (ρ₂ : W₂ → ℝ) (Adm : Finset Q → Prop)
    (h : ∀ A, Adm A → ∀ α, cylProb ev₁ ρ₁ A α = cylProb ev₂ ρ₂ A α) :
    ∀ (T : QTree Q O) (A : Finset Q) (α : Q → ZMod 2), T.Within Adm A → ∀ o,
      jointLaw ev₁ ρ₁ A α T o = jointLaw ev₂ ρ₂ A α T o
  | leaf o', A, α, hT, o => by
    unfold jointLaw
    by_cases ho : o' = o
    · simp only [run, ho, and_true]
      exact h A hT α
    · simp [run, ho]
  | query q f, A, α, hT, o => by
    rw [jointLaw_query, jointLaw_query]
    split_ifs with hq
    · refine jointLaw_eq ev₁ ρ₁ ev₂ ρ₂ Adm h (f (α q)) A α ?_ o
      have := hT (α q)
      rwa [insert_eq_of_mem hq] at this
    · exact sum_congr rfl fun b _ =>
        jointLaw_eq ev₁ ρ₁ ev₂ ρ₂ Adm h (f b) _ _ (hT b) o

/-- Equality of transcript laws: if two weighted worlds give the same probability to every
pattern on every admissible set of queries, every observer whose paths are admissible has the
same output law in both. -/
theorem outLaw_eq_of_cylProb_eq (ev₁ : W₁ → Q → ZMod 2) (ρ₁ : W₁ → ℝ) (ev₂ : W₂ → Q → ZMod 2)
    (ρ₂ : W₂ → ℝ) (Adm : Finset Q → Prop)
    (h : ∀ A, Adm A → ∀ α, cylProb ev₁ ρ₁ A α = cylProb ev₂ ρ₂ A α)
    (T : QTree Q O) (hT : T.Within Adm ∅) (o : O) :
    outLaw ev₁ ρ₁ T o = outLaw ev₂ ρ₂ T o := by
  have := jointLaw_eq ev₁ ρ₁ ev₂ ρ₂ Adm h T ∅ 0 hT o
  simpa [jointLaw, outLaw] using this

/-- The law of the full transcript (queries, answers and output). -/
def transcriptLaw (ev : W → Q → ZMod 2) (ρ : W → ℝ) (T : QTree Q O)
    (l : List (Q × ZMod 2) × O) : ℝ :=
  ∑ w with (T.trace (ev w), T.run (ev w)) = l, ρ w

theorem transcriptLaw_eq_outLaw (ev : W → Q → ZMod 2) (ρ : W → ℝ) (T : QTree Q O)
    (l : List (Q × ZMod 2) × O) : transcriptLaw ev ρ T l = outLaw ev ρ T.withTrace l := by
  simp only [transcriptLaw, outLaw, run_withTrace]

theorem transcriptLaw_eq (ev₁ : W₁ → Q → ZMod 2) (ρ₁ : W₁ → ℝ) (ev₂ : W₂ → Q → ZMod 2)
    (ρ₂ : W₂ → ℝ) (Adm : Finset Q → Prop)
    (h : ∀ A, Adm A → ∀ α, cylProb ev₁ ρ₁ A α = cylProb ev₂ ρ₂ A α)
    (T : QTree Q O) (hT : T.Within Adm ∅) (l : List (Q × ZMod 2) × O) :
    transcriptLaw ev₁ ρ₁ T l = transcriptLaw ev₂ ρ₂ T l := by
  rw [transcriptLaw_eq_outLaw, transcriptLaw_eq_outLaw]
  exact outLaw_eq_of_cylProb_eq ev₁ ρ₁ ev₂ ρ₂ Adm h _ (within_withTrace Adm T ∅ hT) l

/-- An observer with private coins: the coin outcome `c` (in a finite set) has probability
`weight c`, after which the observer follows the deterministic tree `tree c`. -/
structure RandObserver (C Q O : Type*) [Fintype C] where
  weight : C → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  weight_sum : ∑ c, weight c = 1
  tree : C → QTree Q O

/-- The output law of an observer with private coins. -/
def RandObserver.law {C : Type*} [Fintype C] (R : RandObserver C Q O)
    (ev : W → Q → ZMod 2) (ρ : W → ℝ) (o : O) : ℝ :=
  ∑ c, R.weight c * outLaw ev ρ (R.tree c) o

theorem RandObserver.law_eq {C : Type*} [Fintype C] (R : RandObserver C Q O)
    (ev₁ : W₁ → Q → ZMod 2) (ρ₁ : W₁ → ℝ) (ev₂ : W₂ → Q → ZMod 2) (ρ₂ : W₂ → ℝ)
    (Adm : Finset Q → Prop) (h : ∀ A, Adm A → ∀ α, cylProb ev₁ ρ₁ A α = cylProb ev₂ ρ₂ A α)
    (hR : ∀ c, (R.tree c).Within Adm ∅) (o : O) :
    R.law ev₁ ρ₁ o = R.law ev₂ ρ₂ o :=
  sum_congr rfl fun c _ => by
    rw [outLaw_eq_of_cylProb_eq ev₁ ρ₁ ev₂ ρ₂ Adm h (R.tree c) (hR c) o]

end Generic

section Movies

open QTree

variable {F V O : Type*} [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]
  [DecidableEq O]

/-- The answer of the movie `ω` to the query `(i, v)`: the bit at site `v` of frame `i`. -/
def movieAns (ω : F → Cfg V) (p : F × V) : ZMod 2 :=
  ω p.1 p.2

/-- The sites of frame `i` in the set of queries `A`. -/
def frameSites (A : Finset (F × V)) (i : F) : Finset V :=
  univ.filter fun v => (i, v) ∈ A

omit [Fintype F] in
theorem mem_frameSites {A : Finset (F × V)} {i : F} {v : V} : v ∈ frameSites A i ↔ (i, v) ∈ A := by
  simp [frameSites]

/-- At most `k` distinct sites in each frame. -/
def FrameBudget (k : ℕ) (A : Finset (F × V)) : Prop :=
  ∀ i, (frameSites A i).card ≤ k

/-- The observer's budget: along every path, at most `k` distinct sites in each frame
(frames may be revisited, in any order, and queries repeated). -/
def Budget (k : ℕ) (T : QTree (F × V) O) : Prop :=
  T.Within (FrameBudget k) ∅

/-- The output law of an observer of a movie with law `ρ`. -/
def movieLaw (ρ : (F → Cfg V) → ℝ) (T : QTree (F × V) O) (o : O) : ℝ :=
  outLaw movieAns ρ T o

/-- The law of the full transcript of an observer of a movie with law `ρ`. -/
def movieTranscriptLaw (ρ : (F → Cfg V) → ℝ) (T : QTree (F × V) O)
    (l : List ((F × V) × ZMod 2) × O) : ℝ :=
  transcriptLaw movieAns ρ T l

theorem cylProb_movieAns (ρ : (F → Cfg V) → ℝ) (A : Finset (F × V)) (α : F × V → ZMod 2) :
    cylProb movieAns ρ A α = recordMass ρ (frameSites A) (fun i v => α (i, v)) := by
  unfold cylProb recordMass
  simp only [sum_filter]
  refine sum_congr rfl fun ω _ => ite_congr_iff ?_ _ _
  simp only [mem_frameSites, movieAns]
  constructor
  · intro h i v hv; exact h (i, v) hv
  · intro h p hp; exact h p.1 p.2 hp

/-- Two processes with uniform records at budget `k` agree on every pattern of at most `k`
sites per frame. -/
theorem cylProb_eq_of_uniformRecords {k : ℕ} {ρ₁ ρ₂ : (F → Cfg V) → ℝ}
    (h₁ : UniformRecords k ρ₁) (h₂ : UniformRecords k ρ₂) (A : Finset (F × V))
    (hA : FrameBudget k A) (α : F × V → ZMod 2) :
    cylProb movieAns ρ₁ A α = cylProb movieAns ρ₂ A α := by
  rw [cylProb_movieAns, cylProb_movieAns, h₁ _ hA, h₂ _ hA]

/-- Every adaptive observer with at most `k` sites per frame has the same output law for all
processes with uniform records at budget `k`. -/
theorem movieLaw_eq_of_uniformRecords {k : ℕ} {ρ₁ ρ₂ : (F → Cfg V) → ℝ}
    (h₁ : UniformRecords k ρ₁) (h₂ : UniformRecords k ρ₂) (T : QTree (F × V) O)
    (hT : Budget k T) (o : O) : movieLaw ρ₁ T o = movieLaw ρ₂ T o :=
  outLaw_eq_of_cylProb_eq _ _ _ _ _ (cylProb_eq_of_uniformRecords h₁ h₂) T hT o

/-- The same for the full transcript. -/
theorem movieTranscriptLaw_eq_of_uniformRecords {k : ℕ} {ρ₁ ρ₂ : (F → Cfg V) → ℝ}
    (h₁ : UniformRecords k ρ₁) (h₂ : UniformRecords k ρ₂) (T : QTree (F × V) O)
    (hT : Budget k T) (l : List ((F × V) × ZMod 2) × O) :
    movieTranscriptLaw ρ₁ T l = movieTranscriptLaw ρ₂ T l :=
  transcriptLaw_eq _ _ _ _ _ (cylProb_eq_of_uniformRecords h₁ h₂) T hT l

/-- The same for observers with private coins. -/
theorem movieRandLaw_eq_of_uniformRecords {k : ℕ} {ρ₁ ρ₂ : (F → Cfg V) → ℝ}
    (h₁ : UniformRecords k ρ₁) (h₂ : UniformRecords k ρ₂) {C : Type*} [Fintype C]
    (R : RandObserver C (F × V) O) (hR : ∀ c, Budget k (R.tree c)) (o : O) :
    R.law movieAns ρ₁ o = R.law movieAns ρ₂ o :=
  R.law_eq _ _ _ _ _ (cylProb_eq_of_uniformRecords h₁ h₂) hR o

end Movies

end Irrev.Observer
