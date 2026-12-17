module

public import IrrevObserverKernel

/-! # Long records of a chain with `k`-wise fresh kernel

Second layer of the observer part ("From one step to arbitrarily long records",
`papers/local-arrow-of-time/arrow.tex`). Paths of `t + 1` frames are maps
`ω : Fin (t + 1) → Cfg V`; more generally a process with frames indexed by a finite type `F` is a
weight function `ρ : (F → Cfg V) → ℝ`.

Definitions.
* `chainLaw μ P t` : the law of the path `(X₀, …, X_t)` of the Markov chain with initial law
  `μ` and kernel `P`: `μ(ω₀) ∏_{i<t} P(ω_i, ω_{i+1})`.
* `recordMass ρ S a` : the probability that every frame `i` shows the pattern `a i` on the
  sites of `S i`.
* `UniformRecords k ρ` : every record with at most `k` sites per frame has the probability of
  independent fair bits, `∏_i 2^{-|S i|}`.
* `revPath ρ` : the law of the movie played backwards, `ω ↦ ρ (ω ∘ rev)`.
* `prodLaw ν` : independent frames with laws `ν i`.

Main results.
1. `uniformRecords_chainLaw` (peeling): if `μ` is `k`-wise uniform (e.g. the uniform law) and
   `P` is `k`-wise fresh, the chain has uniform records, for every length. The proof peels
   the times in reverse order: given the whole past, the pattern of the last frame has
   probability `2^{-|S t|}` (`recordMass_chainLaw_succ`).
2. `revPath_chainLaw` : the stationary chain from the uniform law, played backwards, is the
   chain from the uniform law with kernel `revKernel P` (no hypothesis is needed for this
   identity; under `UniformStationary P` the kernel `revKernel P` is Markov,
   `isMarkovKernel_revKernel`). `uniformRecords_revPath` : it has uniform records when
   `revKernel P` is `k`-wise fresh.
3. `uniformRecords_prodLaw` : independent frames with `k`-wise uniform laws have uniform
   records; `UniformRecords.sum_eq_one` : a process with uniform records has total mass one.
-/

@[expose] public section
noncomputable section

namespace Irrev.Observer

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The law of the path `(X₀, …, X_t)` of the Markov chain with initial law `μ` and kernel
`P`. -/
def chainLaw (μ : Cfg V → ℝ) (P : Cfg V → Cfg V → ℝ) (t : ℕ) (ω : Fin (t + 1) → Cfg V) : ℝ :=
  μ (ω 0) * ∏ i : Fin t, P (ω i.castSucc) (ω i.succ)

section Records

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The probability of a record: every frame `i` shows the pattern `a i` on the sites of
`S i`. -/
def recordMass (ρ : (F → Cfg V) → ℝ) (S : F → Finset V) (a : F → Cfg V) : ℝ :=
  ∑ ω with ∀ i, ∀ v ∈ S i, ω i v = a i v, ρ ω

/-- Uniform records at budget `k`: every observation of at most `k` sites per frame, over all
frames, has the law of independent fair bits. -/
def UniformRecords (k : ℕ) (ρ : (F → Cfg V) → ℝ) : Prop :=
  ∀ S : F → Finset V, (∀ i, (S i).card ≤ k) → ∀ a : F → Cfg V,
    recordMass ρ S a = ∏ i, (1 / 2 : ℝ) ^ (S i).card

/-- A process with uniform records has total mass one. -/
theorem UniformRecords.sum_eq_one {k : ℕ} {ρ : (F → Cfg V) → ℝ} (h : UniformRecords k ρ) :
    ∑ ω, ρ ω = 1 := by
  have := h (fun _ => ∅) (fun _ => by simp) 0
  simpa [recordMass] using this

/-- Independent frames, frame `i` with law `ν i`. -/
def prodLaw (ν : F → Cfg V → ℝ) (ω : F → Cfg V) : ℝ :=
  ∏ i, ν i (ω i)

theorem recordMass_prodLaw (ν : F → Cfg V → ℝ) (S : F → Finset V) (a : F → Cfg V) :
    recordMass (prodLaw ν) S a = ∏ i, cylMass (ν i) (S i) (a i) := by
  unfold recordMass prodLaw cylMass
  rw [prod_univ_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp [Fintype.mem_piFinset, mem_cyl]

theorem uniformRecords_prodLaw {k : ℕ} {ν : F → Cfg V → ℝ} (h : ∀ i, KWiseUniform k (ν i)) :
    UniformRecords k (prodLaw ν) := by
  intro S hS a
  rw [recordMass_prodLaw]
  exact prod_congr rfl fun i _ => h i (S i) (hS i) (a i)

end Records

section Chain

omit [Fintype V] [DecidableEq V] in
theorem chainLaw_snoc (μ : Cfg V → ℝ) (P : Cfg V → Cfg V → ℝ) (t : ℕ)
    (ω : Fin (t + 1) → Cfg V) (x : Cfg V) :
    chainLaw μ P (t + 1) (Fin.snoc (α := fun _ => Cfg V) ω x) =
      chainLaw μ P t ω * P (ω (Fin.last t)) x := by
  unfold chainLaw
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc, mul_assoc]

/-- One peeling step: given the whole past, the pattern of the last frame has probability
`2^{-|S|}`. -/
theorem recordMass_chainLaw_succ {k : ℕ} {μ : Cfg V → ℝ} {P : Cfg V → Cfg V → ℝ}
    (hP : KWiseFresh k P) (t : ℕ) (S : Fin (t + 2) → Finset V)
    (hS : (S (Fin.last (t + 1))).card ≤ k) (a : Fin (t + 2) → Cfg V) :
    recordMass (chainLaw μ P (t + 1)) S a =
      recordMass (chainLaw μ P t) (fun i => S i.castSucc) (fun i => a i.castSucc) *
        (1 / 2 : ℝ) ^ (S (Fin.last (t + 1))).card := by
  unfold recordMass
  rw [sum_filter, sum_filter, sum_mul]
  rw [← (Fin.snocEquiv fun _ => Cfg V).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  have hlast := hP (ω (Fin.last t)) _ hS (a (Fin.last (t + 1)))
  unfold cylMass cyl at hlast
  rw [sum_filter] at hlast
  have key : ∀ x, (Fin.snocEquiv fun _ => Cfg V) (x, ω) = Fin.snoc (α := fun _ => Cfg V) ω x :=
    fun _ => rfl
  simp only [key, chainLaw_snoc]
  rw [← hlast, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.forall_fin_succ' (n := t + 1), Fin.snoc_castSucc, Fin.snoc_last]
  rw [ite_zero_mul_ite_zero]
  congr 1

/-- Long records (peeling the times in reverse order): a chain whose initial law is `k`-wise
uniform and whose kernel is `k`-wise fresh has uniform records, at every length. -/
theorem uniformRecords_chainLaw {k : ℕ} {μ : Cfg V → ℝ} {P : Cfg V → Cfg V → ℝ}
    (hμ : KWiseUniform k μ) (hP : KWiseFresh k P) (t : ℕ) :
    UniformRecords k (chainLaw μ P t) := by
  induction t with
  | zero =>
    intro S hS a
    unfold recordMass chainLaw
    rw [Fin.prod_univ_one, ← hμ (S 0) (hS 0) (a 0), cylMass, cyl, sum_filter, sum_filter]
    rw [← (Equiv.funUnique (Fin 1) (Cfg V)).symm.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    simp [Fin.forall_fin_one]
  | succ t ih =>
    intro S hS a
    rw [recordMass_chainLaw_succ hP t S (hS _) a, ih _ (fun i => hS _) _]
    conv_rhs => rw [Fin.prod_univ_castSucc]

end Chain

section Reversal

variable {F : Type*}

/-- The law of the movie played backwards. -/
def revPath {t : ℕ} (ρ : (Fin (t + 1) → Cfg V) → ℝ) (ω : Fin (t + 1) → Cfg V) : ℝ :=
  ρ (ω ∘ Fin.rev)

omit [DecidableEq V] in
/-- The chain from the uniform law played backwards is the chain from the uniform law with the
reversed kernel. -/
theorem revPath_chainLaw (P : Cfg V → Cfg V → ℝ) (t : ℕ) :
    revPath (chainLaw (uniformLaw V) P t) = chainLaw (uniformLaw V) (revKernel P) t := by
  funext ω
  unfold revPath chainLaw
  simp only [revKernel_apply, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  congr 1
  exact Equiv.prod_comp (Fin.revPerm (n := t)) fun j => P (ω j.succ) (ω j.castSucc)

/-- The reversed movie of a chain from the uniform law has uniform records when the reversed
kernel is `k`-wise fresh. -/
theorem uniformRecords_revPath {k : ℕ} {P : Cfg V → Cfg V → ℝ}
    (hR : KWiseFresh k (revKernel P)) (t : ℕ) :
    UniformRecords k (revPath (chainLaw (uniformLaw V) P t)) := by
  rw [revPath_chainLaw]
  exact uniformRecords_chainLaw (kWiseUniform_uniformLaw k) hR t

end Reversal

end Irrev.Observer
