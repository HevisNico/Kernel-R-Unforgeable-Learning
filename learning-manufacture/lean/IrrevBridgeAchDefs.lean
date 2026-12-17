import IrrevBridgeDeadlines

/-! # The effective channel of the bridge construction

Shared definitions for the attainability half of "The cost of hidden memory on graphs"
(Sections "Local masks on almost all of the expanding part" to "Equal preparation sets and
simultaneous reliability").

After undoing the known permutation `L₀` of the active sites, the construction turns every
deadline into one effective channel, eq. (effective):
`L₀^{-t} X_t = X₀ ⊕ W_t ⊕ E^{(t)}`, with `W_t` uniform on a subspace `W` and `E^{(t)}`
independent flips of rate `p_t`. This file fixes

* words on a finite set of active sites (`Word`), the Hamming weight `wt`;
* the product flip law `bern`, the uniform laws `unifSub` on a subspace and `unifSet` on a
  finite set of words;
* the effective channel `chan W q x y = Pr[x ⊕ w ⊕ e = y]`;
* deterministic decoders on words, one per deadline (`WDecs`), for the message tuples `Msg L`
  of `IrrevBridgeDeadlines`;
* the joint law `prepJoint` of a uniform tuple and a uniform initial word in its prepared set;
* `effErrs`, the error probabilities of the decoders at the deadlines
  `T_i = Δ_1 + ⋯ + Δ_i`, with the same marginalization as `stageErrs`.

The coding part bounds `effErrs` and the graph part realizes `effErrs` as the errors `errs` of a
`DeadlineScheme`.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real

/-- Words on the active sites. -/
abbrev Word (ι : Type*) := ι → ZMod 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamming weight of a word. -/
def wt (x : Word ι) : ℕ := #{i | x i ≠ 0}

/-- Independent flips of rate `q` on every site. -/
def bern (q : ℝ) (e : Word ι) : ℝ := ∏ i, if e i = 0 then 1 - q else q

open Classical in
/-- The uniform law on a subspace `W`. -/
def unifSub (W : Submodule (ZMod 2) (Word ι)) (w : Word ι) : ℝ :=
  if w ∈ W then (Nat.card W : ℝ)⁻¹ else 0

/-- The uniform law on a finite set of words. -/
def unifSet (A : Finset (Word ι)) (x : Word ι) : ℝ :=
  if x ∈ A then (#A : ℝ)⁻¹ else 0

/-- **The effective channel** at flip rate `q`: the law of `y = x ⊕ w ⊕ e` with `w` uniform on
`W` and `e` independent flips of rate `q`. -/
def chan (W : Submodule (ZMod 2) (Word ι)) (q : ℝ) (x y : Word ι) : ℝ :=
  ∑ w, unifSub W w * bern q (y - x - w)

/-- Deterministic decoders on words, one per deadline; the `i`-th returns the word `M_i`. -/
inductive WDecs (ι : Type*) : List (ℕ × ℕ) → Type _
  | nil : WDecs ι []
  | cons {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (d : Word ι → Fin x.1) (tail : WDecs ι L) :
      WDecs ι (x :: L)

/-- The joint law of `(M, X₀)`: the tuple `M` is uniform and `X₀` is uniform on `prep M`. -/
def prepJoint {L : List (ℕ × ℕ)} (prep : Msg L → Finset (Word ι)) (a : Msg L) (x : Word ι) :
    ℝ :=
  (Fintype.card (Msg L) : ℝ)⁻¹ * unifSet (prep a) x

/-- **The effective error probabilities.** For the list `L` of pairs `(|M_i|, Δ_i)`, a law `ψ` of
`(M, X₀)` and decoders `ds`, the `i`-th entry is the probability that the `i`-th decoder, reading
the effective channel at flip rate `p_{T_i}` with `T_i = t + Δ_1 + ⋯ + Δ_i`, does not return
`M_i`. As in `stageErrs`, the earlier words are summed out before the next deadline. -/
def effErrs (W : Submodule (ZMod 2) (Word ι)) (p : ℝ) :
    (L : List (ℕ × ℕ)) → ℕ → (Msg L → Word ι → ℝ) → WDecs ι L → List ℝ
  | [], _, _, _ => []
  | x :: L, t, ψ, .cons d ds =>
    (∑ a : Fin x.1 × Msg L, ∑ x₀, ψ a x₀ *
        ∑ y, chan W (ptime p (t + x.2)) x₀ y * (if d y = a.1 then 0 else 1)) ::
      effErrs W p L (t + x.2) (fun b x₀ => ∑ a₁ : Fin x.1, ψ (a₁, b) x₀) ds

theorem effErrs_length (W : Submodule (ZMod 2) (Word ι)) (p : ℝ) :
    ∀ (L : List (ℕ × ℕ)) (t : ℕ) (ψ : Msg L → Word ι → ℝ) (ds : WDecs ι L),
      (effErrs W p L t ψ ds).length = L.length
  | [], _, _, .nil => rfl
  | x :: L, t, ψ, .cons d ds => by
    simp only [effErrs, List.length_cons, effErrs_length W p L _ _ ds]

end Irrev.Bridge.Ach
