module

public import ExposureParseval
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Shared model for one-bit leakage from shifted tables (consensus.tex).
A hidden index `x` in a finite binary space `X` and a seed `u` in a finite binary
space `U` are uniform. Read `j` has a bit table `T_j : X → F₂` and a binary linear
shift `M_j : U → X`; it returns `Z_j = T_j(x + M_j u)`. Signs are `sign z = (-1)^z`.
The interfaces `TopBound`, `BottomBound` and `TraceFacts` state the estimates
(eq:top), (eq:bottom) and the field facts of the paper as explicit propositions. -/
@[expose] public section
noncomputable section
namespace Leak
open Finset Exposure
open scoped BigOperators Classical ProbeBounds.Sampling

/-! ### Tables, shifts and reads -/

/-- `b` reads of a hidden index, indexed by `ι`: bit tables `T_j : X → F₂` and
binary linear shift maps `M_j : U → X` (the `n × r` matrices). -/
structure System (ι X U : Type) [AddCommGroup X] [Module F X] [AddCommGroup U]
    [Module F U] where
  table : ι → X → F
  shift : ι → U →ₗ[F] X

variable {ι X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]

/-- The read bits `Z_j = T_j(x + M_j u)` in bit notation. -/
def System.read (S : System ι X U) (x : X) (u : U) : ι → F :=
  fun j => S.table j (x + S.shift j u)

/-- Rank promise: every stack of at most `t` distinctly indexed shift matrices has full
row rank, that is the stacked map `u ↦ (M_j u)_{j ∈ s}` is onto. -/
def RankPromise (M : ι → U →ₗ[F] X) (t : ℕ) : Prop :=
  ∀ s : Finset ι, s.card ≤ t → Function.Surjective (fun u : U => fun j : s => M j u)

/-- Every table takes both values (constant reads are dropped in the paper). -/
def System.Nonconstant (S : System ι X U) : Prop :=
  ∀ j, ∃ y y', S.table j y ≠ S.table j y'

/-- The parity `χ_s(z) = ∏_{j ∈ s} z_j` of read signs. -/
def chi (s : Finset ι) (z : ι → F) : ℝ := ∏ j ∈ s, sign (z j)

/-- Real degree at most `M` on the sign cube: a combination of parities of size at most `M`. -/
def DegreeLE [Fintype ι] (P : (ι → F) → ℝ) (M : ℕ) : Prop :=
  ∃ c : Finset ι → ℝ, (∀ s, M < s.card → c s = 0) ∧ ∀ z, P z = ∑ s, c s * chi s z

/-- Binary degree at most `D`: the multilinear polynomial over `F₂` has degree at most `D`. -/
def BinDegreeLE [Fintype ι] (f : (ι → F) → F) (D : ℕ) : Prop :=
  ∃ c : Finset ι → F, (∀ s, D < s.card → c s = 0) ∧ ∀ z, f z = ∑ s, c s * ∏ j ∈ s, z j

/-! ### Laws -/

section Laws
variable [Fintype X] [Fintype U]

/-- Probability of an event under uniform independent `x` and `u`. -/
def prob (P : X → U → Prop) : ℝ := 𝔼 x, 𝔼 u, if P x u then (1:ℝ) else 0

/-- The actual joint law of the read vector `Z`. -/
def System.law (S : System ι X U) (z : ι → F) : ℝ := prob fun x u => S.read x u = z

/-- The joint law of a function `D` of the index together with `Z`. -/
def System.jointLaw {Y : Type} (S : System ι X U) (D : X → Y) (p : Y × (ι → F)) : ℝ :=
  prob fun x u => D x = p.1 ∧ S.read x u = p.2

/-- The conditional law `L(Z | D = a)`. -/
def System.condLaw {Y : Type} (S : System ι X U) (D : X → Y) (a : Y) (z : ι → F) : ℝ :=
  S.jointLaw D (a, z) / prob fun x (_ : U) => D x = a

/-- The individual law of read `j`: its address is uniform, so this is the law of `T_j`
at a uniform point. -/
def System.marginal (S : System ι X U) (j : ι) (a : F) : ℝ :=
  𝔼 y : X, if S.table j y = a then (1:ℝ) else 0

/-- The product law `ρ` of the individual read laws. -/
def System.prodLaw [Fintype ι] (S : System ι X U) (z : ι → F) : ℝ :=
  ∏ j, S.marginal j (z j)

/-- The mean sign `β_j = E Z_j`. -/
def System.bias (S : System ι X U) (j : ι) : ℝ := 𝔼 y : X, sign (S.table j y)

/-- `a_j = √(1 - β_j²)`. -/
def System.spread (S : System ι X U) (j : ι) : ℝ := Real.sqrt (1 - S.bias j ^ 2)

/-- The normalized local basis vector `ψ_j(z_j) = (z_j - β_j)/a_j`. -/
def System.psi (S : System ι X U) (j : ι) (a : F) : ℝ := (sign a - S.bias j) / S.spread j

/-- `ψ_s(z) = ∏_{j ∈ s} ψ_j(z_j)`, an orthonormal basis of `L²(ρ)`. -/
def System.psiSet (S : System ι X U) (s : Finset ι) (z : ι → F) : ℝ :=
  ∏ j ∈ s, S.psi j (z j)

/-- The coefficient `C_g(s) = E g(x) ψ_s(Z)` of the signed density of a sign `g = (-1)^g`. -/
def System.coef (S : System ι X U) (g : X → F) (s : Finset ι) : ℝ :=
  𝔼 x, 𝔼 u, sign (g x) * S.psiSet s (S.read x u)

/-- The signed density `V = Σ_s C_g(s) ψ_s` relative to `ρ`. -/
def System.density [Fintype ι] (S : System ι X U) (g : X → F) (z : ι → F) : ℝ :=
  ∑ s : Finset ι, S.coef g s * S.psiSet s z

/-- `‖P‖_{2,ρ}`. -/
def System.norm2 [Fintype ι] (S : System ι X U) (P : (ι → F) → ℝ) : ℝ :=
  Real.sqrt (∑ z, S.prodLaw z * P z ^ 2)

/-- `‖P‖_{1,ρ}`. -/
def System.norm1 [Fintype ι] (S : System ι X U) (P : (ι → F) → ℝ) : ℝ :=
  ∑ z, S.prodLaw z * |P z|

/-- `ε² = Σ_{b - |s| > m} C_g(s)²`, the squared `L²(ρ)` norm of `V_-`. -/
def System.bottomMass [Fintype ι] (S : System ι X U) (g : X → F) (m : ℕ) : ℝ :=
  ∑ s : Finset ι with m < Fintype.card ι - s.card, S.coef g s ^ 2

end Laws

/-- Total variation distance `TV(P,Q) = ½ Σ |P - Q|` of two finite laws. -/
def tv {α : Type} [Fintype α] (P Q : α → ℝ) : ℝ := (∑ a, |P a - Q a|) / 2

/-! ### Quantities of the index sign -/

section Sign
variable [Fintype X]

/-- `η(g) = E_{h,k} |E_x g(x)g(x+h)g(x+k)g(x+h+k)|`. -/
def eta (g : X → F) : ℝ :=
  𝔼 h, 𝔼 k, |𝔼 x, sign (g x + g (x + h) + g (x + k) + g (x + h + k))|

/-- All normalized Walsh coefficients of the sign `(-1)^g` are at most `B` in absolute value. -/
def FourierBound (g : X → F) (B : ℝ) : Prop :=
  ∀ l : Mask X, |coeff (fun x => sign (g x)) l| ≤ B

end Sign

/-- The width `t = ⌊N^τ⌋`. -/
def width (τ : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ) ^ τ⌋₊

/-! ### Interfaces to the other parts -/

/-- The square lemma of §square: for `4M ≤ t` and `|H| ≤ 3t - 8M`, every polynomial `P` of
real degree at most `M` satisfies `|E g(x) χ_H(Z) P(Z)|⁴ ≤ η(g) ‖P‖_{2,ρ}⁴`. -/
def SquareLemma : Prop :=
  ∀ (ι X U : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
    [AddCommGroup U] [Module F U] [Fintype U]
    (S : System ι X U) (t M : ℕ) (H : Finset ι) (g : X → F) (P : (ι → F) → ℝ),
    RankPromise S.shift t → 4 * M ≤ t → H.card + 8 * M ≤ 3 * t → DegreeLE P M →
    |𝔼 x, 𝔼 u, sign (g x) * chi H (S.read x u) * P (S.read x u)| ^ 4 ≤
      eta g * S.norm2 P ^ 4

/-- (eq:top) with the abstract `η(g)`: the square lemma for `H = [b]`, so `b ≤ 3t - 8M`.
With `η(g) ≤ 34/N` this is `|E g χ_{[b]} P| ≤ (34/N)^{1/4} ‖P‖_{2,ρ}`. -/
def TopBound : Prop :=
  ∀ (ι X U : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
    [AddCommGroup U] [Module F U] [Fintype U]
    (S : System ι X U) (t M : ℕ) (g : X → F) (P : (ι → F) → ℝ),
    RankPromise S.shift t → 4 * M ≤ t → Fintype.card ι + 8 * M ≤ 3 * t → DegreeLE P M →
    |𝔼 x, 𝔼 u, sign (g x) * chi univ (S.read x u) * P (S.read x u)| ^ 4 ≤
      eta g * S.norm2 P ^ 4

theorem SquareLemma.top (h : SquareLemma) : TopBound := by
  intro ι X U _ _ _ _ _ _ _ S t M g P hS hM hb hP
  exact h ι X U S t M univ g P hS hM (by rwa [card_univ]) hP

/-- (eq:bottom) with an abstract Fourier bound `B_g`: for `t = ⌊N^τ⌋`, `m = ⌊t/2048⌋`,
`b ≤ 2t + c√t`, nonconstant tables and the rank promise, eventually in `N`,
`ε² = Σ_{b-|S|>m} C_g(S)² ≤ K t^{d+1/2} B_g²`. With `B_g² ≤ 72/N` this is
`O(t^{d+1/2}/N)`. The constant `K` depends on `τ, c, d` only. -/
def BottomBound (τ c : ℝ) (d : ℕ) : Prop :=
  ∃ K : ℝ, ∃ N₀ : ℕ, ∀ (ι X U : Type) [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
    [AddCommGroup U] [Module F U] [Fintype U]
    (S : System ι X U) (g : X → F) (B : ℝ),
    N₀ ≤ Fintype.card X → S.Nonconstant →
    RankPromise S.shift (width τ (Fintype.card X)) →
    (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
      c * Real.sqrt (width τ (Fintype.card X)) →
    FourierBound g B →
    S.bottomMass g (width τ (Fintype.card X) / 2048) ≤
      K * (width τ (Fintype.card X) : ℝ) ^ ((d:ℝ) + 1/2) * B ^ 2

/-- The cubic trace sign `x ↦ Tr(λ x⁷)` on a finite field of characteristic two. -/
def cubicTrace (E : Type) [Field E] [Algebra F E] (lam : E) (x : E) : F :=
  Algebra.trace F E (lam * x ^ 7)

/-- §opposite: `η(g) ≤ 17/N'` for every nonzero trace multiplier. -/
def TraceEta : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (lam : E), lam ≠ 0 →
    eta (cubicTrace E lam) ≤ 17 / Fintype.card E

/-- §opposite, odd-power Weil bound for `λX⁷ + aX`: `B_g ≤ 6/√N'`. -/
def TraceFourier : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (lam : E), lam ≠ 0 →
    FourierBound (cubicTrace E lam) (6 / Real.sqrt (Fintype.card E))

/-- Nondegeneracy of the trace pairing: every binary linear form is `y ↦ Tr(λ y)`. -/
def TraceDual : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (φ : Mask E),
    ∃ lam : E, ∀ y, φ y = Algebra.trace F E (lam * y)

/-- The seventh power map is a permutation when `3 ∤ n'`, so `D` is uniform. -/
def SeventhPower : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
    ¬ 3 ∣ Module.finrank F E → Function.Bijective (fun x : E => x ^ 7)

/-- The field facts used by Theorem 1 (part `weil`). -/
def TraceFacts : Prop := TraceEta ∧ TraceFourier ∧ TraceDual ∧ SeventhPower

/-! ### The consensus problem (§task) -/

/-- An input of consensus avoidance: `L` groups of `b` tables with shift maps and one
common voter `f`. Votes are `V_i(x,u) = f((T_{ij}(x + M_{ij} u))_j)` in bit notation. -/
structure Consensus (X U : Type) [AddCommGroup X] [Module F X] [AddCommGroup U]
    [Module F U] (L b : ℕ) where
  table : Fin L → Fin b → X → F
  shift : Fin L → Fin b → U →ₗ[F] X
  voter : (Fin b → F) → F

namespace Consensus
variable {L b : ℕ} (C : Consensus X U L b)

/-- Group `i` as a system of `b` reads. -/
def group (i : Fin L) : System (Fin b) X U := ⟨C.table i, C.shift i⟩

/-- The vote `V_i(x,u)`. -/
def vote (i : Fin L) (x : X) (u : U) : F := C.voter ((C.group i).read x u)

/-- The support `Pr_{i ∈ [L]}[V_i(x,u) = y_x]` of a word `y` at index `x` and seed `u`. -/
def support (y : X → F) (x : X) (u : U) : ℝ :=
  ((univ.filter fun i => C.vote i x u = y x).card : ℝ) / L

/-- A seed witnesses `y` if some index has support at most `3/5`. -/
def Witness (y : X → F) (u : U) : Prop := ∃ x, C.support y x u ≤ 3/5

/-- The witness seeds of `y`. -/
def witnesses [Fintype U] (y : X → F) : Finset U := univ.filter (C.Witness y)

/-- `y` is a valid answer: at least `2^⌊√r⌋` distinct seeds witness it. -/
def Avoids [Fintype U] (r : ℕ) (y : X → F) : Prop := 2 ^ Nat.sqrt r ≤ (C.witnesses y).card

/-- The positions `(i,j)` of all groups with their shift maps. -/
def shifts : Fin L × Fin b → U →ₗ[F] X := fun p => C.shift p.1 p.2

end Consensus

/-- A balanced table. -/
def Balanced [Fintype X] (T : X → F) : Prop := 𝔼 y, sign (T y) = 0

end Leak
